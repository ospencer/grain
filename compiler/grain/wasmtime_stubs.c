#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include <caml/alloc.h>
#include <caml/memory.h>
#include <caml/mlvalues.h>
#include <caml/signals.h>

#ifdef GRAIN_WITH_WASMTIME

#include <wasi.h>
#include <wasmtime.h>

static char **copy_string_array(value strings, size_t *length) {
  *length = Wosize_val(strings);
  char **copies = calloc(*length + 1, sizeof(char *));
  for (size_t i = 0; i < *length; i++) {
    copies[i] = strdup(String_val(Field(strings, i)));
  }
  return copies;
}

static void free_string_array(char **strings, size_t length) {
  for (size_t i = 0; i < length; i++) {
    free(strings[i]);
  }
  free(strings);
}

static void print_error(const char *context, wasmtime_error_t *error) {
  wasm_name_t message;
  wasmtime_error_message(error, &message);
  fprintf(stderr, "%s: %.*s\n", context, (int)message.size, message.data);
  wasm_byte_vec_delete(&message);
}

static void print_trap(wasm_trap_t *trap) {
  wasm_name_t message;
  wasm_trap_message(trap, &message);
  fprintf(stderr, "%.*s\n", (int)message.size, message.data);
  wasm_byte_vec_delete(&message);
}

static int read_file(const char *path, wasm_byte_vec_t *bytes) {
  FILE *file = fopen(path, "rb");
  if (file == NULL) {
    return 0;
  }
  fseek(file, 0, SEEK_END);
  long size = ftell(file);
  fseek(file, 0, SEEK_SET);
  wasm_byte_vec_new_uninitialized(bytes, size);
  size_t read = fread(bytes->data, 1, size, file);
  fclose(file);
  return read == (size_t)size;
}

static wasi_config_t *make_wasi_config(char **argv, size_t argc, char **env,
                                       size_t envc, char **preopens,
                                       size_t preopen_count) {
  wasi_config_t *wasi = wasi_config_new();
  wasi_config_set_argv(wasi, argc, (const char **)argv);

  const char **names = calloc(envc + 1, sizeof(char *));
  const char **values = calloc(envc + 1, sizeof(char *));
  for (size_t i = 0; i < envc; i++) {
    char *separator = strchr(env[i], '=');
    *separator = '\0';
    names[i] = env[i];
    values[i] = separator + 1;
  }
  wasi_config_set_env(wasi, envc, names, values);
  free(names);
  free(values);

  for (size_t i = 0; i + 1 < preopen_count; i += 2) {
    if (!wasi_config_preopen_dir(wasi, preopens[i], preopens[i + 1], true)) {
      fprintf(stderr, "Unable to preopen directory: %s\n", preopens[i]);
    }
  }

  wasi_config_inherit_stdin(wasi);
  wasi_config_inherit_stdout(wasi);
  wasi_config_inherit_stderr(wasi);
  return wasi;
}

static int run(const char *path, char **argv, size_t argc, char **env,
               size_t envc, char **preopens, size_t preopen_count) {
  wasm_config_t *config = wasm_config_new();
  wasmtime_config_wasm_gc_set(config, true);
  wasmtime_config_wasm_function_references_set(config, true);
  wasmtime_config_wasm_exceptions_set(config, true);
  wasmtime_config_wasm_tail_call_set(config, true);
  // a cache that fails to load only costs compile time
  wasmtime_error_t *cache_error = wasmtime_config_cache_config_load(config, NULL);
  if (cache_error != NULL) {
    wasmtime_error_delete(cache_error);
  }
  wasm_engine_t *engine = wasm_engine_new_with_config(config);

  int exit_code = 1;
  wasm_byte_vec_t bytes;
  if (!read_file(path, &bytes)) {
    fprintf(stderr, "Unable to read file: %s\n", path);
    wasm_engine_delete(engine);
    return exit_code;
  }

  wasmtime_module_t *module = NULL;
  wasmtime_error_t *error =
      wasmtime_module_new(engine, (uint8_t *)bytes.data, bytes.size, &module);
  wasm_byte_vec_delete(&bytes);
  if (error != NULL) {
    print_error("Unable to compile WebAssembly module", error);
    wasmtime_error_delete(error);
    wasm_engine_delete(engine);
    return exit_code;
  }

  wasmtime_store_t *store = wasmtime_store_new(engine, NULL, NULL);
  wasmtime_context_t *context = wasmtime_store_context(store);
  wasmtime_linker_t *linker = wasmtime_linker_new(engine);

  error = wasmtime_linker_define_wasi(linker);
  if (error == NULL) {
    error = wasmtime_context_set_wasi(
        context,
        make_wasi_config(argv, argc, env, envc, preopens, preopen_count));
  }
  if (error == NULL) {
    error = wasmtime_linker_module(linker, context, "", 0, module);
  }

  wasmtime_func_t start;
  if (error == NULL) {
    error = wasmtime_linker_get_default(linker, context, "", 0, &start);
  }

  if (error != NULL) {
    print_error("Unable to instantiate WebAssembly module", error);
    wasmtime_error_delete(error);
  } else {
    wasm_trap_t *trap = NULL;
    error = wasmtime_func_call(context, &start, NULL, 0, NULL, 0, &trap);
    if (error != NULL) {
      if (!wasmtime_error_exit_status(error, &exit_code)) {
        print_error("Error", error);
        exit_code = 1;
      }
      wasmtime_error_delete(error);
    } else if (trap != NULL) {
      print_trap(trap);
      wasm_trap_delete(trap);
      exit_code = 1;
    } else {
      exit_code = 0;
    }
  }

  wasmtime_linker_delete(linker);
  wasmtime_store_delete(store);
  wasmtime_module_delete(module);
  wasm_engine_delete(engine);
  return exit_code;
}

CAMLprim value grain_wasmtime_available(value unit) { return Val_true; }

CAMLprim value grain_wasmtime_run(value path, value argv, value env,
                                  value preopens) {
  CAMLparam4(path, argv, env, preopens);
  char *path_copy = strdup(String_val(path));
  size_t argc, envc, preopen_count;
  char **argv_copy = copy_string_array(argv, &argc);
  char **env_copy = copy_string_array(env, &envc);
  char **preopens_copy = copy_string_array(preopens, &preopen_count);

  fflush(stdout);
  caml_enter_blocking_section();
  int exit_code = run(path_copy, argv_copy, argc, env_copy, envc,
                      preopens_copy, preopen_count);
  fflush(stdout);
  fflush(stderr);
  caml_leave_blocking_section();

  free(path_copy);
  free_string_array(argv_copy, argc);
  free_string_array(env_copy, envc);
  free_string_array(preopens_copy, preopen_count);
  CAMLreturn(Val_int(exit_code));
}

#else

CAMLprim value grain_wasmtime_available(value unit) { return Val_false; }

CAMLprim value grain_wasmtime_run(value path, value argv, value env,
                                  value preopens) {
  return Val_int(1);
}

#endif
