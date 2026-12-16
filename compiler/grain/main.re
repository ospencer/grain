open Cmdliner;

let version = Embedded.version;

let rec make_directories = path =>
  if (!Sys.file_exists(path)) {
    make_directories(Filename.dirname(path));
    try(Sys.mkdir(path, 0o755)) {
    | Sys_error(_) when Sys.file_exists(path) => ()
    };
  };

let write_file = (path, contents) => {
  make_directories(Filename.dirname(path));
  Out_channel.with_open_bin(path, out =>
    Out_channel.output_string(out, contents)
  );
};

let rec remove_tree = path =>
  if (Sys.is_directory(path)) {
    Array.iter(
      entry => remove_tree(Filename.concat(path, entry)),
      Sys.readdir(path),
    );
    Sys.rmdir(path);
  } else {
    Sys.remove(path);
  };

let cache_dir = () => {
  let home = () => Option.value(~default=".", Sys.getenv_opt("HOME"));
  let base =
    switch (Sys.os_type, Sys.getenv_opt("XDG_CACHE_HOME")) {
    | ("Win32", _) =>
      Option.value(
        ~default=Filename.get_temp_dir_name(),
        Sys.getenv_opt("LOCALAPPDATA"),
      )
    | (_, Some(xdg_cache)) when xdg_cache != "" => xdg_cache
    | _ when Sys.file_exists("/System/Library") =>
      Filename.concat(home(), "Library/Caches")
    | _ => Filename.concat(home(), ".cache")
    };
  Filename.concat(base, "grain");
};

let unpack_once = (~name, files) => {
  let destination = Filename.concat(cache_dir(), name);
  if (!Sys.file_exists(destination)) {
    let staging = Printf.sprintf("%s.partial-%d", destination, Unix.getpid());
    List.iter(
      ((path, contents)) =>
        write_file(Filename.concat(staging, path), contents),
      files,
    );
    try(Sys.rename(staging, destination)) {
    | Sys_error(_) when Sys.file_exists(destination) => remove_tree(staging)
    };
  };
  destination;
};

let adjacent_stdlib = () => {
  let executable_dir = Filename.dirname(Sys.executable_name);
  List.find_opt(
    path => Sys.file_exists(path) && Sys.is_directory(path),
    [
      Filename.concat(executable_dir, "stdlib"),
      List.fold_left(
        Filename.concat,
        executable_dir,
        [Filename.parent_dir_name, "lib", "grain", "stdlib"],
      ),
    ],
  );
};

let stdlib_dir = () =>
  switch (adjacent_stdlib(), Embedded.stdlib_files) {
  | (Some(dir), _) => Some(dir)
  | (None, []) => None
  | (None, files) =>
    Some(unpack_once(~name="stdlib-" ++ Embedded.stdlib_digest, files))
  };

let runner_script = () => {
  let name = "run-" ++ Digest.to_hex(Digest.string(Embedded.runner));
  Filename.concat(
    unpack_once(~name, [("run.js", Embedded.runner)]),
    "run.js",
  );
};

let json_object = pairs =>
  Yojson.Safe.to_string(
    `Assoc(List.map(((k, v)) => (k, `String(v)), pairs)),
  );

let split_on_first = (~separator, string) =>
  switch (String.index_opt(string, separator)) {
  | Some(i) => (
      String.sub(string, 0, i),
      Some(String.sub(string, i + 1, String.length(string) - i - 1)),
    )
  | None => (string, None)
  };

external wasmtime_available: unit => bool = "grain_wasmtime_available";
external wasmtime_run:
  (string, array(string), array(string), array(string)) => int =
  "grain_wasmtime_run";

let run_with_wasmtime = (~preopens, ~env_vars, ~program_args, wasm_file) =>
  wasmtime_run(
    wasm_file,
    Array.of_list([wasm_file, ...program_args]),
    Array.of_list(
      List.map(((name, value)) => name ++ "=" ++ value, env_vars),
    ),
    Array.of_list(
      List.concat_map(((guest, host)) => [host, guest], preopens),
    ),
  );

let run_with_node = (~preopens, ~env_vars, ~program_args, wasm_file) => {
  let environment =
    Array.append(
      Unix.environment(),
      [|
        "PREOPENS=" ++ json_object(preopens),
        "ENV_VARS=" ++ json_object(env_vars),
      |],
    );
  let args =
    Array.of_list([
      "node",
      "--experimental-wasi-unstable-preview1",
      "--no-warnings",
      runner_script(),
      wasm_file,
      ...program_args,
    ]);
  switch (
    Unix.create_process_env(
      "node",
      args,
      environment,
      Unix.stdin,
      Unix.stdout,
      Unix.stderr,
    )
  ) {
  | pid =>
    switch (snd(Unix.waitpid([], pid))) {
    | WEXITED(code) => code
    | WSIGNALED(_)
    | WSTOPPED(_) => 1
    }
  | exception (Unix.Unix_error(Unix.ENOENT, _, _)) =>
    prerr_endline(
      "Running WebAssembly needs Node.js 22.13 or later on your PATH; `grain compile` works without it.",
    );
    1;
  };
};

let run_wasm = (~preopens, ~env_vars, ~program_args, wasm_file) => {
  let preopens =
    List.map(
      preopen => {
        let (guest, host) = split_on_first(~separator='=', preopen);
        (guest, Option.value(~default=guest, host));
      },
      preopens,
    );
  let env_vars =
    List.map(
      env_var => {
        let (name, value) = split_on_first(~separator='=', env_var);
        (name, Option.value(~default="", value));
      },
      env_vars,
    );
  let run = wasmtime_available() ? run_with_wasmtime : run_with_node;
  exit(run(~preopens, ~env_vars, ~program_args, wasm_file));
};

let preopens = {
  let doc = "Directory to preopen, as GUEST=HOST or DIR";
  Arg.(value & opt_all(string, []) & info(["dir"], ~docv="DIR", ~doc));
};

let env_vars = {
  let doc = "WASI environment variable, as NAME=VALUE";
  Arg.(value & opt_all(string, []) & info(["env"], ~docv="ENV", ~doc));
};

let run_cmd = (~program_args) => {
  let wasm_file = {
    let doc = "WebAssembly file to run";
    Arg.(
      required & pos(0, some(file), None) & info([], ~docv="FILE", ~doc)
    );
  };
  let ignored_arguments = Arg.(value & pos_right(0, string, []) & info([]));
  Cmd.v(
    Cmd.info("run", ~doc="Run a wasm file via Grain's WASI runner"),
    Term.(
      Grain_utils.Config.with_cli_options(
        (preopens, env_vars, wasm_file, _ignored_arguments) =>
        run_wasm(~preopens, ~env_vars, ~program_args, wasm_file)
      )
      $ preopens
      $ env_vars
      $ wasm_file
      $ ignored_arguments
    ),
  );
};

let compile_and_run_cmd = (~program_args) => {
  let compile_and_run = (input_path, output, preopens, env_vars) => {
    Compile_command.grainc(false, input_path, output);
    let wasm_file =
      switch (output) {
      | Some(file) => file
      | None =>
        Grain.Compile.default_wasm_filename(
          Grain_utils.Filepath.to_string(input_path),
        )
      };
    run_wasm(~preopens, ~env_vars, ~program_args, wasm_file);
  };
  Cmd.v(
    Cmd.info("grain", ~version, ~doc="Compile and run Grain programs"),
    Term.(
      Grain_utils.Config.with_cli_options(compile_and_run)
      $ Compile_command.input_filename
      $ Compile_command.output_filename
      $ preopens
      $ env_vars
    ),
  );
};

let subcommands = (~program_args) => [
  Compile_command.cmd(~name="compile"),
  run_cmd(~program_args),
  Doc_command.cmd(~name="doc"),
  Format_command.cmd(~name="format"),
  Lsp_command.cmd(~name="lsp"),
];

let is_option = String.starts_with(~prefix="-");

let rec split_option_values =
  fun
  | [value, ...rest] when !is_option(value) => {
      let (values, rest) = split_option_values(rest);
      ([value, ...values], rest);
    }
  | rest => ([], rest);

let rec expand_variadic_options =
  fun
  | [("--env" | "--dir") as option, ...rest] => {
      switch (split_option_values(rest)) {
      | ([], rest) => [option, ...expand_variadic_options(rest)]
      | (values, rest) =>
        List.concat_map(value => [option, value], values)
        @ expand_variadic_options(rest)
      };
    }
  | [arg, ...rest] => [arg, ...expand_variadic_options(rest)]
  | [] => [];

let translate_node_cli_flag =
  fun
  | "--release" => "--profile=release"
  | "-S" => "--stdlib"
  | "-v" => "--version"
  | flag => flag;

let split_program_args = argv =>
  switch (List.find_index((==)("--"), argv)) {
  | Some(i) => (
      List.filteri((j, _) => j < i, argv),
      List.filteri((j, _) => j > i, argv),
    )
  | None => (argv, [])
  };

let use_bundled_stdlib_unless_given = grain_args => {
  let stdlib_given =
    Sys.getenv_opt("GRAIN_STDLIB") != None
    || List.exists(
         arg =>
           arg == "--stdlib" || String.starts_with(~prefix="--stdlib=", arg),
         grain_args,
       );
  if (!stdlib_given) {
    Option.iter(Unix.putenv("GRAIN_STDLIB"), stdlib_dir());
  };
};

let grain_cmd = (~program_args, grain_args) => {
  let subcommands = subcommands(~program_args);
  let is_group_argument = argument =>
    argument == "-h"
    || argument == "--version"
    || String.starts_with(~prefix="--help", argument)
    || List.exists(cmd => Cmd.name(cmd) == argument, subcommands);
  let runs_a_subcommand =
    switch (grain_args) {
    | [_] => true
    | [_, first, ..._] => is_group_argument(first)
    | [] => false
    };
  if (runs_a_subcommand) {
    Cmd.group(
      Cmd.info(
        "grain",
        ~version,
        ~doc="Compile and run Grain programs",
        ~man=[
          `S(Manpage.s_description),
          `P(
            "$(b,grain) $(i,FILE) compiles $(i,FILE) and runs it. Arguments after $(b,--) are passed to the program.",
          ),
        ],
      ),
      subcommands,
    );
  } else {
    compile_and_run_cmd(~program_args);
  };
};

let () = {
  let (grain_args, program_args) =
    split_program_args(Array.to_list(Sys.argv));
  let grain_args =
    expand_variadic_options(List.map(translate_node_cli_flag, grain_args));
  use_bundled_stdlib_unless_given(grain_args);
  switch (
    Cmd.eval_value(
      ~argv=Array.of_list(grain_args),
      grain_cmd(~program_args, grain_args),
    )
  ) {
  | Error(_) => exit(1)
  | _ => ()
  };
};
