module C = Configurator.V1;

let libbinaryen_macos_deployment_target = "11.0";

let homebrew_static_zstd =
  List.find_opt(
    Sys.file_exists,
    [
      "/usr/local/opt/zstd/lib/libzstd.a",
      "/opt/homebrew/opt/zstd/lib/libzstd.a",
    ],
  );

let wasmtime_dir = () =>
  switch (Sys.getenv_opt("GRAIN_WASMTIME")) {
  | Some(dir) when dir != "" => Some(dir)
  | _ =>
    let fetched =
      Filename.concat(Filename.dirname(Sys.getcwd()), "wasmtime");
    Sys.file_exists(Filename.concat(fetched, "include"))
      ? Some(fetched) : None;
  };

let () = {
  C.main(~name="grain_native_flags", c => {
    let link_flags =
      switch (
        C.ocaml_config_var(c, "system"),
        C.ocaml_config_var(c, "target"),
      ) {
      | (Some("macosx"), _) =>
        let deployment_target = [
          "-ccopt",
          "-mmacosx-version-min=" ++ libbinaryen_macos_deployment_target,
        ];
        // compiler-libs links -lzstd, which is Homebrew's dylib when OCaml found one at configure time
        switch (homebrew_static_zstd) {
        | Some(archive) =>
          deployment_target
          @ ["-ccopt", archive, "-ccopt", "-Wl,-dead_strip_dylibs"]
        | None => deployment_target
        };
      // Alpine's gcc makes -static mean static-pie, which the OCaml runtime crashes under
      | (_, Some(target)) when String.ends_with(~suffix="musl", target) => [
          "-ccopt",
          "-static",
          "-ccopt",
          "-no-pie",
        ]
      | _ => []
      };

    C.Flags.write_sexp("link_flags.sexp", link_flags);

    let (wasmtime_c_flags, wasmtime_library_flags) =
      switch (wasmtime_dir()) {
      | Some(dir) =>
        let rust_system_libraries =
          switch (C.ocaml_config_var(c, "system")) {
          | Some("mingw64") => [
              "-lws2_32",
              "-luserenv",
              "-lbcrypt",
              "-lntdll",
              "-ladvapi32",
              "-lole32",
              "-lshell32",
              "-lkernel32",
            ]
          | Some("macosx") => []
          | _ => ["-lpthread", "-ldl", "-lm"]
          };
        (
          ["-DGRAIN_WITH_WASMTIME", "-I" ++ Filename.concat(dir, "include")],
          [Filename.concat(dir, Filename.concat("lib", "libwasmtime.a"))]
          @ rust_system_libraries,
        );
      | _ => ([], [])
      };
    C.Flags.write_sexp("wasmtime_c_flags.sexp", wasmtime_c_flags);
    C.Flags.write_sexp(
      "wasmtime_library_flags.sexp",
      List.concat_map(flag => ["-cclib", flag], wasmtime_library_flags),
    );
  });
};
