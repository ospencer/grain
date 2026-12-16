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

let () = {
  C.main(~name="grain_link_flags", c => {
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
  });
};
