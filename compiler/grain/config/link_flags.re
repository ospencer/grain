module C = Configurator.V1;

let () = {
  C.main(~name="grain_link_flags", c => {
    let link_flags =
      switch (
        C.ocaml_config_var(c, "system"),
        C.ocaml_config_var(c, "target"),
      ) {
      // libbinaryen is built for 11.0; without this the runner's SDK version becomes the minimum
      | (Some("macosx"), _) => ["-ccopt", "-mmacosx-version-min=11.0"]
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
