let read_file = path => In_channel.with_open_bin(path, In_channel.input_all);

let rec grain_sources = (~root, relative_dir) => {
  let dir = Filename.concat(root, relative_dir);
  Sys.readdir(dir)
  |> Array.to_list
  |> List.sort(String.compare)
  |> List.concat_map(entry => {
       let relative_path =
         relative_dir == "" ? entry : relative_dir ++ "/" ++ entry;
       let path = Filename.concat(root, relative_path);
       if (Sys.is_directory(path)) {
         entry == "node_modules" || entry == "target"
           ? [] : grain_sources(~root, relative_path);
       } else if (Filename.check_suffix(entry, ".gr")) {
         [(relative_path, read_file(path))];
       } else {
         [];
       };
     });
};

let () = {
  let (version, stdlib_dir, runner_path, output_path) =
    switch (Sys.argv) {
    | [|_, version, stdlib_dir, runner_path, output_path|] => (
        version,
        stdlib_dir,
        runner_path,
        output_path,
      )
    | _ =>
      prerr_endline("usage: embed VERSION STDLIB_DIR RUNNER_JS OUTPUT_ML");
      exit(1);
    };
  let stdlib_files =
    stdlib_dir == "" ? [] : grain_sources(~root=stdlib_dir, "");
  let runner = read_file(runner_path);
  let stdlib_digest =
    stdlib_files
    |> List.concat_map(((path, contents)) => [path, contents])
    |> String.concat("\000")
    |> Digest.string
    |> Digest.to_hex;
  Out_channel.with_open_bin(
    output_path,
    out => {
      Printf.fprintf(out, "let version = %S\n", version);
      Printf.fprintf(out, "let stdlib_digest = %S\n", stdlib_digest);
      Printf.fprintf(out, "let runner = %S\n", runner);
      Printf.fprintf(out, "let stdlib_files = [\n");
      List.iter(
        ((path, contents)) =>
          Printf.fprintf(out, "  (%S, %S);\n", path, contents),
        stdlib_files,
      );
      Printf.fprintf(out, "]\n");
    },
  );
};
