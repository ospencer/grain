let () =
  switch (Cmdliner.Cmd.eval_value(Compile_command.cmd(~name=Sys.argv[0]))) {
  | Error(_) => exit(1)
  | _ => ()
  };
