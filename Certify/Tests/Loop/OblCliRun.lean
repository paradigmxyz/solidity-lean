import Certify.Loop.OblCli

/-! Runs the loop CLI commands under `lake env lean --run` (before they are registered in `Certify.Cli`). -/

unsafe def main (args : List String) : IO UInt32 := do
  Lean.enableInitializersExecution
  match args with
  | "loop-obligations" :: rest => Certify.Loop.OblCli.obligations rest
  | "loop-while-probe" :: rest => Certify.Loop.OblCli.whileProbe rest
  | _ => Certify.Loop.OblCli.usageError "loop-obligations | loop-while-probe"
