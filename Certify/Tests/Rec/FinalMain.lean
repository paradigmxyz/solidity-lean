import Certify.Rec.FinalCli
import Certify.Rec.SourceCli

/-! `lake env lean --run Certify/Tests/Rec/FinalMain.lean rec-final|rec-source ARGS…`: the two
commands without the registry (the parent registers them in Certify/Cli.lean). -/

def main : List String → IO UInt32
  | "rec-final" :: args => Certify.Rec.Final.runCli args
  | "rec-source" :: args => Certify.Rec.Source.runCli args
  | _ => Certify.Rec.Final.usageError "rec-final ARGS | rec-source ARGS"
