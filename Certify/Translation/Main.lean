import Certify.Translation.Cli
import Certify.Translation.AnyProperty

/-! Run the same command with `lake env lean --run`, without linking an executable. -/

def main (args : List String) : IO UInt32 :=
  Certify.Translation.Cli.run args
