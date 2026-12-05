import Certify.Cli

/-! # `lake exe certify`

Dispatches to the commands in `Certify.Cli`. Every command prints one JSON object on stdout and
exits 0 when what it checks holds, 1 when it does not (with the failure in the object), and 2 on a
usage or input error. -/

def main (args : List String) : IO UInt32 :=
  Certify.Cli.run args (rt := .production)
