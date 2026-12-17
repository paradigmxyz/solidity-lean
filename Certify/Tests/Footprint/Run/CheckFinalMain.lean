import Certify.Audit.CheckFinal

/-! # check-final's checks in a process of their own

`lean --run Certify/Tests/Footprint/Run/CheckFinalMain.lean NAME PROOF_MODULE HEX ROOT` runs
`Certify.Audit.CheckFinal.check NAME PROOF_MODULE (some HEX) ROOT` and prints its result as one JSON
line (`Certify.Audit.emit`), exiting with its code. Certify/Tests/Footprint/Run/Check.lean runs it
with `Certify.Tests.LeanRun.leanRun`, under the cap its own module builds under: check-final imports
the statement's, the proof module's and the final's environments, which in the test module's
process would come on top of the ones it imported. -/

def main (args : List String) : IO UInt32 := do
  let [name, proofMod, hex, root] := args
    | IO.eprintln "usage: NAME PROOF_MODULE HEX ROOT"; return 2
  let (code, fields) ← Certify.Audit.CheckFinal.check name proofMod (some hex) root
  Certify.Audit.emit code fields
