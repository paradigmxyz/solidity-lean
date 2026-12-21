import Certify.Modules

/-! # A run's module plan builds every module of the run it imports

A stage manifest without `Stage0` (an EVM IR stage alone) used to give a plan whose `Lowering`
imports `<name>.gen.<C>.Stage0`, which no module of the plan builds. The plan refuses it; with
`Stage0` it plans every module of the run that a module imports before that module. -/

open Certify.Schema Certify.Modules

namespace Certify.Tests.ModulesStage0

def demoReq : CertifyRequest := {
  name := "probe"
  contract := "C"
  module := "Certified.probe"
  tier := .compiled
  source := { path := "x.sol", sha256 := "" }
  documents := #[]
  constructorArgs := #[]
  lean := { heartbeats := 1, maxRecDepth := none }
  report := "report.json"
}

def demoInputs : Inputs := { genDir := ["gen", "C"], stages := #["Evm1"] }

/-- Whether every import of a module of the run (`probe.*`) is a module planned before it. -/
def closed (ps : Array Planned) : Bool := Id.run do
  for i in [0:ps.size] do
    for m in ps[i]!.imports do
      if m.startsWith "probe." && !((ps.extract 0 i).any (·.module == m)) then return false
  return true

def showPlan (inp : Inputs) : IO Unit :=
  match plan demoReq inp with
  | .error e => IO.println s!"REFUSED: {e}"
  | .ok ps => IO.println s!"ACCEPTED, planned Stage0: {ps.any (·.module == "probe.gen.C.Stage0")}, closed: {closed ps}"

/-- info: REFUSED: the stage manifest names no Stage0, the source stage the run's Lowering, loop cuts and backend match import -/
#guard_msgs in
#eval showPlan demoInputs

/-- info: ACCEPTED, planned Stage0: true, closed: true -/
#guard_msgs in
#eval showPlan { demoInputs with stages := #["Stage0", "Evm1"] }

end Certify.Tests.ModulesStage0
