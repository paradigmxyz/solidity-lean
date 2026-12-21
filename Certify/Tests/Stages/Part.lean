import Certify.Stages.Part
import counter.gen.Counter.Manifest
import counter.gen.Counter.Stage0
import counter.gen.Counter.Sched
import counter.gen.Counter.Evm1
import counter.gen.Counter.Evm2
import counter.gen.Counter.Evm3
import counter.gen.Counter.Evm4
import counter.gen.Counter.Evm5
import counter.gen.Counter.Bytecode

/-! Tests of the stage parts of `#certify` on Counter's committed export: a request whose
`stage_manifest` names the export, and the reports the parts write beside it. -/

open Lean

/-- A theorem's name in a `lean_report`. -/
structure ReportName where
  name : String
  deriving FromJson

/-- A `lean_report` body's theorems' names. -/
structure ReportNames where
  theorems : Array ReportName
  deriving FromJson

#certify run_evm5 "Certify/Tests/Stages/fixtures/counter_request.json"
#certify assembly "Certify/Tests/Stages/fixtures/counter_request.json"

/-- info: true -/
#guard_msgs in #eval show IO Unit from do
  let p : System.FilePath := "Certify/Tests/Stages/fixtures/Certify.Tests.Stages.Part.report.json"
  let s ← IO.FS.readFile p
  IO.FS.removeFile p
  let r : ReportNames ← IO.ofExcept (Json.parse s >>= Certify.Schema.openEnvelope "lean_report" >>= fromJson?)
  let names := r.theorems.map (·.name)
  IO.println (names.contains "SolarTV.Milestone.Counter.walk_eq" &&
    names.contains "SolarTV.Milestone.Counter.decodes")

-- The run part added its theorem; its report was the module's until the next part wrote it (one
-- part per module in a run's plan).
example : True := by have := @SolarTV.Milestone.Counter.evm5_run; trivial
