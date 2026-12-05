import Certify.Stages.Part
import verify_counter.gen.Counter.Manifest
import verify_counter.gen.Counter.Evm11
import verify_counter.gen.Counter.Bytecode

/-! The assembly part on verify_counter's committed export runs within the request's limits and
never raises them, so the recursion depth it needs, deeper than Lean's default, comes from the
request: at the fixture request's own limits (`lean.max_rec_depth` 100000) every theorem checks.
Certify/Tests/Stages/LimitsNull.lean runs it without a recursion depth. -/

open Lean

/-- A theorem of a `lean_report`, as this test reads it. -/
structure LimitTheorem where
  name : String
  status : String
  «class» : Option String
  deriving FromJson

/-- A `lean_report` body's theorems. -/
structure LimitReport where
  theorems : Array LimitTheorem
  deriving FromJson

/-- The report the part wrote beside the fixture requests, read and removed. -/
def takeReport : IO LimitReport := do
  let p : System.FilePath := "Certify/Tests/Stages/fixtures/verify_counter/Certify.Tests.Stages.Limits.report.json"
  let s ← IO.FS.readFile p
  IO.FS.removeFile p
  IO.ofExcept (Json.parse s >>= Certify.Schema.openEnvelope "lean_report" >>= fromJson?)

#certify assembly "Certify/Tests/Stages/fixtures/verify_counter/certify_request.json"

/-- info: true -/
#guard_msgs in #eval show IO Unit from do
  let r ← takeReport
  IO.println (!r.theorems.isEmpty && r.theorems.all (·.status == "checked") &&
    r.theorems.any (·.name == "SolarTV.Milestone.VerifyCounter.walk_eq"))
