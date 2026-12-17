import Certify.Stages.Part
import verify_counter.gen.Counter.Manifest
import verify_counter.gen.Counter.Evm11
import verify_counter.gen.Counter.Bytecode

/-! The assembly part on verify_counter's committed export, on the fixture request without its
recursion depth (`lean.max_rec_depth` null, so the command's default): the part does not raise the
depth past the request's, so it is refused, and every failure in its report has the class
`recursion_depth`. -/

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
  let p : System.FilePath := "Certify/Tests/Stages/fixtures/verify_counter/Certify.Tests.Stages.LimitsNull.report.json"
  let s ← IO.FS.readFile p
  IO.FS.removeFile p
  IO.ofExcept (Json.parse s >>= Certify.Schema.openEnvelope "lean_report" >>= fromJson?)

#guard_msgs (drop error) in
#certify assembly "Certify/Tests/Stages/fixtures/verify_counter/certify_request_depth_null.json"

/-- info: true -/
#guard_msgs in #eval show IO Unit from do
  let r ← takeReport
  let failed := r.theorems.filter (·.status != "checked")
  IO.println (!failed.isEmpty && failed.all (·.«class» == some "recursion_depth"))
