import Certify.Command

/-! Tests of `#certify`: an unregistered part is an error; a registered part reads the request
and writes its report beside it. -/

open Certify Lean Elab Command

/-- error: #certify: no part nosuchpart (is its module imported?) -/
#guard_msgs in #certify nosuchpart "Certify/Tests/fixtures/certify_request.json"

syntax "certify_selftest " str : command
elab_rules : command
  | `(certify_selftest $r) => runPart "selftest" r.getString do
    let c ← read
    PartM.record { name := "selftest.ok", status := .checked, statement := some c.req.name }
    PartM.probe "documents" (toJson c.req.documents.size)
macro_rules | `(#certify selftest $r) => `(certify_selftest $r)

#certify selftest "Certify/Tests/fixtures/certify_request.json"

/-- info: true -/
#guard_msgs in #eval show IO Unit from do
  let p : System.FilePath := "Certify/Tests/fixtures/Certify.Tests.Command.report.json"
  let s ← IO.FS.readFile p
  IO.FS.removeFile p
  let j ← IO.ofExcept (Json.parse s)
  let b ← IO.ofExcept (Schema.openEnvelope "lean_report" j)
  IO.println ((b.getObjValD "probes").getObjValD "documents" == (6 : Nat) &&
    b.getObjValD "tool" == "selftest")
