import Certify.Command

/-! Tests of `#certify`: an unregistered part is an error; a registered part reads the request
and writes its report beside it, with the documents it read (here only the request). -/

open Certify Lean Elab Command

/-- error: #certify: no part nosuchpart (is its module imported?) -/
#guard_msgs in #certify nosuchpart "Certify/Tests/fixtures/certify_request.json"

syntax "certify_selftest " str : command
elab_rules : command
  | `(certify_selftest $r) => runPart "selftest" r.getString do
    let c ← read
    PartM.record { name := "selftest.ok", status := .checked, statement := some c.req.name }
    PartM.probe "document_count" (toJson c.req.documents.size)
macro_rules | `(#certify selftest $r) => `(certify_selftest $r)

-- The fixture request, copied under the build directory, so the part writes its report beside the
-- copy and never into the source tree.
#eval show IO Unit from do
  let d : System.FilePath := ".lake/build/certify-tests/command"
  IO.FS.createDirAll d
  IO.FS.writeFile (d / "certify_request.json") (← IO.FS.readFile "Certify/Tests/fixtures/certify_request.json")

#certify selftest ".lake/build/certify-tests/command/certify_request.json"

/-- A document the report says the part read. -/
structure ReadDoc where
  kind : String
  path : String
  deriving FromJson

/-- The selftest's probes: what it read, and its own count of the request's documents. -/
structure SelftestProbes where
  documents : Array ReadDoc
  document_count : Nat
  deriving FromJson

/-- The selftest's `lean_report` body, as the test reads it. -/
structure SelftestReport where
  tool : String
  probes : SelftestProbes
  deriving FromJson

/-- info: true -/
#guard_msgs in #eval show IO Unit from do
  let p : System.FilePath := ".lake/build/certify-tests/command/Certify.Tests.Command.report.json"
  let s ← IO.FS.readFile p
  IO.FS.removeFile p
  let j ← IO.ofExcept (Json.parse s)
  let r : SelftestReport ← IO.ofExcept (fromJson? (← IO.ofExcept (Schema.openEnvelope "lean_report" j)))
  -- The runner's own probe: what the part read, the request first (this part reads no document).
  let read := match r.probes.documents with
    | #[d] => d.kind == "certify_request" && d.path == ".lake/build/certify-tests/command/certify_request.json"
    | _ => false
  IO.println (r.probes.document_count == 6 && read && r.tool == "selftest")
