import Certify.Command

/-! Tests of `runPart`'s request digest: the report names the SHA-256 of the bytes the part's
request was decoded from, not of what the file holds when the report is written. A part reads the
request `Before`, records the name it elaborated, and replaces the file with a valid request
`After` before the report is written; the report's `certify_request` digest is `Before`'s. -/

open Lean Elab Command Certify Certify.Schema

def rdir : System.FilePath := ".lake/build/certify-tests/request-once"

/-- The fixture request's body, decoded once to edit its name. -/
def fixtureRequest : IO Json := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "Certify/Tests/fixtures/certify_request.json"))
  IO.ofExcept (openEnvelope "certify_request" j)

#eval show IO Unit from do
  IO.FS.createDirAll rdir
  let body ← fixtureRequest
  writeDocument (rdir / "race-request.json") "certify_request" (body.setObjVal! "name" "Before")
  writeDocument (rdir / "race-replacement.json") "certify_request" (body.setObjVal! "name" "After")
  IO.FS.writeFile (rdir / "before.sha256") (Sha256.hexDigest (← IO.FS.readBinFile (rdir / "race-request.json")))

set_option certify.reportDir ".lake/build/certify-tests/request-once"

-- The part replaces its own request while it runs.
run_cmd runPart "request_once" ".lake/build/certify-tests/request-once/race-request.json" do
  PartM.probe "elaborated_name" (toJson (← read).req.name)
  IO.FS.writeFile (rdir / "race-request.json") (← IO.FS.readFile (rdir / "race-replacement.json"))

/-- A document the report says the part read, with its digest. -/
structure ReadDoc where
  kind : String
  path : String
  sha256 : String
  deriving FromJson

/-- The part's probes: what it read, and the request name it elaborated. -/
structure RaceProbes where
  documents : Array ReadDoc
  elaborated_name : String
  deriving FromJson

/-- The part's `lean_report` body, as the test reads it. -/
structure RaceReport where
  probes : RaceProbes
  deriving FromJson

/-- info: elaborated Before, report names Before's bytes: true, the replacement's: false -/
#guard_msgs in #eval show IO Unit from do
  let p := rdir / "Certify.Tests.RequestOnce.report.json"
  let s ← IO.FS.readFile p
  IO.FS.removeFile p
  let r : RaceReport ← IO.ofExcept (Json.parse s >>= openEnvelope "lean_report" >>= fromJson?)
  let before ← IO.FS.readFile (rdir / "before.sha256")
  let after := Sha256.hexDigest (← IO.FS.readBinFile (rdir / "race-request.json"))
  -- The replacement is in place, and differs from what the part read.
  unless after != before do throw <| IO.userError "the replacement has the request's digest"
  let some d := r.probes.documents.find? (·.kind == "certify_request")
    | throw <| IO.userError "the report names no certify_request"
  IO.println s!"elaborated {r.probes.elaborated_name}, report names Before's bytes: {d.sha256 == before}, the replacement's: {d.sha256 == after}"
