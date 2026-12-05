import Certify.Backend.Certificate
import Certify.Tests.Schema26

/-! # The backend parts' reports name their request

`backend_certificate` and `backend_receipt` run through `runPart`, so each one's report has the
`documents` probe every part's has: first `certify_request`, by the path the `#certify` line names and
the SHA-256 of the bytes the part read it from (once: `Certify.Tests.RequestOnce` shows a request
swapped mid-part does not change it), then each document the part read. Each part here runs on a
request whose run has no backend modules, so it refuses, and its report still names the request. -/

namespace Certify.Tests.Backend.Documents

open Lean Certify Certify.Schema

/-- Where the request and the reports are. -/
def ddir : System.FilePath := ".lake/build/certify-tests/backend-documents"

#eval show IO Unit from do
  IO.FS.createDirAll ddir
  IO.FS.writeFile (ddir / "request.json")
    (← Certify.Tests.Schema26.requestText "2.6" "\"budgets\": {}, \"heartbeats\": 200000, \"max_rec_depth\": null")

set_option certify.reportDir ".lake/build/certify-tests/backend-documents"

/-- A document a report says it read. -/
structure DocRead where
  kind : String
  path : String
  sha256 : String
  deriving FromJson

/-- The report's probes this test reads. -/
structure Probes where
  documents : Array DocRead
  deriving FromJson

/-- A part's report, as this test reads it. -/
structure Rep where
  module : String
  tool : String
  probes : Probes
  deriving FromJson

/-- What this module's report says its part read: the tool, the kinds, and whether the first is the
request by its path and the SHA-256 of its bytes. -/
def readsOf : IO String := do
  let p := ddir / "Certify.Tests.Backend.Documents.report.json"
  let r : Rep ← IO.ofExcept (Json.parse (← IO.FS.readFile p) >>= openEnvelope "lean_report" >>= fromJson?)
  IO.FS.removeFile p
  let req := (ddir / "request.json").toString
  let sha := Sha256.hexDigest (← IO.FS.readBinFile req)
  let first := match r.probes.documents[0]? with
    | some d => d.kind == "certify_request" && d.path == req && d.sha256 == sha
    | none => false
  return s!"{r.tool}: {r.probes.documents.map (·.kind)}, the request by path and digest: {first}"

#guard_msgs (drop error) in
#certify backend_certificate ".lake/build/certify-tests/backend-documents/request.json"

/-- info: "backend_certificate: #[certify_request], the request by path and digest: true" -/
#guard_msgs in #eval readsOf

#guard_msgs (drop error) in
#certify backend_receipt ".lake/build/certify-tests/backend-documents/request.json"

/-- info: "backend_receipt: #[certify_request], the request by path and digest: true" -/
#guard_msgs in #eval readsOf

end Certify.Tests.Backend.Documents
