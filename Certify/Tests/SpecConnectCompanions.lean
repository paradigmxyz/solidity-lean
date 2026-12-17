import Certify.SpecConnect.Part

/-!
# A bundle the spec connection defines, beside constants already defined

The spec connection binds a contract's export by one rule (`bindContractExport`), whether its
bundle is imported or defined from the `spec_export` document: when the bundle is not defined, none
of the constants beside it (`_ghostSets`, `_ghostRefused`, `_ctor`, `_ctorRefused`,
`_ctorGhostSets`) may be defined either, whether the document states it or says it is absent.

The 2.4 fixture (Certify/Tests/fixtures/spec_export.json) states `Entry_ghostSets`,
`Entry_ghostRefused` and `Entry_ctorGhostSets`, and no constructor spec or refusal. Controls:
`certify_spec_bundle` beside an `_ctor` the document says is absent, and beside a `_ctorGhostSets`
it states with the same value, is refused and defines nothing; `#certify spec_connect` on a run whose
bundle is not defined, beside a constructor spec the document says is absent, is refused before
anything is proved, and its report has no theorem checked. The rule itself, on both paths, is tested
in Certify/Tests/SpecConnectReport.lean.
-/

open Lean Elab Command Certify Certify.Schema Certify.SpecConnect SolidCore.Spec

namespace Certify.Tests.Companions.Bundle

/-- A constructor spec beside `Entry`, which the fixture says is absent. -/
def Entry_ctor : List SpecFn × Nat × List Ty × List SolidCore.Spec.Term × List SolidCore.Spec.Term ×
    List SolidCore.Spec.Term := ([], 0, [], [], [], [])

/-- The constructor ghost assignments the fixture states, beside `Other`, with the fixture's value. -/
def Other_ctorGhostSets : List GhostSet := [("deployed", [], .lit 1)]

end Certify.Tests.Companions.Bundle

/-- error: certify_spec_bundle: Certify/Tests/fixtures/spec_export.json: Certify.Tests.Companions.Bundle.Entry_ctor is already defined, but the bundle Certify.Tests.Companions.Bundle.Entry is not, so the spec_export document cannot define them -/
#guard_msgs (whitespace := lax) in
certify_spec_bundle Certify.Tests.Companions.Bundle.Entry from "Certify/Tests/fixtures/spec_export.json"

/-- error: certify_spec_bundle: Certify/Tests/fixtures/spec_export.json: Certify.Tests.Companions.Bundle.Other_ctorGhostSets is already defined, but the bundle Certify.Tests.Companions.Bundle.Other is not, so the spec_export document cannot define them -/
#guard_msgs (whitespace := lax) in
certify_spec_bundle Certify.Tests.Companions.Bundle.Other from "Certify/Tests/fixtures/spec_export.json"

-- A refused bundle defines nothing.
#eval show MetaM Unit from do
  for b in [`Certify.Tests.Companions.Bundle.Entry, `Certify.Tests.Companions.Bundle.Other] do
    for s in ["", "_ghostSets", "_ghostRefused", "_ctorRefused"] do
      if (← getEnv).contains (b.appendAfter s) then throwError "{b.appendAfter s} was defined"

namespace Certify.Tests.AbsentRun.gen.Entry.Spec

/-- A constructor spec beside the run's bundle `Entry`, which is not defined and whose document says
the constructor spec is absent. -/
def Entry_ctor : List SpecFn × Nat × List Ty × List SolidCore.Spec.Term × List SolidCore.Spec.Term ×
    List SolidCore.Spec.Term := ([], 0, [], [], [.lit 1], [])

end Certify.Tests.AbsentRun.gen.Entry.Spec

namespace Certify.Tests.Companions

/-- The run's directory: its request, the fixture as its `spec_export` document, and its report. -/
def runDir : System.FilePath := ".lake/certify-companions"

/-- A request of the run `Certify.Tests.AbsentRun` (contract `Entry`) naming `doc`, the bytes of its
`spec_export` document `spec.json`, with its SHA-256. -/
def request (doc : ByteArray) : Json :=
  Json.mkObj [("schema", "solar-certify"), ("version", "2.4"), ("kind", "certify_request"),
    ("body", Json.mkObj [("any_caller", Json.bool true), ("constructor_args", Json.arr #[]),
      ("constructor_widths", Json.arr #[]), ("contract", "Entry"),
      ("documents", Json.arr #[Json.mkObj [("kind", "spec_export"), ("path", "spec.json"),
        ("sha256", Sha256.hexDigest doc)]]),
      ("lean", Json.mkObj [("heartbeats", 2000000), ("max_rec_depth", Json.null)]),
      ("module", "Certify.Tests.AbsentRun"), ("name", "absent_run"),
      ("negative", Json.mkObj [("expected_class", "stage mismatch"), ("id", "stage-opcode")]),
      ("report", "report.json"), ("routes", Json.arr #[]),
      ("source", Json.mkObj [("path", "absent_run.sol"), ("sha256", "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff")]),
      ("source_closure_sha256", Json.null),
      ("succeeds_witness", Json.mkObj [("args", Json.arr #["1", "0"]), ("arity", 2),
        ("function", "Entry.echo"), ("selector", 2404511224), ("value", "0")]),
      ("tier", "certified")])]

/-- One theorem of a `lean_report`, as this test reads it. -/
structure ReportTheorem where
  name : String
  status : String
  why : Option String
  deriving FromJson

/-- A `lean_report`'s body, as this test reads it. -/
structure Report where
  theorems : List ReportTheorem
  deriving FromJson

end Certify.Tests.Companions

#eval show IO Unit from do
  let d := Certify.Tests.Companions.runDir
  IO.FS.createDirAll d
  let doc ← IO.FS.readBinFile "Certify/Tests/fixtures/spec_export.json"
  IO.FS.writeBinFile (d / "spec.json") doc
  IO.FS.writeFile (d / "request.json") (Certify.Tests.Companions.request doc).compress

/-- error: spec_connect: Certify.Tests.AbsentRun.gen.Entry.Spec.Entry_ctor is already defined, but the bundle Certify.Tests.AbsentRun.gen.Entry.Spec.Entry is not, so the spec_export document cannot define them -/
#guard_msgs (whitespace := lax) in
#certify spec_connect ".lake/certify-companions/request.json"

-- The run defined nothing, and its report has one theorem, the module's, failed for that reason.
#eval show CommandElabM Unit from do
  let B := `Certify.Tests.AbsentRun.gen.Entry.Spec.Entry
  for s in ["", "_ghostSets", "_ghostRefused", "_ctorGhostSets"] do
    if (← getEnv).contains (B.appendAfter s) then throwError "{B.appendAfter s} was defined"
  let mod := (← getEnv).mainModule
  let (req, dir) ← (readRequest (Certify.Tests.Companions.runDir / "request.json") : IO _)
  let text ← IO.FS.readFile (reportPath dir req mod)
  let r : Certify.Tests.Companions.Report ← IO.ofExcept
    (parseDocument text >>= openEnvelope "lean_report" >>= fromJson?)
  let why := s!"spec_connect: {B.appendAfter "_ctor"} is already defined, but the bundle {B} is not, " ++
    "so the spec_export document cannot define them"
  match r.theorems with
  | [t] =>
    unless t.name == s!"{mod}" && t.status == "failed" && t.why == some why do
      throwError "the report has {t.name} {t.status}: {t.why}"
  | ts => throwError "the report has {ts.length} theorems: {ts.map (·.name)} {ts.map (·.status)}"
