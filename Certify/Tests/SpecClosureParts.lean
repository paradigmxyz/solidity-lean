import SolidCore.Refinement.Solar.Events.Lowering
import events.gen.Events.Spec
import Certify.Data.Spec
import Certify.SpecConnect.Part

/-!
# A spec export's closure, checked on every path that reads it

The parts read the request's `spec_export` document themselves (`PartM.document?`), not through
`decodeSpecExport`, so each must refuse a closure solar's reader refuses before it declares
anything. Each case is a run directory holding a request and its `spec_export` document (with its
real SHA-256), built from the 2.4 fixture with a closure (`spec_export_closure.json`, contract
`Entry`), with the closure changed and nothing else:

* `digest`: `source_closure_sha256` set to 64 zeros;
* `twice`: the closure's sources listed twice.

Each is refused, with solar's words: by `CertifyRequest.document?` and the derived decoder (the
path the parts take), by `#certify spec` (no manifest, bundle or well-formedness theorem declared),
by `#certify spec_connect` on the same closure beside the whole `Events` bundle (no bundle bound,
no theorem proved, nothing reported checked) and by `certify_spec_bundle`. Positive controls: the
same runs with the closure unchanged read the document, declare the bundle and prove it well formed,
prove `Events.transfer`, and define the bundle, so each refusal is the closure's.
-/

open Lean Elab Command Certify Certify.Schema Certify.SpecConnect Certify.SpecConnect.SpecJson

namespace Certify.Tests.SpecClosureParts

/-- The scratch directory of these runs. -/
def dir : System.FilePath := ".lake/certify-spec-closure"

/-- A change to an export's closure. -/
inductive Change where
  | keep
  | digest
  | twice

/-- The export `e` with its closure changed. -/
def Change.apply (e : SpecExportJ) : Change → IO SpecExportJ
  | .keep => pure e
  | .digest => do
    let some c := e.closure | throw (IO.userError "the export has no closure")
    pure { e with closure := some { c with source_closure_sha256 := String.ofList (List.replicate 64 '0') } }
  | .twice => do
    let some c := e.closure | throw (IO.userError "the export has no closure")
    pure { e with closure := some { c with sources := c.sources ++ c.sources } }

/-- The 2.4 fixture with a closure (the contract `Entry`), decoded and checked. -/
def entryExport : IO SpecExportJ := do
  let text ← IO.FS.readFile "Certify/Tests/fixtures/spec_export_closure.json"
  IO.ofExcept (parseDocument text >>= openEnvelope "spec_export" >>= decodeSpecExport)

/-- The fixture's export, with its closure and manifest, exporting the whole `Events` bundle. -/
def eventsExport : IO SpecExportJ := do
  let e ← entryExport
  let c : ContractExportJ := {
    name := "Events", bundle := Certified.events.gen.Events.Spec.Events, facts := [], ctor_refused := none,
    ghost_refused := [], ghost_sets := [], ctor_ghost_sets := [], ctor_ghost_sets_declared := false,
    ctor_export := none }
  return { e with contracts := [c] }

/-- The request of the run `name` (module `module`) for `contract`, naming its `spec_export`
document `spec.json` with the SHA-256 `sha`. -/
def request (name contract module sha : String) : CertifyRequest :=
  { name, contract, module, tier := .certified,
    source := { path := s!"{name}.sol", sha256 := String.ofList (List.replicate 64 'f') },
    documents := #[{ kind := "spec_export", path := "spec.json", sha256 := sha }],
    constructorArgs := #[], lean := { heartbeats := 4000000, maxRecDepth := some 400000 },
    report := "report.json",
    succeedsWitness := some
      { function := "Events.transfer", selector := 217554442, arity := 2, args := #[⟨1⟩, ⟨0⟩],
        value := ⟨0⟩ } }

/-- Writes the run directory `dir / name`: the export `e` changed by `k`, and the request. -/
def writeRun (name contract module : String) (e : SpecExportJ) (k : Change) : IO Unit := do
  let d := dir / name
  IO.FS.createDirAll d
  writeDocument (d / "spec.json") "spec_export" (toJson (← k.apply e))
  let sha := Sha256.hexDigest (← IO.FS.readBinFile (d / "spec.json"))
  writeDocument (d / "request.json") "certify_request" (toJson (request name contract module sha))

/-- What reading the run's export as the parts read it gives (`CertifyRequest.document?`, which
decodes it once with the derived decoder, then the request's contract): the contract, or the
refusal. -/
def readAsParts (name : String) : IO String := do
  let (req, d) ← readRequest (dir / name / "request.json")
  try
    let some e ← req.document? SpecExportJ d "spec_export" | return "no spec_export"
    match e.contract req.contract with
    | .ok c => return s!"read {c.name}"
    | .error e => return s!"refused: {e}"
  catch e => return s!"refused: {e}"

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

/-- The report this module's last part wrote for the run `name`. -/
def report (name : String) : CommandElabM Report := do
  let mod := (← getEnv).mainModule
  let (req, d) ← (readRequest (dir / name / "request.json") : IO _)
  let text ← IO.FS.readFile (reportPath d req mod)
  IO.ofExcept (parseDocument text >>= openEnvelope "lean_report" >>= fromJson?)

/-- The run `name` was refused for `what`: its report has a theorem, none checked, one whose
reason says `what`, and none of `decls` is declared. -/
def refusedWith (name what : String) (decls : List Name) : CommandElabM Unit := do
  for n in decls do
    if (← getEnv).contains n then throwError "{name}: {n} was declared"
  let r ← report name
  if r.theorems.isEmpty then throwError "{name}: the report has no theorem"
  if r.theorems.any (·.status == "checked") then throwError "{name}: the report has a checked theorem"
  unless r.theorems.any (fun t => ((t.why.getD "").splitOn what).length > 1) do
    throwError "{name}: the report does not say {what}: {r.theorems.map (·.why)}"

/-- The wrong digest's refusal. -/
def digestWhy : String :=
  "source_closure_sha256 0000000000000000000000000000000000000000000000000000000000000000 is not 5d2d9e11b8fe1fa64f3db07e4f36703f41f05f25a180329ce99818e175cf10e9"

/-- The repeated source's refusal. -/
def twiceWhy : String := "source Entry.sol is listed twice"

/-- What `#certify spec` declares for the run `name`: the manifest, the bundle `Entry`, its
well-formedness theorem and the trusted list. -/
def specDecls (name : String) : List Name :=
  ["manifest", "Entry", "Entry_wf", "trusted"].map fun x =>
    `Certified ++ name.toName ++ `gen ++ `Entry ++ `Spec ++ x.toName

/-- What `#certify spec_connect` declares for the run `name` of the module `module`: the bundle
it binds and the theorem it proves. -/
def connectDecls (name module : String) : List Name :=
  [module.toName ++ `gen ++ `Events ++ `Spec ++ `Events, name.toName ++ `SpecConnect ++ `transfer_holds]

end Certify.Tests.SpecClosureParts

/-! The core modules of the three `spec_connect` runs: the committed `events` contract, as
`<module>.Lowering` states it. -/

namespace Certify.Tests.SpecClosureParts.RunOk.Lowering
abbrev «contract?» := SolidCore.Refinement.Solar.Events.contract?
abbrev fuel := SolidCore.Refinement.Solar.Events.fuel
theorem selector_eq : type_of% SolidCore.Refinement.Solar.Events.selector_eq :=
  SolidCore.Refinement.Solar.Events.selector_eq
theorem digest_eq : type_of% SolidCore.Refinement.Solar.Events.digest_eq :=
  SolidCore.Refinement.Solar.Events.digest_eq
end Certify.Tests.SpecClosureParts.RunOk.Lowering

namespace Certify.Tests.SpecClosureParts.RunDigest.Lowering
abbrev «contract?» := SolidCore.Refinement.Solar.Events.contract?
abbrev fuel := SolidCore.Refinement.Solar.Events.fuel
theorem selector_eq : type_of% SolidCore.Refinement.Solar.Events.selector_eq :=
  SolidCore.Refinement.Solar.Events.selector_eq
theorem digest_eq : type_of% SolidCore.Refinement.Solar.Events.digest_eq :=
  SolidCore.Refinement.Solar.Events.digest_eq
end Certify.Tests.SpecClosureParts.RunDigest.Lowering

namespace Certify.Tests.SpecClosureParts.RunTwice.Lowering
abbrev «contract?» := SolidCore.Refinement.Solar.Events.contract?
abbrev fuel := SolidCore.Refinement.Solar.Events.fuel
theorem selector_eq : type_of% SolidCore.Refinement.Solar.Events.selector_eq :=
  SolidCore.Refinement.Solar.Events.selector_eq
theorem digest_eq : type_of% SolidCore.Refinement.Solar.Events.digest_eq :=
  SolidCore.Refinement.Solar.Events.digest_eq
end Certify.Tests.SpecClosureParts.RunTwice.Lowering

open Certify.Tests.SpecClosureParts in
#eval show IO Unit from do
  let entry ← entryExport
  let events ← eventsExport
  writeRun "spec_ok" "Entry" "spec_ok" entry .keep
  writeRun "spec_digest" "Entry" "spec_digest" entry .digest
  writeRun "spec_twice" "Entry" "spec_twice" entry .twice
  writeRun "connect_ok" "Events" "Certify.Tests.SpecClosureParts.RunOk" events .keep
  writeRun "connect_digest" "Events" "Certify.Tests.SpecClosureParts.RunDigest" events .digest
  writeRun "connect_twice" "Events" "Certify.Tests.SpecClosureParts.RunTwice" events .twice

/-! ## The path the parts read the document by -/

/--
info: spec_ok: read Entry
spec_digest: refused: the request's spec_export document: Certify.SpecConnect.SpecJson.SpecExportJ.closure: source_closure_sha256 0000000000000000000000000000000000000000000000000000000000000000 is not 5d2d9e11b8fe1fa64f3db07e4f36703f41f05f25a180329ce99818e175cf10e9, the digest of its sources and remappings
spec_twice: refused: the request's spec_export document: Certify.SpecConnect.SpecJson.SpecExportJ.closure: source Entry.sol is listed twice
connect_ok: read Events
connect_digest: refused: the request's spec_export document: Certify.SpecConnect.SpecJson.SpecExportJ.closure: source_closure_sha256 0000000000000000000000000000000000000000000000000000000000000000 is not 5d2d9e11b8fe1fa64f3db07e4f36703f41f05f25a180329ce99818e175cf10e9, the digest of its sources and remappings
connect_twice: refused: the request's spec_export document: Certify.SpecConnect.SpecJson.SpecExportJ.closure: source Entry.sol is listed twice
-/
#guard_msgs in #eval show IO Unit from do
  for n in ["spec_ok", "spec_digest", "spec_twice", "connect_ok", "connect_digest", "connect_twice"] do
    IO.println s!"{n}: {← Certify.Tests.SpecClosureParts.readAsParts n}"

/-! ## `#certify spec` -/

/--
error: the request's spec_export document spec.json: Certify.SpecConnect.SpecJson.SpecExportJ.closure: source_closure_sha256 0000000000000000000000000000000000000000000000000000000000000000 is not 5d2d9e11b8fe1fa64f3db07e4f36703f41f05f25a180329ce99818e175cf10e9, the digest of its sources and remappings
-/
#guard_msgs (whitespace := lax) in
#certify spec ".lake/certify-spec-closure/spec_digest/request.json"
open Certify.Tests.SpecClosureParts in
run_cmd refusedWith "spec_digest" digestWhy (specDecls "spec_digest")

/--
error: the request's spec_export document spec.json: Certify.SpecConnect.SpecJson.SpecExportJ.closure: source Entry.sol is listed twice
-/
#guard_msgs (whitespace := lax) in
#certify spec ".lake/certify-spec-closure/spec_twice/request.json"
open Certify.Tests.SpecClosureParts in
run_cmd refusedWith "spec_twice" twiceWhy (specDecls "spec_twice")

-- Positive control: with the closure unchanged, the part declares the bundle and proves it well
-- formed.
#certify spec ".lake/certify-spec-closure/spec_ok/request.json"
example : Certified.spec_ok.gen.Entry.Spec.Entry.WF = true := Certified.spec_ok.gen.Entry.Spec.Entry_wf

/-! ## `#certify spec_connect` -/

/--
error: the request's spec_export document spec.json: Certify.SpecConnect.SpecJson.SpecExportJ.closure: source_closure_sha256 0000000000000000000000000000000000000000000000000000000000000000 is not 5d2d9e11b8fe1fa64f3db07e4f36703f41f05f25a180329ce99818e175cf10e9, the digest of its sources and remappings
-/
#guard_msgs (whitespace := lax) in
#certify spec_connect ".lake/certify-spec-closure/connect_digest/request.json"
open Certify.Tests.SpecClosureParts in
run_cmd refusedWith "connect_digest" digestWhy
            (connectDecls "connect_digest" "Certify.Tests.SpecClosureParts.RunDigest")

/--
error: the request's spec_export document spec.json: Certify.SpecConnect.SpecJson.SpecExportJ.closure: source Entry.sol is listed twice
-/
#guard_msgs (whitespace := lax) in
#certify spec_connect ".lake/certify-spec-closure/connect_twice/request.json"
open Certify.Tests.SpecClosureParts in
run_cmd refusedWith "connect_twice" twiceWhy
            (connectDecls "connect_twice" "Certify.Tests.SpecClosureParts.RunTwice")

-- Positive control: with the closure unchanged, the part binds the bundle and proves every
-- function, each reported checked.
#certify spec_connect ".lake/certify-spec-closure/connect_ok/request.json"

run_cmd do
  let r ← Certify.Tests.SpecClosureParts.report "connect_ok"
  let names := r.theorems.map (·.name)
  unless !r.theorems.isEmpty && r.theorems.all (·.status == "checked") &&
      names.contains "connect_ok.SpecConnect.transfer_holds" do
    throwError "connect_ok: the report has {names} {r.theorems.map (·.status)}"
  for n in Certify.Tests.SpecClosureParts.connectDecls "connect_ok" "Certify.Tests.SpecClosureParts.RunOk" do
    unless (← getEnv).contains n do throwError "connect_ok: {n} was not declared"
  for n in Certify.Tests.SpecClosureParts.specDecls "spec_ok" do
    unless (← getEnv).contains n do throwError "spec_ok: {n} was not declared"

/-! ## `certify_spec_bundle` -/

/--
error: certify_spec_bundle: .lake/certify-spec-closure/connect_digest/spec.json: spec_export: Certify.SpecConnect.SpecJson.SpecExportJ.closure: source_closure_sha256 0000000000000000000000000000000000000000000000000000000000000000 is not 5d2d9e11b8fe1fa64f3db07e4f36703f41f05f25a180329ce99818e175cf10e9, the digest of its sources and remappings
-/
#guard_msgs (whitespace := lax) in
certify_spec_bundle Certify.Tests.SpecClosureParts.DigestB from ".lake/certify-spec-closure/connect_digest/spec.json"

/--
error: certify_spec_bundle: .lake/certify-spec-closure/connect_twice/spec.json: spec_export: Certify.SpecConnect.SpecJson.SpecExportJ.closure: source Entry.sol is listed twice
-/
#guard_msgs (whitespace := lax) in
certify_spec_bundle Certify.Tests.SpecClosureParts.TwiceB from ".lake/certify-spec-closure/connect_twice/spec.json"

-- Positive control: with the closure unchanged, the bundle is defined from the document.
certify_spec_bundle Certify.Tests.SpecClosureParts.OkB from ".lake/certify-spec-closure/connect_ok/spec.json"
example : Certify.Tests.SpecClosureParts.OkB.spec.name = "Events" := rfl

run_cmd do
  for n in [`Certify.Tests.SpecClosureParts.DigestB, `Certify.Tests.SpecClosureParts.TwiceB] do
    if (← getEnv).contains n then throwError "{n} was declared"
