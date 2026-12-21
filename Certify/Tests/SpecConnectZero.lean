import SolidCore.Refinement.Solar.Events.Lowering
import events.gen.Events.Spec
import Certify.SpecConnect.Part

/-!
# The spec connection proves something, or is refused

A spec connection that selects no function spec, or proves no theorem, is refused, never a
success: `certify_spec` on the committed `events` contract with an `only` entry that names no
function spec of the bundle is refused and names the entry, and with a bundle that states no
function spec is refused for selecting nothing; the verdict of each is not ok and lists no proved
theorem. `#certify spec_connect` on a run whose `spec_export` document states no function spec is
refused, and its report has one theorem, refused for that reason. Positive controls: `only` naming
the bundle's function proves it, and `#certify spec_connect` on the whole `Events` export proves
every function, its report listing each proved theorem `checked`.
-/

open Lean Elab Command Certify Certify.Schema Certify.SpecConnect SolidCore.Spec

namespace Certify.Tests.Zero

/-- The `Events` bundle without its function specs. -/
def noSpecs : Bundle :=
  { Certified.events.gen.Events.Spec.Events with
    spec := { Certified.events.gen.Events.Spec.Events.spec with specs := [] } }

/-- The scratch directory of these runs. -/
def dir : System.FilePath := ".lake/certify-zero"

/-- A verdict, as this test reads it. -/
structure VerdictView where
  ok : Bool
  proved : List String
  deriving FromJson

/-- The verdict `certify_spec` wrote to `dir / file`. -/
def verdict (file : String) : IO VerdictView := do
  IO.ofExcept (Json.parse (← IO.FS.readFile (dir / file)) >>= fromJson?)

end Certify.Tests.Zero

#eval show IO Unit from IO.FS.createDirAll Certify.Tests.Zero.dir

/-! ## `certify_spec` -/

/--
error: certify_spec: *: spec: refused (unproved): --only names Events.nope, which is not a function spec of the bundle (its function specs: [Events.transfer])
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
certify_spec Certify.Tests.ZeroOnly from
  { «namespace» := `SolidCore.Refinement.Solar.Events,
    bundle := `Certified.events.gen.Events.Spec.Events,
    «using» := #[`SolidCore.Refinement.Solar.Events.digest_eq],
    specSlots := false, only := #["Events.nope"],
    output := some (Certify.Tests.Zero.dir / "only.json") }

/--
error: certify_spec: *: spec: refused (unproved): no function spec is selected, so the run would prove nothing
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
certify_spec Certify.Tests.ZeroSpecs from
  { «namespace» := `SolidCore.Refinement.Solar.Events,
    bundle := `Certify.Tests.Zero.noSpecs,
    «using» := #[`SolidCore.Refinement.Solar.Events.digest_eq],
    specSlots := false,
    output := some (Certify.Tests.Zero.dir / "specs.json") }

-- Positive control: `only` naming the bundle's function proves it.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
certify_spec Certify.Tests.ZeroKnown from
  { «namespace» := `SolidCore.Refinement.Solar.Events,
    bundle := `Certified.events.gen.Events.Spec.Events,
    «using» := #[`SolidCore.Refinement.Solar.Events.digest_eq],
    specSlots := false, only := #["Events.transfer"],
    output := some (Certify.Tests.Zero.dir / "known.json") }

#eval show MetaM Unit from do
  for (file, ok) in [("only.json", false), ("specs.json", false), ("known.json", true)] do
    let v ← Certify.Tests.Zero.verdict file
    unless v.ok == ok && v.proved.isEmpty == !ok do
      throwError "{file}: ok {v.ok}, proved {v.proved}"
  unless (← getEnv).contains `Certify.Tests.ZeroKnown.transfer_holds do
    throwError "the positive control declared no Certify.Tests.ZeroKnown.transfer_holds"
  for n in [`Certify.Tests.ZeroOnly.transfer_holds, `Certify.Tests.ZeroSpecs.transfer_holds] do
    if (← getEnv).contains n then throwError "{n} was declared"

/-! ## `#certify spec_connect`

Two runs whose core module is the committed `events` contract (`<module>.Lowering` states its
`contract?`, `fuel`, `selector_eq` and `digest_eq`), each with a `spec_export` document built
from the fixture's manifest: `Certify.Tests.ZeroRun` exports `noSpecs`, `Certify.Tests.FullRun`
the whole `Events` bundle. Neither bundle is defined, so the part defines each from its document. -/

namespace Certify.Tests.ZeroRun.Lowering
abbrev «contract?» := SolidCore.Refinement.Solar.Events.contract?
abbrev fuel := SolidCore.Refinement.Solar.Events.fuel
theorem selector_eq : type_of% SolidCore.Refinement.Solar.Events.selector_eq :=
  SolidCore.Refinement.Solar.Events.selector_eq
theorem digest_eq : type_of% SolidCore.Refinement.Solar.Events.digest_eq :=
  SolidCore.Refinement.Solar.Events.digest_eq
end Certify.Tests.ZeroRun.Lowering

namespace Certify.Tests.FullRun.Lowering
abbrev «contract?» := SolidCore.Refinement.Solar.Events.contract?
abbrev fuel := SolidCore.Refinement.Solar.Events.fuel
theorem selector_eq : type_of% SolidCore.Refinement.Solar.Events.selector_eq :=
  SolidCore.Refinement.Solar.Events.selector_eq
theorem digest_eq : type_of% SolidCore.Refinement.Solar.Events.digest_eq :=
  SolidCore.Refinement.Solar.Events.digest_eq
end Certify.Tests.FullRun.Lowering

namespace Certify.Tests.Zero

open SpecJson in
/-- A `spec_export` document of the contract `Events` with the bundle `b`, beside the fixture's
manifest. -/
def exportDoc (b : Bundle) : IO Json := do
  let j ← IO.ofExcept (parseDocument (← IO.FS.readFile "Certify/Tests/fixtures/spec_export.json"))
  let e ← IO.ofExcept (openEnvelope "spec_export" j >>= decodeSpecExport)
  let c : ContractExportJ := {
    name := "Events", bundle := b, facts := [], ctor_refused := none, ghost_refused := [],
    ghost_sets := [], ctor_ghost_sets := [], ctor_ghost_sets_declared := false, ctor_export := none }
  return Json.mkObj [("schema", "solar-certify"), ("version", "2.4"), ("kind", "spec_export"),
    ("body", toJson { e with contracts := [c] })]

/-- A request of the run `module` (contract `Events`, name `name`) naming `doc`, the bytes of its
`spec_export` document `spec.json`, with its SHA-256. -/
def request (name module : String) (doc : ByteArray) : Json :=
  Json.mkObj [("schema", "solar-certify"), ("version", "2.4"), ("kind", "certify_request"),
    ("body", Json.mkObj [("any_caller", Json.bool false), ("constructor_args", Json.arr #[]),
      ("constructor_widths", Json.arr #[]), ("contract", "Events"),
      ("documents", Json.arr #[Json.mkObj [("kind", "spec_export"), ("path", "spec.json"),
        ("sha256", Sha256.hexDigest doc)]]),
      ("lean", Json.mkObj [("heartbeats", 4000000), ("max_rec_depth", 400000)]),
      ("module", module), ("name", name),
      ("negative", Json.null),
      ("report", "report.json"), ("routes", Json.arr #[]),
      ("source", Json.mkObj [("path", s!"{name}.sol"), ("sha256", "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff")]),
      ("source_closure_sha256", Json.null),
      ("succeeds_witness", Json.mkObj [("args", Json.arr #["1", "0"]), ("arity", 2),
        ("function", "Events.transfer"), ("selector", 217554442), ("value", "0")]),
      ("tier", "certified")])]

/-- Writes the run directory `dir / sub`: the document of `b` and the request. -/
def writeRun (sub name module : String) (b : Bundle) : IO Unit := do
  let d := dir / sub
  IO.FS.createDirAll d
  let doc := (← exportDoc b).compress.toUTF8
  IO.FS.writeBinFile (d / "spec.json") doc
  IO.FS.writeFile (d / "request.json") (request name module doc).compress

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

/-- The report the part wrote for the run `dir / sub`. -/
def report (sub : String) : CommandElabM Report := do
  let mod := (← getEnv).mainModule
  let (req, d) ← (readRequest (dir / sub / "request.json") : IO _)
  let text ← IO.FS.readFile (reportPath d req mod)
  IO.ofExcept (parseDocument text >>= openEnvelope "lean_report" >>= fromJson?)

end Certify.Tests.Zero

#eval Certify.Tests.Zero.writeRun "zero" "zero_run" "Certify.Tests.ZeroRun" Certify.Tests.Zero.noSpecs
#eval Certify.Tests.Zero.writeRun "full" "full_run" "Certify.Tests.FullRun" Certified.events.gen.Events.Spec.Events

/--
error: spec_connect: 1 failures, 0 refutations (see the report)
-/
#guard_msgs (whitespace := lax) in
#certify spec_connect ".lake/certify-zero/zero/request.json"

-- The refused run's report: the refusal, for selecting nothing, and the module's failure; nothing
-- checked.
#eval show CommandElabM Unit from do
  let mod := (← getEnv).mainModule
  let r ← Certify.Tests.Zero.report "zero"
  match r.theorems with
  | [t, m] =>
    unless t.name == "zero_run.SpecConnect.*.spec" && t.status == "refused" &&
        t.why == some "spec refused: refused (unproved): no function spec is selected, so the run would prove nothing" &&
        m.name == s!"{mod}" && m.status == "failed" do
      throwError "the report has {t.name} {t.status}: {t.why}, {m.name} {m.status}"
  | ts => throwError "the report has {ts.length} theorems: {ts.map (·.name)} {ts.map (·.status)}"

-- Positive control: the whole export proves every function, and the part succeeds.
#certify spec_connect ".lake/certify-zero/full/request.json"

#eval show CommandElabM Unit from do
  let r ← Certify.Tests.Zero.report "full"
  let names := r.theorems.map (·.name)
  unless !r.theorems.isEmpty && r.theorems.all (·.status == "checked") &&
      names.contains "full_run.SpecConnect.transfer_holds" do
    throwError "the report has {names} {r.theorems.map (·.status)}"
