import Certify.Tests.Data.Fixtures
import Certify.Tests.Data.SpecDump

/-! Tests that the spec dump round-trips through its reader: the dump of the bundle
`#certify spec` declared from the schema's `spec_export` fixture (`Certify.Tests.Data.Fixtures`)
is read by `readChecked` (its digest, envelope and whole form), decodes to the fixture's export
but for what the module does not hold (each contract's `facts`), and `#certify spec` on it
declares the same bundle, ghost assignments and constructor ghost assignments. -/

open Lean Certify Certify.Data Certify.Schema Certify.SpecConnect Certify.SpecConnect.SpecJson

def rtdir : System.FilePath := ".lake/certify-data-spec-roundtrip"

#eval show IO Unit from do
  IO.FS.createDirAll rtdir
  IO.FS.writeFile (rtdir / "config.json") (toJson (Json.mkObj [("modules", toJson #["Certify.Tests.Data.Fixtures"]),
    ("ns", "Certified.fx.gen.Entry.Spec"), ("name", "rt"), ("contract", "Entry"),
    ("bundles", toJson #["Entry"]), ("ctors", toJson (#[] : Array String)),
    ("out", toJson (rtdir / "dump").toString)])).compress

/-- info: dumped 1 bundles of Certified.fx.gen.Entry.Spec -/
#guard_msgs in #eval discard <| main [(rtdir / "config.json").toString]

/-- The export with each contract's `facts` left out, which a spec module does not hold. -/
def withoutFacts (e : SpecExportJ) : SpecExportJ :=
  { e with contracts := e.contracts.map fun c => { c with facts := [] } }

/-- info: read back: true, the fixture's export: true -/
#guard_msgs in #eval show IO Unit from do
  let p := rtdir / "dump" / "spec_export.json"
  let read ← try
      let body ← readChecked p "spec_export" (Sha256.hexDigest (← IO.FS.readBinFile p))
      pure (some (← IO.ofExcept (decodeSpecExport body)))
    catch e => do IO.println s!"refused: {e}"; pure none
  let fp : System.FilePath := "Certify/Tests/Data/fixtures/spec_export.json"
  let fixture ← IO.ofExcept (decodeSpecExport (← readChecked fp "spec_export" (Sha256.hexDigest (← IO.FS.readBinFile fp))))
  let same := read.any fun e => toJson (withoutFacts e) == toJson (withoutFacts fixture)
  IO.println s!"read back: {read.isSome}, the fixture's export: {same}"

#certify spec ".lake/certify-data-spec-roundtrip/dump/certify_request.json"

open Certified in
example : rt.gen.Entry.Spec.Entry = fx.gen.Entry.Spec.Entry := rfl
open Certified in
example : rt.gen.Entry.Spec.Entry_ghostSets = fx.gen.Entry.Spec.Entry_ghostSets := rfl
open Certified in
example : rt.gen.Entry.Spec.Entry_ctorGhostSets = fx.gen.Entry.Spec.Entry_ctorGhostSets := rfl
open Certified in
example : rt.gen.Entry.Spec.manifest = fx.gen.Entry.Spec.manifest := rfl
