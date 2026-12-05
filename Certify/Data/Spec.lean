import Certify.Command
import Certify.Data.Stage
import Certify.SpecConnect.SpecExport

/-!
# `#certify spec "<request>"`: the exported specification bundle

The module `gen/<C>/Spec.lean` of a run (`Certified.<name>.gen.<C>.Spec`), as solar-verify's
`--emit-lean-spec` writes it today, built from the `spec_export` document the request names (its
SHA-256 checked, and refused unless it exports the request's contract, exactly once):
`manifest : Manifest`, for each contract of the export (bases included, in the export's order) its
bundle `<X> : Bundle` and `<X>_wf : <X>.WF = true` (by `decide +kernel`, as the
text proves it), `<X>_ctor` when its constructor's spec is exported (`ctor_export`), else
`<X>_ctorRefused` when the export says why not (`ctor_refused`), `<X>_ghostSets` and `<X>_ghostRefused`
when the contract has ghosts (`ghost_sets` and `ghost_refused`), `<X>_ctorGhostSets` when
its constructor's ghost assignments are declared (`ctor_ghost_sets_declared`), and
`trusted : List String`.

The document is read strictly (every field and no other, every integer as the schema writes it,
ghost assignments nested as Lean's products, and its closure checked as solar's reader checks it: no
source listed twice, and `source_closure_sha256` the digest of its sources and remappings) before
anything is added: `PartM.document?` checks its form and decodes it once with
`Certify.SpecConnect`'s decoders, whose closure decoder is `SpecClosureJ.ofWire` (as
`decodeSpecExport` reads it); lists are built as their literals elaborate (`listLitExpr`).
-/

namespace Certify.Data

open Lean Elab Command Meta Schema SolidCore.Spec Certify.SpecConnect SpecJson

-- Re-derived here so that their lists are built as literals elaborate.
deriving instance ToExpr for SolidCore.Spec.SpecFn
deriving instance ToExpr for SolidCore.Spec.FnSpec
deriving instance ToExpr for SolidCore.Spec.CtorSpec
deriving instance ToExpr for SolidCore.Spec.ContractSpec
deriving instance ToExpr for SolidCore.Spec.Bundle
deriving instance ToExpr for SolidCore.Spec.Manifest

structure SpecExportBody where
  manifest : Manifest
  contracts : List ContractExport
  trusted : List String

/-- A `spec_export` body decoded once (`SpecJson.SpecExportJ`, after its form), with its contracts read
as the spec connection reads them (`SpecExportJ.contractExports`). -/
def SpecExportBody.ofWire (e : SpecExportJ) : Except String SpecExportBody := do
  let m := e.manifest
  return { manifest := { source := m.source, sourceSha256 := m.sourceSha256, compiler := m.compiler,
                         options := m.options, bytecodeSha256 := m.bytecodeSha256 },
           contracts := ← e.contractExports, trusted := e.trusted }

/-- A `spec_export` body: its whole shape checked against its form, then decoded once. -/
def readSpecExport (j : Json) : Except String SpecExportBody := do
  SpecExportBody.ofWire (← decodeSpecExport j)

/-- `#certify spec "<request>"`. -/
syntax (name := certifySpecCmd) "certify_spec_module " str : command

@[command_elab certifySpecCmd]
def elabCertifySpec : CommandElab := fun stx => do
  let some path := stx[1].isStrLit? | throwError "certify_spec_module: expected the request's path"
  runPart "spec" path do
    let c ← read
    -- Decoded once and checked whole, its closure included (`FromJson SpecClosureJ`), before
    -- anything is declared.
    let some e ← PartM.document? SpecExportJ "spec_export"
      | throwError "#certify spec: the request names no spec_export document"
    -- The export is the requested contract's: exactly one of its contracts is that one, so the
    -- part declares its bundle and proves its well-formedness.
    if let .error err := e.contract c.req.contract then throwError "#certify spec: {err}"
    let body ← match SpecExportBody.ofWire e with
      | .ok b => pure b
      | .error e => throwError "#certify spec: {e}"
    let ns : Name := `Certified ++ c.req.name.toName ++ `gen ++ c.req.contract.toName ++ `Spec
    let ctorTy := toTypeExpr (α := List SpecFn × Nat × List Ty × List SolidCore.Spec.Term ×
      List SolidCore.Spec.Term × List SolidCore.Spec.Term)
    let gsTy := toTypeExpr (α := List (String × List SolidCore.Spec.Term × SolidCore.Spec.Term))
    let mut ds : Array DataDecl := #[]
    let dm : DataDecl := { name := ns ++ `manifest, type := mkConst ``Manifest, value := toExpr body.manifest }
    ds := ds.push dm
    for k in body.contracts do
      let db : DataDecl := { name := ns ++ k.name.toName, type := mkConst ``Bundle, value := toExpr k.bundle }
      ds := ds.push db
      if let some t := k.ctor then
        let dc : DataDecl := { name := ns ++ (k.name ++ "_ctor").toName, type := ctorTy, value := toExpr t }
        ds := ds.push dc
      else if let some why := k.ctorRefused then
        let dr : DataDecl := { name := ns ++ (k.name ++ "_ctorRefused").toName, type := mkConst ``String,
                               value := toExpr why }
        ds := ds.push dr
      if let some sets := k.ghostSets then
        let dgs : DataDecl := { name := ns ++ (k.name ++ "_ghostSets").toName,
                                type := toTypeExpr (α := List (String × Nat × List GhostSet)), value := toExpr sets }
        ds := ds.push dgs
        let dgr : DataDecl := { name := ns ++ (k.name ++ "_ghostRefused").toName,
                                type := toTypeExpr (α := List (String × String)), value := toExpr k.ghostRefused }
        ds := ds.push dgr
      if let some g := k.ctorGhostSets then
        let dg : DataDecl := { name := ns ++ (k.name ++ "_ctorGhostSets").toName, type := gsTy, value := toExpr g }
        ds := ds.push dg
    let dt : DataDecl := { name := ns ++ `trusted, type := toTypeExpr (List String), value := toExpr body.trusted }
    ds := ds.push dt
    addDataDecls ds
    -- Each bundle's well-formedness, proved as the exported text proves it.
    for k in body.contracts do
      let b := mkIdent (ns ++ k.name.toName)
      let t := mkIdent (ns ++ (k.name ++ "_wf").toName)
      elabCommand (← `(/-- Every spec function call resolves and nests within the fuel. -/
        theorem $t : SolidCore.Spec.Bundle.WF $b = true := by decide +kernel))
      let tr : TheoremResult := { name := toString t.getId, status := .checked, statement := some (k.name ++ ".WF = true") }
      PartM.record tr

macro_rules | `(#certify spec $r) => `(certify_spec_module $r)

end Certify.Data
