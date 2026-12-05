import Certify.Data.Spec

/-! Test tool: evaluates an exported `gen/<C>/Spec.lean` module's constants and writes them as a
`spec_export` document and a `certify_request` for `#certify spec`. Run: `lake env lean --run
Certify/Tests/Data/SpecDump.lean <config.json>`.

The document is the typed wire structure (`SpecJson.SpecExportJ`) encoded by its derived encoder,
so it has every field its reader requires: each contract's ghost assignments and refusals and its
constructor's, as the module declares them (`#certify spec` declares `<X>_ghostSets` and
`<X>_ghostRefused` only for a contract with ghosts, `<X>_ctor` or else `<X>_ctorRefused`, and
`<X>_ctorGhostSets` when they are declared), and the export's `closure`. What the module does not
hold is written empty: each contract's `facts` (the spec connection's, not the module's) and the
`closure` (`null`, as before an export records it). -/

open Lean Certify Certify.Data Certify.Schema SolidCore.Spec Certify.SpecConnect Certify.SpecConnect.SpecJson

structure SCfg where
  modules : Array String
  ns : String
  name : String
  contract : String
  bundles : Array String
  out : String
  deriving FromJson

instance : Inhabited Bundle := ⟨⟨default, 0⟩⟩

unsafe def evalAs (env : Environment) (α : Type) [Inhabited α] (n : Name) : IO α :=
  IO.ofExcept (env.evalConst α {} n)

/-- The constant `n` when the module declares it. -/
unsafe def evalOpt (env : Environment) (α : Type) [Inhabited α] (n : Name) : IO (Option α) :=
  if env.contains n then some <$> evalAs env α n else pure none

/-- One contract of the export, from the constants `#certify spec` declared for it under `ns`. -/
unsafe def contractOf (env : Environment) (ns : Name) (b : String) : IO ContractExportJ := do
  let c (sfx : String) : Name := ns ++ (b ++ sfx).toName
  let ctor ← evalOpt env (List SpecFn × Nat × List Ty × List SolidCore.Spec.Term ×
    List SolidCore.Spec.Term × List SolidCore.Spec.Term) (c "_ctor")
  let ctorGhostSets ← evalOpt env (List GhostSet) (c "_ctorGhostSets")
  return {
    name := b, bundle := ← evalAs env Bundle (ns ++ b.toName), facts := []
    ctor_refused := ← evalOpt env String (c "_ctorRefused")
    ghost_refused := (← evalOpt env (List (String × String)) (c "_ghostRefused")).getD []
    ghost_sets := (← evalOpt env (List (String × Nat × List GhostSet)) (c "_ghostSets")).getD []
    ctor_ghost_sets := ctorGhostSets.getD [], ctor_ghost_sets_declared := ctorGhostSets.isSome
    ctor_export := ctor.map fun (fns, fuel, params, requires, ensures, succeeds_if) =>
      { fns, fuel, params, requires, ensures, succeeds_if } }

/-- The export the constants under `ns` declare, for the contracts `bundles` in their order. -/
unsafe def exportOf (env : Environment) (ns : Name) (bundles : Array String) : IO SpecExportJ := do
  let man : Manifest ← evalAs env Manifest (ns ++ `manifest)
  return {
    manifest := { source := man.source, sourceSha256 := man.sourceSha256, compiler := man.compiler,
                  options := man.options, bytecodeSha256 := man.bytecodeSha256 }
    contracts := ← bundles.toList.mapM (contractOf env ns)
    trusted := ← evalAs env (List String) (ns ++ `trusted), closure := none }

unsafe def main (args : List String) : IO UInt32 := do
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile args[0]!) >>= fromJson? (α := SCfg))
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (cfg.modules.map fun m => { module := m.toName }) {} (loadExts := true)
  let ns ← IO.ofExcept (parseDotted cfg.ns)
  let out : System.FilePath := cfg.out
  IO.FS.createDirAll out
  writeDocument (out / "spec_export.json") "spec_export" (toJson (← exportOf env ns cfg.bundles))
  let sha := Sha256.hexDigest (← IO.FS.readBinFile (out / "spec_export.json"))
  writeDocument (out / "certify_request.json") "certify_request" (Json.mkObj [("name", cfg.name),
    ("contract", cfg.contract), ("module", cfg.name), ("tier", "compiled"),
    ("source", Json.mkObj [("path", "spec_export.json"), ("sha256", sha)]),
    ("documents", Json.arr #[Json.mkObj [("kind", "spec_export"), ("path", "spec_export.json"), ("sha256", sha)]]),
    ("constructor_args", Json.arr #[]), ("lean", Json.mkObj [("budgets", Json.mkObj []), ("heartbeats", (400000 : Nat)), ("max_rec_depth", (100000 : Nat))]),
    ("report", "report.json"), ("succeeds_witness", Json.null), ("routes", Json.arr #[]),
    ("any_caller", false), ("constructor_widths", Json.arr #[]), ("negative", Json.null),
    ("source_closure_sha256", Json.null)])
  IO.println s!"dumped {cfg.bundles.size} bundles of {cfg.ns}"
  return 0
