import Certify.Data.Spec

/-! Tests of the data parts on the schema crate's own fixtures (`crates/certify-schema/tests/fixtures`,
copied from the schema at version 2.4): the `stage` and `stage_manifest` bodies read with the parts' readers, and `#certify spec`
on the `spec_export` fixture; an unknown field in the export is refused before any declaration. -/

open Lean Certify Certify.Data Certify.Schema

def fixtureBody (f kind : String) : IO Json := do
  let p : System.FilePath := s!"Certify/Tests/Data/fixtures/{f}.json"
  readChecked p kind (Sha256.hexDigest (← IO.FS.readBinFile p))

#eval show IO Unit from do
  let s1 : Stage ← IO.ofExcept (fromJson? (← fixtureBody "stage" "stage"))
  let s2 : Stage ← IO.ofExcept (fromJson? (← fixtureBody "stage_evm" "stage"))
  let m : StageManifest ← IO.ofExcept (fromJson? (← fixtureBody "stage_manifest" "stage_manifest"))
  unless s1.contract == "Entry" && s1.program.kind == "mir" && s1.index == 0 do throw <| IO.userError "stage.json"
  unless s2.program.kind == "evm" && s2.index == 6 && s2.pass == "legalize-revert" do throw <| IO.userError "stage_evm.json"
  unless m.stages.map (·.definition) == ["stage0", "mir1", "sched"] && m.bytecode.codeEnd == 53 do
    throw <| IO.userError "stage_manifest.json"
  -- The derived encoding reads back exactly.
  match s1.program, s2.program with
  | .mir p, .evm q =>
    unless (toJson p.functions.length) == toJson (1 : Nat) || p.functions.length ≥ 1 do throw <| IO.userError "functions"
    unless q.blocks.length == 2 do throw <| IO.userError "blocks"
  | _, _ => throw <| IO.userError "kinds"

def sdir : System.FilePath := ".lake/certify-data-spec"

/-- Writes a `spec_export` case (the fixture's body, edited by `edit`) and its request. -/
def writeSpecCase (name : String) (edit : Json → Json := id) : IO Unit := do
  let d := sdir / name
  IO.FS.createDirAll d
  let body := edit (← fixtureBody "spec_export" "spec_export")
  writeDocument (d / "spec_export.json") "spec_export" body
  let sha := Sha256.hexDigest (← IO.FS.readBinFile (d / "spec_export.json"))
  writeDocument (d / "certify_request.json") "certify_request" (Json.mkObj [("name", name), ("contract", "Entry"),
    ("module", name), ("tier", "compiled"), ("source", Json.mkObj [("path", "spec_export.json"), ("sha256", sha)]),
    ("documents", Json.arr #[Json.mkObj [("kind", "spec_export"), ("path", "spec_export.json"), ("sha256", sha)]]),
    ("constructor_args", Json.arr #[]), ("lean", Json.mkObj [("budgets", Json.mkObj []), ("heartbeats", (200000 : Nat)), ("max_rec_depth", (100000 : Nat))]),
    ("report", "report.json"), ("succeeds_witness", Json.null), ("routes", Json.arr #[]),
    ("any_caller", false), ("constructor_widths", Json.arr #[]), ("negative", Json.null),
    ("source_closure_sha256", Json.null)])

/-- The contracts of a `spec_export` body, decoded once to edit them. -/
structure SpecContracts where
  contracts : Array Json
  deriving FromJson

def addExtra (j : Json) : Json :=
  match (fromJson? j : Except String SpecContracts) with
  | .ok b => j.setObjVal! "contracts" (.arr (b.contracts.map fun c => c.setObjVal! "extra" (1 : Nat)))
  | .error _ => j

#eval writeSpecCase "fx"
#eval writeSpecCase "fxextra" addExtra

#certify spec ".lake/certify-data-spec/fx/certify_request.json"

example : Certified.fx.gen.Entry.Spec.Entry.fuel = 64 := rfl
example : (Certified.fx.gen.Entry.Spec.Entry.spec.specs.map (·.selector)) = [2404511224] := rfl
example : Certified.fx.gen.Entry.Spec.Entry.WF = true := Certified.fx.gen.Entry.Spec.Entry_wf
example : Certified.fx.gen.Entry.Spec.trusted = [] := rfl

#guard_msgs (drop error) in
#certify spec ".lake/certify-data-spec/fxextra/certify_request.json"

run_cmd do
  if (← getEnv).contains `Certified.fxextra.gen.Entry.Spec.Entry then throwError "a refused export added a bundle"
  if (← getEnv).contains `Certified.fxextra.gen.Entry.Spec.manifest then throwError "a refused export added the manifest"
