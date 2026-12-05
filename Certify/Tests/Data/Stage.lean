import Certify.Data.Stage

/-! Tests of `#certify stage`: a stage document reads back to the module it encodes, and a document
with a wrong digest, an unknown field or a word not written canonically is refused before any
declaration. The documents are written here, through the same encoders the test harness uses. -/

open Lean Certify Certify.Data Certify.Schema

def tdir : System.FilePath := ".lake/certify-data-test"

def tblocks : List SolarTV.MIR.Lowered.Block :=
  [⟨[], [.effect (some 1) .callvalue [], .pure 2 .iszero [.value 1]], .branch (.value 2) 1 2⟩,
   ⟨[(3, [(0, .const 32)])], [.effect none .mstore [.const 0, .value 3]], .ret (.const 0) (.const 32)⟩,
   ⟨[], [], .revert (.const 0) (.const 0)⟩]

def tmod : SolarTV.MIR.Lowered.Module := ⟨[{ blocks := tblocks }], 0⟩

def tstage : Json := toJson ({ contract := "C", index := 0, pass := "lower-evm-shaped", program := .mir tmod } : Stage)

/-- Writes a case: the stage document (`edit` applied to its text), the manifest naming it with
`sha?` or its real digest, and the request. -/
def writeCase (name : String) (stage : Json) (edit : String → String := id) (sha? : Option String := none) :
    IO Unit := do
  let d := tdir / name
  IO.FS.createDirAll d
  IO.FS.writeFile (d / "Stage0.json") (edit ((envelope "stage" stage).pretty ++ "\n"))
  let sha := sha?.getD (Sha256.hexDigest (← IO.FS.readBinFile (d / "Stage0.json")))
  let bytes := ByteArray.mk #[0x5f, 0x5f, 0xfd]
  let compiler : Compiler :=
    { version := "test", commit := none, treeClean := true,
      binarySha256 := String.ofList (List.replicate 64 '0'), profile := "release" }
  let entry : StageEntry :=
    { file := "Stage0.json", sha256 := sha, definition := "stage0", kind := "mir", index := 0,
      pass := "lower-evm-shaped", passRun := 0, previous := none }
  let bc : Bytecode := { hex := "5f5ffd", sha256 := Sha256.hexDigest bytes, codeEnd := 3 }
  let m : StageManifest :=
    { contract := "C", ns := s!"Certify.Tests.DataT.{name}", sources := [], compiler,
      arguments := [], evmVersion := "osaka", optimization := "gas", stages := [entry],
      bytecode := bc, data := [], immutables := [], remappings := [], sourceClosureSha256 := none }
  writeDocument (d / "stages.json") "stage_manifest" (toJson m)
  let msha := Sha256.hexDigest (← IO.FS.readBinFile (d / "stages.json"))
  writeDocument (d / "certify_request.json") "certify_request" (Json.mkObj [("name", "t"), ("contract", "C"),
    ("module", "t"), ("tier", "compiled"), ("source", Json.mkObj [("path", "stages.json"), ("sha256", msha)]),
    ("documents", Json.arr #[Json.mkObj [("kind", "stage_manifest"), ("path", "stages.json"), ("sha256", msha)]]),
    ("constructor_args", Json.arr #[]), ("lean", Json.mkObj [("budgets", Json.mkObj []), ("heartbeats", (200000 : Nat)), ("max_rec_depth", (100000 : Nat))]),
    ("report", "report.json"), ("succeeds_witness", Json.null), ("routes", Json.arr #[]),
    ("any_caller", false), ("constructor_widths", Json.arr #[]), ("negative", Json.null),
    ("source_closure_sha256", Json.null)])

#eval writeCase "ok" tstage
#eval writeCase "digest" tstage (sha? := some (String.ofList (List.replicate 64 'a')))
#eval writeCase "unknown" (tstage.setObjVal! "extra" (1 : Nat))
#eval writeCase "word" tstage (edit := fun s => s.replace "\"0x20\"" "\"0x020\"")
#eval writeCase "label" tstage (edit := fun s => s.replace "\"entryHeap\": null" "\"entryHeap\": null, \"color\": 1")

certify_stage ".lake/certify-data-test/ok/certify_request.json" for "Stage0"
certify_stage ".lake/certify-data-test/ok/certify_request.json" for "Bytecode"
certify_stage ".lake/certify-data-test/ok/certify_request.json" for "Manifest"

/-- The constant read back is the module the document encodes. -/
example : Certify.Tests.DataT.ok.stage0 = tmod := rfl
example : Certify.Tests.DataT.ok.bytecode = [0x5f, 0x5f, 0xfd] := rfl
example : Certify.Tests.DataT.ok.Manifest.stages.map (·.1) = ["Stage0", "Bytecode"] := rfl

/-- A refused document adds nothing, and the report says why. -/
def refused (case what : String) : Lean.Elab.Command.CommandElabM Unit := do
  if (← getEnv).contains (Name.mkStr4 "Certify" "Tests" "DataT" case |>.str "stage0") then
    throwError "{case}: a declaration was added"
  let r ← IO.FS.readFile (tdir / case / "Certify.Tests.Data.Stage.report.json")
  unless (r.splitOn what).length > 1 do throwError "{case}: the report does not say {what}"

#guard_msgs (drop error) in
certify_stage ".lake/certify-data-test/digest/certify_request.json" for "Stage0"
run_cmd refused "digest" "SHA-256"

#guard_msgs (drop error) in
certify_stage ".lake/certify-data-test/unknown/certify_request.json" for "Stage0"
run_cmd refused "unknown" "unknown field"

#guard_msgs (drop error) in
certify_stage ".lake/certify-data-test/word/certify_request.json" for "Stage0"
run_cmd refused "word" "not canonical"

#guard_msgs (drop error) in
certify_stage ".lake/certify-data-test/label/certify_request.json" for "Stage0"
run_cmd refused "label" "unknown field"
