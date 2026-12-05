import Certify.Loop.Part.Common

-- The part's report goes under the build directory, not beside the request.
set_option certify.reportDir ".lake/build/certify-tests/reports"

/-! The loop and recursion parts read each stage document once, through the validated stage reader
(`Certify.Data.readStage`), and take its MIR function names and EVM IR block numbers from that read.
A request for `Entry` whose manifest (of `Entry`, correctly pinned) lists a first stage about
another contract (`Other`), or one after another pass than its row lists, with the stage's digest
recomputed in the manifest and the manifest's in the request, is refused at `input`; the same
stage about `Entry` gives its function names. -/

namespace Certify.Tests.Loop.StageNames

open Lean Elab Command Certify Certify.Data Certify.Schema Certify.Loop.Part

def tdir : System.FilePath := ".lake/certify-loop-stage-names"

def tblocks : List SolarTV.MIR.Lowered.Block :=
  [⟨[], [.effect (some 1) .callvalue [], .pure 2 .iszero [.value 1]], .branch (.value 2) 1 2⟩,
   ⟨[(3, [(0, .const 32)])], [.effect none .mstore [.const 0, .value 3]], .ret (.const 0) (.const 32)⟩,
   ⟨[], [], .revert (.const 0) (.const 0)⟩]

/-- Writes the case `name`: a first stage about `contract` after `pass`, the manifest of `Entry`
listing it after `lower-evm-shaped` with its real digest, and a request for `Entry` naming the
manifest with its real digest. -/
def writeCase (name contract pass : String) : IO Unit := do
  let d := tdir / name
  IO.FS.createDirAll (d / "gen")
  let st : Stage := { contract, index := 0, pass, program := .mir ⟨[{ blocks := tblocks }], 0⟩ }
  writeDocument (d / "gen" / "Stage0.json") "stage" (toJson st)
  let sha (p : System.FilePath) : IO String := return Sha256.hexDigest (← IO.FS.readBinFile p)
  let bytes := ByteArray.mk #[0x5f, 0x5f, 0xfd]
  let compiler : Compiler :=
    { version := "test", commit := none, treeClean := true,
      binarySha256 := String.ofList (List.replicate 64 '0'), profile := "release" }
  let e0 : StageEntry :=
    { file := "Stage0.json", sha256 := ← sha (d / "gen" / "Stage0.json"), definition := "stage0",
      kind := "mir", index := 0, pass := "lower-evm-shaped", passRun := 0, previous := none }
  let m : StageManifest :=
    { contract := "Entry", ns := s!"Certify.Tests.StageNames.{name}", sources := [], compiler,
      arguments := [], evmVersion := "osaka", optimization := "gas", stages := [e0],
      bytecode := { hex := "5f5ffd", sha256 := Sha256.hexDigest bytes, codeEnd := 3 }, data := [],
      immutables := [], remappings := [], sourceClosureSha256 := none }
  writeDocument (d / "gen" / "stages.json") "stage_manifest" (toJson m)
  let msha ← sha (d / "gen" / "stages.json")
  writeDocument (d / "certify_request.json") "certify_request" (Json.mkObj [("name", name),
    ("contract", "Entry"), ("module", name), ("tier", "compiled"),
    ("source", Json.mkObj [("path", "gen/stages.json"), ("sha256", msha)]),
    ("documents", Json.arr #[Json.mkObj [("kind", "stage_manifest"), ("path", "gen/stages.json"), ("sha256", msha)]]),
    ("constructor_args", Json.arr #[]),
    ("lean", Json.mkObj [("budgets", Json.mkObj []), ("heartbeats", (200000 : Nat)), ("max_rec_depth", (100000 : Nat))]),
    ("report", "report.json"), ("succeeds_witness", Json.null), ("routes", Json.arr #[]),
    ("any_caller", false), ("constructor_widths", Json.arr #[]), ("negative", Json.null),
    ("source_closure_sha256", Json.null)])

#eval show IO Unit from do
  writeCase "own" "Entry" "lower-evm-shaped"
  writeCase "other" "Other" "lower-evm-shaped"
  writeCase "pass" "Entry" "dce"

/-- Logs the export's MIR function names, in a loop part. -/
elab "mir_names_of " r:str : command =>
  loopPart "loop_resources" r.getString do
    logInfo s!"{← mirNames?}"

/-- info: (some [f0]) -/
#guard_msgs in
mir_names_of ".lake/certify-loop-stage-names/own/certify_request.json"

/-- error: {"ok":false,"reason":"Stage0.json is mir 0 after lower-evm-shaped of Other; the manifest lists mir 0 after lower-evm-shaped of Entry","step":"input"} -/
#guard_msgs in
mir_names_of ".lake/certify-loop-stage-names/other/certify_request.json"

/-- error: {"ok":false,"reason":"Stage0.json is mir 0 after dce of Entry; the manifest lists mir 0 after lower-evm-shaped of Entry","step":"input"} -/
#guard_msgs in
mir_names_of ".lake/certify-loop-stage-names/pass/certify_request.json"

end Certify.Tests.Loop.StageNames
