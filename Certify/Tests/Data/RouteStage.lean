import Certify.Data.CallerRoute

/-! The caller route reads each stage the stage manifest lists through the validated stage
reader (`Certify.Data.readStage`), before any route is chosen from it. A request for `Entry`
whose manifest (of `Entry`, correctly pinned) lists a stage document about another contract
(`Other`), with that document's digest recomputed in the manifest and the manifest's in the
request, is refused at that stage by `routeOfRequest`, for the first program stage and for the
last; the same request with the stages about `Entry` reads both stages and goes on to the
translation of its `solc_ast`. -/

open Lean Certify Certify.Data Certify.Schema Certify.Data.CallerRoute

namespace Certify.Tests.Data.RouteStage

def rdir : System.FilePath := ".lake/certify-data-route-stage"

def fixtureBody (path kind : String) : IO Json := do
  readChecked path kind (Sha256.hexDigest (← IO.FS.readBinFile path))

def tblocks : List SolarTV.MIR.Lowered.Block :=
  [⟨[], [.effect (some 1) .callvalue [], .pure 2 .iszero [.value 1]], .branch (.value 2) 1 2⟩,
   ⟨[(3, [(0, .const 32)])], [.effect none .mstore [.const 0, .value 3]], .ret (.const 0) (.const 32)⟩,
   ⟨[], [], .revert (.const 0) (.const 0)⟩]

/-- The first program stage: lowered MIR of `contract`. -/
def stage0 (contract : String) : Stage :=
  { contract, index := 0, pass := "lower-evm-shaped", program := .mir ⟨[{ blocks := tblocks }], 0⟩ }

/-- The last program stage: EVM IR of `contract`. -/
def evm1 (contract : String) : Stage :=
  { contract, index := 1, pass := "legalize-revert", program := .evm { blocks := [[]] } }

/-- Writes the case `name`: the two stages (about `c0` and `c1`), the manifest of `Entry` listing
them with their real digests, the fixture `interface` and `solc_ast` (of `Entry`), and a request
for `Entry` at the tier `certified` naming the manifest, the interface and the AST with their real
digests. -/
def writeCase (name c0 c1 : String) : IO Unit := do
  let d := rdir / name
  IO.FS.createDirAll (d / "gen")
  writeDocument (d / "gen" / "Stage0.json") "stage" (toJson (stage0 c0))
  writeDocument (d / "gen" / "Evm1.json") "stage" (toJson (evm1 c1))
  let sha (p : System.FilePath) : IO String := return Sha256.hexDigest (← IO.FS.readBinFile p)
  let bytes := ByteArray.mk #[0x5f, 0x5f, 0xfd]
  let compiler : Compiler :=
    { version := "test", commit := none, treeClean := true,
      binarySha256 := String.ofList (List.replicate 64 '0'), profile := "release" }
  let e0 : StageEntry :=
    { file := "Stage0.json", sha256 := ← sha (d / "gen" / "Stage0.json"), definition := "stage0",
      kind := "mir", index := 0, pass := "lower-evm-shaped", passRun := 0, previous := none }
  let e1 : StageEntry :=
    { file := "Evm1.json", sha256 := ← sha (d / "gen" / "Evm1.json"), definition := "evm1",
      kind := "evm", index := 1, pass := "legalize-revert", passRun := 0, previous := some "Stage0.json" }
  let m : StageManifest :=
    { contract := "Entry", ns := s!"Certify.Tests.RouteStage.{name}", sources := [], compiler,
      arguments := [], evmVersion := "osaka", optimization := "gas", stages := [e0, e1],
      bytecode := { hex := "5f5ffd", sha256 := Sha256.hexDigest bytes, codeEnd := 3 }, data := [],
      immutables := [], remappings := [], sourceClosureSha256 := none }
  writeDocument (d / "gen" / "stages.json") "stage_manifest" (toJson m)
  writeDocument (d / "interface.json") "interface" (← fixtureBody "Certify/Tests/fixtures/interface.json" "interface")
  writeDocument (d / "solc_ast.json") "solc_ast" (← fixtureBody "Certify/Tests/fixtures/solc_ast.json" "solc_ast")
  let ref (kind path : String) : IO Json := do
    return Json.mkObj [("kind", kind), ("path", path), ("sha256", ← sha (d / path))]
  writeDocument (d / "certify_request.json") "certify_request" (Json.mkObj [("name", name),
    ("contract", "Entry"), ("module", name), ("tier", "certified"),
    ("source", Json.mkObj [("path", "solc_ast.json"), ("sha256", ← sha (d / "solc_ast.json"))]),
    ("documents", Json.arr #[← ref "stage_manifest" "gen/stages.json", ← ref "interface" "interface.json",
      ← ref "solc_ast" "solc_ast.json"]),
    ("constructor_args", Json.arr #[]),
    ("lean", Json.mkObj [("budgets", Json.mkObj []), ("heartbeats", (200000 : Nat)), ("max_rec_depth", (100000 : Nat))]),
    ("report", "report.json"), ("succeeds_witness", Json.null), ("routes", Json.arr #[]),
    ("any_caller", false), ("constructor_widths", Json.arr #[]), ("negative", Json.null),
    ("source_closure_sha256", Json.null)])

#eval show IO Unit from do
  writeCase "own" "Entry" "Entry"
  writeCase "first_other" "Other" "Entry"
  writeCase "last_other" "Entry" "Other"

/-- The route's answer, as the plan reads it: an error, or none. -/
structure Answer where
  error : Option String := none
  deriving FromJson

/-- What `routeOfRequest` gives for the case: refused at a stage (with why), or past the stages
(with where it ended). -/
def outcome (case : String) : IO String := do
  let j ← routeOfRequest (rdir / case / "certify_request.json").toString
  let a ← IO.ofExcept (fromJson? j : Except String Answer)
  match a.error with
  | some e =>
    if (e.splitOn "the manifest lists").length > 1 then return s!"refused: {e}"
    return s!"past the stages: {(e.splitOn ":").headD e}"
  | none => return "past the stages: a route"

/-- info: own: past the stages: solc_ast
first_other: refused: Stage0.json is mir 0 after lower-evm-shaped of Other; the manifest lists mir 0 after lower-evm-shaped of Entry
last_other: refused: Evm1.json is evm 1 after legalize-revert of Other; the manifest lists evm 1 after legalize-revert of Entry -/
#guard_msgs in #eval show IO Unit from do
  for c in ["own", "first_other", "last_other"] do
    IO.println s!"{c}: {← outcome c}"

end Certify.Tests.Data.RouteStage
