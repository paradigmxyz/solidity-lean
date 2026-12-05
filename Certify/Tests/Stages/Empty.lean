import Certify.Data.Stage
import Certify.Stages.Part
import Certify.Stages.Compare

/-! Tests that the stage parts and the parity check fail when they have nothing to check: a
correctly pinned stage manifest that lists no program stage gives `#certify runs` and
`#certify ends` no proof to record, so both fail rather than report no theorem; `certify_compare`
over two absent namespaces, or with an `only` name declared under neither, fails rather than
report `ok` over zero names. A comparison of two equal namespaces still passes. -/

open Lean Certify Certify.Data Certify.Schema

def edir : System.FilePath := ".lake/certify-stages-empty"

/-- Writes a stage manifest that lists no program stage (only the bytecode, which every manifest
has), and a request naming it with its real digest. -/
def writeEmpty : IO Unit := do
  IO.FS.createDirAll edir
  let bytes := ByteArray.mk #[0x5f, 0x5f, 0xfd]
  let compiler : Compiler :=
    { version := "test", commit := none, treeClean := true,
      binarySha256 := String.ofList (List.replicate 64 '0'), profile := "release" }
  let bc : Bytecode := { hex := "5f5ffd", sha256 := Sha256.hexDigest bytes, codeEnd := 3 }
  let m : StageManifest :=
    { contract := "C", ns := "Certify.Tests.StagesEmpty", sources := [], compiler,
      arguments := [], evmVersion := "osaka", optimization := "gas", stages := [],
      bytecode := bc, data := [], immutables := [], remappings := [], sourceClosureSha256 := none }
  writeDocument (edir / "stages.json") "stage_manifest" (toJson m)
  let msha := Sha256.hexDigest (← IO.FS.readBinFile (edir / "stages.json"))
  writeDocument (edir / "certify_request.json") "certify_request" (Json.mkObj [("name", "empty_runs"),
    ("contract", "C"), ("module", "empty_runs"), ("tier", "compiled"),
    ("source", Json.mkObj [("path", "stages.json"), ("sha256", msha)]),
    ("documents", Json.arr #[Json.mkObj [("kind", "stage_manifest"), ("path", "stages.json"), ("sha256", msha)]]),
    ("constructor_args", Json.arr #[]), ("lean", Json.mkObj [("budgets", Json.mkObj []), ("heartbeats", (200000 : Nat)), ("max_rec_depth", (100000 : Nat))]),
    ("report", "report.json"), ("succeeds_witness", Json.null), ("routes", Json.arr #[]),
    ("any_caller", false), ("constructor_widths", Json.arr #[]), ("negative", Json.null),
    ("source_closure_sha256", Json.null)])

#eval writeEmpty

certify_stage ".lake/certify-stages-empty/certify_request.json" for "Manifest"
certify_stage ".lake/certify-stages-empty/certify_request.json" for "Bytecode"

-- The manifest and the bytecode are declared: the export is read, and lists no program stage.
example : Certify.Tests.StagesEmpty.Manifest.stages.map (·.1) = ["Bytecode"] := rfl

/-- A theorem of a `lean_report`, as the test reads it. -/
structure Row where
  name : String
  status : String
  why : Option String := none
  deriving FromJson

/-- A `lean_report` body's theorems. -/
structure Rows where
  theorems : Array Row
  deriving FromJson

/-- The part's report: no theorem checked, and one failure that says there is nothing to prove. -/
def nothingProved (what : String) : IO Unit := do
  let p := edir / "Certify.Tests.Stages.Empty.report.json"
  let r : Rows ← IO.ofExcept (Json.parse (← IO.FS.readFile p) >>= openEnvelope "lean_report" >>= fromJson?)
  IO.FS.removeFile p
  if r.theorems.isEmpty then throw <| IO.userError s!"{what}: the report has no row"
  if r.theorems.any (·.status == "checked") then throw <| IO.userError s!"{what}: a theorem checked"
  unless r.theorems.any (fun t => t.status != "checked" && ((t.why.getD "").splitOn "nothing to prove").length > 1) do
    throw <| IO.userError s!"{what}: no row says there is nothing to prove"

#guard_msgs (drop error) in
#certify runs ".lake/certify-stages-empty/certify_request.json"
#eval nothingProved "runs"

#guard_msgs (drop error) in
#certify ends ".lake/certify-stages-empty/certify_request.json"
#eval nothingProved "ends"

/-! ## Parity -/

/-- The record `certify_compare` writes, as the test reads it. -/
structure Parity where
  ok : Bool
  names : Nat
  /-- The names asked for that neither namespace declares (none in a record without the field). -/
  absent : Option (Array String) := none
  deriving FromJson

def parity (f : String) : IO Parity := do
  let p := edir / f
  let r ← IO.ofExcept (Json.parse (← IO.FS.readFile p) >>= fromJson?)
  IO.FS.removeFile p
  return r

namespace Certify.Tests.ParityA
def x : Nat := 1
end Certify.Tests.ParityA

namespace Certify.Tests.ParityB
def x : Nat := 1
end Certify.Tests.ParityB

-- Two equal namespaces: one name compared, and the check passes.
certify_compare Certify.Tests.ParityA Certify.Tests.ParityB ".lake/certify-stages-empty/equal.json"

/-- info: true -/
#guard_msgs in #eval do
  let r ← parity "equal.json"
  IO.println (r.ok && r.names == 1 && (r.absent.getD #[]).isEmpty)

-- Two namespaces with no declaration: nothing compared, so the check fails.
#guard_msgs (drop error) in
certify_compare Certify.Tests.ParityAbsentA Certify.Tests.ParityAbsentB ".lake/certify-stages-empty/absent.json"

/-- info: true -/
#guard_msgs in #eval do
  let r ← parity "absent.json"
  IO.println (!r.ok && r.names == 0)

-- A name asked for that neither namespace declares fails the check, beside a name both declare.
#guard_msgs (drop error) in
certify_compare Certify.Tests.ParityA Certify.Tests.ParityB ".lake/certify-stages-empty/only.json" only [x, y]

/-- info: true -/
#guard_msgs in #eval do
  let r ← parity "only.json"
  IO.println (!r.ok && r.names == 1 && r.absent == some #["y"])
