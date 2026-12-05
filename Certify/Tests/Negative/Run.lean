import Certify.Negative.Run

/-! Tests of what `certify negatives` reads and writes (Certify/Negative/Run.lean), each decoded
into a structure and written from one: a request written for a case is the request read, field for
field; a stage document's function names and block labels survive an edit of its term; a built
tree's schedule map becomes a `schedule` document the parts read; and a case's obligation is the
table's, made the case's stage, and met only by a failure at its module and theorem. -/

open Lean Certify Certify.Schema Certify.Data Certify.Negative

namespace Certify.Tests.NegativeRun

/-- The body of the document at `path` of kind `kind`. -/
def bodyOf (path : System.FilePath) (kind : String) : IO Json := do
  IO.ofExcept (openEnvelope kind (← IO.ofExcept (parseDocument (← IO.FS.readFile path))))

-- The fixture request, written as `writeCase` writes a case's, is the request as read: every
-- field, `none` as `null`.
/-- info: true -/
#guard_msgs in #eval show IO Unit from do
  let body ← bodyOf "Certify/Tests/fixtures/certify_request.json" "certify_request"
  let (req, _) ← readRequest "Certify/Tests/fixtures/certify_request.json"
  IO.println (toJson req == body)

-- A negative control's request written and read back keeps its negative.
#guard
  let req : CertifyRequest := {
    name := "x", contract := "C", module := "Certified.x", tier := .certified,
    source := { path := "x.sol", sha256 := "" }, documents := #[], constructorArgs := #[],
    lean := { heartbeats := 1, maxRecDepth := some 7 }, report := "report.json",
    routes := #[{ function := "C.f", selector := 1, route := .unrolled 0 ⟨3⟩ }],
    negative := some { id := "<last>-add-sub", expectedClass := "stage_check" } }
  match (fromJson? (toJson req) : Except String CertifyRequest) with
  | .ok r => r.negative.map (·.id) == some "<last>-add-sub" && r.lean.maxRecDepth == some 7 &&
      toJson r == toJson req
  | .error _ => false

-- A stage document's names: what the term does not hold, decoded once, and written back with the
-- term, so an unedited copy is the document itself, for a lowered MIR stage and an EVM IR stage.
/-- info: true true -/
#guard_msgs in #eval show IO Unit from do
  let mut out := #[]
  for f in ["stage.json", "stage_evm.json"] do
    let body ← bodyOf (System.FilePath.mk "Certify/Tests/Data/fixtures" / f) "stage"
    let s ← IO.ofExcept (fromJson? body : Except String Stage)
    let names ← IO.ofExcept (StageNames.ofBody body)
    out := out.push (toString (stageBody s names == body))
  IO.println (" ".intercalate out.toList)

-- Names the term's encoding would not give are kept; names of another count are not used.
#guard
  let s : Stage := { contract := "C", index := 1, pass := "p", program := .evm ⟨[[], []]⟩ }
  let kept := stageBody s { labels := #[4, 9] }
  let other := stageBody s { labels := #[4] }
  (StageNames.ofBody kept).toOption.map (·.labels) == some #[4, 9] &&
    (StageNames.ofBody other).toOption.map (·.labels) == some #[0, 1]

-- A built tree's schedule map: the contract added, the exporter's slots as the schema writes them,
-- a function without calls given none; the result reads as a `schedule` document. A slot the schema
-- does not know, or a field the schema requires that the map lacks, is refused.
def treeMap (extra : List (String × Json) := []) (slot : Json := "v3") : Json :=
  let block : Json := Json.mkObj [("block", (0 : Nat)), ("start", Json.arr #[(0 : Nat), (0 : Nat)]),
    ("layout", Json.arr #[slot, "junk", "ret"]), ("floating", false), ("continues", Json.null)]
  let fields : List (String × Json) := [("function", (0 : Nat)), ("entry", Json.null),
    ("returns", false), ("rebuilt", false), ("unsupported", Json.null), ("blocks", Json.arr #[block])]
  Json.mkObj [("functions", Json.arr #[Json.mkObj (fields ++ extra)])]

#guard match scheduleOfTree "C" (treeMap) with
  | .ok j => (Certify.Stages.Cut.Schedule.ofJson j).isOk
  | .error _ => false
#guard (scheduleOfTree "C" (treeMap (slot := "w3"))).toOption.isNone
#guard (scheduleOfTree "C" (Json.mkObj [("functions", Json.arr #[Json.mkObj [("function", (0 : Nat))]])])).toOption.isNone

-- An obligation made a stage: its module the stage's file stem, its theorem the stage's definition.
#guard ({ module := "Proofs.Runs.<last>", theorems := #["<last>_run", "<last>_certified"] } : Obligation).instantiate "Evm5" "evm5" ==
  { module := "Proofs.Runs.Evm5", theorems := #["evm5_run", "evm5_certified"] }
#guard ({ module := "Proofs.Runs.<mir>", theorems := #[] } : Obligation).instantiate "Mir2" "mir2" ==
  { module := "Proofs.Runs.Mir2", theorems := #[] }

-- A failure meets a target in its module at one of its declarations, by full name (either form of
-- a stage's proof, in the namespace the run's proofs are declared in); not at another module,
-- another declaration of it, the same last component in another namespace, or the module itself.
-- A target that names no declaration (a module-level row) is met by any failure of its module.
def ob : Target := (Layout.ofRun "x" "C").targetOf { module := "Proofs.Runs.Evm5", theorems := #["evm5_run", "evm5_certified"] }
#guard ob == { module := `x.Proofs.Runs.Evm5, declarations := #[`SolarTV.Milestone.X.evm5_run, `SolarTV.Milestone.X.evm5_certified] }
def failAt (m : String) (t : Option String) : NegativeFailure := { module := m, «theorem» := t, «class» := .stageCheck }
#guard (failAt "x.Proofs.Runs.Evm5" (some "SolarTV.Milestone.X.evm5_run")).meets ob
#guard (failAt "x.Proofs.Runs.Evm5" (some "SolarTV.Milestone.X.evm5_certified")).meets ob
#guard !(failAt "x.Proofs.Runs.Evm5" none).meets ob
#guard !(failAt "x.Proofs.Runs.Evm5" (some "SolarTV.Milestone.X.evm5_seg0")).meets ob
#guard !(failAt "x.Proofs.Runs.Evm5" (some "Certified.x.Proofs.evm5_run")).meets ob
#guard !(failAt "x.Proofs.Runs.Evm5" (some "SolarTV.Milestone.X.evm5_ends")).meets ob
#guard !(failAt "x.Proofs.Runs.Sched" (some "SolarTV.Milestone.X.sched_run")).meets ob
#guard (failAt "x.Proofs.Runs.Evm5" none).meets { module := `x.Proofs.Runs.Evm5, declarations := #[] }
#guard !(failAt "x.Proofs.Runs.Sched" none).meets { module := `x.Proofs.Runs.Evm5, declarations := #[] }

-- Every mutant `certify negatives` makes is in the table, so each case has the table's obligation.
#guard ["bytecode-control", "bytecode-opcode", "bytecode-lt", "bytecode-jump-table", "<last>-control",
  "sched-add-sub", "<mir>-control", "<mir>-wrote", "<mir>-wrote-cast", "<mir>-wrote-phi", "<mir>-wrote-op",
  "<last-mir>-control", "<last-mir>-swap-results", "<last-mir>-unbound-result", "control-Lowering",
  "Stage0-value-branch", "Stage0-callvalue-as-caller"].all (fun id => table.any (·.id == id)) &&
  evmCases.all (fun (id, _) => table.any (·.id == s!"<last>-{id}"))

end Certify.Tests.NegativeRun
