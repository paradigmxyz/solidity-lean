import Certify.Negative.Table
import Certify.Negative.Mutants

/-! Tests of the mutant table's contract (Certify/Negative/Table.lean): the committed
`Certify/Negative/table.json` decodes, entry for entry the table `Certify.Negative.table` writes,
obligation included; and an unknown or missing field (`obligation` and its own fields among them),
an obligation with an unknown placeholder, an empty theorem or one listed twice, a control that
names a class, an
unknown class or script, an id twice and a control that must check but lists no theorem are
each refused. -/

open Lean Certify Certify.Negative

namespace Certify.Tests.NegativeTable

/-- The committed table, decoded. -/
def committed : IO (Array TableEntry) := readTable "Certify/Negative/table.json"

-- The committed file decodes, with the ids, scripts, obligations, controls and classes of `table`.
#guard_msgs in #eval show IO Unit from do
  let t ← committed
  unless t.size == table.size && t.size == 77 do throw <| IO.userError s!"{t.size} entries, the table has {table.size}"
  for (e, m) in t.zip table do
    unless e.id == m.id && e.script.name == m.script && e.edits == m.edits && e.edit == m.edit &&
        e.«when» == m.when && e.checks == m.checks && e.obligation == m.obligation &&
        e.control == m.expected.isNone && e.expected_class == m.expected && e.not_class == m.notClass &&
        e.acceptable_classes == m.acceptable && e.in_lean == m.inLean do
      throw <| IO.userError s!"{e.id}: not the table's entry {m.id}"

-- What the table writes is what the contract reads.
#guard (decodeTable (toJson table)).toOption.map (·.size) == some table.size

-- The obligations name what the checks name: a stage's mutants and controls both forms of the
-- stage's proof, the source stage's mutants and control both of its checks, a pattern control the
-- module itself.
#guard (table.find? (·.id == "<last>-add-sub")).map (·.obligation) ==
  some { module := "Proofs.Runs.<last>", theorems := #["<last>_run", "<last>_certified"] }
#guard (table.find? (·.id == "<mir>-wrote")).map (·.obligation) ==
  some { module := "Proofs.Runs.<mir>", theorems := #["<mir>_run", "<mir>_certified"] }
#guard (table.find? (·.id == "bytecode-lt")).map (·.obligation) ==
  some { module := "Proofs.Assembly", theorems := #["walk_eq"] }
#guard (table.find? (·.id == "<mir>-control")).map (·.obligation) ==
  some { module := "Proofs.Runs.<mir>", theorems := #["<mir>_run", "<mir>_certified"] }
#guard (table.find? (·.id == "<last>-control")).map (·.obligation) ==
  some { module := "Proofs.Runs.<last>", theorems := #["<last>_run", "<last>_certified"] }
#guard (table.find? (·.id == "<last-mir>-control")).map (·.obligation) ==
  some { module := "Proofs.Runs.Sched", theorems := #["sched_run", "sched_certified"] }
#guard (table.find? (·.id == "control-Lowering")).map (·.obligation) ==
  some { module := "Lowering", theorems := #["check_sym_stage0", "checkValueSym_stage0"] }
#guard (table.find? (·.id == "control-AnyCaller")).map (·.obligation) ==
  some { module := "AnyCaller", theorems := #["published_any"] }
#guard (table.find? (·.id == "control-Final")).map (·.obligation) ==
  some { module := "Final", theorems := #["final"] }
#guard (table.find? (·.id == "control-Lowering-pattern")).map (·.obligation) ==
  some { module := "Lowering", theorems := #[] }
-- Every control that must check names the theorems it checks.
#guard table.all fun m => m.expected.isSome || m.notClass.isSome || !m.obligation.theorems.isEmpty
#guard (table.find? (·.id == "Stage0-value-branch")).map (·.obligation) ==
  some { module := "Lowering", theorems := #["check_sym_stage0", "checkValueSym_stage0"] }
#guard (table.find? (·.id == "clampwrongspec-r2")).map (·.obligation) ==
  some { module := "SpecConnect", theorems := #["clamp_meets0_refuted"] }
-- Every mutant (a row with an expected class) of the stages names the theorems a refusal counts at.
#guard table.all fun m => m.script != "negative.sh" || m.expected.isNone || !m.obligation.theorems.isEmpty
#guard table.all fun m => m.obligation.validate.isOk

/-- The first entry of the table as JSON, with `f` applied to its fields. -/
def entryWith (f : List (String × Json) → List (String × Json)) : Json :=
  let base : List (String × Json) := [("id", "x"), ("script", "negative.sh"), ("edits", "e"), ("edit", "e"),
    ("when", "always"), ("checks", "c"), ("obligation", Json.mkObj [("module", "M"), ("theorems", Json.arr #["t"])]),
    ("control", true), ("expected_class", Json.null),
    ("not_class", Json.null), ("acceptable_classes", Json.arr #[]), ("in_lean", true)]
  Json.mkObj (f base)

/-- `f` with the field `k` set to `v`. -/
def setField (k : String) (v : Json) (fs : List (String × Json)) : List (String × Json) :=
  fs.map fun (k', v') => if k' == k then (k, v) else (k', v')

def refused (j : Json) (pat : String) : Bool :=
  match decodeTable j with
  | .ok _ => false
  | .error e => mentions e pat

#guard (decodeTable (Json.arr #[entryWith id])).toOption.map (·.size) == some 1
#guard refused (Json.arr #[entryWith (· ++ [("extra", (true : Json))])]) "unknown field \"extra\""
#guard refused (Json.arr #[entryWith (·.filter (·.1 != "when"))]) "missing field \"when\""
#guard refused (Json.arr #[entryWith (·.filter (·.1 != "not_class"))]) "missing field \"not_class\""
-- The obligation is required, and has exactly its two fields; its theorems are a list.
#guard refused (Json.arr #[entryWith (·.filter (·.1 != "obligation"))]) "missing field \"obligation\""
#guard refused (Json.arr #[entryWith (setField "obligation" (Json.mkObj [("module", "M")]))])
  "table.json[0].obligation: missing field \"theorems\""
#guard refused (Json.arr #[entryWith (setField "obligation"
    (Json.mkObj [("module", "M"), ("theorems", Json.arr #[]), ("class", "stage_check")]))])
  "table.json[0].obligation: unknown field \"class\""
#guard refused (Json.arr #[entryWith (setField "obligation" (Json.mkObj [("module", "M"), ("theorems", "walk_eq")]))])
  "table.json[0].obligation.theorems: expected an array"
#guard refused (Json.arr #[entryWith (setField "obligation" (Json.mkObj [("module", "M"), ("theorem", "walk_eq")]))])
  "unknown field \"theorem\""
#guard refused (Json.arr #[entryWith (setField "obligation" "Proofs.Assembly (walk_eq)")]) "expected an object"
#guard refused (Json.arr #[entryWith (setField "obligation" (Json.mkObj [("module", "Proofs.Runs.<stage>"), ("theorems", Json.arr #[])]))])
  "holds <stage>, not one of"
#guard refused (Json.arr #[entryWith (setField "obligation" (Json.mkObj [("module", "M"), ("theorems", Json.arr #[""])]))])
  "the obligation lists an empty theorem"
#guard refused (Json.arr #[entryWith (setField "obligation" (Json.mkObj [("module", "M"), ("theorems", Json.arr #["a", "a"])]))])
  "the obligation lists \"a\" twice"
#guard refused (Json.arr #[entryWith (setField "obligation" (Json.mkObj [("module", ""), ("theorems", Json.arr #[])]))])
  "the obligation names no module"
#guard (decodeTable (Json.arr #[entryWith (setField "obligation"
    (Json.mkObj [("module", "Proofs.Runs.<evmN>"), ("theorems", Json.arr #["<evmN>_run", "<evmN>_certified"])]))])).isOk
#guard (decodeTable (Json.arr #[entryWith (setField "obligation"
    (Json.mkObj [("module", "Proofs.Runs.<last-mir>"), ("theorems", Json.arr #["<last-mir>_run", "<last-mir>_certified"])]))])).isOk
#guard refused (Json.arr #[entryWith (setField "expected_class" "gas_bound")])
  "control is true, but expected_class is set"
#guard refused (Json.arr #[entryWith (setField "control" false)])
  "control is false, but expected_class is null"
#guard refused (Json.arr #[entryWith (setField "not_class" "no_such_class")]) "unknown \"no_such_class\""
#guard refused (Json.arr #[entryWith (setField "script" "other.sh")]) "unknown \"other.sh\""
#guard refused (Json.arr #[entryWith id, entryWith id]) "the id \"x\" is already in the table"
-- A control that must check names a theorem it checks; a pattern control (with a class its failure
-- must not have) may oblige the module itself.
#guard refused (Json.arr #[entryWith (setField "obligation" (Json.mkObj [("module", "M"), ("theorems", Json.arr #[])]))])
  "table.json[0] (x): the control must check, but its obligation lists no theorem it checks"
#guard (decodeTable (Json.arr #[entryWith fun fs => setField "not_class" "source_stage_check"
    (setField "obligation" (Json.mkObj [("module", "M"), ("theorems", Json.arr #[])]) fs)])).isOk
#guard refused (Json.mkObj [("entries", Json.arr #[])]) "table.json"
-- Every class name the driver knows decodes, and only those.
#guard Class.all.length == 21 && Class.all.all fun c =>
  match (fromJson? (toJson c) : Except String Class) with
  | .ok c' => c' == c
  | .error _ => false

end Certify.Tests.NegativeTable
