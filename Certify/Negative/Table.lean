import Lean.Data.Json
import Certify.Class
import Certify.Schema.Document
import Certify.Negative.Class

/-! # The mutant table's contract

`Certify/Negative/table.json` (what `certify negatives table` writes from `Certify.Negative.table`,
Certify/Negative/Mutants.lean) is read by the certify driver, which decodes it into its own types.
This is the same contract, decoded once into typed structures: the table is an array of entries;
an entry has exactly the fields of `tableEntryForm`, every one required (`null` counts as
present); `id` is unique; `script` is one of the four shell drivers; `obligation` is the module
and the theorems in it the entry's check counts at, with only the placeholders
`obligationPlaceholders`; `control` holds exactly when `expected_class` is `null`; a control that
must check (no `not_class`) lists the theorems it checks; and every class is one of
`Certify.Class`'s names. A new field or class needs a driver change first. -/

namespace Certify.Negative

open Lean Certify.Schema

/-- The shell driver an entry comes from. -/
inductive TableScript where
  | negative | negativeAny | stageNeg | finalNeg
  deriving BEq, Repr, DecidableEq, Inhabited

def TableScript.name : TableScript → String
  | .negative => "negative.sh"
  | .negativeAny => "negative_any.sh"
  | .stageNeg => "stage_neg.sh"
  | .finalNeg => "final_neg.sh"

def TableScript.all : List TableScript := [.negative, .negativeAny, .stageNeg, .finalNeg]

instance : FromJson TableScript := ⟨fun j => do
  let s ← j.getStr?
  match TableScript.all.find? (·.name == s) with
  | some t => .ok t
  | none => .error s!"unknown script {s.quote}"⟩

instance : ToJson TableScript := ⟨fun t => .str t.name⟩

/-- One entry of the table, as the driver reads it. -/
structure TableEntry where
  id : String
  script : TableScript
  edits : String
  edit : String
  /-- When a run has it: free text. -/
  «when» : String
  checks : String
  /-- The module and theorems `checks` names, which a refusal counts at. -/
  obligation : Obligation
  control : Bool
  expected_class : Option Class
  not_class : Option Class
  acceptable_classes : Array Class
  in_lean : Bool
  deriving FromJson, ToJson, Inhabited

/-- The form of an entry: exactly these fields, each required. -/
def tableEntryForm : Form :=
  let cls : Form := .enum (Class.all.map (·.name))
  .obj [("id", .str), ("script", .enum (TableScript.all.map (·.name))), ("edits", .str), ("edit", .str),
    ("when", .str), ("checks", .str), ("obligation", .obj [("module", .str), ("theorems", .arr .str)]),
    ("control", .bool), ("expected_class", .opt cls), ("not_class", .opt cls),
    ("acceptable_classes", .arr cls), ("in_lean", .bool)]

/-- The entry at index `k`: exactly `tableEntryForm`, decoded once, with an obligation that holds
only the known placeholders, `control` holding exactly when it has no expected class, and a
control that must check (no `not_class`) listing the theorems it checks. -/
def decodeTableEntry (k : Nat) (j : Json) : Except String TableEntry := do
  let w := s!"table.json[{k}]"
  tableEntryForm.check [] w j
  let e : TableEntry ← (fromJson? j).mapError (s!"{w}: " ++ ·)
  e.obligation.validate.mapError (s!"{w} ({e.id}): " ++ ·)
  unless e.control == e.expected_class.isNone do
    throw s!"{w} ({e.id}): control is {e.control}, but expected_class is {if e.expected_class.isNone then "null" else "set"}"
  if e.control && e.not_class.isNone && e.obligation.theorems.isEmpty then
    throw s!"{w} ({e.id}): the control must check, but its obligation lists no theorem it checks"
  return e

/-- The table: an array of entries (`decodeTableEntry`), with no id twice. -/
def decodeTable (j : Json) : Except String (Array TableEntry) := do
  let es : Array Json ← (fromJson? j).mapError ("table.json: " ++ ·)
  let mut out : Array TableEntry := #[]
  for h : k in [0:es.size] do
    let e ← decodeTableEntry k es[k]
    if out.any (·.id == e.id) then throw s!"table.json[{k}]: the id {e.id.quote} is already in the table"
    out := out.push e
  return out

/-- The table at `path`, decoded. -/
def readTable (path : System.FilePath) : IO (Array TableEntry) := do
  let j ← IO.ofExcept ((parseDocument (← IO.FS.readFile path)).mapError (s!"{path}: " ++ ·))
  IO.ofExcept ((decodeTable j).mapError (s!"{path}: " ++ ·))

end Certify.Negative
