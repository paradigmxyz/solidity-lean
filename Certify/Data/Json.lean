import Lean
import SolarTV.MIR.Program
import SolarTV.EVMIR.Program

/-!
# The backend stages as data

A `stage` document's program mirrors `SolarTV.MIR.Lowered.Module` and `SolarTV.EVM.Program.Program`
in Lean's derived JSON encoding (the schema's README, `crates/certify-schema`): a constructor
without fields is its name, one with fields `{"ctor": {"field": value, ..}}`, a pair a two-element
array, `Option` `null` or the value. Words are `0x` and lowercase hex without leading zeros, and a
`Fin` index a number below its bound. Two fields are for people and not part of the Lean term: a
MIR function's `name` and an EVM IR block's `label`; every other field is the term's.

The readers are strict: a field outside the encoding, a word not written canonically or an index
out of range is an error, and every derived-encoded part is checked to re-encode to exactly the
JSON it was read from, so a document is never half read.

`ToExpr` builds the term the exported Lean text elaborated to: numerals are `OfNat.ofNat` at the
type the constructor's field declares (`EvmRules.Word` for a word), and a `Fin` literal carries the
instance proof the elaborator synthesizes, which `addDataDef` abstracts as the elaborator does.
-/

namespace Certify.Data

open Lean Elab Meta SolarTV

/-! ## Words and indices -/

/-- A word as the schema writes it: `0x` and lowercase hex without leading zeros. -/
def wordHex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- A word of the schema, refusing anything not written as `wordHex` writes it or past 2^256. -/
def wordOfJson? : Json → Except String Nat
  | .str s => do
    unless s.startsWith "0x" && s.length > 2 do throw s!"word {s.quote}: expected 0x and hex digits"
    let n ← (s.drop 2).toString.toList.foldlM (init := 0) fun n ch =>
      if ch.isDigit then .ok (16 * n + (ch.toNat - '0'.toNat))
      else if 'a' ≤ ch && ch ≤ 'f' then .ok (16 * n + (ch.toNat - 'a'.toNat + 10))
      else .error s!"word {s.quote}: not lowercase hex"
    unless wordHex n == s do throw s!"word {s.quote}: not canonical (leading zeros)"
    unless n < 2 ^ 256 do throw s!"word {s.quote}: past 2^256"
    return n
  | j => .error s!"expected a word string, got {j.compress}"

instance : ToJson EvmRules.Word := ⟨fun w => .str (wordHex w.toNat)⟩
instance : FromJson EvmRules.Word := ⟨fun j => do return BitVec.ofNat 256 (← wordOfJson? j)⟩

/-- A word's term as `(n : Word)` elaborates: `@OfNat.ofNat Word n (BitVec.instOfNat 256 n)`. -/
def wordExpr (n : Nat) : Expr :=
  mkApp3 (mkConst ``OfNat.ofNat [0]) (mkConst ``EvmRules.Word) (mkRawNatLit n)
    (mkApp2 (mkConst ``BitVec.instOfNat) (mkNatLit 256) (mkRawNatLit n))

instance : ToExpr EvmRules.Word where
  toExpr w := wordExpr w.toNat
  toTypeExpr := mkConst ``EvmRules.Word

instance {n : Nat} : ToJson (Fin n) := ⟨fun i => toJson i.val⟩
instance {n : Nat} : FromJson (Fin n) where
  fromJson? j := do
    let i : Nat ← fromJson? j
    if h : i < n then return ⟨i, h⟩ else throw s!"index {i} is not below {n}"

/-- The instance proof the elaborator synthesizes for `NeZero n` (`n - 1 + 1` for a positive
`n`), as `Fin.instOfNat` takes it. -/
def neZeroProof (n : Nat) : Expr :=
  mkApp (mkConst ``Nat.instNeZeroSucc) (mkNatLit (n - 1))

/-- A `Fin n` literal's term as `(i : Fin n)` elaborates, before `abstractNestedProofs`. -/
def finExpr (n i : Nat) : Expr :=
  mkApp3 (mkConst ``OfNat.ofNat [0]) (mkApp (mkConst ``Fin) (mkNatLit n)) (mkRawNatLit i)
    (mkApp3 (mkConst ``Fin.instOfNat) (mkNatLit n) (neZeroProof n) (mkRawNatLit i))

/-- For the positive bounds stages use (`Fin 256` and `Fin 32`). -/
instance {n : Nat} : ToExpr (Fin n) where
  toExpr i := finExpr n i.val
  toTypeExpr := mkApp (mkConst ``Fin) (mkNatLit n)

/-! ## List literals

A list literal `[a, b, ..]` of more than 32 elements does not elaborate to a chain of `List.cons`:
Lean's list-literal macro writes it as `%[a, b, .. | List.nil]`, which splits the elements in halves,
binding the second half as `have y := %[second | tail]` and continuing with `%[first | y]`, until fewer
than 8 remain (`Init/Prelude`'s and `Init/Data/List/Notation`'s `%[...]` rules). `listLitExpr` builds
that same term, so a constant built from data is the term the exported text's literal elaborated to. -/

/-- `%[xs | tail]` as the macro expands and the elaborator elaborates it. -/
partial def listLitTail (ty : Expr) (xs : Array Expr) (tail : Expr) : Expr :=
  if xs.size < 8 then
    xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) ty x acc) tail
  else
    let m := xs.size / 2
    let v := listLitTail ty (xs.extract m xs.size) tail
    let body := listLitTail ty (xs.extract 0 m) (mkBVar 0)
    .letE `y (mkApp (mkConst ``List [0]) ty) v body true

/-- The term `[xs]` elaborates to, at element type `ty`. -/
def listLitExpr (ty : Expr) (xs : List Expr) : Expr :=
  if xs.length ≤ 32 then
    xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) ty x acc) (mkApp (mkConst ``List.nil [0]) ty)
  else listLitTail ty xs.toArray (mkApp (mkConst ``List.nil [0]) ty)

/-- Lists as literals elaborate (see `listLitExpr`), for the instances derived below and the parts. -/
scoped instance (priority := high) listLitToExpr {α : Type} [ToExpr α] : ToExpr (List α) where
  toExpr xs := listLitExpr (toTypeExpr α) (xs.map toExpr)
  toTypeExpr := mkApp (mkConst ``List [0]) (toTypeExpr α)

/-! ## Derived encodings -/

deriving instance ToJson, FromJson, ToExpr for SolarTV.Machine.CallKind
deriving instance ToJson, FromJson, ToExpr for SolarTV.Machine.ImmutableRead
deriving instance ToJson, FromJson, ToExpr for SolarTV.Machine.Effect
deriving instance ToJson, FromJson, ToExpr for SolarTV.EVM.Op
deriving instance ToJson, FromJson, ToExpr for SolarTV.EVM.Memory.Op
deriving instance ToJson, FromJson, ToExpr for SolarTV.EVM.Program.Instr
deriving instance ToJson, FromJson, ToExpr for SolarTV.MIR.Lowered.Operand
deriving instance ToJson, FromJson, ToExpr for SolarTV.MIR.Lowered.Placement
deriving instance ToJson, FromJson, ToExpr for SolarTV.MIR.Lowered.Inst
deriving instance ToJson, FromJson, ToExpr for SolarTV.MIR.Lowered.Terminator
deriving instance ToJson, FromJson, ToExpr for SolarTV.MIR.Lowered.Block
deriving instance ToExpr for SolarTV.MIR.Lowered.Function
deriving instance ToExpr for SolarTV.MIR.Lowered.Module
deriving instance ToExpr for SolarTV.EVM.Program.Program

/-- Decodes `j` into the structure `β` that mirrors it field for field (its derived decoder, which
refuses a missing field), refusing a field outside `fields`, `β`'s fields. -/
def exactly {β} [FromJson β] (what : String) (fields : List String) (j : Json) : Except String β := do
  let .obj kvs := j | throw s!"{what}: expected an object, got {j.compress}"
  for (k, _) in kvs.toArray do
    unless fields.contains k do throw s!"{what}: unknown field {k.quote}"
  (fromJson? j).mapError (s!"{what}: " ++ ·)

/-- Reads a derived-encoded value, refusing JSON it does not re-encode to exactly (an unknown or
missing field, a non-canonical number). -/
def strict {α} [FromJson α] [ToJson α] (what : String) (j : Json) : Except String α := do
  let v : α ← (fromJson? j).mapError (s!"{what}: " ++ ·)
  unless toJson v == j do throw s!"{what}: not in the schema's encoding: {(j.compress.take 200).toString}"
  return v

/-! The objects the readers below read field by field, each decoded once (`exactly`); a part in
Lean's derived encoding stays JSON here, and is read with `strict`. -/

/-- A MIR function as a `stage` document writes it. -/
structure FunctionJ where
  name : String
  blocks : Json
  params : Json
  entryHeap : Json
  deriving FromJson

/-- A MIR module as a `stage` document writes it. -/
structure ModuleJ where
  functions : Array Json
  entry : Json
  deriving FromJson

/-- An EVM IR block as a `stage` document writes it. -/
structure BlockJ where
  label : Nat
  instrs : Json
  deriving FromJson

/-- An EVM IR program as a `stage` document writes it. -/
structure ProgramJ where
  blocks : Array Json
  deriving FromJson

/-- A `stage` document's body as it is written. -/
structure StageJ where
  contract : String
  index : Json
  pass : String
  program : Json
  deriving FromJson

open SolarTV.MIR.Lowered in
instance : ToJson SolarTV.MIR.Lowered.Function where
  toJson f := Json.mkObj [("name", ""), ("blocks", toJson f.blocks), ("params", toJson f.params),
    ("entryHeap", toJson f.entryHeap)]

open SolarTV.MIR.Lowered in
/-- A MIR function as a `stage` document writes it, read once: the function, and its `name`. -/
def readFunction (j : Json) : Except String (SolarTV.MIR.Lowered.Function × String) := do
  let f : FunctionJ ← exactly "function" ["name", "blocks", "params", "entryHeap"] j
  return ({ blocks := ← strict "function.blocks" f.blocks, params := ← strict "function.params" f.params,
            entryHeap := ← strict "function.entryHeap" f.entryHeap }, f.name)

open SolarTV.MIR.Lowered in
instance : FromJson SolarTV.MIR.Lowered.Function where
  fromJson? j := return (← readFunction j).1

open SolarTV.MIR.Lowered in
instance : ToJson SolarTV.MIR.Lowered.Module where
  toJson m := Json.mkObj [("functions", Json.arr (m.functions.toArray.mapIdx fun i f =>
    (toJson f).setObjVal! "name" (.str s!"f{i}"))), ("entry", toJson m.entry)]

open SolarTV.MIR.Lowered in
/-- A MIR module as a `stage` document writes it, read once: the module, and its functions'
`name`s in order. -/
def readModule (j : Json) : Except String (SolarTV.MIR.Lowered.Module × Array String) := do
  let m : ModuleJ ← exactly "module" ["functions", "entry"] j
  let fs ← m.functions.mapM readFunction
  return ({ functions := (fs.map (·.1)).toList, entry := ← strict "module.entry" m.entry }, fs.map (·.2))

open SolarTV.MIR.Lowered in
instance : FromJson SolarTV.MIR.Lowered.Module where
  fromJson? j := return (← readModule j).1

open SolarTV.EVM.Program in
instance : ToJson SolarTV.EVM.Program.Program where
  toJson p := Json.mkObj [("blocks", Json.arr (p.blocks.toArray.mapIdx fun i b =>
    Json.mkObj [("label", toJson i), ("instrs", toJson b)]))]

open SolarTV.EVM.Program in
/-- An EVM IR program as a `stage` document writes it, read once: the program, and its blocks'
`label`s in order. -/
def readProgram (j : Json) : Except String (SolarTV.EVM.Program.Program × Array Nat) := do
  let p : ProgramJ ← exactly "program" ["blocks"] j
  let bs ← p.blocks.mapM fun b => do
    let b : BlockJ ← exactly "block" ["label", "instrs"] b
    let instrs : List Instr ← strict "block.instrs" b.instrs
    return (instrs, b.label)
  return ({ blocks := (bs.map (·.1)).toList }, bs.map (·.2))

open SolarTV.EVM.Program in
instance : FromJson SolarTV.EVM.Program.Program where
  fromJson? j := return (← readProgram j).1

/-! ## The `stage` document -/

/-- A stage's program, by kind. -/
inductive StageProgram where
  | mir (m : SolarTV.MIR.Lowered.Module)
  | sched (p : SolarTV.EVM.Program.Program)
  | evm (p : SolarTV.EVM.Program.Program)

/-- A `stage` document's body. -/
structure Stage where
  contract : String
  index : Nat
  pass : String
  program : StageProgram

/-- The kind's name, as the stage manifest writes it. -/
def StageProgram.kind : StageProgram → String
  | .mir _ => "mir" | .sched _ => "sched" | .evm _ => "evm"

instance : ToJson StageProgram where
  toJson
    | .mir m => Json.mkObj [("mir", toJson m)]
    | .sched p => Json.mkObj [("sched", toJson p)]
    | .evm p => Json.mkObj [("evm", toJson p)]

/-- A stage's program, read once: the program, and the fields for people beside it, its MIR
functions' `name`s (`names`) or its EVM IR blocks' `label`s (`labels`), in order. -/
structure StageProgramRead where
  program : StageProgram
  names : Array String := #[]
  labels : Array Nat := #[]

/-- A stage's program as a `stage` document writes it: one of its three kinds. -/
def readStageProgram (j : Json) : Except String StageProgramRead := do
  let .obj kvs := j | throw s!"program: expected an object"
  match kvs.toArray with
  | #[("mir", m)] => let (m, names) ← readModule m; return { program := .mir m, names }
  | #[("sched", p)] => let (p, labels) ← readProgram p; return { program := .sched p, labels }
  | #[("evm", p)] => let (p, labels) ← readProgram p; return { program := .evm p, labels }
  | _ => throw s!"program: expected one of mir, sched, evm"

instance : FromJson StageProgram where
  fromJson? j := return (← readStageProgram j).program

instance : ToJson Stage where
  toJson s := Json.mkObj [("contract", s.contract), ("index", s.index), ("pass", s.pass),
    ("program", toJson s.program)]

/-- A `stage` document's body, read once: the stage, and the fields for people beside its
program (`StageProgramRead`). -/
structure StageRead where
  stage : Stage
  /-- The MIR functions' `name`s, in order (a MIR program; else empty). -/
  names : Array String := #[]
  /-- The EVM IR blocks' `label`s, in order (an EVM IR program; else empty). -/
  labels : Array Nat := #[]

instance : FromJson StageRead where
  fromJson? j := do
    let s : StageJ ← exactly "stage" ["contract", "index", "pass", "program"] j
    let p ← readStageProgram s.program
    return { stage := { contract := s.contract, index := ← strict "stage.index" s.index, pass := s.pass,
                        program := p.program },
             names := p.names, labels := p.labels }

instance : FromJson Stage where
  fromJson? j := return (← (fromJson? j : Except String StageRead)).stage

/-! ## Declarations -/

/-- Adds `name : type := value` as `def` adds it: nested proofs abstracted as auxiliary theorems
`name._proof_<i>` (shared with earlier ones of the same type in this module, as the elaborator
shares them), regular reducibility hints of the value's height, compiled, with its docstring. -/
def addDataDef (name : Name) (type value : Expr) (doc? : Option String := none) : MetaM Unit := do
  let value ← withDeclNameForAuxNaming name <| Meta.abstractNestedProofs (cache := true) value
  let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) value + 1)
  let decl := Declaration.defnDecl
    { name, levelParams := [], type, value, hints, safety := .safe, all := [name] }
  addDecl decl
  compileDecl decl
  enableRealizationsForConst name
  if let some doc := doc? then addDocStringCore name doc

end Certify.Data
