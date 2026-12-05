import Lean
import Verify.LoopSource.Equiv.Cut
import Certify.Schema.Document
import Certify.Loop.Record

/-!
# The cut-point certificate of a loop, computed in Lean

A loop-carrying function's cut-point certificate (`Verify.LoopSource.Equiv.Cut`) is read off its
lowered MIR (the export's `stage0`, a `SolarTV.MIR.Lowered.Module` value) and the loop-head
manifest solar-verify writes (`--emit-loop-heads`). `cutOf` computes it: a Lean function the
command evaluates in the interpreter. The certificate is a claim only: `Cut.check` re-runs the MIR
in the kernel (the obligation modules' `leaves`) and fails unless every arrival at the header
matches the template, so a wrong certificate fails there, never silently.

Rules, all read off the MIR and the manifest:

* the header is the one block of the function with a phi arm from a block it reaches (a back
  edge); a function whose manifest lists other than one loop is refused;
* every value the header's phis, the loop's blocks or the blocks before the header bind is a
  template value; a `calldataload` of argument word `i` and an `sload` of a constant slot are
  fixed words (`arg i`, `init k`); every other value is a header word, and a memory word that an
  `assume … eq` in the loop pins to a value shares that value's header word;
* values the module's entry function binds are the word 0 after the tail call into the function;
* memory words at constant offsets that the loop or the blocks before the header write are header
  words; a storage write before the header or in the loop is refused;
* the cases: every `assume` the loop makes on a header comparison holds, or the header's branch
  leaves the loop.

Constant operands are matched as the exporter prints them: an offset, slot or calldata position
is a constant below `0x10000` (the exporter prints larger words in hexadecimal, which the
certificate's rules do not read as offsets).

`certify_loop_cut` elaborates the certificate as a definition (`toExpr` of the computed value, no
text); `lake exe certify loop-cut` prints it, or the refusal, as JSON.
-/

namespace Certify.Loop

open Lean Elab Command Meta
open SolarTV SolarTV.MIR.Lowered SolidCore.Refinement.Generic Verify.LoopSource.Equiv

/-- The lowered MIR module type (not `Lean.Module`). -/
abbrev LModule := SolarTV.MIR.Lowered.Module

/- The instances live in their own namespace, so a module may import this one beside the other
loop commands, which derive their own. -/
namespace CutInst
deriving instance ToExpr for SolidCore.Refinement.Generic.BinOp
deriving instance ToExpr for SolidCore.Refinement.Generic.UnOp
deriving instance ToExpr for SolidCore.Refinement.Generic.WExpr
deriving instance ToExpr for Verify.LoopSource.Equiv.Slot
end CutInst

/-- A list literal's term at element type `ty`, as the elaborator writes `[x, …]`. -/
def listExpr (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (.const ``List.cons [0]) ty x acc) (mkApp (.const ``List.nil [0]) ty)

/-- The certificate's term as the elaborator writes the certificate's structure instance: the
cases are a list at type `Facts`, the abbreviation `Cut.cases` is declared with. -/
def cutExpr (c : Cut) : Expr :=
  mkAppN (mkConst ``Verify.LoopSource.Equiv.Cut.mk)
    #[toExpr c.fn, toExpr c.head, toExpr c.ids, toExpr c.mem, toExpr c.writes, toExpr c.nhw,
      listExpr (mkConst ``SolidCore.Refinement.Generic.Facts) (c.cases.map toExpr), toExpr c.fuel]

/-! ## Refusals -/

/-- Why a step of the loop route refuses, as the record the driver reads. -/
structure Refusal where
  step : String
  reason : String
  deriving Repr, BEq

def Refusal.toJson (r : Refusal) : Json := StepRefusal.json r.step r.reason

/-! ## The loop-head manifest (the `loop_heads` document, solar-verify's `--emit-loop-heads`) -/

/-- A loop of a function, as the manifest lists it (only its occurrence is read here). -/
structure HeadsLoop where
  occurrence : Nat
  deriving FromJson, ToJson

/-- A function of the manifest: its name and its loops. -/
structure HeadsFunction where
  «function» : String
  loops : List HeadsLoop
  status : String
  deriving FromJson, ToJson

/-- The manifest: the fields of a `loop_heads` document's body the certificate reads (its whole
shape is checked against `Schema.Form.loopHeads` before it is decoded). -/
structure Heads where
  functions : List HeadsFunction
  deriving FromJson, ToJson

/-- loop_equiv's rule on the manifest: exactly one function of the name (its last part), with
exactly one loop. -/
def manifestLoops (h : Heads) (fname : String) : Except Refusal Unit := do
  let es := h.functions.filter fun f => (f.function.splitOn ".").getLast! == fname
  match es with
  | [e] => if e.loops.length == 1 then pure () else
      throw ⟨"cut", s!"loop_equiv: {fname}: need exactly one loop in the manifest"⟩
  | _ => throw ⟨"cut", s!"loop_equiv: {fname}: need exactly one loop in the manifest"⟩

/-! ## The MIR, read as the certificate's rules read it -/

/-- A constant the exporter prints in decimal: below `0x10000`. -/
def decConst? : Operand → Option Nat
  | .const w => if w.toNat < 0x10000 then some w.toNat else none
  | .value _ => none

/-- The value an instruction binds, as the rules count them (not `select` or `call`). -/
def dst? : Inst → Option Nat
  | .pure d _ _ | .ne d _ _ | .word d _ | .low d _ _ | .heapFloor d _ | .alloc d _ => some d
  | .effect (some d) _ _ => some d
  | _ => none

def succs : Terminator → List Nat
  | .jump t => [t]
  | .branch _ a b => [a, b]
  | .switch _ d cs => d :: cs.map (·.2)
  | _ => []

/-- The blocks reachable from `start` (itself included), not through `avoid`. -/
def reach (blocks : Array Block) (start : Nat) (avoid : Option Nat := none) : List Nat := Id.run do
  let mut seen : Array Nat := #[]
  let mut todo := [start]
  let mut steps := 0
  while !todo.isEmpty && steps < 1000000 do
    steps := steps + 1
    match todo with
    | [] => pure ()
    | b :: rest =>
      todo := rest
      if seen.contains b || avoid == some b then continue
      seen := seen.push b
      let ss := match blocks[b]? with | some blk => succs blk.term | none => []
      todo := ss ++ todo
  return seen.toList

/-- Block `b` (an empty one past the end, which no rule reads). -/
def blockAt (blocks : Array Block) (b : Nat) : Block := (blocks[b]?).getD ⟨[], [], .stop⟩

def sortNub (l : List Nat) : List Nat := (l.eraseDups.toArray.qsort (· < ·)).toList

/-- The MIR operation as the generic fragment's word operation of the same name. The EVM's `MOD` is
`BinOp.mod`, zero divisor included (`SolidCore.Refinement.Generic.mod_toNat_eval`). -/
def binOpOf? : EVM.Op → Option BinOp
  | .add => some .add | .sub => some .sub | .mul => some .mul | .div => some .div
  | .lt => some .lt | .gt => some .gt | .eq => some .eq | .and => some .and | .or => some .or
  | .xor => some .xor | .shl => some .shl | .shr => some .shr | .byte => some .byte
  | .mod => some .mod
  | _ => none

/-- The function the selector dispatches to: the tail calls the entry function's switch case for
`sel` reaches. -/
def fnOfSelector? (m : LModule) (sel : Nat) : Option Nat := do
  let ef ← m.functions[m.entry]?
  let blocks := ef.blocks.toArray
  let targets := ef.blocks.flatMap fun b => match b.term with
    | .switch _ _ cs => cs.filterMap fun (o, t) => match o with
        | .const w => if w.toNat == sel then some t else none
        | _ => none
    | _ => []
  let callees := (targets.flatMap fun t => reach blocks t).filterMap fun b =>
    match (blocks[b]?).map (·.term) with
    | some (Terminator.tailCall f _) => some f
    | _ => none
  match callees.eraseDups with
  | [f] => some f
  | _ => none

inductive SlotC where
  | hw (k : Nat)
  | fixed (e : WExpr)
  deriving BEq, Repr

def SlotC.toSlot : SlotC → Slot
  | .hw k => .hw k
  | .fixed e => .fixed e

/-- An association list in insertion order. -/
abbrev Assoc := Array (Nat × SlotC)

def Assoc.get? (a : Assoc) (k : Nat) : Option SlotC := (a.find? (·.1 == k)).map (·.2)

/-- **The cut-point certificate** of the loop of function `fn` of `m`, for a call of `nargs`
argument words, or the refusal. `fname` only names the function in a refusal. -/
def cutOfFn (m : LModule) (fn : Nat) (fname : String) (nargs : Nat) : Except Refusal Cut := do
  let refuse {α} (msg : String) : Except Refusal α := throw ⟨"cut", s!"loop_equiv: {fname}: {msg}"⟩
  let some f := m.functions[fn]? | refuse "not in the module"
  let blocks := f.blocks.toArray
  let nb := blocks.size
  let heads := (List.range nb).filter fun h =>
    let b := blockAt blocks h
    !b.phis.isEmpty && b.phis.any fun (_, arms) => arms.any fun (p, _) => (reach blocks h).contains p
  let head ← match heads with
    | [h] => pure h
    | hs => refuse s!"need exactly one loop header in the MIR, found {hs.length}"
  let pre := (reach blocks 0 (some head)).filter fun b => (reach blocks b).contains head
  let after := reach blocks head
  let loopB := ((reach blocks head).filter fun b => (reach blocks b).contains head).filter (· != head)
  let insts (b : Nat) : List Inst := (blockAt blocks b).insts
  let mut slots : Assoc := #[]
  let mut nhw := 0
  -- The header's phis, then the loop's values, are header words.
  for (d, _) in (blockAt blocks head).phis do
    if (slots.get? d).isNone then
      slots := slots.push (d, .hw nhw); nhw := nhw + 1
  for b in sortNub (head :: loopB) do
    for i in insts b do
      if let .effect none .sstore _ := i then refuse "a storage write in the loop"
      if let some d := dst? i then
        if (slots.get? d).isNone then
          slots := slots.push (d, .hw nhw); nhw := nhw + 1
  -- Memory at constant offsets: shared with the value an assume pins it to.
  let mut pins : Array (Nat × Nat) := #[]
  for b in sortNub after do
    let mut loads : Array (Nat × Nat) := #[]
    for i in insts b do
      if let .effect (some a) .mload [o] := i then
        if let some o := decConst? o then loads := (loads.filter (·.1 != a)).push (a, o)
      if let .assume false .eq [.value a, .value c] := i then
        if let some (_, o) := loads.find? (·.1 == a) then
          if (slots.get? c).isSome then pins := (pins.filter (·.1 != o)).push (o, c)
  let mut mem : Assoc := #[]
  for b in sortNub (head :: loopB ++ pre) do
    for i in insts b do
      if let .effect none .mstore (o :: _ :: _) := i then
        if let some o := decConst? o then
          if (mem.get? o).isNone then
            match (pins.find? (·.1 == o)).bind (fun (_, c) => slots.get? c) with
            | some s => mem := mem.push (o, s)
            | none => mem := mem.push (o, .hw nhw); nhw := nhw + 1
  -- The values before the header.
  for b in sortNub pre do
    for i in insts b do
      if let .effect none .sstore _ := i then refuse "a storage write before the loop"
  for b in sortNub pre do
    for i in insts b do
      let some d := dst? i | continue
      if (slots.get? d).isSome then continue
      let cd? := match i with
        | .effect (some _) .calldataload [o] => decConst? o
        | _ => none
      let sl? := match i with
        | .effect (some _) .sload [o] => decConst? o
        | _ => none
      match cd?, sl? with
      | some c, _ =>
        if c ≥ 4 && (c - 4) % 32 == 0 && (c - 4) / 32 < nargs then
          slots := slots.push (d, .fixed (.arg ((c - 4) / 32)))
        else
          slots := slots.push (d, .hw nhw); nhw := nhw + 1
      | none, some k => slots := slots.push (d, .fixed (.init k))
      | none, none =>
          slots := slots.push (d, .hw nhw); nhw := nhw + 1
  -- The entry function's values are 0 after its tail call.
  let some ef := m.functions[m.entry]? | refuse "no module entry"
  for b in ef.blocks do
    for i in b.insts do
      if let some d := dst? i then
        if (slots.get? d).isNone then slots := slots.push (d, .fixed (.lit 0))
  let slotsF := slots
  let word? (v : Nat) : Option WExpr := (slotsF.get? v).map fun
    | .hw k => .arg (nargs + k)
    | .fixed e => e
  -- The cases: the loop's assumes on header comparisons hold, or the header's branch exits.
  let mut pures : Array (Nat × EVM.Op × Nat × Operand) := #[]
  for b in sortNub (head :: loopB) do
    for i in insts b do
      if let .pure d op [.value a, c] := i then
        pures := (pures.filter (·.1 != d)).push (d, op, a, c)
  let puresF := pures
  let lookup (d : Nat) := (puresF.find? (·.1 == d)).map (·.2)
  let rhs? (c : Operand) : Option WExpr := match c with
    | .const w => some (.lit w.toNat)
    | .value v => word? v
  let mut facts : Array (WExpr × Bool) := #[]
  for b in sortNub loopB do
    for i in insts b do
      if let .assume false .eq [.value v, .const z] := i then
        if z.toNat == 0 then
          if let some (op, a, c) := lookup v then
            if let (some wa, some r) := (word? a, rhs? c) then
              let some bop := binOpOf? op
                | refuse "the loop assumes a comparison outside the fragment's word operations"
              facts := facts.push (.bin bop wa r, false)
  let cases ← if facts.isEmpty then pure [[]] else
    match (blockAt blocks head).term with
    | Terminator.branch (.value v) _ _ =>
      match lookup v with
      | some (op, a, c) =>
        let some bop := binOpOf? op
          | refuse "the header branches on an operation outside the fragment's word operations"
        match word? a, rhs? c with
        | some wa, some r => pure [facts.toList, [(.bin bop wa r, false)]]
        | _, _ => refuse "the header's comparison reads a word outside the template"
      | none => refuse "the loop assumes facts and the header does not branch on a comparison"
    | _ => refuse "the loop assumes facts and the header does not branch on a comparison"
  let total := m.functions.foldl (fun n g => n + g.blocks.length) 0
  let srt (a : Assoc) : List (Nat × Slot) :=
    (a.qsort (fun x y => x.1 < y.1)).toList.map fun (k, s) => (k, s.toSlot)
  return { fn, head, ids := srt slotsF, mem := srt mem, writes := [], nhw, cases, fuel := 4 * total + 8 }

/-- The certificate of `fname`'s loop. The function is found by the names the exporter gives the
module's functions, in order, when the driver passes them, else by the selector's dispatch in the
entry function. -/
def cutOf (m : LModule) (heads : Heads) (fname : String) (sel nargs : Nat)
    (names? : Option (List String) := none) : Except Refusal (Nat × Cut) := do
  manifestLoops heads fname
  let fn ← match names? with
    | some names =>
      match (names.zipIdx.filter (·.1 == fname)) with
      | [(_, i)] => pure i
      | _ => throw ⟨"cut", s!"loop_equiv: {fname}: not in the module"⟩
    | none =>
      match fnOfSelector? m sel with
      | some i => pure i
      | none => throw ⟨"cut", s!"loop_equiv: {fname}: not in the module"⟩
  return (fn, ← cutOfFn m fn fname nargs)

/-! ## Inputs -/

/-- The manifest from a `loop_heads` document's body, checked against the schema's form (every
field, and no other) first. Only the function names and their loops are read. -/
def headsOfBody (body : Json) : Except String Heads := do
  Certify.Schema.checkForm "loop_heads" Certify.Schema.Form.loopHeads body
  fromJson? body

/-- The manifest from a `loop_heads` document (its envelope opened). -/
def headsOfJson (j : Json) : Except String Heads := do
  headsOfBody (← Certify.Schema.openEnvelope "loop_heads" j)

def readHeads (path : System.FilePath) : IO Heads := do
  let txt ← IO.FS.readFile path
  match Certify.Schema.parseDocument txt >>= headsOfJson with
  | .ok h => pure h
  | .error e => throw (IO.userError s!"{path}: {e}")

/-- The value of an imported `Module` constant, evaluated in the interpreter. -/
def evalModule (stage0 : Name) : CommandElabM LModule := do
  let env ← getEnv
  let opts ← getOptions
  match (unsafe env.evalConstCheck LModule opts ``SolarTV.MIR.Lowered.Module stage0) with
  | .ok m => pure m
  | .error e => throwError "cannot evaluate {stage0}: {e}"

/-- Add `name : type := value` as a definition, as `def` would (definitional height, compiled). -/
def addDef (name : Name) (type value : Expr) (doc? : Option String := none) : CommandElabM Unit := do
  liftTermElabM do
    let decl := Declaration.defnDecl {
      name, levelParams := [], type, value,
      hints := ReducibilityHints.regular (getMaxHeight (← getEnv) value + 1),
      safety := .safe }
    addAndCompile decl
    if let some d := doc? then addDocStringCore name d

/-! ## The command -/

/-- The command's named arguments: `(key := value)`. Keys are identifiers, so the command adds no
keyword to the grammar. -/
syntax certifyArg := "(" ident " := " term ")"

/-- `certify_loop_cut cut (stage0 := S) (heads := "loop-heads.json") (fn := "f") (sel := 0x…)
(nargs := k) [(names := ["f", …])]` defines `cut : Cut` in the current namespace, the computed
certificate; a refusal is an error whose message is the refusal's JSON record. `names` passes the
exporter's function names, in order; without it the selector's dispatch finds the function. -/
syntax (name := certifyLoopCut) "certify_loop_cut " ident (ppSpace certifyArg)* : command

def argsOf (as : Array (TSyntax `Certify.Loop.certifyArg)) : CommandElabM (List (Name × Term)) :=
  as.toList.mapM fun a => match a with
    | `(certifyArg| ($k := $v)) => pure (k.getId, v)
    | _ => throwUnsupportedSyntax

def argOf (args : List (Name × Term)) (k : Name) : CommandElabM Term :=
  match args.lookup k with
  | some v => pure v
  | none => throwError "certify_loop_cut: missing argument ({k} := …)"

def strOf (t : Term) : CommandElabM String :=
  match t.raw.isStrLit? with
  | some s => pure s
  | none => throwErrorAt t "expected a string literal"

def natOf (t : Term) : CommandElabM Nat :=
  match t.raw.isNatLit? with
  | some n => pure n
  | none => throwErrorAt t "expected a numeral"

def strsOf (t : Term) : CommandElabM (List String) :=
  match t with
  | `([$xs,*]) => xs.getElems.toList.mapM strOf
  | _ => throwErrorAt t "expected a list of string literals"

@[command_elab certifyLoopCut] def elabCertifyLoopCut : CommandElab := fun stx => do
  match stx with
  | `(certify_loop_cut $id $as*) =>
    let args ← argsOf as
    let s ← argOf args `stage0
    unless s.raw.isIdent do throwErrorAt s "expected the stage constant"
    let m ← evalModule (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo (mkIdentFrom s s.raw.getId))
    let heads ← readHeads (← strOf (← argOf args `heads))
    let fname ← strOf (← argOf args `fn)
    let sel ← natOf (← argOf args `sel)
    let nargs ← natOf (← argOf args `nargs)
    let names? ← match args.lookup `names with
      | some t => some <$> strsOf t
      | none => pure none
    match cutOf m heads fname sel nargs names? with
    | .error r => throwError (r.toJson.compress)
    | .ok (_, c) =>
      let name := (← getCurrNamespace) ++ id.getId
      addDef name (mkConst ``Verify.LoopSource.Equiv.Cut) (cutExpr c)
        s!" The cut-point certificate of `{fname}`'s loop. "
  | _ => throwUnsupportedSyntax

/-! ## The JSON form (`lake exe certify loop-cut`) -/

namespace CutInst
deriving instance ToJson for SolidCore.Refinement.Generic.BinOp
deriving instance ToJson for SolidCore.Refinement.Generic.UnOp
deriving instance ToJson for SolidCore.Refinement.Generic.WExpr
deriving instance ToJson for Verify.LoopSource.Equiv.Slot
deriving instance ToJson for Verify.LoopSource.Equiv.Cut
end CutInst

/-- The certificate, or the refusal, as one JSON object: what the CLI prints. `headsText` is the
loop-head manifest's text; `namesText` the exporter's function names as a JSON array, or empty. -/
def cutJson (m : LModule) (headsText fname : String) (sel nargs : Nat) (namesText : String) : String :=
  let r : Except Refusal (Nat × Cut) := do
    let heads ← match Certify.Schema.parseDocument headsText >>= headsOfJson with
      | .ok h => pure h
      | .error e => throw ⟨"cut", s!"loop_equiv: the loop-head manifest does not parse: {e}"⟩
    let names? ← if namesText.isEmpty then pure none else
      match Json.parse namesText >>= fromJson? with
      | .ok (ns : List String) => pure (some ns)
      | .error e => throw ⟨"cut", s!"loop_equiv: the function names do not parse: {e}"⟩
    cutOf m heads fname sel nargs names?
  match r with
  | .ok (fn, c) => (Json.mkObj [("ok", true), ("step", "cut"), ("fn", fn), ("cut", toJson c)]).compress
  | .error e => e.toJson.compress

end Certify.Loop
