import Lean

/-! # The exported data as values

A mutant is made from the exporter's data, not its text: each case reads the constants an
exported module defines (the bytecode, a stage's program or module), changes one instruction,
operand or literal of their values, and the elaborated value goes back into a copy of the module.
This file reads those values: list literals, numerals and constructor applications, and the EVM
IR programs and lowered MIR modules of the stages as arrays of their instructions. Re-encoding a
value that no case changed gives back the same expression, which the controls check. -/

namespace Certify.Negative

open Lean

/-- `e` with every `let` and `have` replaced by its value: long list literals elaborate to a
chain of `have`s over their chunks. -/
partial def zeta (e : Expr) : Expr :=
  match e with
  | .letE _ _ v b _ => zeta (b.instantiate1 v)
  | .app f a => .app (zeta f) (zeta a)
  | .mdata d e => .mdata d (zeta e)
  | .lam n t b bi => .lam n t (zeta b) bi
  | .forallE n t b bi => .forallE n t (zeta b) bi
  | e => e

/-- The elements of a list literal (`List.cons`, `List.nil`). -/
partial def listElems? (e : Expr) : Option (Array Expr) :=
  go e #[]
where
  go (e : Expr) (acc : Array Expr) : Option (Array Expr) :=
    let e := e.consumeMData
    if e.isAppOfArity ``List.cons 3 then go e.appArg! (acc.push e.appFn!.appArg!)
    else if e.isAppOfArity ``List.nil 1 then some acc
    else none

/-- The universe levels and element type of a list literal. -/
def listType? (e : Expr) : Option (List Level × Expr) :=
  let e := e.consumeMData
  match e.getAppFn with
  | .const n ls =>
    if (n == ``List.cons || n == ``List.nil) && e.getAppNumArgs ≥ 1 then some (ls, e.getAppArgs[0]!)
    else none
  | _ => none

/-- The list literal of `xs` with the levels and element type `ty`. -/
def mkListOf (ty : List Level × Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (.const ``List.cons ty.1) ty.2 x acc) (mkApp (.const ``List.nil ty.1) ty.2)

/-- A numeral's value: a raw literal or `OfNat.ofNat _ n _`. -/
def natLit? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      match e.appFn!.appArg!.consumeMData with
      | .lit (.natVal n) => some n
      | _ => none
    else none

/-- A string literal's value. -/
def strLit? (e : Expr) : Option String :=
  match e.consumeMData with
  | .lit (.strVal s) => some s
  | _ => none

/-- The head constant's name. -/
def headName? (e : Expr) : Option Name :=
  e.consumeMData.getAppFn.constName?

/-- The last component of the head constant's name (a constructor's own name). -/
def head? (e : Expr) : Option String :=
  match headName? e with
  | some (.str _ s) => some s
  | _ => none

/-- Whether the head constant is `Ty.ctor` for a type whose name ends in `ty`. -/
def isCtor (e : Expr) (ty ctor : String) : Bool :=
  match headName? e with
  | some (.str (.str _ t) c) => t == ty && c == ctor
  | _ => false

/-- The arguments of an application (no type parameters for this file's constructors). -/
def args (e : Expr) : Array Expr :=
  e.consumeMData.getAppArgs

/-- `e` with its head constant renamed to the sibling `ctor` (`Op.add` as `Op.sub`). -/
def renameHead (e : Expr) (ctor : String) : Expr :=
  let e := e.consumeMData
  match e.getAppFn with
  | .const n ls => mkAppN (.const (n.getPrefix.str ctor) ls) e.getAppArgs
  | _ => e

/-- `e` with argument `i` of its head application replaced. -/
def setArg (e : Expr) (i : Nat) (a : Expr) : Expr :=
  let e := e.consumeMData
  mkAppN e.getAppFn (e.getAppArgs.set! i a)

/-- The first subterm, left to right before its arguments' subterms, that `f` replaces. -/
partial def replaceFirst (f : Expr → Option Expr) (e : Expr) : Option Expr :=
  match f e with
  | some r => some r
  | none =>
    match e.consumeMData with
    | .forallE n t b bi =>
      match replaceFirst f t with
      | some t' => some (.forallE n t' b bi)
      | none => (replaceFirst f b).map (.forallE n t · bi)
    | .lam n t b bi =>
      match replaceFirst f t with
      | some t' => some (.lam n t' b bi)
      | none => (replaceFirst f b).map (.lam n t · bi)
    | e =>
      if e.isApp then
        let fn := e.getAppFn
        let as := e.getAppArgs
        match (if fn.isConst then none else replaceFirst f fn) with
        | some fn' => some (mkAppN fn' as)
        | none => go fn as 0
      else none
where
  go (fn : Expr) (as : Array Expr) (i : Nat) : Option Expr :=
    if h : i < as.size then
      match replaceFirst f as[i] with
      | some r => some (mkAppN fn (as.set i r))
      | none => go fn as (i + 1)
    else none

/-! ## EVM IR programs -/

/-- One instruction of an EVM IR program, as far as the cases read it. -/
inductive Instr where
  /-- `.op (.stack op)`, with the immediate of `push`, `dup` and `swap`. -/
  | stack (op : String) (imm : Option Nat)
  /-- `.op op`: a memory instruction. -/
  | mem (op : String)
  /-- `.effect kind arity`; `sub` is the topic count of a log and the kind of a call. -/
  | effect (kind : String) (sub : Option String) (arity : Nat)
  | jump (target : Nat)
  | jumpi (target : Nat)
  | pushLabel (target : Nat)
  | jumpDyn
  | jumpiDyn
  | jumpTable (targets : Array Nat)
  | stop | ret | revert | invalid
  | other
  deriving BEq, Inhabited, Repr

def Instr.of (e : Expr) : Instr :=
  let as := args e
  match head? e with
  | some "op" =>
    let m := as[0]!
    match head? m with
    | some "stack" =>
      let o := (args m)[0]!
      match head? o with
      | some s => .stack s ((args o)[0]?.bind natLit?)
      | none => .other
    | some s => .mem s
    | none => .other
  | some "effect" =>
    let ef := as[0]!
    let arity := (as[1]?.bind natLit?).getD 0
    match head? ef with
    | some "log" => .effect "log" (((args ef)[0]?.bind natLit?).map toString) arity
    | some "call" => .effect "call" ((args ef)[0]?.bind head?) arity
    | some k => .effect k none arity
    | none => .other
  | some "jump" => match as[0]?.bind natLit? with | some t => .jump t | none => .other
  | some "jumpi" => match as[0]?.bind natLit? with | some t => .jumpi t | none => .other
  | some "pushLabel" => match as[0]?.bind natLit? with | some t => .pushLabel t | none => .other
  | some "jumpDyn" => .jumpDyn
  | some "jumpiDyn" => .jumpiDyn
  | some "jumpTable" =>
    match as[0]?.bind listElems? with
    | some ts => match ts.mapM natLit? with | some ts => .jumpTable ts | none => .other
    | none => .other
  | some "stop" => .stop
  | some "ret" => .ret
  | some "revert" => .revert
  | some "invalid" => .invalid
  | _ => .other

/-- An EVM IR program: `Program.mk` of its blocks of instructions. -/
structure Evm where
  ctor : Expr
  outer : List Level × Expr
  inner : List Level × Expr
  blocks : Array (Array Expr)
  deriving Inhabited

def Evm.decode? (v : Expr) : Option Evm := do
  let v := v.consumeMData
  guard v.isApp
  let bs := v.appArg!
  let outer ← listType? bs
  let blocks ← listElems? bs
  let inner ← blocks.findSome? listType?
  let blocks ← blocks.mapM listElems?
  return { ctor := v.appFn!, outer, inner, blocks }

def Evm.encode (p : Evm) : Expr :=
  mkApp p.ctor (mkListOf p.outer (p.blocks.map (mkListOf p.inner)))

/-- The instruction at block `b`, index `i`. -/
def Evm.get (p : Evm) (b i : Nat) : Expr := p.blocks[b]![i]!

def Evm.instr (p : Evm) (b i : Nat) : Instr := Instr.of (p.get b i)

/-- Replace `del` instructions at `(b, i)` by `ins`. -/
def Evm.splice (p : Evm) (b i del : Nat) (ins : Array Expr) : Evm :=
  let blk := p.blocks[b]!
  { p with blocks := p.blocks.set! b (blk.extract 0 i ++ ins ++ blk.extract (i + del) blk.size) }

/-- The instructions in text order: `(block, index)`. -/
def Evm.sites (p : Evm) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  for b in [0:p.blocks.size] do
    for i in [0:p.blocks[b]!.size] do
      out := out.push (b, i)
  return out

/-! ## Lowered MIR modules -/

/-- A block: `Block.mk phis insts term`. -/
structure MBlock where
  fn : Expr
  phis : Expr
  insts : Array Expr
  instsTy : List Level × Expr
  term : Expr
  deriving Inhabited

/-- A function: `Function.mk blocks params entryHeap`. -/
structure MFn where
  fn : Expr
  blocksTy : List Level × Expr
  blocks : Array MBlock
  params : Expr
  entryHeap : Expr
  deriving Inhabited

/-- A module: `Module.mk functions entry`. -/
structure Mir where
  fn : Expr
  fnsTy : List Level × Expr
  fns : Array MFn
  entry : Expr
  deriving Inhabited

def MBlock.decode? (e : Expr) : Option MBlock := do
  let as := args e
  guard (as.size == 3)
  let instsTy ← listType? as[1]!
  let insts ← listElems? as[1]!
  return { fn := e.consumeMData.getAppFn, phis := as[0]!, insts, instsTy, term := as[2]! }

def MBlock.encode (b : MBlock) : Expr :=
  mkApp3 b.fn b.phis (mkListOf b.instsTy b.insts) b.term

def MFn.decode? (e : Expr) : Option MFn := do
  let as := args e
  guard (as.size == 3)
  let blocksTy ← listType? as[0]!
  let bs ← listElems? as[0]!
  let blocks ← bs.mapM MBlock.decode?
  return { fn := e.consumeMData.getAppFn, blocksTy, blocks, params := as[1]!, entryHeap := as[2]! }

def MFn.encode (f : MFn) : Expr :=
  mkApp3 f.fn (mkListOf f.blocksTy (f.blocks.map MBlock.encode)) f.params f.entryHeap

def Mir.decode? (e : Expr) : Option Mir := do
  let as := args e
  guard (as.size == 2)
  let fnsTy ← listType? as[0]!
  let fs ← listElems? as[0]!
  let fns ← fs.mapM MFn.decode?
  return { fn := e.consumeMData.getAppFn, fnsTy, fns, entry := as[1]! }

def Mir.encode (m : Mir) : Expr :=
  mkApp2 m.fn (mkListOf m.fnsTy (m.fns.map MFn.encode)) m.entry

def Mir.modifyBlock (m : Mir) (f b : Nat) (g : MBlock → MBlock) : Mir :=
  let fn := m.fns[f]!
  { m with fns := m.fns.set! f { fn with blocks := fn.blocks.set! b (g fn.blocks[b]!) } }

end Certify.Negative
