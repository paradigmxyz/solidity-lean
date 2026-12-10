import Lean
import Certify.Loop.Record
import Verify.LoopSource.Equiv.GenObl
import Verify.LoopSource.Invariant.While

/-!
# Loop data as terms, and structured refusals

The loop commands (`Certify/Loop/Obl.lean`, `Certify/Loop/While.lean`) compute a loop's leaves,
trees, invariants and sequents in the interpreter and declare them as definitions. A value goes
out through its derived `ToExpr` and `exprTerm`, which reads the constructor application back as
syntax: constructors by their global names with their explicit fields, numerals, strings, list
literals and pairs. The definitions elaborate that syntax against their declared types, so they
are elaborated exactly as a written-out literal of the value would be. Nothing is printed and
parsed back.

A refusal is an error whose message is one compact JSON object
`{"ok":false,"step":…,"reason":…}`, the step and the reason the loop driver reports.
-/

namespace Certify.Loop

open Lean Meta Elab Term Command

deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.BinOp
deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.UnOp
deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.WExpr
deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.OByte
deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.Log
deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.Tree
deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.Fail
deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.Tag
deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.SymState
deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.Leaf
deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.Br
deriving instance Lean.ToExpr for Verify.LoopSource.Equiv.Out
deriving instance Lean.ToExpr for Verify.LoopSource.Equiv.Inv.F
deriving instance Lean.ToExpr for Verify.LoopSource.Invariant.WhileData

/-- The refusal record of a step, as one compact JSON object. -/
def refusalJson (step reason : String) : Json := StepRefusal.json step reason

/-- Refuse: an error whose message is the refusal record. -/
def refuse {m : Type → Type} {α : Type} [Monad m] [MonadError m] (step reason : String) : m α :=
  throwError (refusalJson step reason).compress

/-- A numeral term. -/
def numTerm (n : Nat) : Term := ⟨(Syntax.mkNumLit (toString n)).raw⟩

/-- The natural number of a numeral `Expr` (`OfNat.ofNat Nat n _` or a raw literal). -/
def natOf? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      match e.appFn!.appArg! with
      | .lit (.natVal n) => some n
      | _ => none
    else none

/-- **The term of a value's `Expr`**: constructor applications with their explicit fields (the
inductive's parameters left to elaboration), numerals, strings, list literals and pairs. -/
partial def exprTerm (e : Expr) : MetaM Term := do
  if let some n := natOf? e then return numTerm n
  if let .lit (.strVal s) := e then return ⟨(Syntax.mkStrLit s).raw⟩
  if e.isAppOfArity ``List.nil 1 then return ← `([])
  if e.isAppOfArity ``List.cons 3 then
    let mut xs : Array Term := #[]
    let mut cur := e
    while cur.isAppOfArity ``List.cons 3 do
      xs := xs.push (← exprTerm cur.appFn!.appArg!)
      cur := cur.appArg!
    unless cur.isAppOfArity ``List.nil 1 do throwError "exprTerm: a list that does not end in nil"
    return ← `([$xs,*])
  if e.isAppOfArity ``Prod.mk 4 then
    let a ← exprTerm e.appFn!.appArg!
    let b ← exprTerm e.appArg!
    return ← `(($a, $b))
  let .const c _ := e.getAppFn | throwError "exprTerm: not a constructor application: {e}"
  let some (.ctorInfo ci) := (← getEnv).find? c | throwError "exprTerm: {c} is not a constructor"
  let args := e.getAppArgs
  let fields ← (args.extract ci.numParams args.size).mapM exprTerm
  let f : Term := mkCIdent c
  if fields.isEmpty then `(($f)) else `(($f $fields*))

/-- The term of a value. -/
def valTerm {α : Type} [ToExpr α] (a : α) : MetaM Term := exprTerm (toExpr a)

/-- Declare the commands in the namespace `ns`, with the module scope of the generated loop
modules (`open Verify.LoopSource.Equiv Verify.LoopSource.Equiv.Inv`). -/
def inNamespace (ns : Ident) (cmds : Array (TSyntax `command)) : CommandElabM Unit := do
  elabCommand (← `(command| namespace $ns))
  elabCommand (← `(command| open Verify.LoopSource.Equiv Verify.LoopSource.Equiv.Inv))
  for c in cmds do elabCommand c
  elabCommand (← `(command| end $ns))

/-- The number of names `ns.<stem>0`, `ns.<stem>1`, … declared, counted up to the first missing one. -/
def countDecls (ns : Name) (stem : String) : CoreM Nat := do
  let env ← getEnv
  let mut i := 0
  while env.contains (ns ++ Name.mkSimple s!"{stem}{i}") do i := i + 1
  return i

/-- The indices `i` of the constants `ns.<stem><i>` a list-literal definition lists, in its order. -/
def listedIndices (ns : Name) (stem : String) (d : Name) : CoreM (List Nat) := do
  let some (.defnInfo di) := (← getEnv).find? d | throwError "{d} is not a definition"
  let mut out : Array Nat := #[]
  -- A long list literal elaborates through `have` bindings: read through them.
  let rec zeta : Nat → Expr → Expr
    | 0, e => e
    | k + 1, e => if e.isLet then zeta k (e.letBody!.instantiate1 e.letValue!) else e
  let mut cur := zeta 1000000 di.value
  while cur.isAppOfArity ``List.cons 3 do
    let .const n _ := zeta 1000000 cur.appFn!.appArg! | throwError "{d} lists a value that is not a constant"
    let s := n.componentsRev.head?.map toString |>.getD ""
    unless n.getPrefix == ns && s.startsWith stem do throwError "{d} lists {n}, not a {stem}<i> of {ns}"
    let some i := (s.drop stem.length).toString.toNat? | throwError "{d} lists {n}"
    out := out.push i
    cur := zeta 1000000 cur.appArg!
  unless cur.isAppOfArity ``List.nil 1 do throwError "{d} is not a list literal of constants"
  return out.toList

/-- `List.forall_mem_cons.mpr ⟨v_i, …⟩` over the names, closed by the empty list's case: every
member of the listed sequents is valid. -/
def conjTerm (names : List Ident) : MetaM Term := do
  let nil ← `(fun _ h => absurd h List.not_mem_nil)
  names.foldrM (fun v acc => `(List.forall_mem_cons.mpr ⟨$v, $acc⟩)) nil

/-- An unsafe evaluation, made safe by `implemented_by`: the value of a closed `Expr` of type `ty`. -/
unsafe def evalUnsafe (α : Type) [Inhabited α] (ty e : Expr) : MetaM α := Meta.evalExpr α ty e

end Certify.Loop
