import Verify.VC.Model
import Verify.Spec.Tree
import SolidCore.Refinement.Generic.StageFrom
import SolidCore.Refinement.Wide.Refines

/-!
# What evaluating a contract against its exported spec gives

The spec connection needs, for each function of the exported spec bundle, SolidCore's function of
that selector and the generic source stage's erasure of it (`eraseFn`), and the storage the
constructor leaves. `probe` computes them as a Lean value. The `certify_spec` command evaluates it
in the interpreter and turns the trees into terms (`ToExpr`); nothing is printed or parsed.

The result is untrusted: every tree it gives is stated of the contract by a kernel check
(`kernel_rfl`), so a wrong probe fails the module, never certifies it.

The loop and while routes' probes are in Certify/SpecConnect/ProbeLoop.lean, and the unrolled-loop
stage's in Certify/SpecConnect/ProbeUnroll.lean, which a module imports only for those routes (as
spec_connect.py's probe imported their modules only then).
-/

namespace Certify.SpecConnect

open SolidCore.Refinement.Generic

deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.BinOp
deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.UnOp
deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.WExpr
deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.OByte
deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.Log
deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.Tree

example : Lean.ToExpr SolidCore.Refinement.Generic.Tree := inferInstance

/-- What the probe gives for one function of the bundle. -/
inductive FnProbe where
  /-- No function of the contract has the spec's selector. -/
  | missing
  /-- The generic stage does not erase the function, of that many parameters. -/
  | noErase (arity : Nat)
  /-- The function's erased tree, with its parameter count, its spec's number of succeeds-if
  conditions and its selector. -/
  | tree (arity succeedsIf selector : Nat) (t : SolidCore.Refinement.Generic.Tree)
  deriving Repr, Inhabited

/-- What the probe gives for a contract and its exported spec bundle. -/
structure Probe where
  /-- The bundle's contract name and the checked contract's name, which must agree. -/
  specName : String
  contractName : String
  /-- The storage the constructor leaves, when it deploys with no logs. -/
  deployed : Option (List (Nat × Nat))
  /-- Each spec function by name, in the bundle's order. -/
  fns : List (String × FnProbe)
  deriving Repr, Inhabited

/-- The erasure the generic stage uses: `eraseFn`, or with unrolled loops `eraseFnL` (passed in by
ProbeUnroll.lean). -/
abbrev Eraser := EraseEnv → Nat → SolidCore.Solidity.Source.FunctionDef → Option Tree

/-- The probe of `b` against SolidCore's checked contract `c` at fuel `fuel`, with the erasure `erase`. -/
def probeCheckedWith (erase : Eraser) (c : SolidCore.Solidity.TypeCheck.CheckedContract) (fuel : Nat)
    (b : SolidCore.Spec.Bundle) : Probe :=
  let deployed :=
    match SolidCore.Solidity.TypeCheck.CheckedContract.constructWithContext? fuel c (SolidCore.Refinement.Wide.ctxOf c)
        SolidCore.Solidity.Source.State.empty SolidCore.Refinement.selfAddress 0 [] with
    | some (SolidCore.Solidity.Source.CallResult.returned d _) =>
      if d.events.isEmpty then some d.storage.toList else none
    | _ => none
  let fns := b.spec.specs.map fun fs =>
    let r := match c.core.findFunctionBySelector? fs.selector with
      | none => FnProbe.missing
      | some f =>
        match erase (envOf c.core) fuel f with
        | none => .noErase f.params.length
        | some t => .tree f.params.length fs.succeedsIf.length fs.selector t
    (fs.name, r)
  { specName := b.spec.name, contractName := c.decl.name, deployed, fns }

/-- The probe of `b` against SolidCore's checked contract `c` at fuel `fuel`. -/
def probeChecked (c : SolidCore.Solidity.TypeCheck.CheckedContract) (fuel : Nat) (b : SolidCore.Spec.Bundle) : Probe :=
  probeCheckedWith eraseFn c fuel b

/-- The probe, or why there is none: the contract does not type check. -/
def probe (contract? : Except SolidCore.Solidity.TypeCheck.TypeError SolidCore.Solidity.TypeCheck.CheckedContract) (fuel : Nat)
    (b : SolidCore.Spec.Bundle) : Except String Probe :=
  match contract? with
  | .error _ => .error "the contract does not type check"
  | .ok c => .ok (probeChecked c fuel b)

/-- The probe with the erasure `erase`. -/
def probeWith (erase : Eraser)
    (contract? : Except SolidCore.Solidity.TypeCheck.TypeError SolidCore.Solidity.TypeCheck.CheckedContract) (fuel : Nat)
    (b : SolidCore.Spec.Bundle) : Except String Probe :=
  match contract? with
  | .error _ => .error "the contract does not type check"
  | .ok c => .ok (probeCheckedWith erase c fuel b)

/-! ## Every caller (`--any-caller`) -/

/-- The erasure with `msg.sender` the symbolic word (`eraseFnSym`), for one spec function. -/
inductive SymProbe where
  | missing
  | noErase
  /-- Whether the function is payable, its argument widths (`widthsOf`) and the tree. -/
  | tree (payable : Bool) (widths : Option (List Nat)) (t : Tree)
  deriving Repr, Inhabited

/-- The every-caller probe of each spec function, by name. -/
def symProbe (contract? : Except SolidCore.Solidity.TypeCheck.TypeError SolidCore.Solidity.TypeCheck.CheckedContract)
    (fuel : Nat) (b : SolidCore.Spec.Bundle) : List (String × SymProbe) :=
  match contract? with
  | .error _ => []
  | .ok c => b.spec.specs.map fun fs =>
    (fs.name, match c.core.findFunctionBySelector? fs.selector with
      | none => .missing
      | some f =>
        match eraseFnSym (envOf c.core) fuel f with
        | none => .noErase
        | some t => .tree f.payable (widthsOf f.params f.paramAbiCleanups) t)

/-! ## Loops (their probes are in ProbeLoop.lean) -/

/-- The loop erasure of one spec function the generic stage does not erase. -/
inductive LoopProbe where
  /-- Its arguments are not all uint or address (`widthsOf`). -/
  | noWidths
  /-- Its returns are not all words (`wordBinding`). -/
  | returns
  /-- The loop erasure gives no tree (not one counted loop). -/
  | noLoop
  /-- The spec's number of succeeds-if conditions, the selector, the widths and the tree. -/
  | tree (succeedsIf selector : Nat) (widths : List Nat) (t : Tree)
  deriving Repr, Inhabited

/-- The while erasure of one spec function. -/
inductive WhileProbe where
  | missing
  | noWidths
  | returns
  | noWhile
  /-- The spec's number of succeeds-if conditions, the selector, the widths, the arity and the tree. -/
  | tree (succeedsIf selector : Nat) (widths : List Nat) (arity : Nat) (t : Tree)
  deriving Repr, Inhabited

/-! ## Mapping slots -/

/-- The mapping slots `w` hashes keys into, as (literal slots, slots of mappings of mappings), or
`none` when a key is hashed into a slot that is neither a literal nor a literal mapping's entry. -/
def wslots : WExpr → Option (List Nat × List Nat)
  | .lit _ | .arg _ | .init _ | .caller => some ([], [])
  | .un _ a => wslots a
  | .bin _ a b => do let x ← wslots a; let y ← wslots b; pure (x.1 ++ y.1, x.2 ++ y.2)
  | .sinit k => wslots k
  | .sel c a b => do
    let x ← wslots c; let y ← wslots a; let z ← wslots b
    pure (x.1 ++ y.1 ++ z.1, x.2 ++ y.2 ++ z.2)
  | .hash k s => do
    let x ← wslots k
    let y ← match s with
      | .lit n => some ([n], [])
      | .hash k' (.lit n) => do let z ← wslots k'; pure (z.1, n :: z.2)
      | _ => none
    pure (x.1 ++ y.1, x.2 ++ y.2)

/-- `wslots` over a list. -/
def wslotsAll (ws : List WExpr) : Option (List Nat × List Nat) :=
  ws.foldlM (fun acc w => do let x ← wslots w; pure (acc.1 ++ x.1, acc.2 ++ x.2)) ([], [])

/-- The mapping slots a tree hashes keys into (spec_connect.py's `mapping_slots`): the first-level
slots (without those that are also slots of mappings of mappings) and the nested ones, sorted. -/
def treeSlots (T : Tree) : Option (List Nat × List Nat) := do
  let (flat, nested) ← go T
  let nested := nested.eraseDups.mergeSort
  pure ((flat.eraseDups.filter (· ∉ nested)).mergeSort, nested)
where
  go : Tree → Option (List Nat × List Nat)
    | .halt _ out writes logs => do
      let a ← wslotsAll (out.filterMap fun | .byteOf e _ => some e | .lit _ => none)
      let b ← wslotsAll (writes.flatMap fun (k, e) => [k, e])
      let c ← wslotsAll (logs.flatMap fun l => l.topics ++
        l.data.filterMap fun | .byteOf e _ => some e | .lit _ => none)
      pure (a.1 ++ b.1 ++ c.1, a.2 ++ b.2 ++ c.2)
    | .ite c t e => do
      let x ← wslots c; let y ← go t; let z ← go e
      pure (x.1 ++ y.1 ++ z.1, x.2 ++ y.2 ++ z.2)

/-! ## The mapping slots the spec reads, and each function's premise -/

section
open Lean

/-- A natural number literal. -/
partial def natLit? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => if e.isAppOfArity ``OfNat.ofNat 3 then natLit? e.appFn!.appArg! else none

/-- The `.entry (.slot N) _` (first) and `.entry (.entry (.slot N) _) _` (second) slots in `e`. -/
partial def entrySlots (e : Expr) (acc : List Nat × List Nat) : List Nat × List Nat :=
  let acc :=
    if e.isAppOfArity ``SolidCore.Spec.Place.entry 2 then
      let b := e.appFn!.appArg!
      if b.isAppOfArity ``SolidCore.Spec.Place.slot 1 then
        match natLit? b.appArg! with
        | some n => (n :: acc.1, acc.2)
        | none => acc
      else if b.isAppOfArity ``SolidCore.Spec.Place.entry 2 then
        let b' := b.appFn!.appArg!
        if b'.isAppOfArity ``SolidCore.Spec.Place.slot 1 then
          match natLit? b'.appArg! with
          | some n => (acc.1, n :: acc.2)
          | none => acc
        else acc
      else acc
    else acc
  match e with
  | .app f a => entrySlots a (entrySlots f acc)
  | .lam _ t b _ | .forallE _ t b _ => entrySlots b (entrySlots t acc)
  | .letE _ t v b _ => entrySlots b (entrySlots v (entrySlots t acc))
  | .mdata _ b | .proj _ _ b => entrySlots b acc
  | _ => acc

/-- The mapping slots the exported spec reads (spec_connect.py's `spec_mapping_slots`): every
`.entry (.slot N) _` and `.entry (.entry (.slot N) _) _` of the bundle's definition and the
definitions of its module it reaches, as (slots of mappings, slots of mappings of mappings). -/
def specSlots (bundle : Name) : CoreM (List Nat × List Nat) := do
  let env ← getEnv
  let mod := env.getModuleIdxFor? bundle
  let mut todo := [bundle]
  let mut seen : NameSet := {}
  let mut acc : List Nat × List Nat := ([], [])
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c then continue
    seen := seen.insert c
    let some v := (env.find? c).bind (·.value?) | continue
    for d in v.getUsedConstants do
      if env.getModuleIdxFor? d == mod && !seen.contains d then todo := d :: todo
    acc := entrySlots v acc
  let nested := acc.2.eraseDups
  return (acc.1.eraseDups.filter (· ∉ nested), nested)

/-- **The mapping slots of a function's connected theorem**: its tree's and its spec's, the slots of
mappings of mappings apart, each sorted, as the spec connection states each function's footprint
row (Certify/SpecConnect/Footprint.lean); `none` when the tree hashes a key into a slot that is not a
literal. -/
def fnSlots (t : Tree) (specSl : List Nat × List Nat) : Option (List Nat × List Nat) := do
  let sl ← treeSlots t
  let nested := (sl.2 ++ specSl.2).eraseDups
  let lits := ((sl.1 ++ specSl.1).eraseDups.filter (· ∉ nested)).mergeSort
  pure (lits, nested.mergeSort)

end

end Certify.SpecConnect
