import Certify.Translation.Paired
import Certify.Translation.Invariants

/-!
# Recover source words at an MIR loop header

The discovery pass need not fit a function for the final value, or even
reach a normal exit. It samples a few *successive* headers to propose a
coupling. A wrong coupling, an unsafe body or a spurious decreasing measure
fails the universal sequents. No trace or sample reaches the theorem.
-/

namespace Certify.Translation.Paired
open SolidCore.Solidity.Source SolidCore.Refinement
open SolidCore.Refinement.Universal SolidCore.Refinement.Generic
open SolidCore.Refinement.Generic.Loop Verify.LoopSource.Invariant
open Verify.LoopSource.Equiv Verify.LoopSource.Multi

structure Plan where
  path : List Nat
  loop : WhileData
  hint : Hint
  ss : List Inv.Seq

/-- Try one trip including the optional update. Start without extra
storage words, then repeat with the constant slots the loop writes. -/
def headerOf (E : EraseEnv) (S : SymState) (cond : Expr) (body : Stmt)
    (post : Option Stmt) : Option WhileData := do
  let walk := fun (slots : List Nat) => do
    let w : WhileData := { S1 := S, slots, k := 0, c := .lit 0, gs := [], S2 := S, exit := [] }
    let H := w.H E
    let some ([], c) := eraseExpr E.fields H cond | none
    (List.range 65).findSome? fun k => do
      let (gs, S2) ← splitStep (← iteration E k body post H)
      return { w with k, c, gs, S2 }
  let w ← walk []
  let slots := (litSlots w.S2.writes).eraseDups
  let w ← if slots.isEmpty then some w else walk slots
  let _ ← matchesLoop E w cond body post
  return w

/-- Locate a supported loop by the child indices in its enclosing blocks.
Statements before it must fall through and supply the loop's initial state. -/
def locate (E : EraseEnv) : Nat → Stmt → SymState → Option (List Nat × WhileData)
  | 0, _, _ => none
  | _ + 1, .whileLoop cond body, S => do return ([], ← headerOf E S cond body none)
  | n + 1, .forLoop init cond post body, S => do
    let .leaf (.normal A) ← eraseStepA E n init S.push | none
    return ([], ← headerOf E A cond body (some post))
  | n + 1, .block ss, S => do
    let mut a := S.push
    for s in ss, i in [:ss.length] do
      if let some (is, w) := locate E n s a then return (i :: is, w)
      let .leaf (.normal b) ← eraseStepA E n s a | none
      a := b
    none
  | _, _, _ => none

private def sample (E : EraseEnv) (w : WhileData) (n : Nat) (li : List (Facts × Out)) :
    Nat → Val → Val → List (Val × Val)
  | 0, _, _ => []
  | k + 1, x, y => (x, y) :: match Inv.leafAt y li with
    | some (.back hs) => sample E w n li k (next E w x) (nextVal n y hs)
    | _ => []

/-- An increasing source index may become a negative remaining count in
the MIR. If the cut starts at `0 - limit` and increments to zero, try
recovering the index as `limit - (0 - cut)`. The extra relation is a goal,
not a restriction on the call. -/
def offsets (n : Nat) (le li : List (Facts × Out)) : List (WExpr × Inv.F) := Id.run do
  let some (_, hs) := Inv.entryOf le | return []
  return (Inv.nzTests n li).filterMap fun i => do
    guard (Inv.steps n li i 1)
    let .bin .sub (.lit 0) limit ← hs[i]? | none
    let remaining := WExpr.bin .sub (.lit 0) (Inv.hw n i)
    return (.bin .sub limit remaining, .le remaining limit)

/-- A deferred store can be guarded by a dirty bit. In particular, the
zero-trip exit need not write at all. Reuse only the candidates connecting
an actual exit test to a reconstructed source word. Entry and *all* back
edges must establish the implication before an exit can use it. -/
def deferredStores (n count : Nat) (le li : List (Facts × Out)) (words : List WExpr) :
    List Inv.F :=
  let tests := (Inv.nzTests n li).map (Inv.hw n)
  (Inv.cands n count le li).filter fun
    | .or (.not (.eq flag _)) (.eq x (.init _)) => tests.contains flag && words.contains x
    | _ => false

/-- Vary the initial storage as well as the call. Otherwise an accumulator
loaded from storage and a zero-initialized index can appear identical.
Vary the gap in both directions: with a one-word gap a guarded increment
can stop after its first step, making a dirty bit look like the index. -/
def fit (E : EraseEnv) (w : WhileData) (n count : Nat) (le li : List (Facts × Out)) :
    Except String Hint := do
  let calls := (GenWhile.smallCalls n).flatMap fun ρ =>
    [ρ, { ρ with store := fun i => (i + 7) % 101, caller := 11 },
      { ρ with store := fun i => (17 * i + 3) % 101, caller := 19 },
      { ρ with store := fun i => 100 - (17 * i + 3) % 101, caller := 23 }]
  let ps := calls.flatMap fun ρ => match Inv.leafAt ρ le with
    | some (.back hs) => sample E w n li 12 (start E w ρ) (nextVal n ρ hs)
    | _ => []
  if ps.isEmpty then throw "no sampled call reached the MIR header"
  let shifted := offsets n le li
  let candidates := (List.range count).map (Inv.hw n) ++ shifted.map (·.1)
  let words ← (List.range w.len).mapM fun j => do
    let target := Inv.hw n j
    let some e := (w.θ0 j :: candidates).find? fun e => ps.all fun (x, y) =>
        target.eval x == e.eval y
      | throw s!"no MIR expression for source word {j}"
    pure e
  let (_, extra) := Cyclic.directions n count le li
  let some measure := (Inv.measures n li ++ extra).find? fun e => ps.all fun (_, y) =>
      match Inv.leafAt y li with
      | some (.back hs) => decide ((Inv.sub n hs e).eval y < e.eval y)
      | _ => true
    | throw "no decreasing MIR measure"
  let facts := shifted.filterMap fun (e, f) => if words.contains e then some f else none
  return ⟨words, measure, facts ++ deferredStores n count le li words⟩

def plan (s : Subject) (c : SolidCore.Solidity.TypeCheck.CheckedContract) (k : Subject.Key) (C : Cut) :
    Except String Plan := do
  let some fn := c.core.findFunctionBySelector? k.1 | throw "no source function"
  let E := { envOf c.core with facts := [callerFact] }
  let some (path, w) := locate E 64 fn.body (initFrom fn)
    | throw "no erasable loop in its lexical context"
  let some (le, li) := C.check .off s.w.path.first k.1 k.2 | throw "invalid lowered cut"
  let p ← fit E w k.2 C.nhw le li
  let some ss := s.describePair k C path w p | throw "ABI, source or loop shape mismatch"
  return ⟨path, w, p, ss⟩

end Certify.Translation.Paired
