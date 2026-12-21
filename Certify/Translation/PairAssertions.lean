import Certify.Translation.PairPolicy
import Certify.Translation.SpecSearch
import Certify.Translation.PairSearch

/-!
# Propose exit facts and a concrete success

Use source updates, not compiler variable names. Variables unchanged
by a trip retain their initial values. Checked additions and subtractions
suggest one-sided bounds relative to the initial call. A guard may fail,
so the facts describe the *last header*, not a promise of normal exit.
-/

namespace Certify.Translation.Policy
open SolidCore.Spec SolidCore.Refinement.Generic
open Verify.LoopSource.Equiv Verify.LoopSource.Invariant

structure Assertions where
  cut : Cut
  pair : Paired.Plan
  facts : List Inv.F
  limit : Nat

def trends (n : Nat) (w : WhileData) : List Inv.F :=
  (List.range w.len).filterMap fun i =>
    let before := w.θ0 i
    let x := Inv.hw n i
    let y := w.step i
    if x == y then some (.eq x before)
    else match y with
      | .bin .add a b =>
        if (a == x || b == x) && w.gs.contains (.bin .lt y x) then some (.le before x)
        else none
      | .bin .sub a b =>
        if a == x && (w.gs.contains (.bin .lt a b) || w.gs.contains (.bin .gt y x))
          then some (.le x before) else none
      | _ => none

/-- Only a normal checked increment is an integer addition. Without its
overflow guard, two growing words need not stay the same distance apart. -/
private def checkedStep (n : Nat) (w : WhileData) (i : Nat) : Bool :=
  let x := Inv.hw n i
  let y := w.step i
  (y == .bin .add x (.lit 1) || y == .bin .add (.lit 1) x) &&
    w.gs.contains (.bin .lt y x)

/-- A zero-based index compared to a stable limit cannot pass that limit.
A word incremented in lockstep records the number of completed trips. These
are *proposals*: the kernel checks them at entry and under the actual guard
and every checked-arithmetic condition on the back edge. -/
def progressFacts (n : Nat) (w : WhileData) : List Inv.F := Id.run do
  let .bin .lt (.arg a) bound := w.c | return []
  unless n ≤ a && a - n < w.len && w.θ0 (a - n) == .lit 0 &&
      checkedStep n w (a - n) do return []
  let stable := match bound with
    | .arg b => b < n || (b - n < w.len && w.step (b - n) == bound)
    | .lit _ | .init _ => true
    | _ => false
  unless stable do return []
  let pairs := (List.range w.len).filterMap fun j =>
    if j != a - n && checkedStep n w j then
      some (Inv.F.lin (Inv.hw n j) (w.θ0 j) (.arg a) (.lit 0))
    else none
  return .le (.arg a) bound :: pairs

/-- At most this many states may be tried for one witness. No search
budget appears in the verified postcondition or call domain. -/
def fit (s : Subject) (b : Bundle) (f : FnSpec) (cut : Cut) (p : Paired.Plan) :
    Except String (Tree × Witness × Assertions) := do
  let n := f.params.length
  let some t := exitTree s (f.selector, n) p.path p.loop | throw "could not recover source exit"
  let limit := 32
  let some w := suggestBy b f (·.reaches f p.loop t limit)
    | throw "no successful loop witness with a nontrivial postcondition"
  return (t, w, ⟨cut, p, trends n p.loop ++ progressFacts n p.loop, limit⟩)

end Certify.Translation.Policy
