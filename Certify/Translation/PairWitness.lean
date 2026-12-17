import Certify.Translation.PairInvariant

/-!
# Check one successful execution, not a bound on the program

For a witness of a policy's preconditions, follow concrete loop steps
until an exit is known. If the budget runs out the witness is rejected.
This check is never used for the universal postcondition. It agrees with
every terminal trace starting at the chosen header.
-/

namespace Certify.Translation.Paired
open SolidCore.Refinement.Generic SolidCore.Refinement.Generic.Loop
open Verify.LoopSource.Invariant

def tryExit (w : WhileData) (n : Nat) (T : Tree) : Nat → Val → Bool
  | 0, _ => false
  | k + 1, σ =>
    if w.c.eval σ = 0 ∨ fires w σ then (T.eval σ).success
    else tryExit w n T k (extV σ n w.len (w.stepV σ))

def succeeds (w : WhileData) (n : Nat) (T : Tree) (limit : Nat) (ρ : Val) : Bool :=
  tryExit w n T limit (headVal ρ n w.S1 w.slots)

variable {w : WhileData} {E : EraseEnv} {σ ρ τ : Val} {n m k : Nat} {T : Tree}

theorem Trail.success (tr : Trail E w σ m τ) (hb : w.base E = n)
    (ok : tryExit w n T k σ = true) : (T.eval τ).success = true := by
  subst n
  induction tr generalizing k with
  | stop h =>
    cases k with
    | zero => contradiction
    | succ k => simpa [tryExit, h] using ok
  | more go safe tail lt ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      apply ih (k := k)
      simpa [tryExit, go, safe, next] using ok

theorem Trail.succeeds (tr : Trail E w (start E w ρ) m τ) (hb : w.base E = n)
    (ok : Paired.succeeds w n T k ρ = true) : (T.eval τ).success = true := by
  subst n
  exact tr.success (k := k) rfl ok

/-- info: 'Certify.Translation.Paired.Trail.succeeds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Trail.succeeds

end Certify.Translation.Paired
