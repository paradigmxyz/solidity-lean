import Certify.Translation.Compiler

/-!
# A gas reserve for a concrete invocation

Count the blocks of the actual final EVM IR, not the proof-search budget
or an upper bound on all inputs. A caller chooses how much work to spend.
Exhaustion gives no estimate. A larger limit never raises an estimate.

The reserve uses the existing conservative assembly cost, not a guess at
the gas used or the transaction's intrinsic cost. It can be unrepresentable.
-/

namespace Certify.Translation
open SolarTV Machine SolidCore.Refinement SolidCore.Refinement.Universal

namespace Cost

/-- A tail-recursive counter. The final block also consumes a step. -/
def count {σ : Type} (step : σ → Option ((Halt × State) ⊕ σ)) :
    Nat → σ → Nat → Option Nat
  | 0, _, _ => none
  | n + 1, x, used =>
    match step x with
    | some (.inl _) => some (used + 1)
    | some (.inr y) => count step n y (used + 1)
    | none => none

/-- If an execution terminates at all, there is a single count that
works for *all* budgets. It suffices to reproduce the very same halt. -/
theorem counted {σ : Type} {step : σ → Option ((Halt × State) ⊕ σ)}
    {x : σ} {k : Nat} {r : Halt × State} (hit : iterate step k x = some r) :
    ∃ n, 0 < n ∧ n ≤ k ∧ iterate step n x = some r ∧
      ∀ cap used, count step cap x used = if n ≤ cap then some (used + n) else none := by
  induction k generalizing x with
  | zero => simp [iterate] at hit
  | succ k ih =>
    rw [iterate] at hit
    cases hx : step x with
    | none => simp [hx] at hit
    | some val => cases val with
      | inl endState =>
        simp only [hx, Option.some.injEq] at hit
        refine ⟨1, by decide, by omega, by simp [iterate, hx, hit], ?_⟩
        intro cap used
        cases cap <;> simp [count, hx]
      | inr y =>
        simp only [hx] at hit
        obtain ⟨n, pos, le, exactRun, first⟩ := ih hit
        refine ⟨n + 1, by omega, by omega, by simp [iterate, hx, exactRun], ?_⟩
        intro cap used
        cases cap with
        | zero => simp [count]
        | succ c =>
          simp only [count, hx, first, Nat.succ_le_succ_iff]
          rw [Nat.add_assoc, Nat.add_comm 1 n]

end Cost

namespace Subject

/-- The observation and its gas reserve come from the same run. The
computation never has to choose a global cap for a data-dependent loop. -/
def reserve? (s : Subject) (a : Nat) (call : Call) (cap : Nat) : Option Nat :=
  (Cost.count (EVM.Program.block (oracleFrom a) call s.w.path.last) cap
    (0, [], State.initial call) 0).map s.w.assembly.bound

theorem reserve_of_run (s : Subject) {a n : Nat} {call : Call} {r : Halt × State}
    (hit : EVM.Program.run (oracleFrom a) s.w.path.last call n = some r) :
    ∃ k, 0 < k ∧ k ≤ n ∧ EVM.Program.run (oracleFrom a) s.w.path.last call k = some r ∧
      ∀ cap, s.reserve? a call cap =
        if k ≤ cap then some (s.w.assembly.bound k) else none := by
  obtain ⟨k, pos, le, run, key⟩ := Cost.counted hit
  refine ⟨k, pos, le, run, fun cap => ?_⟩
  simp only [reserve?, key, Nat.zero_add]
  split <;> rfl

/-- info: 'Certify.Translation.Subject.reserve_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reserve_of_run

end Subject
end Certify.Translation
