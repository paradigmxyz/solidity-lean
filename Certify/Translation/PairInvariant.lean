import Certify.Translation.PairVC
import Verify.LoopSource.Invariant.Seqs

/-!
# An invariant at the actual source exit

A translation invariant relates two machines. It need not mention the
property of interest to a user. This independent invariant constrains
only the source words. It holds at entry, on every normal update and at
the final header, even when the next source operation will panic. It does
not presume safety of the arithmetic, termination or a closed form.
-/

namespace Certify.Translation.Paired
open SolidCore.Refinement.Generic SolidCore.Refinement.Generic.Loop
open Verify.LoopSource.Invariant Verify.LoopSource.Equiv Verify.LoopSource.Equiv.Inv

def steps (w : WhileData) : List F :=
  .fact w.c true :: w.gs.map (fun g => .fact g false)

def stopped (w : WhileData) : F :=
  .or (.fact w.c false) (noCase (w.gs.map (·, false)))

/-- No user precondition occurs here. Every possible state at the
beginning of an iteration must establish the next invariant. -/
def invariantGoals (n : Nat) (w : WhileData) (I : List F) : List Inv.Seq :=
  requireAll [] (I.map (instF n w.len w.θ0)) ++
  requireAll (I ++ steps w) (I.map (instF n w.len w.step))

variable {w : WhileData} {E : EraseEnv} {σ ρ τ : Val} {n m k : Nat} {I : List F}

theorem steps_ok (go : w.c.eval σ ≠ 0) (ok : fires w σ = false) : All (steps w) σ := by
  simp [All, steps, F.Holds, go]
  simpa [fires, List.any_eq_false] using ok

theorem Trail.stopped (tr : Trail E w σ m τ) : (Paired.stopped w).Holds τ := by
  induction tr with
  | more _ _ _ _ ih => exact ih
  | stop h =>
    rcases h with endLoop | fail
    · exact .inl (by simp [F.Holds, endLoop])
    · right
      apply noCase_holds
      simp only [fires, List.any_eq_true] at fail
      obtain ⟨g, hg, yes⟩ := fail
      intro guards
      have zero := guards (g, false) (List.mem_map.mpr ⟨g, hg, rfl⟩)
      exact (bne_iff_ne.mp yes) (zero.mpr rfl)

theorem Trail.stable (tr : Trail E w σ m τ) (hb : w.base E = n)
    (proof : Valid (invariantGoals n w I)) (atStart : All I σ) : All I τ := by
  induction tr with
  | stop _ => exact atStart
  | @more x y k m go ok tail lt ih =>
    apply ih
    have hyps : All (I ++ steps w) x := by
      intro f hf
      exact (List.mem_append.mp hf).elim (atStart f) (steps_ok go ok f)
    have holds := requireAll_sound (splitValid proof).2 hyps
    intro g hg
    rw [next, hb]
    exact (holds_instF x n w.len w.step g).mp (holds _ (List.mem_map.mpr ⟨g, hg, rfl⟩))

theorem Trail.invariant (tr : Trail E w (start E w ρ) m τ) (hb : w.base E = n)
    (proof : Valid (invariantGoals n w I)) : All (Paired.stopped w :: I) τ := by
  have initial : All I (start E w ρ) := by
    intro g hg
    have hold := requireAll_sound (splitValid proof).1 (σ := ρ)
      (fun _ h => absurd h List.not_mem_nil)
    rw [start, headVal, hb]
    exact (holds_instF ρ n w.len w.θ0 g).mp (hold _ (List.mem_map.mpr ⟨g, hg, rfl⟩))
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact tr.stopped
  · exact tr.stable hb proof initial g hg

theorem Trail.extras (tr : Trail E w σ m τ) {f : Nat → Nat}
    (head : σ = extV ρ (w.base E) w.len f) :
    ∃ g, τ = extV ρ (w.base E) w.len g := by
  induction tr generalizing f with
  | stop _ => exact ⟨_, head⟩
  | more _ _ _ _ ih =>
    subst head
    exact ih (f := _) (by rw [next, extV_extV])

theorem Trail.prefix (tr : Trail E w (start E w ρ) m τ) (hb : w.base E = ρ.args.length) :
    ∃ extra : List Nat, τ = { ρ with args := ρ.args ++ extra } := by
  obtain ⟨f, hf⟩ := tr.extras (ρ := ρ) (f := fun j => (w.θ0 j).eval ρ) rfl
  have eq : (List.range ρ.args.length).map (fun i => ρ.args.getD i 0) = ρ.args := by
    apply List.ext_getElem
    · simp
    · intro i _ hi
      simp [List.getD_eq_getElem?_getD, hi]
  refine ⟨(List.range w.len).map f, ?_⟩
  rw [hf, extV, hb, eq]

/-- info: 'Certify.Translation.Paired.Trail.invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Trail.invariant
/-- info: 'Certify.Translation.Paired.Trail.prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Trail.prefix

end Certify.Translation.Paired
