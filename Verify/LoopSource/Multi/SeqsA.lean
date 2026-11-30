import Verify.LoopSource.Invariant.Seqs
import Verify.LoopSource.Multi.WhileA

/-!
# A `while` loop's abstract obligations as sequents over words

`Invariant.whileSeqs` (`Invariant/Seqs.lean`) lists the obligations of `Invariant.Obl` as sequents a generator
emits and the kernel checks one by one, among them the exit sequents that tie the `exit` words to the
loop. `OblA` (`WhileA.lean`) has no exit field, so its sequents are `whileSeqs`'s without them:

* `whileSeqsA E wd I μ`: initiation, guards, preservation and descent (`whileSeqs`'s lists, in its order),
  `none` unless the call's facts mention only the call's words;
* `oblA_of_whileSeqsA`: every sequent valid gives `OblA E wd (InvP I) (measP μ)`. The proof is
  `obl_of_whileSeqs`'s without its exit case.

No exit word is proposed, fitted or checked: the loop ends at its own exit (`runs_whileU`).
-/

namespace Verify.LoopSource.Multi
open SolidCore.Refinement SolidCore.Refinement.Generic SolidCore.Refinement.Generic.Loop
open Verify.LoopSource.Invariant
open Verify.LoopSource.Equiv.Inv (F Seq factsF factsF_holds)

/-- **The abstract obligations' sequents**: `whileSeqs` without the exit sequents. -/
def whileSeqsA (E : EraseEnv) (wd : WhileData) (I : List F) (μ : WExpr) : Option (List Seq) :=
  if factsBelow (wd.base E) E.facts then
    some (initSeqs E wd I ++ guardSeqs E wd I ++ presSeqs E wd I ++
      [decSeq E wd I μ])
  else none

/-- **Valid sequents give the abstract obligations.** -/
theorem oblA_of_whileSeqsA {E : EraseEnv} {wd : WhileData} {I : List F} {μ : WExpr}
    {ss : List Seq} (h : whileSeqsA E wd I μ = some ss) (hv : ∀ s ∈ ss, s.Valid) :
    OblA E wd (InvP I) (measP μ) := by
  unfold whileSeqsA at h
  split at h
  · rename_i hK
    cases h
    have vI : ∀ s ∈ initSeqs E wd I, s.Valid := fun s hs => hv s (by simp [hs])
    have vG : ∀ s ∈ guardSeqs E wd I, s.Valid := fun s hs => hv s (by simp [hs])
    have vP : ∀ s ∈ presSeqs E wd I, s.Valid := fun s hs => hv s (by simp [hs])
    have vD : (decSeq E wd I μ).Valid := hv _ (by simp)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ρ _ hfacts g hg
      have hs := vI _ (List.mem_map_of_mem (f := fun g => (factsF E.facts,
        some (instF (wd.base E) wd.len wd.θ0 g))) hg)
      exact (holds_instF ρ _ _ _ g).mp (goal_of hs (factsF_holds hfacts))
    · intro ρ _ _
      show _ < 2 ^ 256 + 1
      exact Nat.lt_succ_of_lt (WExpr.eval_lt _ _)
    · intro ρ f _ hfacts _ hI hnz g hg
      have hs := vG _ (List.mem_map_of_mem (f := fun g =>
        (iterHyps E wd I, some (F.fact g false))) hg)
      have he := goal_of hs (iterHyps_holds hK hfacts hI hnz)
      simp only [F.Holds] at he
      exact he.mpr trivial
    · intro ρ f _ hfacts _ hI hnz g hg
      have hs := vP _ (List.mem_map_of_mem (f := fun g =>
        (iterHyps E wd I, some (instF (wd.base E) wd.len wd.step g))) hg)
      have he := (holds_instF _ _ _ _ g).mp (goal_of hs (iterHyps_holds hK hfacts hI hnz))
      rw [extV_step] at he
      exact he
    · intro ρ f _ hfacts _ hI hnz
      have he := goal_of vD (iterHyps_holds hK hfacts hI hnz)
      simp only [F.Holds, eval_instW] at he
      rw [extV_step] at he
      exact he
  · cases h

/-- info: 'Verify.LoopSource.Multi.oblA_of_whileSeqsA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms oblA_of_whileSeqsA

end Verify.LoopSource.Multi
