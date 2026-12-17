import SolidCore.Refinement.Generic.SourceStmt

/-!
# The unique continuation of a guarded iteration

Retain the original branching program for the exit observation. Only the
question of whether execution reaches the next header is reduced to a
list of tests. A test can fail on either edge, and different failures can
carry different revert data. Never join two distinct back edges.
-/

namespace Certify.Translation.Paired
open SolidCore.Refinement.Generic

def aborts : Br → Bool
  | .leaf (.reverted _) | .leaf (.raised _) => true
  | .ite _ t e => aborts t && aborts e
  | _ => false

def Aborted : Leaf → Prop
  | .reverted _ | .raised _ => True
  | _ => False

private theorem aborts_sound (σ : Val) {b : Br} (h : aborts b = true) :
    Aborted (b.eval σ) := by
  induction b with
  | leaf l => cases l <;> first | contradiction | exact True.intro
  | ite c t e ht he =>
    simp only [aborts, Bool.and_eq_true] at h
    rw [Br.eval]
    split
    · exact he h.2
    · exact ht h.1

def splitStep : Br → Option (List WExpr × SymState)
  | .leaf (.normal s) => some ([], s)
  | .ite c t e =>
    if aborts t then (splitStep e).map fun (gs, s) => (c :: gs, s)
    else if aborts e then (splitStep t).map fun (gs, s) => (.un .iszero c :: gs, s)
    else none
  | _ => none

theorem splitStep_sound (σ : Val) {b : Br} {gs : List WExpr} {S : SymState}
    (h : splitStep b = some (gs, S)) :
    if gs.any (fun g => g.eval σ != 0) then Aborted (b.eval σ) else b.eval σ = .normal S := by
  induction b generalizing gs S with
  | leaf l =>
    cases l <;> try contradiction
    simp only [splitStep, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    rfl
  | ite c t e ht he =>
    rw [splitStep] at h
    split at h
    · rename_i yes
      obtain ⟨⟨rest, state⟩, ok, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      rw [Br.eval, List.any_cons]
      by_cases hc : c.eval σ = 0
      · simpa [hc] using he ok
      · simpa [hc] using aborts_sound σ yes
    · split at h
      · rename_i no
        obtain ⟨⟨rest, state⟩, ok, eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        rw [Br.eval, List.any_cons]
        by_cases hc : c.eval σ = 0
        · simpa [WExpr.eval, UnOp.eval, hc, wordSize] using aborts_sound σ no
        · simpa [WExpr.eval, UnOp.eval, hc] using ht ok
      · contradiction

end Certify.Translation.Paired
