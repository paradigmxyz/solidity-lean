import SolidCore.Refinement.Generic.EqFacts

/-!
# Comparing symbolic trees with reordered branches

The final EVM IR can test conditions in a different order from the lowered MIR. Try the
ordinary, cheap comparison first. On failure, split both trees under the same path facts
and compare the reachable leaves. Branch order is not evidence of agreement: every leaf
pair that the facts do not exclude must agree. This reuses the generic stage's word
normalization, including its ordering of commutative operands. At a pair of leaves the
equalities on the path may also rewrite words in the two observations.
-/

namespace SolidCore.Refinement.Universal
open SolidCore.Refinement.Generic

/-- A leaf of one tree against the other tree, split on the other tree's branches on the path's
facts: each leaf of the other tree, both simplified on the facts and ordered, agrees with it. -/
def splitRight (h1 : Tree) : Facts → Tree → Bool
  | K, .ite c a b =>
    match K.lookup c with
    | some true => splitRight h1 K a
    | some false => splitRight h1 K b
    | none => splitRight h1 ((c, true) :: K) a && splitRight h1 ((c, false) :: K) b
  | K, h2@(.halt ..) => GuardedEq.agree K (Tree.comm (h1.simp K)) (Tree.comm (h2.simp K))

/-- Two trees compared branch by branch, whatever order each tests its words in: every path of
the first, then every path of the second on its facts, ends in agreeing leaves. -/
def agreeSplit : Facts → Tree → Tree → Bool
  | K, .ite c a b, t2 =>
    match K.lookup c with
    | some true => agreeSplit K a t2
    | some false => agreeSplit K b t2
    | none => agreeSplit ((c, true) :: K) a t2 && agreeSplit ((c, false) :: K) b t2
  | K, h1@(.halt ..), t2 => splitRight h1 K t2

/-- The side of a branch a word's facts take. -/
theorem eval_ite_of_lookup {ρ : Val} {K : Facts} (hK : K.Hold ρ) {c : WExpr} {b : Bool}
    (hl : K.lookup c = some b) (a e : Tree) :
    (Tree.ite c a e).eval ρ = (if b then a else e).eval ρ := by
  have := Facts.lookup_sound hK hl
  cases b
  · simp only [Tree.eval, this.mpr rfl, ite_true]; rfl
  · have h0 : ¬ c.eval ρ = 0 := fun h => by simpa using this.mp h
    simp only [Tree.eval, h0, ite_false]; rfl

theorem splitRight_sound {ρ : Val} (h1 : Tree) :
    ∀ (K : Facts) (t2 : Tree), K.Hold ρ → splitRight h1 K t2 = true → h1.eval ρ = t2.eval ρ
  | K, .ite c a b, hK, h => by
    unfold splitRight at h
    split at h
    · rename_i hl
      rw [eval_ite_of_lookup hK hl]
      exact splitRight_sound h1 K a hK h
    · rename_i hl
      rw [eval_ite_of_lookup hK hl]
      exact splitRight_sound h1 K b hK h
    · simp only [Bool.and_eq_true] at h
      by_cases h0 : c.eval ρ = 0
      · simp only [Tree.eval, h0, ite_true]
        exact splitRight_sound h1 _ b (hK.cons (by simp [h0])) h.2
      · simp only [Tree.eval, h0, ite_false]
        exact splitRight_sound h1 _ a (hK.cons (by simp [h0])) h.1
  | K, .halt ok out ws ls, hK, h => by
    unfold splitRight at h
    have := GuardedEq.agree_ok hK h
    rw [Tree.eval_comm, Tree.eval_comm, Tree.eval_simp hK, Tree.eval_simp hK] at this
    exact this

theorem agreeSplit_sound {ρ : Val} :
    ∀ (K : Facts) (t1 t2 : Tree), K.Hold ρ → agreeSplit K t1 t2 = true → t1.eval ρ = t2.eval ρ
  | K, .ite c a b, t2, hK, h => by
    unfold agreeSplit at h
    split at h
    · rename_i hl
      rw [eval_ite_of_lookup hK hl]
      exact agreeSplit_sound K a t2 hK h
    · rename_i hl
      rw [eval_ite_of_lookup hK hl]
      exact agreeSplit_sound K b t2 hK h
    · simp only [Bool.and_eq_true] at h
      by_cases h0 : c.eval ρ = 0
      · simp only [Tree.eval, h0, ite_true]
        exact agreeSplit_sound _ b t2 (hK.cons (by simp [h0])) h.2
      · simp only [Tree.eval, h0, ite_false]
        exact agreeSplit_sound _ a t2 (hK.cons (by simp [h0])) h.1
  | K, .halt ok out ws ls, t2, hK, h => by
    unfold agreeSplit at h
    exact splitRight_sound _ K t2 hK h

/-- The ordered canonical form: canonical with comparisons in one spelling, operands ordered,
canonical again. -/
def branchForm (t : Tree) : Tree := (Tree.comm t.canonCmp).canon

theorem eval_branchForm (ρ : Val) (t : Tree) : (branchForm t).eval ρ = t.eval ρ := by
  rw [branchForm, Tree.eval_canon, Tree.eval_comm, Tree.eval_canonCmp]

/-- Two trees agree (`Tree.agree`), or agree once their commutative operands are ordered, or their
ordered canonical forms are equal, or agree branch by branch (`agreeSplit`), whatever order each
tests its words in. -/
def agreeComm (t1 t2 : Tree) : Bool :=
  Tree.agree t1 t2 || Tree.agree (Tree.comm t1) (Tree.comm t2) ||
    (branchForm t1).beq (branchForm t2) || agreeSplit [] (branchForm t1) (branchForm t2)

/-- **Trees that agree up to commutative operands and branch order give every call the same
result.** -/
theorem eval_of_agreeComm {t1 t2 : Tree} (h : agreeComm t1 t2 = true) (ρ : Val) :
    t1.eval ρ = t2.eval ρ := by
  unfold agreeComm at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact Tree.eval_of_agree h ρ
  · rw [← Tree.eval_comm ρ t1, ← Tree.eval_comm ρ t2]
    exact Tree.eval_of_agree h ρ
  · rw [← eval_branchForm ρ t1, ← eval_branchForm ρ t2, Tree.eq_of_beq h]
  · rw [← eval_branchForm ρ t1, ← eval_branchForm ρ t2]
    exact agreeSplit_sound [] _ _ (fun _ hp => absurd hp List.not_mem_nil) h

end SolidCore.Refinement.Universal
