import Verify.LoopSource.Equiv.Seq

/-!
# Ends that return computed words

`Inv.haltGoals` (`Equiv/Inv.lean`) compares two ends only when their output bytes normalize to the same constant
bytes, so a loop function that returns a word it computed (`return s`) has no sequents there. This module
compares outputs byte by byte: bytes that normalize alike need nothing, and two bytes `byteOf e i` and
`byteOf e' i` of the same position need `e = e'`, a goal over words.

* `byteGoals`, `byteGoals_sound`: the goals of two outputs, and that they give equal byte values;
* `haltGoalsA`, `haltA_obs`: `haltGoals` and `halt_obs` with the outputs compared by `byteGoals`;
* `endSeqsA`, `endSeqsA_sound`: `endSeqs` and `endSeqs_sound` over `haltGoalsA`.
-/

namespace Verify.LoopSource.Multi
open SolidCore.Refinement.Generic Verify.LoopSource.Equiv
open Verify.LoopSource.Equiv.Inv

/-- The goals under which two outputs have equal byte values. -/
def byteGoals : List OByte → List OByte → Option (List F)
  | [], [] => some []
  | a :: as, b :: bs => do
    let rest ← byteGoals as bs
    if a.norm = b.norm then some rest
    else match a.norm, b.norm with
      | .byteOf e i, .byteOf e' i' => if i = i' then some (.eq e e' :: rest) else none
      | _, _ => none
  | _, _ => none

theorem byteGoals_sound {ρ : Val} : ∀ {out out' : List OByte} {gs : List F},
    byteGoals out out' = some gs → (∀ g ∈ gs, g.Holds ρ) →
      out.map (OByte.eval ρ) = out'.map (OByte.eval ρ)
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by simp [byteGoals] at h
  | _ :: _, [], _, h, _ => by simp [byteGoals] at h
  | a :: as, b :: bs, gs, h, hg => by
    simp only [byteGoals, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rest, hrest, h⟩ := h
    by_cases hab : a.norm = b.norm
    · rw [ite_eq_left hab, Option.some.injEq] at h
      subst h
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨by rw [← OByte.eval_norm ρ a, ← OByte.eval_norm ρ b, hab], byteGoals_sound hrest hg⟩
    · rw [ite_eq_right hab] at h
      split at h
      · rename_i e i e' i' ha hb
        split at h
        · rename_i hi
          simp only [Option.some.injEq] at h
          subst h hi
          have he : e.eval ρ = e'.eval ρ := hg _ (List.mem_cons_self ..)
          simp only [List.map_cons, List.cons.injEq]
          refine ⟨?_, byteGoals_sound hrest fun g hgm => hg g (List.mem_cons_of_mem _ hgm)⟩
          rw [← OByte.eval_norm ρ a, ← OByte.eval_norm ρ b, ha, hb]
          simp only [OByte.eval, he]
        · cases h
      · cases h

/-- **What two ends must agree on**, outputs compared byte by byte. -/
def haltGoalsA : Tree → Tree → Option (List F)
  | .halt ok out ws ls, .halt ok' out' ws' ls' =>
    if ok ≠ ok' then some [.lt (.lit 0) (.lit 0)]
    else if ls = [] ∧ ls' = [] ∧ ws.all isLitKey = true ∧ ws'.all isLitKey = true then do
      let og ← byteGoals out out'
      if ok then
        let wg ← (keysLit ws ++ keysLit ws').mapM fun K => do
          let a ← readLit K ws
          let b ← readLit K ws'
          some (F.eq a b)
        some (og ++ wg)
      else some og
    else none
  | _, _ => none

/-- **Two ends whose goals hold show the same.** -/
theorem haltA_obs {ρ : Val} (hρ : ρ.Ok) {H H' : Tree} {gs : List F} (h : haltGoalsA H H' = some gs)
    (hg : ∀ g ∈ gs, g.Holds ρ) : (H.eval ρ).obs = (H'.eval ρ).obs := by
  cases H with
  | ite => simp [haltGoalsA] at h
  | halt ok out ws ls =>
  cases H' with
  | ite => simp [haltGoalsA] at h
  | halt ok' out' ws' ls' =>
  simp only [haltGoalsA] at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact absurd (hg _ (List.mem_singleton_self _)) (by simp [F.Holds, WExpr.eval])
  · rename_i hok
    simp only [ne_eq, Decidable.not_not] at hok
    subst hok
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, hw, hw'⟩ := hc
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨og, hog, h⟩ := h
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp only [Tree.eval, Res.obs, byteGoals_sound hog hg, List.map_nil, ite_self]
        rfl
      | true =>
        simp only [↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨wg, hwg, rfl⟩ := h
        have hgo : ∀ g ∈ og, g.Holds ρ := fun g hg' => hg g (List.mem_append_left _ hg')
        have hgw : ∀ g ∈ wg, g.Holds ρ := fun g hg' => hg g (List.mem_append_right _ hg')
        simp only [Tree.eval, Res.obs, byteGoals_sound hog hgo, ↓reduceIte, List.map_nil,
          SolarTV.Observable.mk.injEq, true_and]
        funext k
        rw [← Writes.store_mod ρ hρ k ws, ← Writes.store_mod ρ hρ k ws']
        obtain ⟨a, ha⟩ := readLit_some (K := k % wordSize) hw
        obtain ⟨b, hb⟩ := readLit_some (K := k % wordSize) hw'
        have hk : (k % wordSize) % W = k % wordSize := Nat.mod_mod _ _
        rw [store_readLit hρ (k % wordSize) (by rw [hk]; exact ha),
          store_readLit hρ (k % wordSize) (by rw [hk]; exact hb)]
        by_cases hin : k % wordSize ∈ keysLit ws ++ keysLit ws'
        · obtain ⟨g, hgm, hgk⟩ := mapM_mem hwg _ hin
          simp [ha, hb] at hgk
          subst hgk
          exact hgw _ hgm
        · simp only [List.mem_append, not_or] at hin
          rw [readLit_none hw hin.1] at ha
          rw [readLit_none hw' hin.2] at hb
          simp only [Option.some.injEq] at ha hb
          subst ha hb
          rfl
    · simp at h

/-- The sequents of an end against a tree, outputs compared byte by byte. -/
def endSeqsA (S K : List F) (T' T : Tree) : List Seq :=
  (paths T').flatMap fun p' => (paths T).flatMap fun p =>
    let k := K ++ factsF p'.1 ++ factsF p.1
    match haltGoalsA p'.2 p.2 with
    | some gs => gs.map fun g => (hyp S k (some g), some g)
    | none => [(hyp S k none, none)]

/-- **An end whose sequents are valid shows the tree's result.** -/
theorem endSeqsA_sound {S K : List F} {T' T : Tree} (h : ∀ s ∈ endSeqsA S K T' T, s.Valid) {ρ : Val}
    (hρ : ρ.Ok) (hS : ∀ f ∈ S, f.Holds ρ) (hK : ∀ f ∈ K, f.Holds ρ) :
    (T'.eval ρ).obs = (T.eval ρ).obs := by
  obtain ⟨p', hp', hh', he', -⟩ := paths_sound ρ T'
  obtain ⟨p, hp, hhp, he, -⟩ := paths_sound ρ T
  have hk : ∀ f ∈ K ++ factsF p'.1 ++ factsF p.1, f.Holds ρ := by
    simp only [List.mem_append]
    rintro f ((hf | hf) | hf)
    exacts [hK f hf, factsF_holds hh' f hf, factsF_holds hhp f hf]
  have hv := fun s hs => h s (List.mem_flatMap.mpr ⟨p', hp', List.mem_flatMap.mpr ⟨p, hp, hs⟩⟩)
  simp only [] at hv
  rw [he', he]
  cases hg : haltGoalsA p'.2 p.2 with
  | none => exact (false_of_valid (hv _ (by rw [hg]; exact List.mem_singleton_self _)) hS hk).elim
  | some gs =>
    exact haltA_obs hρ hg fun g hgm =>
      goal_of_valid (hv _ (by rw [hg]; exact List.mem_map_of_mem hgm)) hS hk

/-- info: 'Verify.LoopSource.Multi.endSeqsA_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms endSeqsA_sound

end Verify.LoopSource.Multi
