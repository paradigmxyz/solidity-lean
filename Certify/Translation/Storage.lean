import Verify.LoopSource.Equiv.CtorBridge

/-!
# Exact storage agreement

The concrete creation checker takes a write list, while the source
interpreter returns a map. Check normalization of every key and value,
then prove agreement on *all* loads, including those absent from the map.
Neither the map's iteration order nor a particular storage layout matters.
-/

namespace Certify.Translation
open SolidCore.Solidity SolidCore.Refinement.Generic SolarTV

def wordsOk (entries : List (Nat × Nat)) : Bool :=
  entries.all fun p => decide (p.1 < 2 ^ 256 ∧ p.2 < 2 ^ 256)

theorem loads_of_wordsOk (d : Source.State) (ok : wordsOk d.storage.toList = true) (k : Nat) :
    slotValue d.storage.toList k = d.loadSlot k := by
  rw [Loop.loadSlot_eq_getD]
  simp only [wordsOk, List.all_eq_true, decide_eq_true_eq] at ok
  let q := k % 2 ^ 256
  let v := (d.storage[q]?).getD 0
  let same := fun e : Nat × Nat => e.1 % 2 ^ 256 == q
  let update := fun (old : Nat) (e : Nat × Nat) => if e.1 % 2 ^ 256 = q then e.2 % 2 ^ 256 else old
  have step : ∀ (l : List (Nat × Nat)), l ⊆ d.storage.toList →
      ∀ a, l.foldl update a = if l.any same then v else a := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih =>
      intro sub a
      have he := sub List.mem_cons_self
      have hn := ok e he
      have hl := ih (fun _ hm => sub (List.mem_cons_of_mem _ hm))
      rw [List.foldl_cons, hl, List.any_cons]
      by_cases h : e.1 = q
      · have lookup : d.storage[q]? = some e.2 := by
          rw [← h]
          exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mp he
        simp only [same, update, Nat.mod_eq_of_lt hn.1, Nat.mod_eq_of_lt hn.2]
        simp [h, v, lookup]
      · simp only [same, update, Nat.mod_eq_of_lt hn.1]
        have hb : (e.1 == q) = false := beq_eq_false_iff_ne.mpr h
        rw [hb, Bool.false_or, ite_eq_right h]
  change d.storage.toList.foldl update 0 = v
  rw [step _ (by exact fun _ h => h)]
  split
  · rfl
  · rename_i miss
    cases hit : d.storage[q]? with
    | none => simp [v, hit]
    | some w =>
      have member : (q, w) ∈ d.storage.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hit
      exact (miss (List.any_eq_true.mpr ⟨(q,w), member,
        by simp [same, q]⟩)).elim

end Certify.Translation

/-- info: 'Certify.Translation.loads_of_wordsOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Certify.Translation.loads_of_wordsOk
