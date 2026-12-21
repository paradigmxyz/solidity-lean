import Verify.Gas.Loop.PerCall
import Verify.Gas.FixedFuel.Counted

/-!
# The per-call statement from a loop route's tiers

The loop route proves, for one loop function, a family of tiers: for every iteration bound
`K ≤ Kmax`, `∃ c, X = .ok c ∧ Shapes.Certified S c code (V K) A P (fun _ => K * pi + ex)` (its
`join`), and, with the export's spec, a witness the postcondition rejects at every bound (its
`post_rejects`). These lemmas turn such a family into the per-call statement solar's final.py writes
for a part with a `gas_term`:

* `exists_per_call_of_join`: `∃ c, X = .ok c ∧ Shapes.Certified S c code (Fits V iters pi ex) A P
  (fun call => callGas pi ex (iters call))`; the checked contract is the same at every bound, since
  `X` is one term;
* `nonvac_per_call_of_join`: the rejected witness, inside `Fits` (the bound-0 one);
* `Tier1`, `iters1`, `own1`, `le1`: a function of one word argument, its limit: the calls final.py's
  expected statement writes (`expected_valid`) and their own iteration count, the word at calldata
  offset 4.

Nothing here names a contract.
-/

namespace Verify.Gas.Loop

open SolarTV

/-- The calls of selector `sel` with one word argument at most `K`, no value, any storage. -/
abbrev Tier1 (sel K : Nat) (call : Call) : Prop :=
  ∃ σ a0, a0 < 2 ^ 256 ∧ a0 ≤ K ∧
    call = { calldata := SolidCore.Refinement.Abi.calldata sel [a0], callvalue := 0, storage := σ }

/-- The iterations such a call asks for: its word at calldata offset 4. -/
abbrev iters1 (call : Call) : Nat := (SolarTV.Machine.calldataWord call (BitVec.ofNat 256 4)).toNat

theorem iters1_call {sel a : Nat} (hs : sel < 2 ^ 32) (ha : a < 2 ^ 256) (σ : List (Nat × Nat)) :
    iters1 { calldata := SolidCore.Refinement.Abi.calldata sel [a], callvalue := 0, storage := σ } =
      a :=
  (Verify.Gas.FixedFuel.Counted.call_facts sel hs [a]
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact ha)
    σ (n := 1) rfl 0 (by decide) (by decide)).2.2.2

/-- **A call is in the tier of its own iteration count.** -/
theorem own1 {sel : Nat} (hs : sel < 2 ^ 32) :
    ∀ K call, Tier1 sel K call → Tier1 sel (iters1 call) call := by
  rintro K call ⟨σ, a, ha, -, rfl⟩
  exact ⟨σ, a, ha, (iters1_call hs ha σ).ge, rfl⟩

/-- **A call's own iteration count is at most its tier's bound.** -/
theorem le1 {sel : Nat} (hs : sel < 2 ^ 32) : ∀ K call, Tier1 sel K call → iters1 call ≤ K := by
  rintro K call ⟨σ, a, ha, haK, rfl⟩
  rw [iters1_call hs ha σ]; exact haK

theorem le_kmax {pi ex Kmax K : Nat} (hp : 0 < pi) (hex : ex < 2 ^ 64)
    (hK : (2 ^ 64 - 1 - ex) / pi ≤ Kmax) (h : callGas pi ex K < 2 ^ 64) : K ≤ Kmax :=
  Nat.le_trans ((fits_iff hp hex).1 h) hK

/-- **The per-call statement from a family of tiers**: from the join at every bound up to `Kmax`
(at least the largest bound whose gas fits), the strongest status at the call's own gas on every
call whose own bound fits. -/
theorem exists_per_call_of_join {S : SolarTV.Sem} {ε : Type} {X : Except ε S.Prog} {code : ByteArray}
    {V : Nat → Call → Prop} {A P : Call → Observable → Prop} {iters : Call → Nat}
    {pi ex Kmax : Nat}
    (join : ∀ {K : Nat}, K ≤ Kmax → ∃ c, X = .ok c ∧
      SolidCore.Refinement.Shapes.Certified S c code (V K) A P (fun _ => K * pi + ex))
    (own : ∀ K call, V K call → V (iters call) call) (le : ∀ K call, V K call → iters call ≤ K)
    (hp : 0 < pi) (hex : ex < 2 ^ 64) (hK : (2 ^ 64 - 1 - ex) / pi ≤ Kmax) :
    ∃ c, X = .ok c ∧ SolidCore.Refinement.Shapes.Certified S c code
      (fun call => Fits V iters pi ex call) A P (fun call => callGas pi ex (iters call)) := by
  obtain ⟨c, hc, -⟩ := join (K := 0) (Nat.zero_le _)
  refine ⟨c, hc, certified_per_call (fun K hfit => ?_) own le hex⟩
  obtain ⟨c', hc', h⟩ := join (le_kmax hp hex hK hfit)
  rw [hc] at hc'
  cases hc'
  exact h

/-- **The rejected witness, inside the per-call valid calls**: the join's witness at bound 0. -/
theorem nonvac_per_call_of_join {V : Nat → Call → Prop} {iters : Call → Nat} {pi ex : Nat}
    {Q : Call → Observable → Prop} (h0 : ∃ (call : Call) (obs : Observable), V 0 call ∧ Q call obs)
    (own : ∀ K call, V K call → V (iters call) call) (le : ∀ K call, V K call → iters call ≤ K)
    (hex : ex < 2 ^ 64) : ∃ (call : Call) (obs : Observable), Fits V iters pi ex call ∧ Q call obs := by
  obtain ⟨call, obs, hv, hq⟩ := h0
  have hz : iters call = 0 := Nat.le_zero.mp (le 0 call hv)
  refine ⟨call, obs, ⟨own 0 call hv, ?_⟩, hq⟩
  rw [hz]; unfold callGas; simpa using hex

end Verify.Gas.Loop

/-- info: 'Verify.Gas.Loop.exists_per_call_of_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.exists_per_call_of_join

/-- info: 'Verify.Gas.Loop.nonvac_per_call_of_join' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.nonvac_per_call_of_join

/-- info: 'Verify.Gas.Loop.own1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.own1

/-- info: 'Verify.Gas.Loop.le1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.le1

/-- info: 'Verify.Gas.Loop.iters1_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.iters1_call

/-- info: 'Verify.Gas.Loop.le_kmax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.le_kmax
