import Certify.WP.Core

/-! # Gas-bounded total correctness

The MIR and EVM IR layers have no gas; the bytecode stage (EthLib's frame) does, and the
driver states it there: below a path's threshold the frame is out of gas, from it on it ends
with the source's result and exactly the path's charge deducted (Entry's `spec_to_bytecode`).
Today that threshold comes from a fixed fuel bound per loop (tools/certify/fixed_fuel.py), which
refuses Counter because `bump`'s bound reaches 2^64.

This module meters any block step with a cost per step and states the same shape as a
judgment indexed by the cost of the derivation, not by a global bound:

* `of_wp`: from any unmetered derivation, the metered run ends in the same result or runs out
  of gas, at every gas. No termination argument and no bound: the derivation is finite.
* `Costs`: the run ends in `Q` charging exactly `k`; `threshold` turns it into Entry's
  shape, out of gas below `k`, the result with `k` deducted from it on.
* `loop`: a loop that charges `c` per iteration and `e` to leave costs `n * c + e` after `n`
  iterations, by induction on `n`: the per-iteration accounting the fixed-fuel bound replaces. -/

namespace SolarTV.WP.Gas

open Machine

variable {σ : Type} (step : σ → Option ((Halt × State) ⊕ σ)) (cost : σ → Nat)

/-- How a metered run ends: out of gas (rolled back), or an end with the gas left. -/
inductive Res where
  | oog
  | ended (r : Halt × State) (left : Nat)

/-- One metered step: charge `cost x` first, out of gas when the gas does not cover it. -/
def mstep : σ × Nat → Option (Res ⊕ (σ × Nat))
  | (x, g) =>
    if g < cost x then some (.inl .oog)
    else match step x with
      | some (.inl r) => some (.inl (.ended r (g - cost x)))
      | some (.inr y) => some (.inr (y, g - cost x))
      | none => none

/-- ⟨x, g⟩ mstep ⟨P⟩. -/
inductive GWp (P : Res → Prop) : σ × Nat → Prop where
  | done {c : σ × Nat} {res : Res} : mstep step cost c = some (.inl res) → P res → GWp P c
  | next {c d : σ × Nat} : mstep step cost c = some (.inr d) → GWp P d → GWp P c

variable {step cost}

/-- **Gas-bounded total correctness from any derivation**: the metered run ends at every gas,
in the source's result or out of gas. -/
theorem of_wp {Q : Halt × State → Prop} {x : σ} (w : Wp step Q x) (g : Nat) :
    GWp step cost (fun res => res = .oog ∨ ∃ r left, res = .ended r left ∧ Q r) (x, g) := by
  induction w generalizing g with
  | @done x r hs hq =>
    by_cases h : g < cost x
    · exact .done (by simp [mstep, h]) (.inl rfl)
    · exact .done (by simp [mstep, h, hs]) (.inr ⟨r, g - cost x, rfl, hq⟩)
  | @next x y hs _ ih =>
    by_cases h : g < cost x
    · exact .done (by simp [mstep, h]) (.inl rfl)
    · exact .next (by simp [mstep, h, hs]) (ih (g - cost x))

/-- The run from `x` ends in `Q` charging exactly `k`. -/
inductive Costs (step : σ → Option ((Halt × State) ⊕ σ)) (cost : σ → Nat)
    (Q : Halt × State → Prop) : σ → Nat → Prop where
  | done {x : σ} {r : Halt × State} : step x = some (.inl r) → Q r → Costs step cost Q x (cost x)
  | next {x y : σ} {k : Nat} : step x = some (.inr y) → Costs step cost Q y k →
      Costs step cost Q x (cost x + k)

/-- Every derivation has its exact cost. -/
theorem costs_of_wp {Q : Halt × State → Prop} {x : σ} (w : Wp step Q x) :
    ∃ k, Costs step cost Q x k := by
  induction w with
  | done hs hq => exact ⟨_, .done hs hq⟩
  | next hs _ ih => obtain ⟨k, c⟩ := ih; exact ⟨_, .next hs c⟩

theorem Costs.wp {Q : Halt × State → Prop} {x : σ} {k : Nat} (c : Costs step cost Q x k) :
    Wp step Q x := by
  induction c with
  | done hs hq => exact .done hs hq
  | next hs _ ih => exact .next hs ih

theorem GWp.mono' {P P' : Res → Prop} {c : σ × Nat} (w : GWp step cost P c)
    (h : ∀ r, P r → P' r) : GWp step cost P' c := by
  induction w with
  | done hs hp => exact .done hs (h _ hp)
  | next hs _ ih => exact .next hs ih

/-- **The threshold form** `spec_to_bytecode` states: below the cost, out of gas; from it on,
the end meets `Q` with exactly the cost deducted. -/
theorem threshold {Q : Halt × State → Prop} {x : σ} {k : Nat} (c : Costs step cost Q x k)
    (g : Nat) :
    GWp step cost
      (fun res => (g < k → res = .oog) ∧ (k ≤ g → ∃ r, res = .ended r (g - k) ∧ Q r)) (x, g) := by
  induction c generalizing g with
  | @done x r hs hq =>
    by_cases h : g < cost x
    · exact .done (by simp [mstep, h]) ⟨fun _ => rfl, fun h' => absurd h' (by omega)⟩
    · exact .done (by simp [mstep, h, hs]) ⟨fun h' => absurd h' h, fun _ => ⟨r, rfl, hq⟩⟩
  | @next x y k hs _ ih =>
    by_cases h : g < cost x
    · exact .done (by simp [mstep, h]) ⟨fun _ => rfl, fun h' => absurd h' (by omega)⟩
    · refine .next (by simp [mstep, h, hs]) ((ih (g - cost x)).mono' ?_)
      rintro res ⟨below, above⟩
      refine ⟨fun h' => below (by omega), fun h' => ?_⟩
      obtain ⟨r, e, hq⟩ := above (by omega)
      exact ⟨r, by rw [e]; congr 1; omega, hq⟩

/-- A finite run from `x` to `y` of at least one step, charging `c`. -/
inductive Path (step : σ → Option ((Halt × State) ⊕ σ)) (cost : σ → Nat) : σ → σ → Nat → Prop where
  | one {x y : σ} : step x = some (.inr y) → Path step cost x y (cost x)
  | more {x y z : σ} {c : Nat} : step x = some (.inr y) → Path step cost y z c →
      Path step cost x z (cost x + c)

theorem Path.costs {Q : Halt × State → Prop} {x y : σ} {c k : Nat} (p : Path step cost x y c)
    (rest : Costs step cost Q y k) : Costs step cost Q x (c + k) := by
  induction p generalizing k with
  | one hs => exact .next hs rest
  | more hs _ ih => rw [Nat.add_assoc]; exact .next hs (ih rest)

/-- **Per-iteration accounting**: configurations indexed by the iterations left, each
iteration a path charging `c` back to the next index, and leaving charging `e`. The cost after
`n` iterations is `n * c + e`, for every `n`: induction on `n`, no global bound. -/
theorem loop {Q : Halt × State → Prop} (at_ : Nat → σ → Prop) (c e : Nat)
    (iter : ∀ n x, at_ (n + 1) x → ∃ y, Path step cost x y c ∧ at_ n y)
    (exit : ∀ x, at_ 0 x → Costs step cost Q x e) :
    ∀ n x, at_ n x → Costs step cost Q x (n * c + e) := by
  intro n
  induction n with
  | zero => intro x h; simpa using exit x h
  | succ n ih =>
    intro x h
    obtain ⟨y, p, hy⟩ := iter n x h
    have := p.costs (ih y hy)
    rwa [show c + (n * c + e) = (n + 1) * c + e by rw [Nat.succ_mul]; omega] at this

end SolarTV.WP.Gas
