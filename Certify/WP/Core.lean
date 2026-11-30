import SolarTV.Machine

/-! # Weakest preconditions as an inductive total-correctness judgment

Schäfer, Schneider and Smolka (CPP 2016) define ⟨σ⟩ s ⟨Q⟩ inductively: every execution of
`s` from `σ` terminates in a state meeting `Q`, and `wp s Q σ := ⟨σ⟩ s ⟨Q⟩`. Here the program is
any deterministic block step of SolarTV's layers (`Machine.iterate`'s `step`: lowered MIR's
`moduleBlock`, EVM IR's `block`), so `Wp step Q x` says the run from configuration `x` ends,
in a result meeting `Q`. A loop is unfolded one step at a time: no invariant and no rank appear
in the rules, and none is needed to use the judgment (`Wp.iff_iterate`).

Everything is stated over `Halt × State`, the ends `iterate` produces. Gas is not part of these
layers; `WP/Gas.lean` has the metered form. -/

namespace SolarTV.WP

open Machine

variable {σ : Type}

/-- ⟨x⟩ step ⟨Q⟩: the run from `x` ends, in a result meeting `Q`. -/
inductive Wp (step : σ → Option ((Halt × State) ⊕ σ)) (Q : Halt × State → Prop) : σ → Prop where
  | done {x : σ} {r : Halt × State} : step x = some (.inl r) → Q r → Wp step Q x
  | next {x y : σ} : step x = some (.inr y) → Wp step Q y → Wp step Q x

variable {step : σ → Option ((Halt × State) ⊕ σ)}

/-- Monotone in the postcondition (the paper's Fact 2/10). -/
theorem Wp.mono {Q Q' : Halt × State → Prop} (h : ∀ r, Q r → Q' r) {x : σ} :
    Wp step Q x → Wp step Q' x := by
  intro w
  induction w with
  | done hs hq => exact .done hs (h _ hq)
  | next hs _ ih => exact .next hs ih

/-- The absurd postcondition is never met (Lemma 3). -/
theorem Wp.not_false {x : σ} : ¬ Wp step (fun _ => False) x := by
  intro w
  induction w with
  | done _ hq => exact hq
  | next _ _ ih => exact ih

/-- **Adequacy** (the paper's Theorem 18): the judgment holds exactly when some fuel reaches
an end that meets the postcondition. -/
theorem Wp.iff_iterate {Q : Halt × State → Prop} {x : σ} :
    Wp step Q x ↔ ∃ n r, iterate step n x = some r ∧ Q r := by
  constructor
  · intro w
    induction w with
    | @done x r hs hq => exact ⟨1, r, by simp [iterate, hs], hq⟩
    | @next x y hs _ ih =>
      obtain ⟨n, r, hr, hq⟩ := ih
      exact ⟨n + 1, r, by simp [iterate, hs, hr], hq⟩
  · rintro ⟨n, r, hr, hq⟩
    induction n generalizing x with
    | zero => simp [iterate] at hr
    | succ n ih =>
      unfold iterate at hr
      cases hs : step x with
      | none => simp [hs] at hr
      | some v =>
        cases v with
        | inl r' =>
          simp only [hs, Option.some.injEq] at hr
          subst hr
          exact .done hs hq
        | inr y =>
          simp only [hs] at hr
          exact .next hs (ih hr)

/-- The end the judgment speaks of is unique: the layers are deterministic. -/
theorem Wp.unique {x : σ} {a b : Halt × State} (wa : Wp step (· = a) x) (wb : Wp step (· = b) x) :
    a = b := by
  induction wa with
  | done hs hq =>
    cases wb with
    | done hs' hq' => rw [hs] at hs'; cases hs'; exact hq.symm.trans hq'
    | next hs' _ => rw [hs] at hs'; cases hs'
  | next hs _ ih =>
    cases wb with
    | done hs' _ => rw [hs] at hs'; cases hs'
    | next hs' w' => rw [hs] at hs'; cases hs'; exact ih w'

/-- **Determinism** (Theorem 21): a judgment is its one end meeting the postcondition. -/
theorem Wp.iff_singleton {Q : Halt × State → Prop} {x : σ} :
    Wp step Q x ↔ ∃ r, Wp step (· = r) x ∧ Q r := by
  constructor
  · intro w
    induction w with
    | @done x r hs hq => exact ⟨r, .done hs rfl, hq⟩
    | next hs _ ih =>
      obtain ⟨r, w, hq⟩ := ih
      exact ⟨r, .next hs w, hq⟩
  · rintro ⟨r, w, hq⟩
    exact w.mono (fun _ e => e ▸ hq)

/-- **Conjunctivity** (Theorem 22). -/
theorem Wp.and {P Q : Halt × State → Prop} {x : σ} (wp : Wp step P x) (wq : Wp step Q x) :
    Wp step (fun r => P r ∧ Q r) x := by
  obtain ⟨a, wa, pa⟩ := Wp.iff_singleton.mp wp
  obtain ⟨b, wb, qb⟩ := Wp.iff_singleton.mp wq
  have e := Wp.unique wa wb
  subst e
  exact wa.mono (fun _ h => h ▸ ⟨pa, qb⟩)

/-- **Continuity** (Lemma 38): for a deterministic layer, `Wp` distributes over the union of
any family of postconditions, chain or not. -/
theorem Wp.exists_iff {ι : Sort _} {Q : ι → Halt × State → Prop} {x : σ} :
    Wp step (fun r => ∃ i, Q i r) x ↔ ∃ i, Wp step (Q i) x := by
  constructor
  · intro w
    obtain ⟨r, w, i, hq⟩ := Wp.iff_singleton.mp w
    exact ⟨i, w.mono (fun _ e => e ▸ hq)⟩
  · rintro ⟨i, w⟩
    exact w.mono (fun _ h => ⟨i, h⟩)

/-! ## The loop as a fixed point -/

/-- One unfolding of the step: the predicate transformer whose least fixed point is `Wp`. -/
def F (step : σ → Option ((Halt × State) ⊕ σ)) (Q : Halt × State → Prop) (P : σ → Prop)
    (x : σ) : Prop :=
  (∃ r, step x = some (.inl r) ∧ Q r) ∨ (∃ y, step x = some (.inr y) ∧ P y)

theorem F.mono {Q : Halt × State → Prop} {P P' : σ → Prop} (h : ∀ x, P x → P' x) (x : σ) :
    F step Q P x → F step Q P' x := by
  rintro (⟨r, hs, hq⟩ | ⟨y, hs, hp⟩)
  · exact .inl ⟨r, hs, hq⟩
  · exact .inr ⟨y, hs, h y hp⟩

/-- `Wp` is a fixed point of `F`. -/
theorem Wp.fixed {Q : Halt × State → Prop} (x : σ) : Wp step Q x ↔ F step Q (Wp step Q) x := by
  constructor
  · intro w
    cases w with
    | done hs hq => exact .inl ⟨_, hs, hq⟩
    | next hs w => exact .inr ⟨_, hs, w⟩
  · rintro (⟨r, hs, hq⟩ | ⟨y, hs, w⟩)
    · exact .done hs hq
    · exact .next hs w

/-- **Fixed-point induction** (Fact 6): `Wp` is below every prefixed point of `F`. -/
theorem Wp.lfp {Q : Halt × State → Prop} {P : σ → Prop} (pre : ∀ x, F step Q P x → P x) :
    ∀ x, Wp step Q x → P x := by
  intro x w
  induction w with
  | done hs hq => exact pre _ (.inl ⟨_, hs, hq⟩)
  | next hs _ ih => exact pre _ (.inr ⟨_, hs, ih⟩)

/-- The ω-approximants `F^n ⊥`. -/
def approx (step : σ → Option ((Halt × State) ⊕ σ)) (Q : Halt × State → Prop) : Nat → σ → Prop
  | 0 => fun _ => False
  | n + 1 => F step Q (approx step Q n)

/-- **ω-iteration** (Fact 39 and Lemma 40): the loop's fixed point is the union of its finite
unfoldings. No invariant: the union of the `n`-step approximations. -/
theorem Wp.iff_approx {Q : Halt × State → Prop} {x : σ} :
    Wp step Q x ↔ ∃ n, approx step Q n x := by
  constructor
  · intro w
    induction w with
    | done hs hq => exact ⟨1, .inl ⟨_, hs, hq⟩⟩
    | next hs _ ih =>
      obtain ⟨n, h⟩ := ih
      exact ⟨n + 1, .inr ⟨_, hs, h⟩⟩
  · rintro ⟨n, h⟩
    induction n generalizing x with
    | zero => exact h.elim
    | succ n ih =>
      rcases h with ⟨r, hs, hq⟩ | ⟨y, hs, hy⟩
      · exact .done hs hq
      · exact .next hs (ih hy)

/-! ## Reaching a configuration

A `Reach` is a finite run to a configuration: the target side of a simulation step. -/

inductive Reach (step : σ → Option ((Halt × State) ⊕ σ)) : σ → σ → Prop where
  | refl (x : σ) : Reach step x x
  | step {x y z : σ} : step x = some (.inr y) → Reach step y z → Reach step x z

theorem Reach.wp {Q : Halt × State → Prop} {x y : σ} (r : Reach step x y) (w : Wp step Q y) :
    Wp step Q x := by
  induction r with
  | refl => exact w
  | step hs _ ih => exact .next hs (ih w)

end SolarTV.WP
