import Certify.Translation.InitialFailure
import Certify.Translation.InitializeVC

/-!
# Validate a failed deployment clause

A failure is checked in the very same evaluation environment as a
successful constructor proof. In particular, it is not enough to
negate the positive witness test: that also fails on a vacuous claim
or an unsuitable input.
-/

namespace Certify.Translation.InitialFailure
open Policy SolidCore.Spec

noncomputable def fails (b : Bundle) (ws : List Nat) (v : InitialFailure) : Bool :=
  let inv := !allTrue b b.spec.invariants (startingEnv [] v.storage)
  match b.spec.ctor with
  | none => match v.clause with
    | .postcondition => false
    | .invariant => inv
  | some cs =>
    match decodeWords cs.params ws with
    | none => false
    | some args =>
      let env := startingEnv args v.storage
      allTrue b cs.requires env && match v.clause with
      | .postcondition => !allTrue b cs.ensures env
      | .invariant => inv

theorem violated {v : InitialFailure} {b : Bundle} {ws : List Nat}
    (bad : fails b ws v = true) : v.Violated b ws := by
  cases v with | mk kind slots =>
    cases hc : b.spec.ctor with
    | none =>
      cases kind <;>
        simp [fails, Violated, hc, startingEnv, allTrue_iff, ← Bool.not_eq_true] at bad ⊢
      exact bad
    | some cs =>
      cases hd : decodeWords cs.params ws with
      | none => simp [fails, hc, hd] at bad
      | some args =>
        cases kind <;>
          simp [fails, Violated, hc, hd, startingEnv, allTrue_iff, ← Bool.not_eq_true] at bad ⊢ <;>
          exact bad

noncomputable def check (b : Bundle) (ws : List Nat) (v : InitialFailure) : Bool :=
  supported b && fails b ws v

theorem sound (s : Subject) (init : CreationInput) (b : Bundle) (v : InitialFailure)
    (claim : s.Claim (some init)) (store : initialSlots s init = some v.storage)
    (bad : check b init.words v = true) : Statement s (some init) b none v := by
  obtain ⟨c, d, o, hc, installed, eq, same⟩ := installedSlots s init v.storage claim store
  obtain ⟨ok, broken⟩ := Bool.and_eq_true_iff.mp bad
  have hit : Happens s (some init) b v :=
    ⟨init, c, d, o, rfl, hc, installed, eq, same, violated broken⟩
  exact ⟨claim, ok, by simp, hit, refutes hit⟩

theorem withText (s : Subject) (x : Option CreationInput) (b : Bundle)
    (v : InitialFailure) (bs : List Nat)
    (link : SourceFile.resolve bs = some (SourceFile.expected s b))
    (h : Statement s x b none v) : Statement s x b (some bs) v :=
  ⟨h.1, h.2.1, fun _ e => Option.some.inj e ▸ link, h.2.2.2⟩

/-- info: 'Certify.Translation.InitialFailure.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sound
/-- info: 'Certify.Translation.InitialFailure.withText' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withText

end Certify.Translation.InitialFailure
