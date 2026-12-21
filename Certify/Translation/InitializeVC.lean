import Certify.Translation.SpecVC

/-!
# Checking constructor obligations

Evaluate the precondition and the guarantee on the *same* deployment.
A second storage is an untrusted test of sensitivity only. It is not
used as the initial state in any property or translation guarantee.
-/

namespace Certify.Translation.Policy
open SolidCore.Spec

def startingEnv (args : List Int) (σ : List (Nat × Nat)) : Env :=
  ctorEnv creationContext args (ctorPost creationContext σ)

noncomputable def startCheck (b : Bundle) (ws : List Nat) (σ bad : List (Nat × Nat)) : Bool :=
  allTrue b b.spec.invariants (startingEnv [] σ) &&
  match b.spec.ctor with
  | none => true
  | some cs =>
    match decodeWords cs.params ws with
    | some args =>
      !cs.ensures.isEmpty && allTrue b cs.requires (startingEnv args σ) &&
        allTrue b cs.ensures (startingEnv args σ) &&
        allTrue b b.spec.invariants (startingEnv args σ) &&
        allTrue b cs.requires (startingEnv args bad) &&
        !allTrue b cs.ensures (startingEnv args bad)
    | none => false

theorem beginsOfCheck (b : Bundle) (ws : List Nat) (σ bad : List (Nat × Nat))
    (ok : startCheck b ws σ bad = true) : Begins b ws σ := by
  obtain ⟨base, test⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨allTrue_iff.mp base, ?_⟩
  intro cs hc
  rw [hc] at test
  cases dec : decodeWords cs.params ws with
  | none => simp [dec] at test
  | some args =>
    simp [dec, allTrue_iff, ← Bool.not_eq_true] at test
    obtain ⟨⟨⟨⟨⟨ne, pre⟩, post⟩, inv⟩, alt⟩, fails⟩ := test
    refine ⟨⟨cs, hc, ne, ⟨args, dec, pre⟩, ?_⟩, args, bad, dec, alt, fails⟩
    intro xs h _
    cases Option.some.inj (h.symm.trans dec)
    exact ⟨post, inv⟩

/-- info: 'Certify.Translation.Policy.beginsOfCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms beginsOfCheck

end Certify.Translation.Policy
