import SolidCore.Refinement.Universal.Check

/-!
# The fixed translation statement

The subject is *data*. It holds the entire independent source unit and selected name,
the actual programs, the assembly witness and the exact bytes. No supplied proposition,
assumption, spec, selector filter or tactic can change the claim.
-/

namespace Certify.Translation
open SolidCore.Solidity SolidCore.Refinement SolidCore.Refinement.Universal SolidCore.Refinement.Generic

/-- A table supplied by the compiler must agree in both directions with every external
function of the independently checked source. No entry can be used to narrow the scope. -/
def matchesInterface (abi : List (Nat × Nat)) (c : TypeCheck.CheckedContract) : Bool :=
  let fs := (selectors c).map fun f => (f.sel, f.params.length)
  -- An override chain can contribute the same signature more than once to the core.
  -- Compare sets without dropping any source function from the actual proof.
  !fs.isEmpty && abi.eraseDups.length == abi.length && abi.all fs.contains && fs.all abi.contains

structure Subject where
  unit : SourceUnit
  contract : String
  abi : List (Nat × Nat)
  w : Certificate
  bytes : ByteArray
  bound : Option Nat

namespace Subject

/-- Distinguish an actual usable bound from a mathematical threshold outside the
gas domain. Neither inference nor a user option chooses which claim to print. -/
def boundFor (w : Certificate) : Option Nat :=
  if w.gas < 2 ^ 64 then some w.gas else none

def check (s : Subject) : Bool :=
  match TypeCheck.CheckedInput.contract s.unit s.contract with
  | .ok c => matchesInterface s.abi c && s.w.check c s.bytes && s.bound == boundFor s.w
  | .error _ => false

def Resources (s : Subject) (c : TypeCheck.CheckedContract) : Prop :=
  match s.bound with
  | some g => g = s.w.gas ∧
      Shapes.Compiled (Loop.solidCoreRuntime s.w.fuel) c s.bytes (Certificate.valid c) (fun _ => g) ∧
      ∀ ws d, Loop.LoadDeployed s.w.fuel c ws d →
        Shapes.Compiled (solidCoreFromArgs callerAddress s.w.fuel ws) c s.bytes
          (Certificate.deployedValid c d) (fun _ => g)
  | none => 2 ^ 64 ≤ s.w.gas

/-- No premise about how the compiler chose the programs or about any optimizer.
If the subject names a bound, the resource guarantee is unconditional. -/
def Expected (s : Subject) : Prop :=
  ∃ c, TypeCheck.CheckedInput.contract s.unit s.contract = .ok c ∧
    matchesInterface s.abi c = true ∧
    Shapes.Translated (Loop.solidCoreRuntime s.w.fuel) c s.bytes (Certificate.valid c) ∧
    s.w.Preserves c s.bytes ∧
    s.w.Activation c ∧ s.Resources c

def InhabitedScope (s : Subject) : Prop :=
  ∃ c, TypeCheck.CheckedInput.contract s.unit s.contract = .ok c ∧ ∃ call, Certificate.valid c call

theorem of_check (s : Subject) (h : s.check = true) : s.Expected := by
  unfold check at h
  split at h
  · rename_i c hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hi, hw⟩, hb⟩ := h
    obtain ⟨ht, hp, ha⟩ := Certificate.sound hw
    refine ⟨c, hc, hi, ht, hp, ha, ?_⟩
    unfold Resources
    rw [hb]
    by_cases hg : s.w.gas < 2 ^ 64
    · rw [boundFor, ite_eq_left hg]
      exact ⟨rfl, Certificate.compiled hw hg, fun _ _ => Certificate.compiled_at hw hg⟩
    · rw [boundFor, ite_eq_right hg]
      exact Nat.le_of_not_lt hg
  · contradiction

theorem inhabited (s : Subject) (h : s.Expected) : s.InhabitedScope := by
  obtain ⟨c, hc, _, ht, _⟩ := h
  exact ⟨c, hc, ht.inhabited⟩

/-- info: 'Certify.Translation.Subject.of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms of_check

/-- info: 'Certify.Translation.Subject.inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inhabited

end Subject
end Certify.Translation
