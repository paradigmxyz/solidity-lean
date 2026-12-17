import Certify.Translation.Statement

/-!
# Factoring the kernel computation

One conversion over the source, the entire history, every selector and the assembly
keeps all its reduction caches alive until the declaration is checked. Prove smaller
closed declarations and compose them. The set of checks is fixed by the actual subject;
a producer cannot drop a selector, one call-value case or the assembly. The conclusion
is the very same Boolean equation used by the monolithic proof.
-/

namespace Certify.Translation.Subject
open SolidCore.Solidity SolidCore.Refinement SolidCore.Refinement.Universal
open SolidCore.Refinement.Generic SolidCore.Refinement.Abi

abbrev Key := Nat × Nat

def keyFn (k : Key) : Fn := ⟨k.1, List.replicate k.2 (.uint 256)⟩

theorem covered {s : Subject} {c : TypeCheck.CheckedContract} (hi : matchesInterface s.abi c = true)
    {f : Fn} (hf : f ∈ selectors c) : ∃ k ∈ s.abi, keyFn k = f := by
  let k := (f.sel, f.params.length)
  have hk : k ∈ (selectors c).map fun g => (g.sel, g.params.length) :=
    List.mem_map.mpr ⟨f, hf, rfl⟩
  refine ⟨k, ?_, ?_⟩
  · unfold matchesInterface at hi
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hi).2 k hk
    exact List.contains_iff_mem.mp h
  · unfold k
    unfold selectors at hf
    obtain ⟨decl, _, e⟩ := List.mem_filterMap.mp hf
    obtain ⟨sel, _, rfl⟩ := Option.map_eq_some_iff.mp e
    simp only [keyFn, List.length_map]
    congr 1
    induction decl.params <;> simp_all [List.replicate_succ]

/-- The header covers the independent type check, interface and witness, not the traces. -/
def header (s : Subject) : Bool :=
  match TypeCheck.CheckedInput.contract s.unit s.contract with
  | .ok c => matchesInterface s.abi c && s.w.activation.all (Certificate.active s.w.fuel c) &&
      s.bound == boundFor s.w
  | .error _ => false

def lowering (s : Subject) (k : Key) : Bool :=
  match TypeCheck.CheckedInput.contract s.unit s.contract with
  | .ok c => lowerFn s.w.fuel s.w.blocks c s.w.path.first (keyFn k) &&
      checkValueFn s.w.blocks c.core s.w.path.first .allSym (keyFn k)
  | .error _ => false

def assembly (s : Subject) : Bool :=
  !s.w.assembly.cert.reads && s.w.assembly.check s.w.path.last s.bytes

def backend (s : Subject) (k : Key) : Bool := s.w.trace (keyFn k)

theorem of_parts (s : Subject) (hh : s.header = true)
    (hl : s.abi.all s.lowering = true) (hb : s.abi.all s.backend = true)
    (ha : s.assembly = true) : s.check = true := by
  unfold header at hh
  cases hc : TypeCheck.CheckedInput.contract s.unit s.contract with
  | error e => simp [hc] at hh
  | ok c =>
    simp only [hc, Bool.and_eq_true] at hh
    obtain ⟨⟨hi, hd⟩, hg⟩ := hh
    have ne : (selectors c).isEmpty = false := by
      unfold matchesInterface at hi
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_map] at hi
      exact hi.1.1.1
    have each : ∀ f ∈ selectors c, lowerFn s.w.fuel s.w.blocks c s.w.path.first f = true ∧
        checkValueFn s.w.blocks c.core s.w.path.first .allSym f = true ∧ s.w.trace f = true := by
      intro f hf
      obtain ⟨k, hk, rfl⟩ := covered hi hf
      have hk' := List.all_eq_true.mp hl k hk
      simp only [lowering, hc, Bool.and_eq_true] at hk'
      exact ⟨hk'.1, hk'.2, List.all_eq_true.mp hb k hk⟩
    unfold assembly at ha
    simp only [check, hc, Certificate.check, Bool.and_eq_true, checkValue, Bool.not_eq_true'] at ha ⊢
    exact ⟨⟨hi, ⟨⟨⟨⟨⟨ne, hd⟩, List.all_eq_true.mpr fun f hf => (each f hf).1⟩,
      List.all_eq_true.mpr fun f hf => (each f hf).2.1⟩,
      List.all_eq_true.mpr fun f hf => (each f hf).2.2⟩, ha⟩⟩, hg⟩

/-- The intermediate contract is a computed value of this particular
source and successful header, not an additional compiler premise. -/
def checkedCore (s : Subject) : Option Source.Contract :=
  match TypeCheck.CheckedInput.contract s.unit s.contract with
  | .ok c => if s.header then some c.core else none
  | .error _ => none

def loweringCore (s : Subject) (core : Source.Contract) (k : Key) : Bool :=
  lowerCore s.w.fuel s.w.blocks core s.w.path.first (keyFn k) &&
    checkValueFn s.w.blocks core s.w.path.first .allSym (keyFn k)

/-- A conversion for the whole dispatcher replaces repeated source type
checks. Each selector still has to pass both call-value cases and every
stage in the original check. -/
theorem of_checked_core (s : Subject) (core : Source.Contract)
    (hh : s.checkedCore = some core)
    (hl : s.abi.all (s.loweringCore core) = true)
    (hb : s.abi.all s.backend = true) (ha : s.assembly = true) : s.check = true := by
  unfold checkedCore at hh
  cases hc : TypeCheck.CheckedInput.contract s.unit s.contract with
  | error e => simp [hc] at hh
  | ok c =>
    simp only [hc] at hh
    split at hh
    · rename_i head
      cases Option.some.inj hh
      refine of_parts s head ?_ hb ha
      apply List.all_eq_true.mpr
      intro k hk
      simpa only [lowering, hc, lowerFn, loweringCore] using List.all_eq_true.mp hl k hk
    · contradiction

/-- info: 'Certify.Translation.Subject.of_checked_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms of_checked_core

theorem startAll (test : Key → Bool) : [].all test = true := rfl

theorem pushAll (test : Key → Bool) (x : Key) (xs : List Key)
    (one : test x = true) (rest : xs.all test = true) : (x :: xs).all test = true :=
  Bool.and_eq_true_iff.mpr ⟨one, rest⟩

/-- info: 'Certify.Translation.Subject.of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms of_parts

end Certify.Translation.Subject
