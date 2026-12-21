import Certify.Translation.Install
import Verify.Spec.Ctor
import Verify.AnyCaller.Context

/-!
# What an annotated constructor has established

The selected deployment must actually succeed. Its preconditions must
hold on the selected words. Reuse the existing `CtorMeets` predicate on
the storage computed by SolidCore and installed by the creation frame.
The declaration of an invariant also matters before the first call.
-/

namespace Certify.Translation.Policy
open SolarTV SolidCore.Solidity SolidCore.Spec SolidCore.Refinement
open SolidCore.Verify.AnyCaller

def creationContext := ctxOfCallFrom callerAddress deployCall

/-- At fixed arguments, there is a storage for which the preconditions
hold and the constructor's guarantees do not. The bad store need not be
reachable. The *good* store comes only from an actual deployment. -/
def Distinguishes (b : Bundle) (cs : CtorSpec) (ws : List Nat) : Prop :=
  ∃ args σ, decodeWords cs.params ws = some args ∧
    b.satAll cs.requires (ctorEnv creationContext args (ctorPost creationContext σ)) ∧
    ¬ b.satAll cs.ensures (ctorEnv creationContext args (ctorPost creationContext σ))

def Begins (b : Bundle) (ws : List Nat) (σ : List (Nat × Nat)) : Prop :=
  b.satAll b.spec.invariants (ctorEnv creationContext [] (ctorPost creationContext σ)) ∧
  ∀ cs, b.spec.ctor = some cs →
    CtorMeets b creationContext ws σ ∧ Distinguishes b cs ws

/-- Do not accept an annotated constructor as a runtime-only policy.
Even when there is no constructor annotation, if a deployment is selected
its actual storage must establish the invariants. -/
def Initialized (s : Subject) (x : Option CreationInput) (b : Bundle) : Prop :=
  (x = none → b.spec.ctor = none) ∧
  ∀ init, x = some init → ∃ c d obs,
    TypeCheck.CheckedInput.contract s.unit s.contract = .ok c ∧
    init.installed c s.bytes d obs ∧ slotValue d.storage.toList = obs.storage ∧
    Begins b init.words d.storage.toList

private theorem same {init : CreationInput} {c : TypeCheck.CheckedContract} {code : ByteArray}
    {d : Source.State} {obs : Observable} (h : init.installed c code d obs) :
    slotValue d.storage.toList = obs.storage := by
  obtain ⟨_, _, _, _, _, _, _, eq, bounded⟩ := h
  exact funext fun k => (loads_of_wordsOk d bounded k).trans (eq k).symm

def needsCheck (x : Option CreationInput) (b : Bundle) : Bool :=
  b.spec.ctor.isSome || (x.isSome && !b.spec.invariants.isEmpty)

theorem implicitStart (s : Subject) (x : Option CreationInput) (b : Bundle)
    (h : s.Claim x) (no : needsCheck x b = false) : Initialized s x b := by
  simp only [needsCheck, Bool.or_eq_false_iff, Option.isSome_eq_false_iff] at no
  have absent : b.spec.ctor = none := by simpa using no.1
  refine ⟨fun _ => absent, ?_⟩
  intro init found
  obtain ⟨c, d, o, hc, hit, _⟩ := h.2 init found
  refine ⟨c, d, o, hc, hit, same hit, ?_⟩
  have inv : b.spec.invariants = [] := by simpa [found] using no.2
  simp [Begins, absent, inv, Bundle.satAll]

/-- A proposed list is never taken on faith. Compute the complete map from
the selected source constructor, not from the input's example state. -/
def initialSlots (s : Subject) (init : CreationInput) : Option (List (Nat × Nat)) := do
  let c ← (TypeCheck.CheckedInput.contract s.unit s.contract).toOption
  let .returned d _ ← init.source c | none
  return d.storage.toList

/-- Relate the executable slot check to the actual creation frame.
The comparison is extensional, including for absent or zero-valued slots. -/
theorem installedSlots (s : Subject) (init : CreationInput) (σ : List (Nat × Nat))
    (h : s.Claim (some init)) (p : initialSlots s init = some σ) :
    ∃ c d o, TypeCheck.CheckedInput.contract s.unit s.contract = .ok c ∧
      init.installed c s.bytes d o ∧ d.storage.toList = σ ∧ slotValue σ = o.storage := by
  obtain ⟨c, d, o, hc, hit, _⟩ := h.2 init rfl
  have eq := same hit
  refine ⟨c, d, o, hc, hit, ?_⟩
  obtain ⟨_, _, src, _⟩ := hit
  simp [initialSlots, hc, Except.toOption, src] at p
  exact ⟨p, p ▸ eq⟩

theorem explicitStart (s : Subject) (init : CreationInput) (b : Bundle) (σ : List (Nat × Nat))
    (h : s.Claim (some init)) (p : initialSlots s init = some σ)
    (start : Begins b init.words σ) : Initialized s (some init) b := by
  refine ⟨by simp, ?_⟩
  intro x e
  cases e
  obtain ⟨c, d, o, hc, hit, rfl, eq⟩ := installedSlots s init σ h p
  exact ⟨c, d, o, hc, hit, eq, start⟩

/-! Both links are audited in every relying replay. -/
/-- info: 'Certify.Translation.Policy.implicitStart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms implicitStart

/-- info: 'Certify.Translation.Policy.explicitStart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms explicitStart

end Certify.Translation.Policy
