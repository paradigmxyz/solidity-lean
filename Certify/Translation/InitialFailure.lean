import Certify.Translation.Counterexample

/-!
# Refute a constructor clause with an actual deployment

A violated requirement does not refute a guarantee. A hypothetical
storage used to exclude tautologies does not refute it either. Only the
state installed by the selected code, on the selected arguments, counts.
-/

namespace Certify.Translation
open SolarTV SolidCore.Solidity SolidCore.Spec Policy

inductive InitialClause where
  | postcondition
  | invariant
  deriving Lean.ToExpr, Lean.FromJson, Lean.ToJson, Inhabited

structure InitialFailure where
  clause : InitialClause
  storage : List (Nat × Nat)
  deriving Lean.ToExpr, Inhabited

/-- Keep transaction and deployment witnesses unambiguously distinct. -/
inductive Violation where
  | call (execution : Counterexample)
  | creation (deployment : InitialFailure)

namespace InitialFailure

def Violated (v : InitialFailure) (b : Bundle) (ws : List Nat) : Prop :=
  let initial := ctorPost creationContext v.storage
  match v.clause with
  | .postcondition => ∃ cs args, b.spec.ctor = some cs ∧ decodeWords cs.params ws = some args ∧
      b.satAll cs.requires (ctorEnv creationContext args initial) ∧
      ¬ b.satAll cs.ensures (ctorEnv creationContext args initial)
  | .invariant =>
      (∀ cs, b.spec.ctor = some cs → ∃ args, decodeWords cs.params ws = some args ∧
        b.satAll cs.requires (ctorEnv creationContext args initial)) ∧
      ¬ b.satAll b.spec.invariants (ctorEnv creationContext [] initial)

theorem notBegins {v : InitialFailure} {b : Bundle} {ws : List Nat}
    (bad : v.Violated b ws) : ¬Begins b ws v.storage := by
  rintro ⟨inv, started⟩
  unfold Violated at bad
  split at bad
  · obtain ⟨cs, args, found, dec, req, neg⟩ := bad
    obtain ⟨other, eq, _, _, post⟩ := (started cs found).1
    cases Option.some.inj (eq.symm.trans found)
    exact neg (post args dec req).1
  · exact bad.2 inv

def Happens (s : Subject) (x : Option CreationInput) (b : Bundle) (v : InitialFailure) : Prop :=
  ∃ init c d obs, x = some init ∧ TypeCheck.CheckedInput.contract s.unit s.contract = .ok c ∧
    init.installed c s.bytes d obs ∧ d.storage.toList = v.storage ∧
    slotValue v.storage = obs.storage ∧ v.Violated b init.words

def Statement (s : Subject) (x : Option CreationInput) (b : Bundle)
    (file : Option (List Nat)) (v : InitialFailure) : Prop :=
  s.Claim x ∧ supported b = true ∧
  (∀ bs, file = some bs → SourceFile.resolve bs = some (SourceFile.expected s b)) ∧
    Happens s x b v ∧ ¬Policy.Statement s x b

def Scope (s : Subject) (x : Option CreationInput) (b : Bundle)
    (file : Option (List Nat)) (v : InitialFailure) : Prop :=
  s.Scope x ∧ (∀ bs, file = some bs → SourceFile.resolve bs = some (SourceFile.expected s b)) ∧
    Happens s x b v

theorem refutes {s : Subject} {x : Option CreationInput} {b : Bundle} {v : InitialFailure}
    (bad : Happens s x b v) : ¬Policy.Statement s x b := by
  rintro ⟨_, ⟨_, start⟩, _⟩
  obtain ⟨init, c, d, o, chosen, hc, installed, store, _, neg⟩ := bad
  obtain ⟨_, _, other, _⟩ := installed
  obtain ⟨c', d', _, decl, done, _, truth⟩ := start.2 init chosen
  obtain ⟨_, _, src, _⟩ := done
  cases decl.symm.trans hc
  cases Option.some.inj (src.symm.trans other)
  exact notBegins neg (store ▸ truth)

theorem covered (s : Subject) (x : Option CreationInput) (b : Bundle)
    (file : Option (List Nat)) (v : InitialFailure) (h : Statement s x b file v) :
    Scope s x b file v :=
  ⟨Subject.Claim.inhabited s x h.1, h.2.2.1, h.2.2.2.1⟩

/-- info: 'Certify.Translation.InitialFailure.refutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms refutes
/-- info: 'Certify.Translation.InitialFailure.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms covered

end InitialFailure
end Certify.Translation
