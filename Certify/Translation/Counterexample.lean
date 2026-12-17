import Certify.Translation.Invocation
import Certify.Translation.SourceFile

/-!
# A real counterexample, as opposed to unsuccessful proof search

One particular valid transaction meets the preconditions of a particular
clause. The source, every exported stage, and the exact code at sufficient
gas agree on a result which violates the spec. A timeout, an unsatisfiable
precondition or an unsuccessful proof tactic can never supply that result.
-/

namespace Certify.Translation

open SolarTV SolidCore.Refinement SolidCore.Spec SolidCore.Solidity.TypeCheck
open SolidCore.Verify.AnyCaller

structure Counterexample where
  index : Nat
  input : Invocation
  result : Receipt
  deriving Lean.ToExpr, Inhabited

namespace Counterexample

def pre (v : Counterexample) : State := ⟨slotValue v.input.storage, Ghost.zero, 0⟩

def ctx (v : Counterexample) : Ctx := ctxOfCallFrom v.input.sender v.input.call

def Violates (v : Counterexample) (s : Subject) (b : Bundle) : Prop :=
  ∃ c f args o, CheckedInput.contract s.unit s.contract = .ok c ∧
    b.spec.specs[v.index]? = some f ∧ v.input.Realizes s c v.result o ∧
    Pre b f v.ctx v.pre v.input.call args ∧ ¬Post b f v.ctx v.pre v.pre.ghost o args

/-- A refutation never proves the positive policy target. The selected
translation, including any requested creation check, must still hold. -/
def Statement (s : Subject) (x : Option CreationInput) (b : Bundle)
    (file : Option (List Nat)) (v : Counterexample) : Prop :=
  s.Claim x ∧ Policy.supported b = true ∧
  (∀ bs, file = some bs → SourceFile.resolve bs = some (SourceFile.expected s b)) ∧
  v.Violates s b ∧ ¬Policy.Statement s x b

def Scope (s : Subject) (x : Option CreationInput) (b : Bundle)
    (file : Option (List Nat)) (v : Counterexample) : Prop :=
  s.Scope x ∧ (∀ bs, file = some bs → SourceFile.resolve bs = some (SourceFile.expected s b)) ∧
    v.Violates s b

theorem refutes {s : Subject} {x : Option CreationInput} {b : Bundle} {v : Counterexample}
    (failure : v.Violates s b) : ¬Policy.Statement s x b := by
  rintro ⟨_, _, c, hc, _, carry, _⟩
  obtain ⟨d, f, args, o, hd, atIndex, h, pre, bad⟩ := failure
  cases hd.symm.trans hc
  have mem := List.mem_of_getElem? atIndex
  obtain ⟨actual, src, post, _⟩ := carry _ h.1 h.2.1 _ h.2.2.1 f mem args v.pre pre
  exact bad (src.unique h.2.2.2.2.1 ▸ post)

theorem covered (s : Subject) (x : Option CreationInput) (b : Bundle)
    (file : Option (List Nat)) (v : Counterexample) (h : Statement s x b file v) :
    Scope s x b file v :=
  ⟨Subject.Claim.inhabited s x h.1, h.2.2.1, h.2.2.2.1⟩

/-- info: 'Certify.Translation.Counterexample.refutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms refutes
/-- info: 'Certify.Translation.Counterexample.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms covered

end Counterexample
end Certify.Translation
