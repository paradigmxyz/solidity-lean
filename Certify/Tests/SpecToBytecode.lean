import Certify.SpecToBytecode

/-! # Tests of the generic spec-to-bytecode theorem that need no generated inputs

The theorems are exercised on real contracts by applying them to the driver's generated modules;
here: the value guard's evaluation, the table's and the verification
conditions' reduction on literal lists, the backend chain on an abstract one-pass chain, and the
axioms of every exported theorem. -/

namespace Certify.Tests.SpecToBytecode

open SolarTV SolarTV.Machine SolarTV.WP Certify.SpecToBytecode
open SolidCore.Spec (FnSpec Term)

/-! ## The value guard -/

example : guardOk { (default : FnSpec) with succeedsIf := [] } = true := by decide
example : guardOk { (default : FnSpec) with succeedsIf := [SolidCore.Refinement.Shapes.valueZero] } = true := by decide
example : guardOk { (default : FnSpec) with
    succeedsIf := [.lit 1, .bin .and SolidCore.Refinement.Shapes.valueZero (.arg 0)] } = true := by decide
example : guardOk { (default : FnSpec) with succeedsIf := [.lit 1] } = false := by decide
example : guardOk { (default : FnSpec) with succeedsIf := [.bin .eq (.env .value) (.lit 1)] } = false := by decide
example : guardOk { (default : FnSpec) with succeedsIf := [.bin .and (.lit 1) SolidCore.Refinement.Shapes.valueZero] } = false := by decide

example (fs : FnSpec) (h : guardOk fs = true) :
    fs.succeedsIf = [] ∨ SolidCore.Refinement.Shapes.valueGuarded fs := guard_of h

/-! ## The table and the verification conditions on literal lists -/

example (core : SolidCore.Solidity.Source.Contract) (fuel : Nat) (fns : List SolidCore.Refinement.Abi.Fn) :
    tableOk .plain core fuel fns [] [] = true := rfl

example (core : SolidCore.Solidity.Source.Contract) (fuel : Nat) (fns : List SolidCore.Refinement.Abi.Fn)
    (fs : FnSpec) : tableOk .unrolled core fuel fns [fs] [] = false := rfl

example (b : SolidCore.Spec.Bundle) : VCs b [] [] := trivial

/-- A verification condition list is the tuple of the per-function conditions. -/
example (b : SolidCore.Spec.Bundle) (fs₀ fs₁ : FnSpec) (e₀ e₁ : FnTree) (h₀ : VC b fs₀ e₀)
    (h₁ : VC b fs₁ e₁) : VCs b [fs₀, fs₁] [e₀, e₁] := ⟨h₀, h₁, trivial⟩

/-- A fixed entry's condition is `TreeMeetsFixed` in the interface's frame. -/
example (b : SolidCore.Spec.Bundle) (fs : FnSpec) (fn : SolidCore.Refinement.Abi.Fn)
    (T : SolidCore.Refinement.Generic.Tree)
    (h : SolidCore.Spec.TreeMeetsFixed b fs ctx0 fn.params.length T) : VC b fs ⟨fn, T, true⟩ := h

example (b : SolidCore.Spec.Bundle) (fs : FnSpec) (fn : SolidCore.Refinement.Abi.Fn)
    (T : SolidCore.Refinement.Generic.Tree)
    (h : SolidCore.Spec.TreeMeets b fs ctx0 fn.params.length T) : VC b fs ⟨fn, T, false⟩ := h

example (call : Call) (h : call.callvalue = 0) : SolidCore.Refinement.Shapes.ctxOfCall call = ctx0 :=
  ctxOfCall_zero call h

/-! ## The backend chain -/

/-- One scheduling pass and one EVM IR pass that changes nothing: the chain composes in WP form. -/
example (o : Oracle) (m : MIR.Lowered.Module) (p : EVM.Program.Program) (n k : Nat)
    (ends : ∀ call, (MIR.Lowered.Module.run o m call n).isSome = true)
    (sched : ∀ call, MIR.Lowered.Module.run o m call n = EVM.Program.run o p call k)
    (scope : Call → Prop) :
    Refines MIR.Lowered.moduleLayer EVM.Program.layer o m p scope :=
  (show Chain.Runs { mir := m, mirFuel := n, sched := p, schedFuel := k, passes := [(p, k)] } o from
    ⟨ends, fun _ => trivial, sched, fun _ => ⟨rfl, trivial⟩⟩).refines scope

/-- An abstract chain with one MIR pass, scheduling and one EVM IR pass. -/
def chain2 (m m' : MIR.Lowered.Module) (p q : EVM.Program.Program) (n n' k j : Nat) : Chain :=
  { mir := m, mirFuel := n, mirPasses := [(m', n')], sched := p, schedFuel := k, passes := [(q, j)] }

/-- Its final program ends at its fuel, and it gives today's `Stage`. -/
example (o : Oracle) (m m' : MIR.Lowered.Module) (p q : EVM.Program.Program) (n n' k j : Nat)
    (ends : ∀ call, (MIR.Lowered.Module.run o m call n).isSome = true)
    (mirPass : ∀ call, MIR.Lowered.Module.run o m call n = MIR.Lowered.Module.run o m' call n')
    (sched : ∀ call, MIR.Lowered.Module.run o m' call n' = EVM.Program.run o p call k)
    (pass : ∀ call, EVM.Program.run o p call k = EVM.Program.run o q call j) (scope : Call → Prop) :
    (∀ call, (EVM.Program.run o q call j).isSome = true) ∧
      Stage (mirSem o) (evmirSem o) m q scope :=
  have h : (chain2 m m' p q n n' k j).Runs o :=
    ⟨ends, fun call => ⟨mirPass call, trivial⟩, sched, fun call => ⟨pass call, trivial⟩⟩
  ⟨h.final_ends, h.stage scope⟩

/-- A backend mixing a cut-point pass (a certificate) with a run-equation pass, in one
`mir_to_evmir_refines` composition. -/
example (o : Oracle) (m : MIR.Lowered.Module) (p q : EVM.Program.Program) (k j : Nat)
    (sched : Certified MIR.Lowered.moduleLayer EVM.Program.layer o m p (fun _ => True))
    (pends : ∀ call, (EVM.Program.run o p call k).isSome = true)
    (pass : ∀ call, EVM.Program.run o p call k = EVM.Program.run o q call j) (scope : Call → Prop) :
    Refines MIR.Lowered.moduleLayer EVM.Program.layer o m q scope :=
  mir_to_evmir_refines o scope ⟨m, [], p, [q]⟩ trivial (refines_of_certified sched scope)
    ⟨refines_of_runs (n := k) (m := j) (fun call _ => pends call) (fun call _ => pass call), trivial⟩

/-! ## Axioms -/

/-- info: 'Certify.SpecToBytecode.compiledK_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledK_of_refines

/-- info: 'Certify.SpecToBytecode.compiledRuntime_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledRuntime_of_refines

/-- info: 'Certify.SpecToBytecode.compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled

/-- info: 'Certify.SpecToBytecode.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certified

/-- info: 'Certify.SpecToBytecode.compiled_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_of_refines

/-- info: 'Certify.SpecToBytecode.certified_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certified_of_refines

/-- info: 'Certify.SpecToBytecode.certified_witnessed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certified_witnessed

/-- info: 'Certify.SpecToBytecode.anyCaller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anyCaller

/-- info: 'Certify.SpecToBytecode.openFunctional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms openFunctional

/-- info: 'Certify.SpecToBytecode.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms holds

/-- info: 'Certify.SpecToBytecode.Chain.Runs.refines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Chain.Runs.refines

/-- info: 'Certify.SpecToBytecode.Chain.Runs.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Chain.Runs.spec

end Certify.Tests.SpecToBytecode
