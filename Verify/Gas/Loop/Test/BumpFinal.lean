import Verify.Gas.Loop.Test.Bump
import Verify.Gas.Loop.Test.BumpInputs

/-!
# bump's per-call statements, at the proof-term types solar's final.py requires

* `single`: the single mode's proof term (`gas_term` with `iters` the call's word at offset 4 and
  `tier` `BumpCallBounded`), over the pinned export's bytes: `bump_per_call` itself.
* `expected_certified`: the expected mode's part proof term, at final.py's own text for a part of
  selector 0xb20eb4c4, one word, limit word 0 (its `Fits` over the K-tier calls final.py writes, its
  per-call gas), with bump's contract, bytes and postcondition; from `bump_per_call`, the two tiers'
  call sets being the same (`certified_congr`).
* `expected_part`: the part's inhabited and Certified conjuncts, by final.py's own term
  (`(proof).elim fun _ h => h.2.inhabited`, then the proof).

The Fits and gas text here is final.py's output, copied by solar's tools/certify test
(test_final_percall.py checks that it still is).

Scope: a building block on the Counter export this repository tracks (`SolarTV.Export.Counter`, the
hand-maintained `Contracts.VerifyCounter.Source`): it shows the per-call statement holds of those
bytes. It is not a fresh run of solar's certify driver on a source; that run's per-call statement
waits on the loop route emitting a `gas_term` part (solar's tools/certify/loop_final.py).
-/

namespace Verify.Gas.Loop.Test.BumpFinal

open SolarTV SolidCore.Refinement

/-- **The same certified claim on the same calls**: Certified moves along valid sets that hold of
the same calls. -/
theorem certified_congr {S : SolarTV.Sem} {p : S.Prog} {code : ByteArray} {V V' : Call → Prop}
    {A P : Call → Observable → Prop} {G : Call → Nat} (h : ∀ call, V' call → V call)
    (h' : ∀ call, V call → V' call) (c : Shapes.Certified S p code V A P G) :
    Shapes.Certified S p code V' A P G where
  inhabited := let ⟨x, hx⟩ := c.inhabited; ⟨x, h' x hx⟩
  equiv := fun g hg call hv => c.equiv g hg call (h call hv)
  terminates := fun call hv => c.terminates call (h call hv)
  meets := fun call hv => c.meets call (h call hv)
  resources := fun call hv => c.resources call (h call hv)

/-- **The single mode's proof term**, at the type of the pinned per-call statement. -/
theorem single : ∃ c, Contracts.VerifyCounter.Source.contract? = .ok c ∧
    Shapes.Certified (BumpInputs.runtime Contracts.VerifyCounter.Source.fuel) c
      (⟨((SolarTV.Export.Counter.bytecode).map UInt8.ofNat).toArray⟩ : ByteArray)
      (_root_.Verify.Gas.Loop.Fits (Verify.LoopSource.Equiv.CounterGas.BumpCallBounded)
        (fun call => (SolarTV.Machine.calldataWord call (BitVec.ofNat 256 4)).toNat) 1414400 3536012)
      (fun _ _ => True) (Verify.LoopSource.MirLink.BumpPost)
      (fun call => _root_.Verify.Gas.Loop.callGas 1414400 3536012
        ((fun call => (SolarTV.Machine.calldataWord call (BitVec.ofNat 256 4)).toNat) call)) :=
  Verify.Gas.Loop.Test.Bump.bump_per_call

/-- **The expected mode's part proof term**, at final.py's text. -/
theorem expected_certified :
    ∃ c, Contracts.VerifyCounter.Source.contract? = .ok c ∧
      _root_.SolidCore.Refinement.Shapes.Certified (_root_.SolidCore.Refinement.Generic.Loop.solidCoreRuntime (2 ^ 256 + 8)) c SolarTV.Milestone.X.code
        (fun call => _root_.Verify.Gas.Loop.Fits (fun (K : Nat) (call : _root_.SolarTV.Call) => ∃ σ a0, a0 < 2 ^ 256 ∧ a0 ≤ K ∧ call = { calldata := _root_.SolidCore.Refinement.Abi.calldata 2987308228 [a0], callvalue := 0, storage := σ }) (fun (call : _root_.SolarTV.Call) => (_root_.SolarTV.Machine.calldataWord call (BitVec.ofNat 256 4)).toNat) 1414400 3536012 call)
        (fun _ _ => True) (Verify.LoopSource.MirLink.BumpPost) (fun call => _root_.Verify.Gas.Loop.callGas 1414400 3536012 ((fun (call : _root_.SolarTV.Call) => (_root_.SolarTV.Machine.calldataWord call (BitVec.ofNat 256 4)).toNat) call)) := by
  obtain ⟨c, hc, h⟩ := Verify.Gas.Loop.Test.Bump.bump_per_call
  refine ⟨c, hc, certified_congr ?_ ?_ h⟩
  · rintro call ⟨⟨σ, a, h1, h2, rfl⟩, hg⟩
    exact ⟨⟨σ, a, h2, h1, rfl⟩, hg⟩
  · rintro call ⟨⟨σ, a, h1, h2, rfl⟩, hg⟩
    exact ⟨⟨σ, a, h2, h1, rfl⟩, hg⟩

/-- **The part's conjuncts by final.py's term**: inhabited from the proof's own Certified. -/
theorem expected_part :
    (∃ (call : _root_.SolarTV.Call), _root_.Verify.Gas.Loop.Fits (fun (K : Nat) (call : _root_.SolarTV.Call) => ∃ σ a0, a0 < 2 ^ 256 ∧ a0 ≤ K ∧ call = { calldata := _root_.SolidCore.Refinement.Abi.calldata 2987308228 [a0], callvalue := 0, storage := σ }) (fun (call : _root_.SolarTV.Call) => (_root_.SolarTV.Machine.calldataWord call (BitVec.ofNat 256 4)).toNat) 1414400 3536012 call) ∧
    ∃ c, Contracts.VerifyCounter.Source.contract? = .ok c ∧
      _root_.SolidCore.Refinement.Shapes.Certified (_root_.SolidCore.Refinement.Generic.Loop.solidCoreRuntime (2 ^ 256 + 8)) c SolarTV.Milestone.X.code
        (fun call => _root_.Verify.Gas.Loop.Fits (fun (K : Nat) (call : _root_.SolarTV.Call) => ∃ σ a0, a0 < 2 ^ 256 ∧ a0 ≤ K ∧ call = { calldata := _root_.SolidCore.Refinement.Abi.calldata 2987308228 [a0], callvalue := 0, storage := σ }) (fun (call : _root_.SolarTV.Call) => (_root_.SolarTV.Machine.calldataWord call (BitVec.ofNat 256 4)).toNat) 1414400 3536012 call)
        (fun _ _ => True) (Verify.LoopSource.MirLink.BumpPost) (fun call => _root_.Verify.Gas.Loop.callGas 1414400 3536012 ((fun (call : _root_.SolarTV.Call) => (_root_.SolarTV.Machine.calldataWord call (BitVec.ofNat 256 4)).toNat) call)) :=
  ⟨(expected_certified).elim fun _ h => h.2.inhabited, (expected_certified)⟩

end Verify.Gas.Loop.Test.BumpFinal

/-- info: 'Verify.Gas.Loop.Test.BumpFinal.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.BumpFinal.single

/-- info: 'Verify.Gas.Loop.Test.BumpFinal.expected_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.BumpFinal.expected_certified

/-- info: 'Verify.Gas.Loop.Test.BumpFinal.expected_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.BumpFinal.expected_part
