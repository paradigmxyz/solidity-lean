import Verify.Gas.Path.W4
import SolidCore.Refinement.Evm.Symex

/-! # w4 on calls with a value: the revert path, exactly

A call of set with a nonzero value runs CALLVALUE, PUSH1 0x20, JUMPI (taken), JUMPDEST, PUSH0,
PUSH0, REVERT on solar's bytes: 2 + 3 + 10 + 1 + 2 + 2 + 0 = 20 gas, every step charging what it
needs. From 20 gas on, runWith gives the empty revert that keeps the storage, at every gas. -/

namespace Verify.Gas.Path.W4
open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic GasCosts
open EthLib.Execution.State
open SolidCore.Refinement SolidCore.Refinement.Evm SolidCore.Refinement.Evm.Logic
open SolidCore.Refinement.Evm.Symex

set_option autoImplicit false

/-- The required (and charged) gas of the value path. -/
def valueRequired : Nat := 20

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **The value path's frame**: from 20 gas on, every message with a nonzero value reverts with
empty output. -/
theorem frame_value (msg : Message .fusaka) (hv : msg.value ≠ 0) (st : TransactionState)
    (ss : Substate) (g : Nat) (hg : valueRequired ≤ g) :
    Spec .fusaka (At code msg 0 [] .empty g st ss .empty) Reverted := by
  have hfork : Fork.fusaka ≤ Fork.fusaka := by decide
  unfold valueRequired at hg
  repeat symex_one [code, codeNat, codeSize] [hv] hfork

/-- **runWith on a call with a value, from 20 gas on**: the empty revert keeping the storage. -/
theorem runWith_value (cd : ByteArray) (v : Nat) (hv0 : v ≠ 0) (hv : v < 2 ^ 256)
    (σ : List (Nat × Nat)) (gas : Nat) (hg : valueRequired ≤ gas) :
    Final.Target.runWith gas code { calldata := cd, callvalue := v, storage := σ } =
      some (Abi.rejected σ) := by
  have hne : BitVec.ofNat 256 v ≠ 0 := fun h => hv0 (by
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this)
  let call : Call := { calldata := cd, callvalue := v, storage := σ }
  obtain ⟨st', hmove⟩ := SolidCore.Refinement.Solar.Assemble.moveEther_preState_any code call
  obtain ⟨evm, _, hr, ⟨herr, hout⟩, he, ho, -⟩ :=
    processMessage_ok_of_spec_value (message := Final.Target.messageWith gas code call) rfl rfl hne
      (precompileAddress_message code call) hmove
      (frame_value (Final.Target.messageWith gas code call) hne st' Substate.empty gas hg)
  unfold Final.Target.runWith Final.Target.runMsg
  rw [hr]
  simp [he.trans herr, ho.trans hout, Abi.rejected, call]

#print axioms frame_value
#print axioms runWith_value

end Verify.Gas.Path.W4
