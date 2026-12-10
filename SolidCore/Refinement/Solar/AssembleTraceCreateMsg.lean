import SolidCore.Refinement.Solar.AssembleTraceCreate

/-!
# One creation message, in EthLib

EthLib's `processCreateMessage` runs a creation message in three steps: it prepares the new
account (`prepareCreation`: its storage destroyed, the account marked created, its nonce raised to 1
from Spurious Dragon), runs the init code as a message on that state (`processMessage`), and ends
with `depositCode` against the state it started from.

* `processCreateMessage_cases`: every result of a creation message is `depositCode` of the frame
  its init code ends on, against the message's starting state.
* `processCreateMessage_outcome`: so, by `AssembleTraceCreate.depositCode_cases`, either the
  creation succeeds and the new account's code is the init code's output, or it fails and the state
  is the starting state, which for CREATE and CREATE2 is the creator's state after its nonce rose.
-/

namespace SolidCore.Refinement.Solar.AssembleTraceCreateMsg

open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.State
open SolidCore.Refinement.Solar.AssembleTraceCreate

/-- A creation message's result is the deposit of the frame its init code ends on, against the state
the message started from. -/
theorem processCreateMessage_cases {message : Message .fusaka} {state : TransactionState}
    {substate : Substate} {meter : Nat} {held : GasMeter.gasHeld meter ≤ message.gas}
    {after : { evm : Evm .fusaka Nat // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (h : processCreateMessage .fusaka message state substate meter held = .ok after) :
    ∃ prepared evm, prepareCreation .fusaka state message.currentTarget = .ok prepared ∧
      depositCode .fusaka state evm = .ok after.1 := by
  rw [processCreateMessage] at h
  cases hp : prepareCreation .fusaka state message.currentTarget with
  | error e => simp [hp, bind, Except.bind] at h
  | ok prepared =>
    simp only [hp, bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i r _
      obtain ⟨evm, _⟩ := r
      split at h
      · simp at h
      · rename_i after' hd
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact ⟨prepared, evm, rfl, hd⟩

/-- **The outcome of a creation message.** It succeeds and the new account's code is the init code's
output, or it fails and the state is the one the message started from. -/
theorem processCreateMessage_outcome {message : Message .fusaka} {state : TransactionState}
    {substate : Substate} {meter : Nat} {held : GasMeter.gasHeld meter ≤ message.gas}
    {after : { evm : Evm .fusaka Nat // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (h : processCreateMessage .fusaka message state substate meter held = .ok after) :
    ∃ evm : Evm .fusaka Nat,
      (evm.error = none ∧ after.1.error = none ∧
        evm.state.setCode .fusaka evm.message.currentTarget evm.output = .ok after.1.state) ∨
      (after.1.error.isSome ∧ after.1.state = evm.state.restoreTxState state) := by
  obtain ⟨_, evm, _, hd⟩ := processCreateMessage_cases h
  exact ⟨evm, depositCode_cases hd⟩

/-- **The new account's nonce.** At Fusaka the creation raises the new account's nonce by one
(EIP-161), after wiping its storage and marking it created: a fresh address (nonce 0, which
launchCreate requires of a deployable one) starts its init code with nonce 1. -/
theorem prepareCreation_nonce {state prepared : TransactionState} {address : Address}
    (h : prepareCreation .fusaka state address = .ok prepared) :
    (prepared.getAccount address).nonce =
      (((state.destroyStorage address).markAccountCreated address).getAccount address).nonce + 1 := by
  unfold prepareCreation at h
  have hs : Fork.fusaka ≥ Fork.spuriousDragon := by decide
  simp only [hs, ↓reduceIte] at h
  cases hi : ((state.destroyStorage address).markAccountCreated address).incrementNonce .fusaka
      address with
  | error e => simp [hi, Except.mapError] at h
  | ok tx' =>
    simp only [hi, Except.mapError, Except.ok.injEq] at h
    subst h
    rw [(TransactionState.getAccount_incrementNonce hi).1]

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMsg.processCreateMessage_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms processCreateMessage_cases

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMsg.processCreateMessage_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms processCreateMessage_outcome

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateMsg.prepareCreation_nonce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prepareCreation_nonce

end SolidCore.Refinement.Solar.AssembleTraceCreateMsg
