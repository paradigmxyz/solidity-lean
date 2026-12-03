import EthLib.Execution.Evm.Call.MessageCall
import EthLib.Execution.Proofs.State.Tracker

/-!
# The end of one creation, in EthLib

What the child frame of a CREATE or CREATE2 leaves, once its init code has run: EthLib's
`depositCode` (`processCreateMessage`'s last step) at Fusaka.

* `depositCode_cases`: either the creation succeeds, the init code ran without error and the new
  account's code is set to its output (`setCode` of the frame's state), or it fails and the state is
  the snapshot taken before the creation, rolled back by `restoreTxState`.
* `codeHash_of_deposit`: on success the new account's code hash is Keccak-256 of the init code's
  output, and every other account reads as before the deposit.
* `account_of_fail`: on failure every account reads as in the snapshot. The snapshot is the creator's
  state after CREATE2 raised its nonce (EthLib's `launchCreate` raises it before sending the
  message), so a failed creation rolls back everything but the creator's nonce.

These are the facts the creation arm of the call trace (`Trace.TOut.child ... created`) states of a
create entry: `created = some a` exactly when the frame succeeds, with `a`'s code the init code's
output. The step that sends the message (its address, value, init code and the creator's nonce) is
EthLib's `Logic.create2With`; the steps that send none are `AssembleCreate`'s.
-/

namespace SolidCore.Refinement.Solar.AssembleTraceCreate

open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.State

/-- **The end of a creation at Fusaka.** A deposit that succeeds set the new account's code to the
init code's output; one that fails put back the snapshot. -/
theorem depositCode_cases {snapshot : TransactionState} {evm after : Evm .fusaka Nat}
    (h : depositCode .fusaka snapshot evm = .ok after) :
    (evm.error = none ∧ after.error = none ∧
      evm.state.setCode .fusaka evm.message.currentTarget evm.output = .ok after.state) ∨
    (after.error.isSome ∧ after.state = evm.state.restoreTxState snapshot) := by
  unfold depositCode at h
  by_cases he : evm.error.isSome
  · simp only [he, ite_true, Except.ok.injEq] at h
    subst h
    exact Or.inr ⟨he, rfl⟩
  · have hnone : evm.error = none := by
      cases hh : evm.error <;> simp_all
    simp only [he, Bool.false_eq_true, ite_false] at h
    split at h
    · simp only [Except.ok.injEq] at h; subst h; exact Or.inr ⟨rfl, rfl⟩
    split at h
    · simp only [Except.ok.injEq] at h; subst h; exact Or.inr ⟨rfl, rfl⟩
    split at h
    · simp only [Except.ok.injEq] at h
      subst h
      have hh : Fork.fusaka ≥ Fork.homestead := by decide
      simp only [hh, ↓reduceIte]
      exact Or.inr ⟨by simp, by simp⟩
    · split at h
      · simp only [Except.ok.injEq] at h; subst h; exact Or.inr ⟨rfl, rfl⟩
      · cases hs : evm.state.setCode .fusaka evm.message.currentTarget evm.output with
        | error e => simp [hs, Except.mapError, bind, Except.bind] at h
        | ok st' =>
          simp only [hs, Except.mapError, bind, Except.bind, pure, Except.pure,
            Except.ok.injEq] at h
          subst h
          exact Or.inl ⟨hnone, hnone, rfl⟩

/-- On success, the new account's code hash is Keccak-256 of the init code's output, and every other
account reads as before the deposit. -/
theorem codeHash_of_deposit {evm : Evm .fusaka Nat} {tx' : TransactionState}
    (h : evm.state.setCode .fusaka evm.message.currentTarget evm.output = .ok tx') :
    (tx'.getAccount evm.message.currentTarget).codeHash =
        EthLib.Cryptography.Hash.Keccak.keccak256 evm.output ∧
      ∀ other, other ≠ evm.message.currentTarget →
        tx'.getAccountOptional other = evm.state.getAccountOptional other := by
  obtain ⟨hself, hother⟩ := TransactionState.getAccount_setCode h
  exact ⟨by rw [hself], hother⟩

/-- On failure, every account reads as in the snapshot (the creator's state once its nonce rose). -/
theorem account_of_fail {snapshot : TransactionState} {evm : Evm .fusaka Nat}
    (hparent : evm.state.parent = snapshot.parent) (address : Address) :
    (evm.state.restoreTxState snapshot).getAccountOptional address =
      snapshot.getAccountOptional address :=
  TransactionState.getAccountOptional_restoreTxState hparent address

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreate.depositCode_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms depositCode_cases

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreate.codeHash_of_deposit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms codeHash_of_deposit

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreate.account_of_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms account_of_fail

end SolidCore.Refinement.Solar.AssembleTraceCreate
