import SolidCore.Refinement.Solar.AssembleTraceTable

/-!
# The world a successful call leaves, from the world it was sent

The table's strategy (`AssembleTraceTable.tableStrategy`) answers a successful CALL with a world. `setSelfStorage`
builds it from the world the call was sent from: the same accounts and code, with the contract's storage
replaced by a finite storage map `S`. The contract's code view is kept (`codeView_setSelfStorage`), so the reply
law R5 holds by construction, and the contract's storage reads as `S` (`storageIn_setSelfStorage`).
-/

namespace SolidCore.Refinement.Solar.AssembleTraceWorld

open SolidCore.Solidity SolidCore.Solidity.Source SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Refinement.Trace

/-- The world `w` with the contract's storage replaced by `S`. -/
def setSelfStorage (w : World') (S : EvmYul.Storage) : World' :=
  { w with accounts := w.accounts.insert (wordToAddress selfAddress) { accountIn w selfAddress with storage := S } }

theorem accountIn_setSelfStorage (w : World') (S : EvmYul.Storage) :
    accountIn (setSelfStorage w S) selfAddress = { accountIn w selfAddress with storage := S } := by
  have hEq : compare (wordToAddress selfAddress) (wordToAddress selfAddress) = Ordering.eq :=
    Std.LawfulEqCmp.compare_eq_iff_eq.2 rfl
  simp [accountIn, setSelfStorage, RBTree.RBMap.find?_insert_of_eq _ hEq]

/-- **The contract's storage in the new world reads as `S`.** -/
theorem storageIn_setSelfStorage (w : World') (S : EvmYul.Storage) (slot : Nat) :
    storageIn (setSelfStorage w S) slot = (StorageMap.lookup? (storageToWordMap S) slot).getD 0 := by
  unfold storageIn
  rw [accountIn_setSelfStorage]

/-- **The contract's code view is the sent world's.** -/
theorem codeView_setSelfStorage (w : World') (S : EvmYul.Storage) :
    CodeView.of (setSelfStorage w S) selfAddress = CodeView.of w selfAddress := by
  show codeIn _ selfAddress = codeIn _ selfAddress
  unfold codeIn
  rw [accountIn_setSelfStorage]

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceWorld.storageIn_setSelfStorage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms storageIn_setSelfStorage

end SolidCore.Refinement.Solar.AssembleTraceWorld
