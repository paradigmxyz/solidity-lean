import SolidCore.Refinement.Solar.AssembleCreateSeg
import SolidCore.Solidity.AdoptionLaws

/-!
# The storage of an account of EthLib's state as an `EvmYul.Storage`

EthLib's storage of an address in a transaction state reads five finite layers: the transaction's
writes and clears, the block's writes and clears, and the state before the block. Outside the keys
the three maps hold for the address, every layer misses and the word is 0. So the storage is
finitely representable: `storageOfTx` builds an `EvmYul.Storage` from those keys, and
`storageToWordMap` reads it back exactly as `AssembleCreateSeg.storeOf` at every slot below `2 ^ 256`
(`storage_of_tx`).
-/

namespace SolidCore.Refinement.Solar.AssembleTraceStorage

open EthLib.Base EthLib.Execution
open SolidCore.Solidity.Source

/-- The keys one storage map holds for an address. -/
def layerKeys (m : State.StorageMap) (a : Address) : List Bytes32 :=
  (m[a]?.getD ∅).keys

/-- A key a storage map holds no word at, for an address, misses. -/
theorem slot_eq_none_of_not_mem {m : State.StorageMap} {a : Address} {k : Bytes32}
    (h : k ∉ layerKeys m a) : State.StorageMap.slot m a k = none := by
  unfold State.StorageMap.slot
  unfold layerKeys at h
  cases hm : m[a]? with
  | none => rfl
  | some t =>
    simp only [hm, Option.getD_some] at h
    simp only [Option.bind_some]
    exact Std.ExtTreeMap.getElem?_eq_none (by simpa using h)

/-- The keys any layer of a transaction state holds for an address. -/
def candKeys (tx : State.TransactionState) (a : Address) : List Bytes32 :=
  layerKeys tx.storageWrites a ++ layerKeys tx.parent.storageWrites a ++
    layerKeys tx.parent.preState.storage a

/-- Outside the keys of its layers, the storage of an address is 0. -/
theorem getStorage_eq_zero {tx : State.TransactionState} {a : Address} {k : Bytes32}
    (h : k ∉ candKeys tx a) : tx.getStorage a k = 0 := by
  simp only [candKeys, List.mem_append, not_or] at h
  unfold State.TransactionState.getStorage State.State.getStorage
  rw [slot_eq_none_of_not_mem h.1.1, slot_eq_none_of_not_mem h.1.2, slot_eq_none_of_not_mem h.2]
  simp

/-- Each key of the layers, as a word, with its word in the storage. -/
def entries (tx : State.TransactionState) (a : Address) : List (Nat × Nat) :=
  (candKeys tx a).map fun k => ((U256.fromBeBytes k).toNat, (tx.getStorage a k).toNat)

/-- The storage of an address as an `EvmYul.Storage`. -/
def storageOfTx (tx : State.TransactionState) (a : Address) : EvmYul.Storage :=
  (entries tx a).foldl (fun acc kv => acc.insert (wordToU256 kv.1) (wordToU256 kv.2)) default

theorem find?_default (u : EvmYul.UInt256) : (default : EvmYul.Storage).find? u = none := rfl

theorem norm_of_lt {n : Nat} (h : n < 2 ^ 256) : SolidCore.Solidity.Shared.norm n = n :=
  Nat.mod_eq_of_lt h

/-- **The storage of an address of a transaction state is finite**: SolidCore reads the
`EvmYul.Storage` `storageOfTx` back as EthLib's storage at every slot below `2 ^ 256`. -/
theorem storage_of_tx (tx : State.TransactionState) (a : Address) :
    ∃ S : EvmYul.Storage, ∀ slot : Nat, slot < 2 ^ 256 →
      (StorageMap.lookup? (storageToWordMap S) slot).getD 0 =
        (SolidCore.Refinement.Solar.AssembleCreateSeg.storeOf tx a (BitVec.ofNat 256 slot)).toNat := by
  refine ⟨storageOfTx tx a, fun slot hs => ?_⟩
  rw [lookup?_storageToWordMap, storageOfTx, find?_storage_foldl]
  cases hf : ((entries tx a).reverse.find? fun kv => wordEq kv.1 slot) with
  | none =>
    have hk : U256.toBeBytes (BitVec.ofNat 256 slot) ∉ candKeys tx a := by
      intro hk
      rw [List.find?_eq_none] at hf
      apply hf _ (List.mem_reverse.2 (List.mem_map.2 ⟨_, hk, rfl⟩))
      rw [wordEq_iff_norm, U256.fromBeBytes_toBeBytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
    simp only [Option.elim, find?_default, Option.map_none, Option.getD_none,
      AssembleCreateSeg.storeOf, getStorage_eq_zero hk]
    rfl
  | some kv =>
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 (List.mem_of_find?_eq_some hf))
    have hp := List.find?_some hf
    rw [wordEq_iff_norm, norm_of_lt (U256.fromBeBytes k).isLt, norm_of_lt hs] at hp
    have hb : BitVec.ofNat 256 slot = U256.fromBeBytes k := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, hp]
    simp only [Option.elim, Option.map_some, Option.getD_some, u256ToWord_wordToU256,
      norm_of_lt (tx.getStorage a k).isLt, AssembleCreateSeg.storeOf, hb,
      U256.toBeBytes_fromBeBytes]

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceStorage.storage_of_tx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms storage_of_tx

end SolidCore.Refinement.Solar.AssembleTraceStorage
