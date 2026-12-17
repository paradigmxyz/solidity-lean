import SolidCore.Refinement.Evm.Lemmas
import SolidCore.Refinement.Solar.AssembleTraceCreateFactory
import SolidCore.Refinement.Solar.AssembleTraceCreateMsg
import SolidCore.Refinement.Solar.AssembleCreate
import EthLib.Execution.Proofs.Evm.Logic.Create
import EthLib.Execution.Proofs.Evm.Logic.Copy
import EthLib.Execution.Proofs.Evm.Logic.Fault
import EthLib.Execution.Proofs.Evm.Logic.Region
import EthLib.Execution.Proofs.Evm.Logic.Steps

/-!
# The Factory fixture's bytes, run in EthLib

Factory's runtime (`AssembleTraceCreateFactory.factoryRuntime2`, 118 bytes, solar 6cd28f94e) stepped
with EthLib's per-opcode rules at Fusaka, without the generic checker: the program is bytes 0 to 69,
and bytes 70 to 117 are Child's init code, carried as data that CODECOPY reads. `factoryCode` is that
code as EthLib runs it (`factoryCode_bytes`: the same bytes as `factoryRuntime2`).

    pc  opcode                       stack after, top first
    00  CALLVALUE                    [v]
    01  PUSH1 0x3a; JUMPI            []                       v ≠ 0 → 0x3a
    04  PUSH0; CALLDATALOAD          [cd[0:32]]
    06  PUSH1 0xe0; SHR              [sel]
    09  DUP1; PUSH4 0x516517ab; SUB  [0x516517ab - sel, sel]
    10  PUSH1 0x3a; JUMPI            [sel]                    sel ≠ make → 0x3a
    13  PUSH1 0x80; PUSH1 0x40; MSTORE                         mem[0x40] = 0x80
    18  PUSH1 0x24; CALLDATASIZE; LT [cds < 36, sel]
    1c  PUSH1 0x3a; JUMPI            [sel]                    short → 0x3a
    1f  PUSH1 0x80; PUSH1 0x30; PUSH1 0x46; DUP3
                                     [0x80, 0x46, 0x30, 0x80, sel]
    26  CODECOPY                     [0x80, sel]              mem[0x80..0xb0] = code[0x46..0x76]
    27  PUSH1 0x04; CALLDATALOAD     [salt, 0x80, sel]
    2a  PUSH1 0x30; DUP3; PUSH0      [0, 0x80, 0x30, salt, 0x80, sel]
    2e  CREATE2                      [a, 0x80, sel]
    2f  DUP1; ISZERO; PUSH1 0x3e; JUMPI
                                     [a, 0x80, sel]           a = 0 → 0x3e
    34  PUSH0; MSTORE; PUSH1 0x20; PUSH0; RETURN              return mem[0..32] = word(a)
    3a  JUMPDEST; PUSH0; PUSH0; REVERT                        revert(0, 0)
    3e  JUMPDEST; RETURNDATASIZE; PUSH0; PUSH0; RETURNDATACOPY
    43  RETURNDATASIZE; PUSH0; REVERT                         revert with the return data
    46  data: Child's init code (48 bytes)

* `reaches_create2` (headline of the prefix): a call with no value, selector `0x516517ab` and at least 36
  bytes of call data reaches the CREATE2 at byte 46 with stack `[0, 128, 48, salt, 128, sel]`
  (salt the call data's word at 4) and memory `memAtCreate`, which holds Child's init code at
  128..176 (`memAtCreate_child`), for 131 gas.
* `create2_step`: EthLib's `Logic.create2With` there: the message runs `childCode` at
  `create2Address` of the salt (EIP-1014) with value 0, and the creator resumes at byte 47.
* `tail_return`, `tail_zero`, `tail_copy`: a nonzero created word is returned as 32 bytes; a zero one
  jumps to the bubbling path, which reverts with the return data (`bubble_data` when it has fewer than
  `2 ^ 256` bytes).
* `make_run` (headline): the whole run from byte 0, under any assumption on the runner of messages:
  the CREATE2 of Child, then the returned word, or the frame at the bubbling RETURNDATACOPY.
* `copy_oog`, `size_oog`, `push0_oog`: below their price, RETURNDATACOPY, RETURNDATASIZE and PUSH0 on
  the bubbling path halt the frame out of gas (`Faulted .outOfGas`: no output, no gas, the state and
  substate kept); REVERT there pays nothing. `tail_bubble`: from byte 66 with any gas, the frame
  reverts with the return data when the gas pays `bubbleCost`, and otherwise halts out of gas.
* `make_end_all` (headline): `make_run` carried to the end of the frame for every gas from 35000 on:
  the returned word, the revert with the child's data, or the out-of-gas halt.

Not covered: the reverting paths at 0x3a (value, selector, short call data); and
the steps of CREATE2 that send no message (`AssembleCreate.createStep2_skip`, `_collision`), excluded by
the hypotheses on the nonce, depth and address. The outcome of the child message itself is
`AssembleTraceCreateMsg.processCreateMessage_outcome`.
-/

namespace SolidCore.Refinement.Solar.AssembleTraceCreateBytes

open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic GasCosts
open SolidCore.Refinement.Evm SolidCore.Refinement.Evm.Logic
open SolidCore.Refinement.Solar.AssembleTraceCreateFactory

/-- Factory's runtime as one number, first byte highest. -/
def factoryNat : Nat := 0x34603a575f3560e01c8063516517ab03603a57608060405260243610603a5760806030604682396004356030825ff58015603e575f5260205ff35b5f5ffd5b3d5f5f3e3d5ffd34600d57601f8060115f395ff35b5f5ffd34601b575f3560e01c806378710d3703601b5760075f5260205ff35b5f5ffd

/-- Factory's runtime as EthLib runs it. -/
def factoryCode : ByteArray := NatCode.ofNat factoryNat 118

theorem factoryCode_bytes : factoryCode.data.toList.map UInt8.toNat = factoryRuntime2 := by
  decide +kernel

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.factoryCode_bytes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms factoryCode_bytes

/-- make's selector `0x516517ab` as a word. -/
def selWord : U256 := 1365579691#256

/-- Memory after the free-memory-pointer store. -/
def mem1 : ByteArray := memoryWrite (memoryExtend ByteArray.empty 96) 64 (wordBytes 128#256)

/-- Memory at CREATE2: Child's init code copied to 128..176. -/
def memAtCreate : ByteArray :=
  memoryWrite (memoryExtend mem1 96) 128 ⟨(bufferRead factoryCode 70 48).toArray⟩

/-- Child's init code as bytes. -/
def childCode : ByteArray := ⟨(childInit.map Nat.toUInt8).toArray⟩

theorem memAtCreate_size : memAtCreate.size = 192 := by decide +kernel

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.memAtCreate_size' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms memAtCreate_size

theorem memAtCreate_child : memoryReadBytes memAtCreate 128 48 = childCode := by decide +kernel

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.memAtCreate_child' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms memAtCreate_child

/-- One step of Factory's code: PUSH0 by its rule, else EthLib's `evm_step`. -/
macro "f_step" : tactic => `(tactic| first
  | (refine' Triple.seq (push0 (by decide) ?lt ?op ?gas ?room) ?next
     case lt => evm_code [factoryCode, factoryNat]
     case op => evm_code [factoryCode, factoryNat]
     case gas => evm_gas
     case room => evm_room
     all_goals evm_tidy)
  | evm_step [factoryCode, factoryNat])

/-- **Factory reaches its CREATE2.** -/
theorem reaches_create2 (msg : Message .fusaka) (hv : msg.value = 0)
    (hsel : bytesToNat (bufferRead msg.data 0 4) = 0x516517ab)
    (hsize : 36 ≤ msg.data.size) (hsz : msg.data.size < 2 ^ 256) {g : Nat} (hg : 131 ≤ g)
    (st : State.TransactionState) (ss : Substate) :
    Hoare .fusaka (At factoryCode msg 0 [] .empty g st ss .empty)
      (At factoryCode msg 46 [0, 128#256, 48#256, loadWord msg.data 4 32, 128#256, selWord]
        memAtCreate (g - 131) st ss .empty) := by
  have hf : Fork.shapella ≤ Fork.fusaka := by decide
  have hshr : bitwiseShr (224#256) (loadWord msg.data 0 32) = 1365579691#256 := by
    have := bitwiseShr_loadWord_zero msg.data 4 (by decide) (by decide)
    rw [show BitVec.ofNat 256 (8 * (32 - 4)) = 224#256 from rfl, hsel] at this
    exact this
  have hlt : lessThan (BitVec.ofNat 256 msg.data.size) 36#256 = 0 := by
    unfold lessThan
    rw [ite_eq_right_iff]
    intro h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz] at h
    simp at h
    omega
  f_step; f_step; f_step; f_step; f_step; f_step; f_step
  rw [hshr]
  f_step; f_step; f_step; f_step; f_step; f_step
  f_step
  have hext1 : extendMemory ByteArray.empty.size [(64#256, (32 : U256))] = ⟨9, 96⟩ := by decide
  refine' Triple.seq (mstore ?lt ?op ?gas) ?_
  case lt => evm_code [factoryCode, factoryNat]
  case op => evm_code [factoryCode, factoryNat]
  case gas => rw [hext1]; show 3 + 9 ≤ g - 54; omega
  simp only [hext1, Nat.sub_sub, Nat.reduceAdd, BitVec.reduceToNat]
  f_step; f_step; f_step
  rw [hlt]
  f_step; f_step; f_step; f_step; f_step
  f_step
  have hext2 : extendMemory mem1.size [(128#256, 48#256)] = ⟨9, 96⟩ := by decide +kernel
  have hwc : wordCount (48#256).toNat = 2 := by decide
  have hwc' : wordCount 48 = 2 := by decide
  refine' Triple.seq (codecopy (memory := mem1) ?lt ?op ?gas) ?_
  case lt => evm_code [factoryCode, factoryNat]
  case op => evm_code [factoryCode, factoryNat]
  case gas => rw [hext2, hwc]; show 3 + 3 * 2 + 9 ≤ g - 99; omega
  simp only [hext2, BitVec.reduceToNat, hwc', Nat.sub_sub, Nat.reduceAdd, Nat.reduceMul]
  f_step; f_step; f_step; f_step; f_step
  exact Triple.of_imp fun _ h => h

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.reaches_create2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reaches_create2

/-- CREATE2's price here: 32000, the hash and the init code's words, no growth of memory. -/
theorem create2_cost : createBaseCost .fusaka + OPCODE_KECCAK256_PER_WORD * wordCount (48#256).toNat +
    (if Fork.fusaka ≥ .shapella then initCodeCost (48#256).toNat else 0) +
    (extendMemory memAtCreate.size [(128#256, 48#256)]).cost = 32016 := by
  rw [memAtCreate_size]; decide

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.create2_cost' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms create2_cost

theorem create2_expand : (extendMemory memAtCreate.size [(128#256, 48#256)]).expandBy = 0 := by
  rw [memAtCreate_size]; decide

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.create2_expand' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms create2_expand

theorem create2_read : memoryReadBytes (memoryExtend memAtCreate
    (extendMemory memAtCreate.size [(128#256, 48#256)]).expandBy) (128#256).toNat (48#256).toNat =
    childCode := by
  rw [create2_expand, memoryExtend_zero]
  exact memAtCreate_child

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.create2_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms create2_read

/-- The word CREATE2 pushes: the address when the child frame ends with no error, else 0. -/
def createdWord (address : Address) (child : Evm .fusaka Nat) : U256 :=
  if child.error.isNone then address.toU256 else 0

/-- The return data after CREATE2: none on success, else the child's output. -/
def childData (child : Evm .fusaka Nat) : ByteArray :=
  if child.error.isNone then .empty else child.output

/-- What the CREATE2 step sends and what the creator holds once it resumes. -/
def Sent (msg : Message .fusaka) (st : State.TransactionState) (ss : Substate) (salt : U256) (g : Nat)
    (caller : Evm .fusaka Nat) (cmsg : Message .fusaka) (child : Evm .fusaka Nat) : Prop :=
  child.gas ≤ cmsg.gas ∧
  ((st.recordAccountRead msg.currentTarget).recordAccountRead
    (create2Address msg.currentTarget salt childCode)).incrementNonce .fusaka msg.currentTarget =
      .ok caller.state ∧
  caller.substate = { ss with accessedAddresses :=
    ss.accessedAddresses.insert (create2Address msg.currentTarget salt childCode) } ∧
  cmsg.gas = createMessageGas .fusaka (g - 32016) ∧ cmsg.caller = msg.currentTarget ∧
  cmsg.target = none ∧ cmsg.currentTarget = create2Address msg.currentTarget salt childCode ∧
  cmsg.codeAddress = none ∧ cmsg.code = childCode ∧ cmsg.data = .empty ∧ cmsg.value = 0 ∧
  cmsg.depth = msg.depth + 1 ∧ cmsg.isStatic = false

/-- **Factory's CREATE2** sends Child's init code at the EIP-1014 address of the salt, with value 0,
and resumes at byte 47 with the created word on its stack. -/
theorem create2_step {callee : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop}
    (msg : Message .fusaka) {salt : U256} {rest : List U256} {g : Nat}
    {st : State.TransactionState} {ss : Substate} {rd : ByteArray}
    (hstatic : msg.isStatic = false)
    (hnonce : (st.getAccount msg.currentTarget).nonce ≠ MAX_NONCE)
    (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hdeploy : st.accountDeployable (create2Address msg.currentTarget salt childCode) = true)
    (hg : 32016 ≤ g) :
    HoareUnder .fusaka callee
      (At factoryCode msg 46 (0 :: 128#256 :: 48#256 :: salt :: rest) memAtCreate g st ss rd)
      fun after => ∃ caller cmsg child, callee caller cmsg child ∧
        Sent msg st ss salt g caller cmsg child ∧
        At factoryCode msg 47
          (createdWord (create2Address msg.currentTarget salt childCode) child :: rest)
          memAtCreate (g - 32016 - createMessageGas .fusaka (g - 32016) + child.gas)
          (incorporateChild .fusaka caller child).state
          (incorporateChild .fusaka caller child).substate (childData child) after := by
  have H := create2With (callee := callee) (code := factoryCode) (message := msg) (pc := 46)
    (memory := memAtCreate) (gas := g) (state := st) (substate := ss) (returnData := rd)
    (value := 0) (start := 128#256) (size := 48#256) (salt := salt) (rest := rest)
    (address := create2Address msg.currentTarget salt childCode)
    (by decide) (by decide)
    (by evm_code [factoryCode, factoryNat]) (by evm_code [factoryCode, factoryNat])
    hstatic (fun _ => by decide) (by simp [BitVec.le_def]) hnonce hdepth
    (by rw [create2_read]; rfl) hdeploy (by rw [create2_cost]; exact hg)
  rw [create2_cost, create2_read, create2_expand, memoryExtend_zero] at H
  refine HoareUnder.consequence H (fun _ h => h) ?_
  rintro e ⟨caller, cmsg, child, hc, hgas, hst, hss, hmg, h1, h2, h3, h4, h5, h6, h7, h8, h9, hat⟩
  exact ⟨caller, cmsg, child, hc, ⟨hgas, hst, hss, hmg, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hat⟩


/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.create2_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms create2_step

/-! ## After CREATE2 -/

/-- The frame stopped with no error and output `out`, keeping the state and substate. -/
def ReturnedWith (out : ByteArray) (st : State.TransactionState) (ss : Substate)
    (e : Evm .fusaka Nat) : Prop :=
  e.running = false ∧ e.error = none ∧ e.output = out ∧ e.state = st ∧ e.substate = ss

/-- The frame stopped with the revert error and output `out`, keeping the state and substate. -/
def RevertedWith (out : ByteArray) (st : State.TransactionState) (ss : Substate)
    (e : Evm .fusaka Nat) : Prop :=
  e.running = false ∧ e.error = some .revert ∧ e.output = out ∧ e.state = st ∧ e.substate = ss

/-- **A nonzero created word is returned** as the 32-byte word, for 29 gas. -/
theorem tail_return {msg : Message .fusaka} {w : U256} {M : ByteArray} {g : Nat}
    {st : State.TransactionState} {ss : Substate} {rd : ByteArray}
    (hw : w ≠ 0) (hM : M.size = 192) (hg : 29 ≤ g) :
    Spec .fusaka (At factoryCode msg 47 [w, 128#256, selWord] M g st ss rd)
      (ReturnedWith (wordBytes w) st ss) := by
  have hf : Fork.shapella ≤ Fork.fusaka := by decide
  have hz : isZero w = 0 := by unfold isZero; exact ite_eq_right_iff.mpr fun h => absurd h hw
  unfold Spec
  f_step; f_step; f_step; f_step; f_step
  have hext : extendMemory M.size [((0 : U256), (32 : U256))] = ⟨0, 0⟩ := by rw [hM]; decide
  refine' Triple.seq (mstore ?lt ?op ?gas) ?_
  case lt => evm_code [factoryCode, factoryNat]
  case op => evm_code [factoryCode, factoryNat]
  case gas => rw [hext]; show 3 + 0 ≤ g - 21; omega
  simp only [hext, memoryExtend_zero, Nat.sub_sub, Nat.reduceAdd, BitVec.reduceToNat]
  f_step; f_step
  have hsz : (memoryWrite M 0 (wordBytes w)).size = 192 := by
    rw [size_memoryWrite (by rw [size_wordBytes, hM]; omega), hM]
  have hext' : extendMemory (memoryWrite M 0 (wordBytes w)).size [((0 : U256), 32#256)] = ⟨0, 0⟩ := by
    rw [hsz]; decide
  refine Spec.consequence (Logic.«return» ?lt ?op ?gas) (fun _ h => h) ?_
  case lt => evm_code [factoryCode, factoryNat]
  case op => evm_code [factoryCode, factoryNat]
  case gas => rw [hext']; exact Nat.zero_le _
  rintro e ⟨hr, herr, hout, -, hs, hss⟩
  refine ⟨hr, herr, ?_, hs, hss⟩
  rw [hout, hext', memoryExtend_zero]
  have := memoryReadBytes_memoryWrite (memory := M) (start := 0) (value := wordBytes w)
    (by rw [size_wordBytes, hM]; omega)
  rw [size_wordBytes] at this
  exact this

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.tail_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tail_return

/-- **A zero created word jumps to the bubbling path**: RETURNDATASIZE, then the operands of
RETURNDATACOPY, for 26 gas. -/
theorem tail_zero {msg : Message .fusaka} {M : ByteArray} {g : Nat}
    {st : State.TransactionState} {ss : Substate} {rd : ByteArray} (hg : 26 ≤ g) :
    Hoare .fusaka (At factoryCode msg 47 [0, 128#256, selWord] M g st ss rd)
      (At factoryCode msg 66 [0, 0, BitVec.ofNat 256 rd.size, 0, 128#256, selWord] M (g - 26)
        st ss rd) := by
  have hf : Fork.shapella ≤ Fork.fusaka := by decide
  f_step; f_step; f_step; f_step; f_step
  refine' Triple.seq (returndatasize (by decide) ?lt ?op ?gas ?room) ?_
  case lt => evm_code [factoryCode, factoryNat]
  case op => evm_code [factoryCode, factoryNat]
  case gas => evm_gas
  case room => evm_room
  simp only [Nat.sub_sub, Nat.reduceAdd]
  f_step; f_step
  exact Triple.of_imp fun _ h => h


/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.tail_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tail_zero

/-- RETURNDATACOPY of the whole return data to 0 grows memory to hold it, so the REVERT that reads
it back pays nothing more and reads the copied bytes. -/
theorem copy_mem {M rd : ByteArray} (hmod : M.size % 32 = 0) :
    extendMemory (memoryWrite (memoryExtend M
        (extendMemory M.size [((0 : U256), BitVec.ofNat 256 rd.size)]).expandBy) 0
        (memoryReadBytes rd 0 (BitVec.ofNat 256 rd.size).toNat)).size
        [((0 : U256), BitVec.ofNat 256 rd.size)] = ⟨0, 0⟩ ∧
    memoryReadBytes (memoryWrite (memoryExtend M
        (extendMemory M.size [((0 : U256), BitVec.ofNat 256 rd.size)]).expandBy) 0
        (memoryReadBytes rd 0 (BitVec.ofNat 256 rd.size).toNat)) 0 (BitVec.ofNat 256 rd.size).toNat =
      memoryReadBytes rd 0 (BitVec.ofNat 256 rd.size).toNat := by
  generalize hs : BitVec.ofNat 256 rd.size = s
  have hk : s.toNat ≤ rd.size := by rw [← hs, BitVec.toNat_ofNat]; exact Nat.mod_le _ _
  have hv : (memoryReadBytes rd 0 s.toNat).size = s.toNat := size_memoryReadBytes (by omega)
  by_cases hz : s = 0
  · subst hz
    simp [extendMemory, memoryReadBytes]
  · have hle := le_ceil32_add_expandBy M.size [((0 : U256), s)] ((0 : U256), s) (by simp) hz
    rw [ceil32_of_mod hmod] at hle
    have h0 : (0 : U256).toNat = 0 := rfl
    simp only [h0, Nat.zero_add] at hle
    have hfit : 0 + (memoryReadBytes rd 0 s.toNat).size ≤
        (memoryExtend M (extendMemory M.size [((0 : U256), s)]).expandBy).size := by
      rw [hv, size_memoryExtend]; omega
    have hsz := size_memoryWrite hfit
    constructor
    · apply extendMemory_of_le
      rw [hsz, size_memoryExtend, h0, Nat.zero_add]
      exact hle
    · have := memoryReadBytes_memoryWrite hfit
      rw [hv] at this
      exact this

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.copy_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms copy_mem

/-- **The bubbling path reverts with the return data**: RETURNDATACOPY of all of it to 0, then
REVERT of those bytes. A return data of `2 ^ 256` bytes or more would be read modulo `2 ^ 256`, as
RETURNDATASIZE pushes its size as a word (`bubble_data` removes that case). -/
theorem tail_copy {msg : Message .fusaka} {M : ByteArray} {g : Nat}
    {st : State.TransactionState} {ss : Substate} {rd : ByteArray} (hM : M.size = 192)
    (hg : 3 + 3 * wordCount (rd.size % 2 ^ 256) +
      (extendMemory 192 [((0 : U256), BitVec.ofNat 256 rd.size)]).cost + 4 ≤ g) :
    Spec .fusaka
      (At factoryCode msg 66 [0, 0, BitVec.ofNat 256 rd.size, 0, 128#256, selWord] M g st ss rd)
      (RevertedWith (memoryReadBytes rd 0 (rd.size % 2 ^ 256)) st ss) := by
  have hf : Fork.shapella ≤ Fork.fusaka := by decide
  have hk : (BitVec.ofNat 256 rd.size).toNat = rd.size % 2 ^ 256 := BitVec.toNat_ofNat _ _
  have h0 : (0 : U256).toNat = 0 := rfl
  obtain ⟨hext, hread⟩ := copy_mem (M := M) (rd := rd) (by rw [hM])
  unfold Spec
  refine' Triple.seq (returndatacopy (by decide) ?lt ?op ?fit ?gas) ?_
  case lt => evm_code [factoryCode, factoryNat]
  case op => evm_code [factoryCode, factoryNat]
  case fit => rw [hk, h0, Nat.zero_add]; exact Nat.mod_le _ _
  case gas => rw [hM, hk]; omega
  simp only [h0]
  generalize hM' : memoryWrite (memoryExtend M
    (extendMemory M.size [((0 : U256), BitVec.ofNat 256 rd.size)]).expandBy) 0
    (memoryReadBytes rd 0 (BitVec.ofNat 256 rd.size).toNat) = M' at hext hread ⊢
  refine' Triple.seq (returndatasize (by decide) ?lt ?op ?gas ?room) ?_
  case lt => evm_code [factoryCode, factoryNat]
  case op => evm_code [factoryCode, factoryNat]
  case gas => rw [hM, hk] at *; omega
  case room => evm_room
  simp only [Nat.reduceAdd, hk, hM]
  f_step
  refine Spec.consequence (revert (by decide) ?lt ?op ?gas) (fun _ h => h) ?_
  case lt => evm_code [factoryCode, factoryNat]
  case op => evm_code [factoryCode, factoryNat]
  case gas => rw [hext]; exact Nat.zero_le _
  rintro e ⟨hr, herr, hout, -, hs, hss⟩
  refine ⟨hr, herr, ?_, hs, hss⟩
  rw [hout, hext, memoryExtend_zero, h0, hread, hk]

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.tail_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tail_copy

/-- Return data below `2 ^ 256` bytes is read back whole. -/
theorem bubble_data {rd : ByteArray} (h : rd.size < 2 ^ 256) :
    memoryReadBytes rd 0 (rd.size % 2 ^ 256) = rd := by
  rw [Nat.mod_eq_of_lt h]
  exact memoryReadBytes_whole


/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.bubble_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bubble_data

/-! ## The whole run of make -/

/-- The gas the creator holds when it resumes at byte 47. -/
def gasAfter (g : Nat) (child : Evm .fusaka Nat) : Nat :=
  g - 131 - 32016 - createMessageGas .fusaka (g - 131 - 32016) + child.gas

/-- How a run of make ends: the CREATE2 sent Child's init code (`Sent`), and then either the created
word is nonzero and the frame returned it as 32 bytes, or it is zero and the frame stands at the
RETURNDATACOPY that bubbles the return data, from which `tail_copy` reverts with it. -/
def MakeEnd (callee : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop)
    (msg : Message .fusaka) (st : State.TransactionState) (ss : Substate) (g : Nat)
    (fin : Evm .fusaka Nat) : Prop :=
  ∃ caller cmsg child, callee caller cmsg child ∧
    Sent msg st ss (loadWord msg.data 4 32) (g - 131) caller cmsg child ∧
    ((createdWord (create2Address msg.currentTarget (loadWord msg.data 4 32) childCode) child ≠ 0 ∧
        ReturnedWith (wordBytes
          (createdWord (create2Address msg.currentTarget (loadWord msg.data 4 32) childCode) child))
          (incorporateChild .fusaka caller child).state
          (incorporateChild .fusaka caller child).substate fin) ∨
      (createdWord (create2Address msg.currentTarget (loadWord msg.data 4 32) childCode) child = 0 ∧
        At factoryCode msg 66
          [0, 0, BitVec.ofNat 256 (childData child).size, 0, 128#256, selWord] memAtCreate
          (gasAfter g child - 26) (incorporateChild .fusaka caller child).state
          (incorporateChild .fusaka caller child).substate (childData child) fin))

/-- After CREATE2 the creator keeps at least a 64th of the gas it had left. -/
theorem gasAfter_ge {g : Nat} (hg : 35000 ≤ g) (child : Evm .fusaka Nat) : 29 ≤ gasAfter g child := by
  unfold gasAfter
  rw [createMessageGas_of_tangerineWhistle (by decide)]
  omega

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.gasAfter_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms gasAfter_ge

/-- **make on the bytes.** A frame of Factory's runtime on a call with no value, the selector
`0x516517ab` and at least 36 bytes of call data, with 35000 gas, in a frame that may change state,
whose account's nonce is below the greatest and whose depth leaves room, with the EIP-1014 address of
Child's init code and the salt free: under every runner of messages, it sends one CREATE2 of
Child's init code with value 0 and the call data's word at 4 as the salt, and then returns the
32-byte created word when it is nonzero, or reaches the copy of the return data when it is zero. -/
theorem make_run (callee : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop)
    (msg : Message .fusaka) (hv : msg.value = 0)
    (hsel : bytesToNat (bufferRead msg.data 0 4) = 0x516517ab)
    (hsize : 36 ≤ msg.data.size) (hsz : msg.data.size < 2 ^ 256)
    (hstatic : msg.isStatic = false) {st : State.TransactionState}
    (hnonce : (st.getAccount msg.currentTarget).nonce ≠ MAX_NONCE)
    (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hdeploy : st.accountDeployable
      (create2Address msg.currentTarget (loadWord msg.data 4 32) childCode) = true)
    {g : Nat} (hg : 35000 ≤ g) (ss : Substate) :
    HoareUnder .fusaka callee (At factoryCode msg 0 [] .empty g st ss .empty)
      (MakeEnd callee msg st ss g) := by
  refine HoareUnder.seq (HoareUnder.of_hoare (reaches_create2 msg hv hsel hsize hsz (by omega) st ss)) ?_
  refine HoareUnder.seq (create2_step (callee := callee) msg (salt := loadWord msg.data 4 32)
    (rest := [128#256, selWord]) hstatic hnonce hdepth hdeploy (by omega)) ?_
  refine HoareUnder.of_exists (α := Evm .fusaka Nat × Message .fusaka × Evm .fusaka Nat)
    (R := fun x e => callee x.1 x.2.1 x.2.2 ∧ Sent msg st ss (loadWord msg.data 4 32) (g - 131) x.1 x.2.1 x.2.2 ∧
      At factoryCode msg 47
        (createdWord (create2Address msg.currentTarget (loadWord msg.data 4 32) childCode) x.2.2 ::
          [128#256, selWord])
        memAtCreate (gasAfter g x.2.2) (incorporateChild .fusaka x.1 x.2.2).state
        (incorporateChild .fusaka x.1 x.2.2).substate (childData x.2.2) e)
    (fun e ⟨c, m, ch, h⟩ => ⟨(c, m, ch), h⟩) ?_
  rintro ⟨caller, cmsg, child⟩
  apply HoareUnder.of_hoare
  rintro e ⟨hc, hs, hat⟩
  dsimp only at hc hs hat
  have hga := gasAfter_ge hg child
  by_cases hw : createdWord (create2Address msg.currentTarget (loadWord msg.data 4 32) childCode) child = 0
  · rw [hw] at hat
    obtain ⟨after, hr, hq⟩ := tail_zero (by omega) e hat
    exact ⟨after, hr, caller, cmsg, child, hc, hs, .inr ⟨hw, hq⟩⟩
  · obtain ⟨after, hr, -, hq⟩ := tail_return hw memAtCreate_size hga e hat
    exact ⟨after, hr, caller, cmsg, child, hc, hs, .inl ⟨hw, hq⟩⟩


/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.make_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_run

/-! ## The bubbling path out of gas -/

/-- The gas the bubbling path pays from byte 66: RETURNDATACOPY of the whole return data to 0 (3, 3 a
word and the growth of memory from 192 bytes), then RETURNDATASIZE and PUSH0 (2 each); the REVERT
reads back the copied bytes and pays nothing more. It is `tail_copy`'s hypothesis on the gas. -/
def bubbleCost (rd : ByteArray) : Nat :=
  3 + 3 * wordCount (rd.size % 2 ^ 256) +
    (extendMemory 192 [((0 : U256), BitVec.ofNat 256 rd.size)]).cost + 4

/-- A charge above the gas left fails out of gas. -/
theorem charge_short {gas amount : Nat} (h : gas < amount) :
    GasMeter.charge gas amount = .error .outOfGas := by
  simp only [GasMeter.charge, h, ↓reduceIte]

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.charge_short' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms charge_short

/-- An instruction that fails out of gas on every frame of the precondition halts the frame
exceptionally, out of gas, keeping its state and substate. -/
theorem fault_oog {code : ByteArray} {message : Message .fusaka} {pc : Nat} {stack : List U256}
    {memory : ByteArray} {gas : Nat} {state : State.TransactionState} {substate : Substate}
    {returnData : ByteArray} {byte : UInt8} {op : Op}
    {run : Evm .fusaka Nat → Except EvmError (Evm .fusaka Nat)}
    (hlt : pc < code.size) (hbyte : code[pc] = byte) (decoded : Op.ofByte .fusaka byte = some op)
    (hrun : instruction .fusaka op = some run)
    (h : ∀ evm, At code message pc stack memory gas state substate returnData evm →
      run evm = .error .outOfGas) :
    Spec .fusaka (At code message pc stack memory gas state substate returnData)
      (Faulted .outOfGas state substate) := by
  refine At.fault rfl fun evm hat => ?_
  obtain ⟨hcode, -, -, hpc, -⟩ := id hat
  subst hcode hpc
  rw [step_of_instruction hlt (by rw [hbyte]; exact decoded) hrun, h evm hat]
  rfl

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.fault_oog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fault_oog

/-- **RETURNDATACOPY out of gas**: below the price of the copy, the frame at byte 66 halts out of gas.
The range fits the return data, so the copy fails only on its gas. -/
theorem copy_oog {msg : Message .fusaka} {M : ByteArray} {g : Nat}
    {st : State.TransactionState} {ss : Substate} {rd : ByteArray} (hM : M.size = 192)
    (hg : g < 3 + 3 * wordCount (rd.size % 2 ^ 256) +
      (extendMemory 192 [((0 : U256), BitVec.ofNat 256 rd.size)]).cost) :
    Spec .fusaka
      (At factoryCode msg 66 [0, 0, BitVec.ofNat 256 rd.size, 0, 128#256, selWord] M g st ss rd)
      (Faulted .outOfGas st ss) := by
  have hk : (BitVec.ofNat 256 rd.size).toNat = rd.size % 2 ^ 256 := BitVec.toNat_ofNat _ _
  have h0 : (0 : U256).toNat = 0 := rfl
  refine fault_oog (byte := 0x3e) ?lt ?op (ofByte_of_decode (op := .returndatacopy) rfl (by decide))
    instruction_returndatacopy ?run
  case lt => evm_code [factoryCode, factoryNat]
  case op => evm_code [factoryCode, factoryNat]
  case run =>
    rintro evm ⟨-, -, -, -, hst, hmem, hgas, -, -, -, -, -, hrd⟩
    rw [returndatacopyStep_cons hst (by rw [hrd, hk, h0, Nat.zero_add]; exact Nat.mod_le _ _)]
    dsimp only
    rw [charge_short]
    · rfl
    · rw [hgas, hmem, hM, hk]
      exact hg

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.copy_oog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms copy_oog

/-- **RETURNDATASIZE out of gas**: with less than 2 gas, the frame at byte 67 halts out of gas. -/
theorem size_oog {msg : Message .fusaka} {s : List U256} {M : ByteArray} {g : Nat}
    {st : State.TransactionState} {ss : Substate} {rd : ByteArray} (hs : s.length < STACK_LIMIT)
    (hg : g < 2) :
    Spec .fusaka (At factoryCode msg 67 s M g st ss rd) (Faulted .outOfGas st ss) := by
  refine fault_oog (byte := 0x3d) ?lt ?op (ofByte_of_decode (op := .returndatasize) rfl (by decide))
    (run := readFrame OPCODE_RETURNDATASIZE fun evm => BitVec.ofNat 256 evm.returnData.size) rfl ?run
  case lt => evm_code [factoryCode, factoryNat]
  case op => evm_code [factoryCode, factoryNat]
  case run =>
    rintro evm ⟨-, -, -, -, hst, -, hgas, -⟩
    rw [readFrame_of_length_lt (by rw [hst]; exact hs), charge_short]
    · rfl
    · rw [hgas]
      exact hg

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.size_oog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms size_oog

/-- **PUSH0 out of gas**: with less than 2 gas, the frame at byte 68 halts out of gas. -/
theorem push0_oog {msg : Message .fusaka} {s : List U256} {M : ByteArray} {g : Nat}
    {st : State.TransactionState} {ss : Substate} {rd : ByteArray} (hs : s.length < STACK_LIMIT)
    (hg : g < 2) :
    Spec .fusaka (At factoryCode msg 68 s M g st ss rd) (Faulted .outOfGas st ss) := by
  refine fault_oog (byte := 0x5f) ?lt ?op (ofByte_of_decode (op := .push 0) rfl (by decide))
    (instruction_push 0) ?run
  case lt => evm_code [factoryCode, factoryNat]
  case op => evm_code [factoryCode, factoryNat]
  case run =>
    rintro evm ⟨-, -, -, -, hst, -, hgas, -⟩
    rw [pushN_of_length_lt (by rw [hst]; exact hs)]
    simp only [Fin.val_zero, ↓reduceIte]
    rw [charge_short]
    · rfl
    · rw [hgas]
      exact hg

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.push0_oog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms push0_oog

/-- How the bubbling path from byte 66 ends with `g` gas: with at least `bubbleCost rd`, it reverts
with the return data; below it, the frame halts exceptionally out of gas, with no output and no gas,
keeping the state and substate it had (no write and no log since byte 66). -/
def BubbleEnd (rd : ByteArray) (g : Nat) (st : State.TransactionState) (ss : Substate)
    (e : Evm .fusaka Nat) : Prop :=
  (bubbleCost rd ≤ g ∧ RevertedWith (memoryReadBytes rd 0 (rd.size % 2 ^ 256)) st ss e) ∨
    (g < bubbleCost rd ∧ Faulted .outOfGas st ss e)

/-- **The bubbling path with any gas**: it reverts with the return data when the gas pays
`bubbleCost`, and otherwise halts out of gas at RETURNDATACOPY, RETURNDATASIZE or PUSH0 (REVERT
pays nothing, as the copy grew memory). -/
theorem tail_bubble {msg : Message .fusaka} {M : ByteArray} {g : Nat}
    {st : State.TransactionState} {ss : Substate} {rd : ByteArray} (hM : M.size = 192) :
    Spec .fusaka
      (At factoryCode msg 66 [0, 0, BitVec.ofNat 256 rd.size, 0, 128#256, selWord] M g st ss rd)
      (BubbleEnd rd g st ss) := by
  have hf : Fork.shapella ≤ Fork.fusaka := by decide
  have hk : (BitVec.ofNat 256 rd.size).toNat = rd.size % 2 ^ 256 := BitVec.toNat_ofNat _ _
  have h0 : (0 : U256).toNat = 0 := rfl
  by_cases hb : bubbleCost rd ≤ g
  · exact Spec.consequence (tail_copy hM hb) (fun _ h => h) fun _ h => .inl ⟨hb, h⟩
  have hb' : g < bubbleCost rd := Nat.lt_of_not_le hb
  refine Spec.consequence ?_ (fun _ h => h) fun _ h => .inr ⟨hb', h⟩
  have hC : 3 + 3 * wordCount (BitVec.ofNat 256 rd.size).toNat +
      (extendMemory M.size [((0 : U256), BitVec.ofNat 256 rd.size)]).cost =
      bubbleCost rd - 4 := by
    unfold bubbleCost
    rw [hk, hM]
    omega
  by_cases hc : g < bubbleCost rd - 4
  · refine copy_oog hM ?_
    unfold bubbleCost at hc
    omega
  refine Spec.seq (returndatacopy (by decide) ?lt ?op ?fit ?gas) ?_
  case lt => evm_code [factoryCode, factoryNat]
  case op => evm_code [factoryCode, factoryNat]
  case fit => rw [hk, h0, Nat.zero_add]; exact Nat.mod_le _ _
  case gas => rw [hC]; omega
  rw [hC]
  by_cases hd : g - (bubbleCost rd - 4) < 2
  · exact size_oog (by decide) hd
  refine Spec.seq (returndatasize (by decide) ?lt ?op ?gas ?room) ?_
  case lt => evm_code [factoryCode, factoryNat]
  case op => evm_code [factoryCode, factoryNat]
  case gas => omega
  case room => evm_room
  exact push0_oog (by simp only [List.length_cons, List.length_nil, Nat.reduceAdd]; decide)
    (by omega)

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.tail_bubble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tail_bubble

/-- How a run of make ends, for every gas from 35000 on: the CREATE2 sent Child's init code
(`Sent`), and then either the created word is nonzero and the frame returned it as 32 bytes, or it is
zero and the frame either reverted with the child's data (when the gas left at byte 66 pays
`bubbleCost`) or halted out of gas, keeping the state and substate it had after CREATE2. -/
def MakeEndAll (callee : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop)
    (msg : Message .fusaka) (st : State.TransactionState) (ss : Substate) (g : Nat)
    (fin : Evm .fusaka Nat) : Prop :=
  ∃ caller cmsg child, callee caller cmsg child ∧
    Sent msg st ss (loadWord msg.data 4 32) (g - 131) caller cmsg child ∧
    ((createdWord (create2Address msg.currentTarget (loadWord msg.data 4 32) childCode) child ≠ 0 ∧
        ReturnedWith (wordBytes
          (createdWord (create2Address msg.currentTarget (loadWord msg.data 4 32) childCode) child))
          (incorporateChild .fusaka caller child).state
          (incorporateChild .fusaka caller child).substate fin) ∨
      (createdWord (create2Address msg.currentTarget (loadWord msg.data 4 32) childCode) child = 0 ∧
        BubbleEnd (childData child) (gasAfter g child - 26)
          (incorporateChild .fusaka caller child).state
          (incorporateChild .fusaka caller child).substate fin))

/-- **make on the bytes, to its end with every gas.** Under `make_run`'s hypotheses and every runner of
messages, the frame sends one CREATE2 of Child's init code, then returns the nonzero created word,
or on a zero word reverts with the child's data or, when the gas left does not pay the copy, halts
out of gas with no output and no gas, keeping the state and substate it had after CREATE2. -/
theorem make_end_all (callee : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop)
    (msg : Message .fusaka) (hv : msg.value = 0)
    (hsel : bytesToNat (bufferRead msg.data 0 4) = 0x516517ab)
    (hsize : 36 ≤ msg.data.size) (hsz : msg.data.size < 2 ^ 256)
    (hstatic : msg.isStatic = false) {st : State.TransactionState}
    (hnonce : (st.getAccount msg.currentTarget).nonce ≠ MAX_NONCE)
    (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hdeploy : st.accountDeployable
      (create2Address msg.currentTarget (loadWord msg.data 4 32) childCode) = true)
    {g : Nat} (hg : 35000 ≤ g) (ss : Substate) :
    HoareUnder .fusaka callee (At factoryCode msg 0 [] .empty g st ss .empty)
      (MakeEndAll callee msg st ss g) := by
  refine HoareUnder.seq (make_run callee msg hv hsel hsize hsz hstatic hnonce hdepth hdeploy hg ss)
    (HoareUnder.of_hoare ?_)
  rintro e ⟨caller, cmsg, child, hc, hs, ⟨hw, hq⟩ | ⟨hw, hat⟩⟩
  · exact ⟨e, .refl e, caller, cmsg, child, hc, hs, .inl ⟨hw, hq⟩⟩
  · obtain ⟨after, hr, -, hq⟩ := tail_bubble memAtCreate_size e hat
    exact ⟨after, hr, caller, cmsg, child, hc, hs, .inr ⟨hw, hq⟩⟩

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.make_end_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_end_all

/-! ## Non-vacuity -/

/-- A block for the examples. -/
def exBlock : BlockEnvironment .fusaka :=
  { chainId := 1, coinbase := default, number := 1, gasLimit := 30000000, timestamp := 1,
    difficulty := 0, blockHashes := [], baseFeePerGas := fun _ => 0,
    prevRandao := fun _ => default, excessBlobGas := fun _ => 0,
    parentBeaconBlockRoot := fun _ => default, slotNumber := fun _ => 0 }

/-- A transaction for the examples. -/
def exTx : TransactionEnvironment .fusaka :=
  { origin := default, gasPrice := 0, blobVersionedHashes := fun _ => [] }

/-- A call of `make(salt)` to Factory: selector `0x516517ab`, the salt word, no value, 35000 gas. -/
def exMsg (salt : U256) : Message .fusaka where
  blockEnv := exBlock
  txEnv := exTx
  caller := default
  target := some default
  currentTarget := default
  gas := 35000
  value := 0
  data := ⟨#[0x51, 0x65, 0x17, 0xab]⟩ ++ wordBytes salt
  codeAddress := some default
  code := factoryCode
  depth := 0
  shouldTransferValue := false
  isStatic := false
  disablePrecompiles := false

/-- A transaction state with no account. -/
def emptyTx : State.TransactionState := .ofBlock ⟨⟨∅, ∅, ∅⟩, ∅, ∅, ∅, ∅⟩

theorem exMsg_size (salt : U256) : (exMsg salt).data.size = 36 := by
  simp [exMsg, ByteArray.size_append, size_wordBytes]; rfl

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.exMsg_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exMsg_size

theorem exMsg_sel (salt : U256) : bytesToNat (bufferRead (exMsg salt).data 0 4) = 0x516517ab := by
  rw [show (exMsg salt).data = ⟨#[0x51, 0x65, 0x17, 0xab]⟩ ++ wordBytes salt from rfl,
    bufferRead_append_of_le _ _ (by decide)]
  decide

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.exMsg_sel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exMsg_sel

theorem exMsg_salt (salt : U256) : loadWord (exMsg salt).data 4 32 = salt :=
  loadWord_append_wordBytes ⟨#[0x51, 0x65, 0x17, 0xab]⟩ salt

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.exMsg_salt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exMsg_salt

theorem emptyTx_account (a : Address) : emptyTx.getAccount a = State.EMPTY_ACCOUNT := by
  simp [emptyTx, State.TransactionState.ofBlock, State.TransactionState.getAccount,
    State.TransactionState.getAccountOptional, State.State.getAccountOptional]

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.emptyTx_account' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms emptyTx_account

/-- The start frame of any message that runs Factory's runtime meets `make_run`'s precondition. -/
theorem at_start {m : Message .fusaka} (hc : m.code = factoryCode) (st : State.TransactionState)
    (ss : Substate) :
    At factoryCode m 0 [] .empty m.gas st ss .empty (startFrame m st ss m.gas) :=
  ⟨hc, by show validJumpDestinations m.code = _; rw [hc], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.at_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms at_start

theorem exMsg_code (salt : U256) : (exMsg salt).code = factoryCode := rfl

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.exMsg_code' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms exMsg_code

example (salt : U256) :
    At factoryCode (exMsg salt) 0 [] .empty (exMsg salt).gas emptyTx Substate.empty .empty
      (startFrame (exMsg salt) emptyTx Substate.empty (exMsg salt).gas) :=
  at_start (exMsg_code salt) emptyTx Substate.empty

/-- **Non-vacuity of `make_run`**: every hypothesis holds of the example call on a state with no
account, for every salt and every assumption on the runner. -/
example (salt : U256) (callee : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop) :
    HoareUnder .fusaka callee
      (At factoryCode (exMsg salt) 0 [] .empty 35000 emptyTx Substate.empty .empty)
      (MakeEnd callee (exMsg salt) emptyTx Substate.empty 35000) :=
  make_run callee (exMsg salt) rfl (exMsg_sel salt) (by rw [exMsg_size]) (by rw [exMsg_size]; decide)
    rfl (by rw [emptyTx_account]; decide) (by show 0 + 1 ≤ STACK_DEPTH_LIMIT; decide)
    (by unfold State.TransactionState.accountDeployable; rw [emptyTx_account]; simp [State.EMPTY_ACCOUNT])
    le_rfl Substate.empty

/-- Non-vacuity of the tails: memory at CREATE2 has their size. -/
example : Spec .fusaka (At factoryCode (exMsg 0) 47 [1, 128#256, selWord] memAtCreate 29 emptyTx
    Substate.empty .empty) (ReturnedWith (wordBytes 1) emptyTx Substate.empty) :=
  tail_return (by decide) memAtCreate_size le_rfl

example : Spec .fusaka (At factoryCode (exMsg 0) 66
    [0, 0, BitVec.ofNat 256 (ByteArray.empty).size, 0, 128#256, selWord] memAtCreate 7 emptyTx
    Substate.empty .empty)
    (RevertedWith (memoryReadBytes .empty 0 (ByteArray.empty.size % 2 ^ 256)) emptyTx Substate.empty) :=
  tail_copy memAtCreate_size (by decide)

/-- **Non-vacuity of `make_end_all`**: every hypothesis holds of the example call on a state with no
account, for every salt and every assumption on the runner. -/
example (salt : U256) (callee : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop) :
    HoareUnder .fusaka callee
      (At factoryCode (exMsg salt) 0 [] .empty 35000 emptyTx Substate.empty .empty)
      (MakeEndAll callee (exMsg salt) emptyTx Substate.empty 35000) :=
  make_end_all callee (exMsg salt) rfl (exMsg_sel salt) (by rw [exMsg_size])
    (by rw [exMsg_size]; decide) rfl (by rw [emptyTx_account]; decide)
    (by show 0 + 1 ≤ STACK_DEPTH_LIMIT; decide)
    (by unfold State.TransactionState.accountDeployable; rw [emptyTx_account]; simp [State.EMPTY_ACCOUNT])
    le_rfl Substate.empty

/-- The empty return data's bubbling path costs 7 gas. -/
theorem bubbleCost_empty : bubbleCost .empty = 7 := by decide

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateBytes.bubbleCost_empty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms bubbleCost_empty

/-- Non-vacuity of the out-of-gas branch: with 5 gas the empty return data's bubbling path halts out
of gas (at PUSH0), and `BubbleEnd` takes that branch. -/
example : Spec .fusaka (At factoryCode (exMsg 0) 66
    [0, 0, BitVec.ofNat 256 (ByteArray.empty).size, 0, 128#256, selWord] memAtCreate 5 emptyTx
    Substate.empty .empty) (BubbleEnd .empty 5 emptyTx Substate.empty) :=
  tail_bubble memAtCreate_size

example : Spec .fusaka (At factoryCode (exMsg 0) 66
    [0, 0, BitVec.ofNat 256 (ByteArray.empty).size, 0, 128#256, selWord] memAtCreate 2 emptyTx
    Substate.empty .empty) (Faulted .outOfGas emptyTx Substate.empty) :=
  copy_oog memAtCreate_size (by decide)

example : Spec .fusaka (At factoryCode (exMsg 0) 67 [0, 128#256, selWord] memAtCreate 1 emptyTx
    Substate.empty .empty) (Faulted .outOfGas emptyTx Substate.empty) :=
  size_oog (by decide) (by decide)

example : Spec .fusaka (At factoryCode (exMsg 0) 68 [0, 0, 128#256, selWord] memAtCreate 1 emptyTx
    Substate.empty .empty) (Faulted .outOfGas emptyTx Substate.empty) :=
  push0_oog (by decide) (by decide)

/-- The frames of the precondition at byte 66 exist: the frame of the example call moved there. -/
example : ∃ e, At factoryCode (exMsg 0) 66
    [0, 0, BitVec.ofNat 256 (ByteArray.empty).size, 0, 128#256, selWord] memAtCreate 5 emptyTx
    Substate.empty .empty e :=
  ⟨{ startFrame (exMsg 0) emptyTx Substate.empty 5 with
      pc := 66, stack := ⟨[0, 0, BitVec.ofNat 256 (ByteArray.empty).size, 0, 128#256, selWord],
        by decide⟩, memory := memAtCreate },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end SolidCore.Refinement.Solar.AssembleTraceCreateBytes
