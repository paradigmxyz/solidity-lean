import SolidCore.Refinement.Solar.AssembleTraceCreateBytes
import SolidCore.Refinement.Solar.AssembleTraceCreateCompose
import SolidCore.Refinement.Wide.Source
import EthLib.Base.Proofs.BigEndian

/-!
# Factory.make: bytes against MIR, and source = MIR = bytes

Closes the link between the EthLib run of Factory's runtime (`AssembleTraceCreateBytes`) and the MIR
run of its lowered module (`AssembleTraceCreateMir2.stage0`), and composes it with
`AssembleTraceCreateCompose.make_source_mir`.

* `make_halts`: `make_run` followed by `tail_copy`: under an assumption on the runner that gives the
  bubbling path its gas (`CopyGas`), the run halts in a frame that returned the nonzero created
  word or reverted with the bubbled return data (`MakeHalt`); `frame_obs`: such a frame shows
  `bytesObs`.
* (1) `BytesAgree o call msg child`: the MIR oracle's address word is `createdWord` of the run's
  CREATE2, and when that is zero its return data after the creation is the bubbled data (the child's
  `childData`, read as `tail_copy` reads it; `bubbled_eq`: the same below `2 ^ 256` bytes).
  `make_mir_bytes`: with `SameCall` and the bytes file's hypotheses, the MIR run's success and output
  are `bytesObs`; `make_mir_frame`: those of the halted frame.
* (2) `bytesOracle_agree`: every run has an agreeing oracle, which also reads the second runtime as
  its code (`bytesOracle_code`), so `BytesAgree` is a consequence of the run.
* (3) `SourceAgree resp msg child`: a creation answer agrees with the run. `make_source_bytes`,
  `make_source_frame`: SolidCore's call of `make(w)` under a strategy whose answer agrees shows the
  bytes run's success and data. `σOf_agree`: every run has such a strategy.
* `make_end`: all of it for every run from byte 0: source = MIR = bytes on the frame the run halts in.
* `make_end_bound`: the same, bound to one call (the same calldata, value and salt on all three
  layers), with the same creation request (`SameCreate`) and the same storage (`bytesStore`), and the
  rollback of a failed creation (`post_rollback`, `mir_rollback`).

Not covered: the bubbling path's out-of-gas halts (`CopyGas` is a hypothesis), and what
`AssembleTraceCreateBytes.make_run` leaves out (reverts at 0x3a, CREATE2 steps that send no message).
-/

namespace SolidCore.Refinement.Solar.AssembleTraceCreateEnd

open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic GasCosts
open SolidCore.Refinement.Evm SolidCore.Refinement.Evm.Logic
open SolidCore.Refinement.Solar.AssembleTraceCreateBytes
open SolidCore.Solidity.Source (byteArrayToBytes bytesToByteArray u256ToWord)
open SolidCore.Refinement.Solar.AssembleTraceCreateMir (addrOf worldAfter s4)
open SolidCore.Refinement.Solar.AssembleTraceCreateAgree (MakeAgree)

/-! ## How the bytes run of make ends -/

/-- The address make's CREATE2 of Child takes on the bytes: EIP-1014, with the call data's word at
4 as the salt. -/
def made (msg : Message .fusaka) : Address :=
  create2Address msg.currentTarget (loadWord msg.data 4 32) childCode

/-- The data the bubbling path reverts with, as `tail_copy` states it. -/
def bubbled (child : Evm .fusaka Nat) : ByteArray :=
  memoryReadBytes (childData child) 0 ((childData child).size % 2 ^ 256)

/-- Below `2 ^ 256` bytes the bubbled data is the child's return data. -/
theorem bubbled_eq {child : Evm .fusaka Nat} (h : (childData child).size < 2 ^ 256) :
    bubbled child = childData child :=
  bubble_data h

/-- What the bytes run of make shows: success and the returned bytes, the created word's 32 bytes
when it is nonzero, else failure and the bubbled return data. -/
def bytesObs (msg : Message .fusaka) (child : Evm .fusaka Nat) : Bool × List Nat :=
  if createdWord (made msg) child = 0 then (false, byteArrayToBytes (bubbled child))
  else (true, byteArrayToBytes (wordBytes (createdWord (made msg) child)))

/-- The frame a run of make halts in: it returned the nonzero created word (`tail_return`) or
reverted with the bubbled data (`tail_copy`). -/
def MakeHalt (msg : Message .fusaka) (child fin : Evm .fusaka Nat) : Prop :=
  fin.running = false ∧
    ((createdWord (made msg) child ≠ 0 ∧ fin.error = none ∧
        fin.output = wordBytes (createdWord (made msg) child)) ∨
      (createdWord (made msg) child = 0 ∧ fin.error = some .revert ∧ fin.output = bubbled child))

/-- A halted frame of make shows `bytesObs`: success is the absence of an error. -/
theorem frame_obs {msg : Message .fusaka} {child fin : Evm .fusaka Nat} (h : MakeHalt msg child fin) :
    (fin.error.isNone, byteArrayToBytes fin.output) = bytesObs msg child := by
  obtain ⟨-, ⟨hw, he, ho⟩ | ⟨hw, he, ho⟩⟩ := h
  · simp only [bytesObs, hw, ↓reduceIte, he, ho]
    rfl
  · simp only [bytesObs, hw, ↓reduceIte, he, ho]
    rfl

/-- The gas the bubbling path needs after CREATE2 (`tail_copy`'s hypothesis). -/
def CopyGas (g : Nat) (child : Evm .fusaka Nat) : Prop :=
  3 + 3 * wordCount ((childData child).size % 2 ^ 256) +
      (extendMemory 192 [((0 : U256), BitVec.ofNat 256 (childData child).size)]).cost + 4 ≤
    gasAfter g child - 26

/-- **make on the bytes, to its end.** Under `make_run`'s hypotheses, and an assumption on the runner
that gives the bubbling path its gas when the created word is zero: the frame halts, after one
CREATE2 of Child (`Sent`), returning the nonzero created word or reverting with the bubbled data. -/
theorem make_halts (callee : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop)
    (msg : Message .fusaka) (hv : msg.value = 0)
    (hsel : bytesToNat (bufferRead msg.data 0 4) = 0x516517ab)
    (hsize : 36 ≤ msg.data.size) (hsz : msg.data.size < 2 ^ 256)
    (hstatic : msg.isStatic = false) {st : State.TransactionState}
    (hnonce : (st.getAccount msg.currentTarget).nonce ≠ MAX_NONCE)
    (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hdeploy : st.accountDeployable (made msg) = true)
    {g : Nat} (hg : 35000 ≤ g) (ss : Substate)
    (hcopy : ∀ caller cmsg child, callee caller cmsg child → createdWord (made msg) child = 0 →
      CopyGas g child) :
    SpecUnder .fusaka callee (At factoryCode msg 0 [] .empty g st ss .empty)
      (fun fin => ∃ caller cmsg child, callee caller cmsg child ∧
        Sent msg st ss (loadWord msg.data 4 32) (g - 131) caller cmsg child ∧
        MakeHalt msg child fin) := by
  refine HoareUnder.seq
    (make_run callee msg hv hsel hsize hsz hstatic hnonce hdepth hdeploy hg ss) ?_
  refine HoareUnder.of_exists (α := Evm .fusaka Nat × Message .fusaka × Evm .fusaka Nat)
    (R := fun x e => callee x.1 x.2.1 x.2.2 ∧
      Sent msg st ss (loadWord msg.data 4 32) (g - 131) x.1 x.2.1 x.2.2 ∧
      ((createdWord (made msg) x.2.2 ≠ 0 ∧
          ReturnedWith (wordBytes (createdWord (made msg) x.2.2))
            (incorporateChild .fusaka x.1 x.2.2).state
            (incorporateChild .fusaka x.1 x.2.2).substate e) ∨
        (createdWord (made msg) x.2.2 = 0 ∧
          At factoryCode msg 66
            [0, 0, BitVec.ofNat 256 (childData x.2.2).size, 0, 128#256, selWord] memAtCreate
            (gasAfter g x.2.2 - 26) (incorporateChild .fusaka x.1 x.2.2).state
            (incorporateChild .fusaka x.1 x.2.2).substate (childData x.2.2) e)))
    (fun e ⟨c, m, ch, h⟩ => ⟨(c, m, ch), h⟩) ?_
  rintro ⟨caller, cmsg, child⟩
  apply HoareUnder.of_hoare
  rintro e ⟨hc, hs, ⟨hw, hr⟩ | ⟨hw, hat⟩⟩
  · exact ⟨e, .refl e, hr.1, caller, cmsg, child, hc, hs, hr.1, .inl ⟨hw, hr.2.1, hr.2.2.1⟩⟩
  · obtain ⟨after, hreach, hrun, hrev⟩ :=
      tail_copy memAtCreate_size (hcopy caller cmsg child hc hw) e hat
    exact ⟨after, hreach, hrun, caller, cmsg, child, hc, hs, hrun, .inr ⟨hw, hrev.2.1, hrev.2.2.1⟩⟩

/-! ## (1) The MIR run against the bytes run -/

/-- A MIR oracle and one EthLib run of make (its message and CREATE2's child frame) agree on the
creation: the address word MIR binds is the word CREATE2 pushed, and when it is zero the oracle's
return data after the creation is the data the bytes revert with. -/
structure BytesAgree (o : SolarTV.Machine.Oracle) (call : SolarTV.Call) (msg : Message .fusaka)
    (child : Evm .fusaka Nat) : Prop where
  addr : addrOf o call = createdWord (made msg) child
  data : createdWord (made msg) child = 0 →
    (List.range (SolarTV.Machine.returndataSize o (worldAfter o call (s4 call))).toNat).map
      (fun i => (SolarTV.Machine.returndataByte o (worldAfter o call (s4 call)) i).toNat) =
      byteArrayToBytes (bubbled child)

/-- The MIR call and the EthLib message are the same call: the same call data and value. -/
structure SameCall (call : SolarTV.Call) (msg : Message .fusaka) : Prop where
  data : call.calldata = msg.data
  value : call.callvalue = msg.value.toNat

/-- The MIR dispatcher's selector fact, from the bytes run's. -/
theorem mir_sel {call : SolarTV.Call} {msg : Message .fusaka} (hcd : call.calldata = msg.data)
    (hsel : bytesToNat (bufferRead msg.data 0 4) = 0x516517ab) :
    SolarTV.MIR.Lowered.evalPure .shr [224, SolarTV.Machine.calldataWord call 0] =
      some 0x516517ab := by
  rw [SolidCore.Refinement.Generic.calldataWord_eq, hcd]
  show SolarTV.MIR.Lowered.evalPure .shr [224, loadWord msg.data 0 32] = _
  have := bitwiseShr_loadWord_zero msg.data 4 (by decide) (by decide)
  rw [show BitVec.ofNat 256 (8 * (32 - 4)) = 224#256 from rfl, hsel] at this
  simp only [SolarTV.MIR.Lowered.evalPure, SolarTV.EVM.step]
  simpa [EvmRules.Evm.shr, EthLib.Execution.Evm.bitwiseShr] using this

/-- The MIR size check's fact, from the bytes run's. -/
theorem mir_size {call : SolarTV.Call} (h1 : 36 ≤ call.calldata.size)
    (h2 : call.calldata.size < 2 ^ 256) :
    SolarTV.MIR.Lowered.evalPure .lt [BitVec.ofNat 256 call.calldata.size, 36] = some 0 := by
  simp only [SolarTV.MIR.Lowered.evalPure, SolarTV.EVM.step, EvmRules.Evm.lt]
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
  have h : ¬ call.calldata.size < (36 : BitVec 256).toNat := by
    show ¬ _ < 36
    omega
  simp only [decide_eq_false h, Bool.cond_false]

/-- MIR's 32 bytes of a word are EthLib's. -/
theorem memWordBytes (x : BitVec 256) :
    (SolarTV.Machine.Mem.wordBytes x).map BitVec.toNat = byteArrayToBytes (wordBytes x) := by
  have h := SolidCore.Refinement.Solar.AssembleTraceCreateAgree.wordBytes_toNat x.toNat x.isLt
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  rw [h, SolidCore.Refinement.Wide.wordToBytesBE_eq]
  simp only [byteArrayToBytes, SolidCore.Refinement.CallNode.toList_eq_data, wordBytes,
    U256.toBeBytes]

/-- The MIR run of make shows `bytesObs`, from the MIR side's facts on the call. -/
theorem mir_bytes_core {o : SolarTV.Machine.Oracle} {call : SolarTV.Call} {msg : Message .fusaka}
    {child : Evm .fusaka Nat} (hag : BytesAgree o call msg child) (hv : call.callvalue = 0)
    (hsel : SolarTV.MIR.Lowered.evalPure .shr [224, SolarTV.Machine.calldataWord call 0] =
      some 0x516517ab)
    (hsize : SolarTV.MIR.Lowered.evalPure .lt [BitVec.ofNat 256 call.calldata.size, 36] = some 0) :
    (SolarTV.MIR.Lowered.Module.run o AssembleTraceCreateMir2.stage0 call 7).map
        (fun r => ((SolarTV.Machine.observe call r.2 r.1).success,
          (SolarTV.Machine.observe call r.2 r.1).output)) =
      some (bytesObs msg child) := by
  rw [AssembleTraceCreateCompose.map_pair (AssembleTraceCreateCompose.make_success o call hv hsel hsize)
    (AssembleTraceCreateMir2.make_output o call hv hsel hsize)]
  by_cases hz : createdWord (made msg) child = 0
  · have h0 : addrOf o call = 0#256 := by rw [hag.addr, hz]; rfl
    simp only [h0, bytesObs, hz, ↓reduceIte, hag.data hz, ne_eq, not_true_eq_false, decide_false]
  · have hne : addrOf o call ≠ 0#256 := by rw [hag.addr]; exact hz
    simp only [hne, bytesObs, hz, ↓reduceIte]
    rw [decide_eq_true hne, memWordBytes, hag.addr]

/-- **(1) make, MIR against bytes.** For a MIR call that is the EthLib message's call, under the bytes
run's hypotheses on the message and an oracle that agrees with the run's CREATE2 (`BytesAgree`),
the MIR run of `stage0` shows the bytes run's success and returned or reverted bytes. -/
theorem make_mir_bytes {o : SolarTV.Machine.Oracle} {call : SolarTV.Call} {msg : Message .fusaka}
    {child : Evm .fusaka Nat} (hag : BytesAgree o call msg child) (hsame : SameCall call msg)
    (hv : msg.value = 0) (hsel : bytesToNat (bufferRead msg.data 0 4) = 0x516517ab)
    (hsize : 36 ≤ msg.data.size) (hsz : msg.data.size < 2 ^ 256) :
    (SolarTV.MIR.Lowered.Module.run o AssembleTraceCreateMir2.stage0 call 7).map
        (fun r => ((SolarTV.Machine.observe call r.2 r.1).success,
          (SolarTV.Machine.observe call r.2 r.1).output)) =
      some (bytesObs msg child) := by
  have hv' : call.callvalue = 0 := by rw [hsame.value, hv]; rfl
  refine mir_bytes_core hag hv' (mir_sel hsame.data hsel) (mir_size ?_ ?_)
  · rw [hsame.data]; exact hsize
  · rw [hsame.data]; exact hsz

/-- **(1), on the halted frame.** The MIR run shows what the frame the bytes run halts in shows. -/
theorem make_mir_frame {o : SolarTV.Machine.Oracle} {call : SolarTV.Call} {msg : Message .fusaka}
    {child fin : Evm .fusaka Nat} (hag : BytesAgree o call msg child) (hsame : SameCall call msg)
    (hv : msg.value = 0) (hsel : bytesToNat (bufferRead msg.data 0 4) = 0x516517ab)
    (hsize : 36 ≤ msg.data.size) (hsz : msg.data.size < 2 ^ 256) (hfin : MakeHalt msg child fin) :
    (SolarTV.MIR.Lowered.Module.run o AssembleTraceCreateMir2.stage0 call 7).map
        (fun r => ((SolarTV.Machine.observe call r.2 r.1).success,
          (SolarTV.Machine.observe call r.2 r.1).output)) =
      some (fin.error.isNone, byteArrayToBytes fin.output) := by
  rw [make_mir_bytes hag hsame hv hsel hsize hsz, frame_obs hfin]

/-! ## (2) Every bytes run has an oracle that agrees with it -/

/-- An oracle whose creations all give the word `w` and whose return data is `L`, in every world. -/
def rdOracle (L : List Nat) (w : U256) : SolarTV.Machine.Oracle :=
  { AssembleTraceCreateMir2.o0 with
    result := fun _ => w
    env := fun name _ args =>
      if name = "returndatasize" then BitVec.ofNat 256 L.length
      else if name = "returndata" then
        match args with
        | [i] => BitVec.ofNat 256 (L.getD i.toNat 0)
        | _ => 0
      else 0 }

/-- The oracle of a bytes run: CREATE2's word as the creation's result, the bubbled data as the
return data, and the second runtime as its code. -/
def bytesOracle (msg : Message .fusaka) (child : Evm .fusaka Nat) : SolarTV.Machine.Oracle :=
  AssembleCodeCopy.codeOracle AssembleTraceCreateMir2.factoryCode2
    (rdOracle (byteArrayToBytes (bubbled child)) (createdWord (made msg) child))

/-- The oracle of a bytes run reads the second runtime as its code. -/
theorem bytesOracle_code (msg : Message .fusaka) (child : Evm .fusaka Nat) :
    AssembleCodeCopy.CodeOk (bytesOracle msg child) AssembleTraceCreateMir2.factoryCode2 :=
  AssembleCodeCopy.codeOracle_ok _ _

/-- The word CREATE2 pushes fits in 160 bits. -/
theorem createdWord_lt (a : Address) (child : Evm .fusaka Nat) :
    (createdWord a child).toNat < 2 ^ 160 := by
  unfold createdWord
  split
  · have h := bytesToNat_lt a.toList
    rw [Vector.length_toList] at h
    rw [Address.toU256, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h
  · simp

/-- The bytes of a byte array, as numbers, are below 256. -/
theorem bytes_lt (b : ByteArray) : ∀ x ∈ byteArrayToBytes b, x < 256 := by
  intro x hx
  simp only [byteArrayToBytes, List.mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact y.toNat_lt

/-- The bubbled data has fewer than `2 ^ 256` bytes. -/
theorem bubbled_len (child : Evm .fusaka Nat) : (byteArrayToBytes (bubbled child)).length < 2 ^ 256 := by
  rw [byteArrayToBytes, List.length_map, SolidCore.Refinement.CallNode.toList_eq_data,
    Array.length_toList]
  show (bubbled child).size < _
  rw [bubbled, size_memoryReadBytes (by rw [Nat.zero_add]; exact Nat.mod_le _ _)]
  exact Nat.mod_lt _ (by decide)

/-- The return data an oracle reads back from a list of bytes is the list. -/
theorem rd_list (L : List Nat) (hL : ∀ x ∈ L, x < 256) (hlen : L.length < 2 ^ 256) :
    (List.range (BitVec.ofNat 256 L.length).toNat).map
      (fun i => ((BitVec.ofNat 256 (L.getD (BitVec.ofNat 256 i).toNat 0)).setWidth 8).toNat) = L := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < 2 ^ 256 := by omega
    have hx := hL _ (List.getElem_mem h2)
    have hg : L.getD i 0 = L[i] := by simp [h2]
    simp only [List.getElem_map, List.getElem_range, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hi, hg]
    rw [Nat.mod_eq_of_lt (by omega : L[i] < 2 ^ 256), Nat.mod_eq_of_lt (by omega : L[i] < 2 ^ 8)]

/-- **(2) Every bytes run has an agreeing oracle.** For every message and child frame of CREATE2,
`bytesOracle` agrees with them on every MIR call (and reads the second runtime as its code,
`bytesOracle_code`). -/
theorem bytesOracle_agree (call : SolarTV.Call) (msg : Message .fusaka) (child : Evm .fusaka Nat) :
    BytesAgree (bytesOracle msg child) call msg child where
  addr := by
    show BitVec.ofNat 256 ((createdWord (made msg) child).toNat % 2 ^ 160) = _
    rw [Nat.mod_eq_of_lt (createdWord_lt _ _)]
    simp
  data := fun _ => by
    have h1 : "returndatasize" ≠ "code" := by decide
    have h2 : "returndata" ≠ "code" := by decide
    simp only [SolarTV.Machine.returndataSize, SolarTV.Machine.returndataByte, bytesOracle,
      AssembleCodeCopy.codeOracle_env _ _ h1, AssembleCodeCopy.codeOracle_env _ _ h2, rdOracle]
    have h3 : ¬ ("returndata" = "returndatasize") := by decide
    simp only [h3, ↓reduceIte]
    exact rd_list _ (bytes_lt _) (bubbled_len _)

/-! ## (3) Source against bytes -/

section Source

open SolidCore.Refinement.TraceCreate
open SolidCore.Solidity.Source (Contract Context FunctionDef BindingDecl wordToU256)
open EvmCompiler.Simulation

/-- A creation answer (the strategy's, on the source side) agrees with one EthLib run of make: its
address word is the word CREATE2 pushed, and when that is zero its return data is the data the bytes
revert with. -/
structure SourceAgree (resp : CreateResponse) (msg : Message .fusaka) (child : Evm .fusaka Nat) :
    Prop where
  addr : u256ToWord resp.address = (createdWord (made msg) child).toNat
  data : u256ToWord resp.address = 0 →
    byteArrayToBytes resp.returnData = byteArrayToBytes (bubbled child)

/-- An oracle that agrees with the run, and an answer that agrees with the run, agree with each
other on make's creation. -/
theorem makeAgree_of {o : SolarTV.Machine.Oracle} {call : SolarTV.Call} {msg : Message .fusaka}
    {child : Evm .fusaka Nat} {resp : CreateResponse} (hb : BytesAgree o call msg child)
    (hs : SourceAgree resp msg child) : MakeAgree o call resp where
  addr := by rw [hb.addr, hs.addr]
  data := fun hz => by
    have hw : createdWord (made msg) child = 0 :=
      BitVec.eq_of_toNat_eq (by rw [← hs.addr, hz]; rfl)
    rw [hb.data hw, hs.data hz]

/-- **(3) Factory.make, source against bytes.** For a call whose calldata is `make(w)`'s with no
value, SolidCore's dispatcher call (answered by the strategy `σ`, with the premises of
`callCalldata_make2`) shows the bytes run's success and returned or reverted bytes, whenever `σ`'s
answer to the body's one CREATE2 agrees with that run (`SourceAgree`). The MIR oracle between them is
`bytesOracle`, so it is no hypothesis. -/
theorem make_source_bytes (σ : Trace.Strategy) (f : Nat) {core : Contract} {base : Context}
    {st0 : SolidCore.Solidity.Source.State} {fn : FunctionDef}
    (hfind : core.findFunctionBySelector? 0x516517ab = some fn)
    (hbody : fn.body = createFnBody2 "Child" "s" true)
    (hparams : fn.params = [{ name := "s", ty := .uint256 }])
    (hcl : fn.paramAbiCleanups = [.uint 256])
    {r : BindingDecl} (hrets : fn.returns = [r]) (hrty : r.ty = .address)
    {w : Nat} (hw : w < 2 ^ 256) (call : SolarTV.Call)
    (hcd : call.calldata = Abi.calldata 0x516517ab [w]) (hv : call.callvalue = 0)
    (msg : Message .fusaka) (child : Evm .fusaka Nat)
    (hsa : SourceAgree (createAns σ [] (makeCtx core base w)
      (makeEntry (makeCtx core base w) st0 w r) "Child" w) msg child) :
    (SolidCore.Refinement.Source.ABI.Oracle.callCalldata (Trace.ansOf σ) (f + 3) core base st0
        selfAddress callerAddress 0 (call.calldata.data.toList.map (·.toNat))).map
        (fun res => ((SolidCore.Refinement.Source.observe call res).success,
          (SolidCore.Refinement.Source.observe call res).output)) =
      some (bytesObs msg child) := by
  have hb := bytesOracle_agree call msg child
  rw [AssembleTraceCreateCompose.make_source_mir σ f hfind hbody hparams hcl hrets hrty hw
    (bytesOracle msg child) call hcd hv (makeAgree_of hb hsa)]
  exact mir_bytes_core hb hv (AssembleTraceCreateCompose.make_sel hw hcd)
    (AssembleTraceCreateCompose.make_size hw hcd)

/-- **(3), on the halted frame.** The source shows what the frame the bytes run halts in shows. -/
theorem make_source_frame (σ : Trace.Strategy) (f : Nat) {core : Contract} {base : Context}
    {st0 : SolidCore.Solidity.Source.State} {fn : FunctionDef}
    (hfind : core.findFunctionBySelector? 0x516517ab = some fn)
    (hbody : fn.body = createFnBody2 "Child" "s" true)
    (hparams : fn.params = [{ name := "s", ty := .uint256 }])
    (hcl : fn.paramAbiCleanups = [.uint 256])
    {r : BindingDecl} (hrets : fn.returns = [r]) (hrty : r.ty = .address)
    {w : Nat} (hw : w < 2 ^ 256) (call : SolarTV.Call)
    (hcd : call.calldata = Abi.calldata 0x516517ab [w]) (hv : call.callvalue = 0)
    {msg : Message .fusaka} {child fin : Evm .fusaka Nat}
    (hsa : SourceAgree (createAns σ [] (makeCtx core base w)
      (makeEntry (makeCtx core base w) st0 w r) "Child" w) msg child)
    (hfin : MakeHalt msg child fin) :
    (SolidCore.Refinement.Source.ABI.Oracle.callCalldata (Trace.ansOf σ) (f + 3) core base st0
        selfAddress callerAddress 0 (call.calldata.data.toList.map (·.toNat))).map
        (fun res => ((SolidCore.Refinement.Source.observe call res).success,
          (SolidCore.Refinement.Source.observe call res).output)) =
      some (fin.error.isNone, byteArrayToBytes fin.output) := by
  rw [make_source_bytes σ f hfind hbody hparams hcl hrets hrty hw call hcd hv msg child hsa,
    frame_obs hfin]

/-! ### `SourceAgree` is satisfiable: every run has a strategy that agrees with it -/

/-- No bubbled data after a nonzero created word: the child succeeded. -/
theorem bubbled_of_ne {a : Address} {child : Evm .fusaka Nat} (h : createdWord a child ≠ 0) :
    bubbled child = .empty := by
  have hn : child.error.isNone = true := by
    cases hc : child.error.isNone
    · exact absurd (by simp only [createdWord, hc, Bool.false_eq_true, ↓reduceIte]) h
    · rfl
  simp only [bubbled, childData, hn, ↓reduceIte]
  rfl

/-- The strategy that answers every request as one bytes run of make did: CREATE2's word as the
created address, and the bubbled data when that word is zero. -/
def σOf (msg : Message .fusaka) (child : Evm .fusaka Nat) : Trace.Strategy := fun _ _ sent =>
  if createdWord (made msg) child = 0 then
    Trace.TOut.child false (byteArrayToBytes (bubbled child)) sent none
  else Trace.TOut.child true [] sent (some (createdWord (made msg) child).toNat)

/-- **Non-vacuity of `SourceAgree`.** For every message and child frame, `σOf`'s answer to every
creation agrees with them. -/
theorem σOf_agree (msg : Message .fusaka) (child : Evm .fusaka Nat)
    (h ctx rt name w) :
    SourceAgree (createAns (σOf msg child) h ctx rt name w) msg child := by
  by_cases hz : createdWord (made msg) child = 0
  · constructor
    · simp only [createAns, σOf, hz, ↓reduceIte, Trace.TOut.toCreateResponse, Option.getD_none]
      decide
    · intro _
      simp only [createAns, σOf, hz, ↓reduceIte, Trace.TOut.toCreateResponse, Bool.false_eq_true]
      exact bytes_roundtrip _ (bytes_lt _)
  · constructor
    · simp only [createAns, σOf, hz, ↓reduceIte, Trace.TOut.toCreateResponse, Option.getD_some,
        SolidCore.Solidity.Source.u256ToWord_wordToU256, SolidCore.Solidity.Shared.norm]
      exact Nat.mod_eq_of_lt (BitVec.isLt _)
    · intro _
      simp only [createAns, σOf, hz, ↓reduceIte, Trace.TOut.toCreateResponse, bubbled_of_ne hz]


/-! ## Source = MIR = bytes, for every run -/

/-- **Factory.make, source = MIR = bytes.** Under `make_halts`'s hypotheses, every run of Factory's runtime
from byte 0 halts, after one CREATE2 of Child whose child frame is `child`, in a frame `fin` that
returned or reverted (`MakeHalt`); and for the MIR call `call` of `make(w)` with no value, the MIR run
under every oracle that agrees with the run (there is one, `bytesOracle_agree`), and SolidCore's
dispatcher call under every strategy whose CREATE2 answer agrees with the run (there is one,
`σOf_agree`), show `fin`'s success and returned or reverted bytes. -/
theorem make_end (callee : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop)
    (msg : Message .fusaka) (hv : msg.value = 0)
    (hsel : bytesToNat (bufferRead msg.data 0 4) = 0x516517ab)
    (hsize : 36 ≤ msg.data.size) (hsz : msg.data.size < 2 ^ 256)
    (hstatic : msg.isStatic = false) {st : State.TransactionState}
    (hnonce : (st.getAccount msg.currentTarget).nonce ≠ MAX_NONCE)
    (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hdeploy : st.accountDeployable (made msg) = true)
    {g : Nat} (hg : 35000 ≤ g) (ss : Substate)
    (hcopy : ∀ caller cmsg child, callee caller cmsg child → createdWord (made msg) child = 0 →
      CopyGas g child)
    {core : Contract} {base : Context} {st0 : SolidCore.Solidity.Source.State} {fn : FunctionDef}
    (hfind : core.findFunctionBySelector? 0x516517ab = some fn)
    (hbody : fn.body = createFnBody2 "Child" "s" true)
    (hparams : fn.params = [{ name := "s", ty := .uint256 }])
    (hcl : fn.paramAbiCleanups = [.uint 256])
    {r : BindingDecl} (hrets : fn.returns = [r]) (hrty : r.ty = .address)
    {w : Nat} (hw : w < 2 ^ 256) (call : SolarTV.Call)
    (hcd : call.calldata = Abi.calldata 0x516517ab [w]) (hvc : call.callvalue = 0) :
    SpecUnder .fusaka callee (At factoryCode msg 0 [] .empty g st ss .empty)
      (fun fin => ∃ caller cmsg child, callee caller cmsg child ∧
        Sent msg st ss (loadWord msg.data 4 32) (g - 131) caller cmsg child ∧
        MakeHalt msg child fin ∧
        (∀ o : SolarTV.Machine.Oracle, BytesAgree o call msg child →
          (SolarTV.MIR.Lowered.Module.run o AssembleTraceCreateMir2.stage0 call 7).map
              (fun r => ((SolarTV.Machine.observe call r.2 r.1).success,
                (SolarTV.Machine.observe call r.2 r.1).output)) =
            some (fin.error.isNone, byteArrayToBytes fin.output)) ∧
        (∀ (σ : Trace.Strategy) (f : Nat), SourceAgree (createAns σ [] (makeCtx core base w)
            (makeEntry (makeCtx core base w) st0 w r) "Child" w) msg child →
          (SolidCore.Refinement.Source.ABI.Oracle.callCalldata (Trace.ansOf σ) (f + 3) core base st0
              selfAddress callerAddress 0 (call.calldata.data.toList.map (·.toNat))).map
              (fun res => ((SolidCore.Refinement.Source.observe call res).success,
                (SolidCore.Refinement.Source.observe call res).output)) =
            some (fin.error.isNone, byteArrayToBytes fin.output))) := by
  refine HoareUnder.consequence
    (make_halts callee msg hv hsel hsize hsz hstatic hnonce hdepth hdeploy hg ss hcopy)
    (fun _ h => h) ?_
  rintro fin ⟨hrun, caller, cmsg, child, hc, hs, hfin⟩
  refine ⟨hrun, caller, cmsg, child, hc, hs, hfin, fun o hag => ?_, fun σ f hsa => ?_⟩
  · rw [mir_bytes_core hag hvc (AssembleTraceCreateCompose.make_sel hw hcd)
      (AssembleTraceCreateCompose.make_size hw hcd), frame_obs hfin]
  · exact make_source_frame σ f hfind hbody hparams hcl hrets hrty hw call hcd hvc hsa hfin

/-! ## Non-vacuity -/

section Examples

open SolidCore.Refinement.Solar.AssembleTraceCreateCompose (makeCall)

/-- The MIR call of the example message `exMsg salt`. -/
def exCallOf (salt : U256) : SolarTV.Call :=
  { calldata := (exMsg salt).data, callvalue := 0, storage := [] }

theorem exCallOf_same (salt : U256) : SameCall (exCallOf salt) (exMsg salt) := ⟨rfl, rfl⟩

/-- A runner whose child frames all end with no error. -/
def calleeOk : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop := fun _ _ ch => ch.error = none

/-- After CREATE2 from 35000 gas the creator keeps at least 33 gas. -/
theorem gasAfter_ge33 {g : Nat} (hg : 35000 ≤ g) (child : Evm .fusaka Nat) : 33 ≤ gasAfter g child := by
  unfold gasAfter
  rw [createMessageGas_of_tangerineWhistle (by decide)]
  omega

/-- `make_halts`' assumption on the runner holds for `calleeOk`: a child with no error leaves no
return data to copy. -/
theorem calleeOk_copy (msg : Message .fusaka) {g : Nat} (hg : 35000 ≤ g) :
    ∀ caller cmsg child, calleeOk caller cmsg child → createdWord (made msg) child = 0 →
      CopyGas g child := by
  intro caller cmsg child hc _
  have hd : childData child = .empty := by
    simp only [childData, show child.error = none from hc, Option.isNone_none, ↓reduceIte]
  unfold CopyGas
  rw [hd]
  have h7 : 3 + 3 * wordCount (ByteArray.empty.size % 2 ^ 256) +
      (extendMemory 192 [((0 : U256), BitVec.ofNat 256 ByteArray.empty.size)]).cost + 4 = 7 := by
    decide
  rw [h7]
  have := gasAfter_ge33 hg child
  omega

theorem exDeploy (salt : U256) : emptyTx.accountDeployable (made (exMsg salt)) = true := by
  unfold State.TransactionState.accountDeployable
  rw [emptyTx_account]
  simp [State.EMPTY_ACCOUNT]

/-- **Non-vacuity of `make_halts`**: all its hypotheses hold for the example call. -/
example (salt : U256) :
    SpecUnder .fusaka calleeOk
      (At factoryCode (exMsg salt) 0 [] .empty 35000 emptyTx Substate.empty .empty)
      (fun fin => ∃ caller cmsg child, calleeOk caller cmsg child ∧
        Sent (exMsg salt) emptyTx Substate.empty (loadWord (exMsg salt).data 4 32) (35000 - 131)
          caller cmsg child ∧ MakeHalt (exMsg salt) child fin) :=
  make_halts calleeOk (exMsg salt) rfl (exMsg_sel salt) (by rw [exMsg_size])
    (by rw [exMsg_size]; decide) rfl (by rw [emptyTx_account]; decide)
    (by show 0 + 1 ≤ STACK_DEPTH_LIMIT; decide) (exDeploy salt) le_rfl Substate.empty
    (calleeOk_copy (exMsg salt) le_rfl)

/-- **Non-vacuity of `make_mir_bytes`**: for every child frame, all its hypotheses hold for the example
call and the run's oracle. -/
example (salt : U256) (child : Evm .fusaka Nat) :
    (SolarTV.MIR.Lowered.Module.run (bytesOracle (exMsg salt) child) AssembleTraceCreateMir2.stage0
        (exCallOf salt) 7).map
        (fun r => ((SolarTV.Machine.observe (exCallOf salt) r.2 r.1).success,
          (SolarTV.Machine.observe (exCallOf salt) r.2 r.1).output)) =
      some (bytesObs (exMsg salt) child) :=
  make_mir_bytes (bytesOracle_agree _ _ _) (exCallOf_same salt) rfl (exMsg_sel salt)
    (by rw [exMsg_size]) (by rw [exMsg_size]; decide)

/-- A child frame that reverted. -/
def exChild : Evm .fusaka Nat :=
  { startFrame (exMsg 7) emptyTx Substate.empty 0 with error := some .revert }

theorem exChild_word (msg : Message .fusaka) : createdWord (made msg) exChild = 0 := by
  simp [createdWord, exChild]

/-- The frame the bubbling path halts in after `exChild`. -/
def exFin : Evm .fusaka Nat :=
  { exChild with running := false, output := bubbled exChild }

theorem exFin_halt (msg : Message .fusaka) : MakeHalt msg exChild exFin :=
  ⟨rfl, .inr ⟨exChild_word msg, rfl, rfl⟩⟩

/-- **Non-vacuity of `make_mir_frame`**: its hypotheses hold together for a halted frame. -/
example : (SolarTV.MIR.Lowered.Module.run (bytesOracle (exMsg 7) exChild)
        AssembleTraceCreateMir2.stage0 (exCallOf 7) 7).map
        (fun r => ((SolarTV.Machine.observe (exCallOf 7) r.2 r.1).success,
          (SolarTV.Machine.observe (exCallOf 7) r.2 r.1).output)) =
      some (exFin.error.isNone, byteArrayToBytes exFin.output) :=
  make_mir_frame (bytesOracle_agree _ _ _) (exCallOf_same 7) rfl (exMsg_sel 7)
    (by rw [exMsg_size]) (by rw [exMsg_size]; decide) (exFin_halt _)

open SolidCore.Refinement.TraceCreate in
/-- **Non-vacuity of `make_source_bytes`**: for every child frame, all its hypotheses hold for
`factoryCore`, `make(7)` and the run's strategy `σOf`. -/
example (child : Evm .fusaka Nat) :
    (SolidCore.Refinement.Source.ABI.Oracle.callCalldata (Trace.ansOf (σOf (exMsg 7) child)) 3
        factoryCore factoryCore.context SolidCore.Solidity.Source.State.empty selfAddress callerAddress 0
        ((makeCall 7).calldata.data.toList.map (·.toNat))).map
        (fun res => ((SolidCore.Refinement.Source.observe (makeCall 7) res).success,
          (SolidCore.Refinement.Source.observe (makeCall 7) res).output)) =
      some (bytesObs (exMsg 7) child) :=
  make_source_bytes (σOf (exMsg 7) child) 0 factoryCore_find rfl rfl rfl rfl rfl (by decide)
    (makeCall 7) rfl rfl (exMsg 7) child (σOf_agree _ _ _ _ _ _ _)

open SolidCore.Refinement.TraceCreate in
/-- **Non-vacuity of `make_source_frame`**: its hypotheses hold together for a halted frame. -/
example :
    (SolidCore.Refinement.Source.ABI.Oracle.callCalldata (Trace.ansOf (σOf (exMsg 7) exChild)) 3
        factoryCore factoryCore.context SolidCore.Solidity.Source.State.empty selfAddress callerAddress 0
        ((makeCall 7).calldata.data.toList.map (·.toNat))).map
        (fun res => ((SolidCore.Refinement.Source.observe (makeCall 7) res).success,
          (SolidCore.Refinement.Source.observe (makeCall 7) res).output)) =
      some (exFin.error.isNone, byteArrayToBytes exFin.output) :=
  make_source_frame (σOf (exMsg 7) exChild) 0 factoryCore_find rfl rfl rfl rfl rfl (by decide)
    (makeCall 7) rfl rfl (σOf_agree _ _ _ _ _ _ _) (exFin_halt _)

open SolidCore.Refinement.TraceCreate in
/-- **Non-vacuity of `make_end`**: all its hypotheses hold at once, for the example message, a runner
whose children end with no error, `factoryCore` and the MIR call of `make(7)`. -/
example := make_end calleeOk (exMsg 7) rfl (exMsg_sel 7) (by rw [exMsg_size])
    (by rw [exMsg_size]; decide) rfl (by rw [emptyTx_account]; decide)
    (by show 0 + 1 ≤ STACK_DEPTH_LIMIT; decide) (exDeploy 7) le_rfl Substate.empty
    (calleeOk_copy (exMsg 7) le_rfl) (st0 := SolidCore.Solidity.Source.State.empty)
    (base := factoryCore.context) factoryCore_find rfl rfl rfl rfl rfl (w := 7) (by decide) (makeCall 7)
    rfl rfl

/-- The MIR call of `make(7)` is the example message's call. -/
theorem makeCall_same : SameCall (makeCall 7) (exMsg 7) := ⟨by decide +kernel, rfl⟩

/-- `make_mir_bytes`' hypotheses hold for the MIR call of `make(7)` against the example message. -/
example (child : Evm .fusaka Nat) :
    (SolarTV.MIR.Lowered.Module.run (bytesOracle (exMsg 7) child) AssembleTraceCreateMir2.stage0
        (makeCall 7) 7).map
        (fun r => ((SolarTV.Machine.observe (makeCall 7) r.2 r.1).success,
          (SolarTV.Machine.observe (makeCall 7) r.2 r.1).output)) =
      some (bytesObs (exMsg 7) child) :=
  make_mir_bytes (bytesOracle_agree _ _ _) makeCall_same rfl (exMsg_sel 7)
    (by rw [exMsg_size]) (by rw [exMsg_size]; decide)

end Examples

end Source

/-! ## Bound to one call: the same inputs, the same creation, the same state

`make_end` assumes the three layers' creation replies agree, but not that they make the same request
or keep the same state. Here the three layers run ONE call, `make(w)` with no value:

* the source reads `makeCalldata w` (`make_calldata_list`), the MIR `Call`'s calldata is
  `Abi.calldata 0x516517ab [w]` with value 0, and the EthLib message carries those bytes with value 0
  (`SameCall`); the salt is `w` on all three (`calldata_salt`, `mir_salt`, `source_req`).
* `SameCreate`: the source's request, the MIR run's one creation event and EthLib's CREATE2 message
  are the same creation (kind, value, salt, init code). SolidCore carries a creation's init code
  symbolically, as the created contract's name (`creationInitCode`); the pinned table `Kids` says
  which bytes each name stands for (`Kids "Child" = childInit`, the fixture's init code), and the
  init code is compared through it. `same_create`: it holds for every run.
* State. `ethStorage`: an EthLib state's storage of an account; `bytesStore`: the storage the bytes
  run shows (the halted frame's on success, the opening state's on failure, which the frame's
  caller restores); `SameStore`: the MIR call's storage is the opening state's. `BytesAgreeS` and
  `SourceAgreeS` extend `BytesAgree` and `SourceAgree` with the storage after the creation (the
  oracle's `storageAfter` on the world after it; the strategy's answered world, on success), equal
  to the EthLib post-child state's storage of the current target. `mir_storage_agree`,
  `source_storage_agree`: the three observables' storage agree.
* Rollback. `RollsBack`: a failed child leaves every storage word as its caller had it, which the
  real runner meets (`meets_rollsBack`, from `processCreateMessage_outcome`: the snapshot is restored,
  all but the nonce, whose rise changes no storage). `post_rollback`: after a failed CREATE2 the
  post-child state's storage is the opening state's, so the MIR oracle's storage after it is too
  (`mir_rollback`).
* `make_end_bound` (headline): all of it on the frame the run halts in.
-/

section Bound

open SolidCore.Refinement.TraceCreate
open SolidCore.Solidity.Source (Contract Context FunctionDef BindingDecl wordToU256 creationInitCode
  buildCreateRequest decodeCreateResponse)
open EvmCompiler.Simulation

/-! ### The calldata of make(w), on the bytes -/

/-- The bytes of make(w)'s calldata start with the selector. -/
theorem calldata_sel {w : Nat} (hw : w < 2 ^ 256) :
    bytesToNat (bufferRead (Abi.calldata 0x516517ab [w]) 0 4) = 0x516517ab := by
  rw [SolidCore.Refinement.Evm.calldata_eq_cdOf _ [w] (by simpa using hw),
    SolidCore.Refinement.Evm.cdOf,
    bufferRead_append_of_le _ _ (by rw [SolidCore.Refinement.Evm.size_selectorOf])]
  have h := bufferRead_zero_size (SolidCore.Refinement.Evm.selectorOf 0x516517ab)
  rw [SolidCore.Refinement.Evm.size_selectorOf] at h
  rw [h]
  exact SolidCore.Refinement.Evm.bytesToNat_selectorOf _ (by decide)

/-- The word at 4 of make(w)'s calldata is the salt `w`. -/
theorem calldata_salt {w : Nat} (hw : w < 2 ^ 256) :
    loadWord (Abi.calldata 0x516517ab [w]) 4 32 = BitVec.ofNat 256 w := by
  rw [SolidCore.Refinement.Evm.calldata_eq_cdOf _ [w] (by simpa using hw)]
  have h := SolidCore.Refinement.Evm.loadWord_cdOf (SolidCore.Refinement.Evm.selectorOf 0x516517ab)
    [BitVec.ofNat 256 w] 0 (by simp)
  rw [SolidCore.Refinement.Evm.size_selectorOf] at h
  simpa using h

/-- make(w)'s calldata is 36 bytes. -/
theorem calldata_size {w : Nat} (hw : w < 2 ^ 256) : (Abi.calldata 0x516517ab [w]).size = 36 := by
  rw [SolidCore.Refinement.Evm.calldata_eq_cdOf _ [w] (by simpa using hw),
    SolidCore.Refinement.Evm.size_cdOf, SolidCore.Refinement.Evm.size_selectorOf]
  rfl

/-- The MIR call's salt word, at 4, is `w`. -/
theorem mir_salt {w : Nat} (hw : w < 2 ^ 256) {call : SolarTV.Call}
    (hcd : call.calldata = Abi.calldata 0x516517ab [w]) :
    SolarTV.Machine.calldataWord call 4 = BitVec.ofNat 256 w := by
  rw [SolidCore.Refinement.Generic.calldataWord_eq, hcd]
  exact calldata_salt hw

/-! ### The same creation request -/

/-- The pinned table of init code. SolidCore's creation request carries the created contract's
name, not its code (`creationInitCode name args`); this table pins the bytes each name stands for.
Only `Child` is pinned, to the fixture's init code `childInit` (the 48 bytes Factory's runtime
copies, `memAtCreate_child`). -/
def Kids (name : String) : Option (List Nat) :=
  if name = "Child" then some AssembleTraceCreateFactory.childInit else none

/-- The MIR creation event's operands and code, `none` for any other event. -/
def createOf : SolarTV.Machine.Event → Option (List (BitVec 256) × List (BitVec 8))
  | .create ops code _ _ => some (ops, code)
  | _ => none

/-- **The same creation.** The source's request `q`, the MIR run's creation event `ev` and EthLib's
creation message `cm` sent by `creator` make one creation: CREATE2 with the same value `v`, the same
salt `s` and the same init code `code`. The source's init code is the name it carries, read through
the pinned table `Kids`; the MIR event creates from those bytes with operands `[v, s]`; the EthLib
message sends them as its code with value `v`, no data, from `creator` to the EIP-1014 address of
`creator`, `s` and that code. -/
def SameCreate (q : Trace.TReq) (ev : SolarTV.Machine.Event) (creator : Address)
    (cm : Message .fusaka) : Prop :=
  ∃ (v s : Nat) (code : List Nat),
    q.kind = .create2 ∧ q.value = v ∧ q.salt = some s ∧
    (∃ name, q.input = byteArrayToBytes (creationInitCode name []) ∧ Kids name = some code) ∧
    createOf ev = some ([BitVec.ofNat 256 v, BitVec.ofNat 256 s], code.map (BitVec.ofNat 8)) ∧
    cm.value = BitVec.ofNat 256 v ∧ cm.code = ⟨(code.map Nat.toUInt8).toArray⟩ ∧
    cm.data = .empty ∧ cm.target = none ∧ cm.caller = creator ∧
    cm.currentTarget = create2Address creator (BitVec.ofNat 256 s) cm.code

/-- The source's request of make(w): CREATE2 of `Child`, value 0, salt `w`. -/
theorem source_req (core : Contract) (base : Context) {w : Nat} (hw : w < 2 ^ 256) :
    (Trace.TReq.ofCreate (buildCreateRequest (makeCtx core base w) "Child" [] 0 (some w))).kind =
        .create2 ∧
      (Trace.TReq.ofCreate (buildCreateRequest (makeCtx core base w) "Child" [] 0 (some w))).value = 0 ∧
      (Trace.TReq.ofCreate (buildCreateRequest (makeCtx core base w) "Child" [] 0 (some w))).salt =
        some w ∧
      (Trace.TReq.ofCreate (buildCreateRequest (makeCtx core base w) "Child" [] 0 (some w))).input =
        byteArrayToBytes (creationInitCode "Child" []) := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  simp only [Trace.TReq.ofCreate, buildCreateRequest, Option.map_some,
    SolidCore.Solidity.Source.u256ToWord_wordToU256, SolidCore.Solidity.Shared.norm, Option.some.injEq]
  exact Nat.mod_eq_of_lt hw

/-- **The three layers make the same creation.** For the MIR call of make(w) with no value, under an
oracle that reads the second runtime as its code, and for every CREATE2 message EthLib's run of
make sends with salt `w` (`Sent`): the MIR run's one event and that message make the source's
request of make(w). -/
theorem same_create {core : Contract} {base : Context} {w : Nat} (hw : w < 2 ^ 256)
    {o : SolarTV.Machine.Oracle} (hc : AssembleCodeCopy.CodeOk o AssembleTraceCreateMir2.factoryCode2)
    {call : SolarTV.Call} (hcd : call.calldata = Abi.calldata 0x516517ab [w])
    (hvc : call.callvalue = 0) {msg : Message .fusaka} {st : State.TransactionState} {ss : Substate}
    {g : Nat} {caller : Evm .fusaka Nat} {cmsg : Message .fusaka} {child : Evm .fusaka Nat}
    (hs : Sent msg st ss (BitVec.ofNat 256 w) g caller cmsg child) :
    ∃ ev, (SolarTV.MIR.Lowered.Module.run o AssembleTraceCreateMir2.stage0 call 7).map
        (fun r => r.2.world) = some [ev] ∧
      SameCreate (Trace.TReq.ofCreate (buildCreateRequest (makeCtx core base w) "Child" [] 0 (some w)))
        ev msg.currentTarget cmsg := by
  refine ⟨_, AssembleTraceCreateMir2.make_creates_child hc call hvc
    (AssembleTraceCreateCompose.make_sel hw hcd) (AssembleTraceCreateCompose.make_size hw hcd), ?_⟩
  obtain ⟨-, -, -, -, hcal, htg, hcur, -, hcode, hdata, hval, -, -⟩ := hs
  obtain ⟨hk, hv, hsl, hin⟩ := source_req core base hw
  refine ⟨0, w, AssembleTraceCreateFactory.childInit, hk, hv, hsl, ⟨"Child", hin, by simp [Kids]⟩,
    ?_, by rw [hval]; rfl, by rw [hcode]; rfl, hdata, htg, hcal, by rw [hcur, hcode]⟩
  rw [mir_salt hw hcd]
  rfl

/-! ### The MIR run's storage -/

open SolarTV.Machine SolarTV.MIR.Lowered SolidCore.Refinement.Solar.AssembleTraceCreateMir in
/-- Block 4 leaves the oracle's storage after its creation. -/
theorem bb4_storage (o : Oracle) (call : SolarTV.Call) (env : Env) (s : SolarTV.Machine.State) :
    (execInsts o call AssembleTraceCreateMir2.bb4 env s).map (fun r => r.2.storage) =
      some (o.storageAfter (worldAfter o call s)) := by
  simp [AssembleTraceCreateMir2.bb4, execInsts, Effect.apply, Operand.eval, Env.set, worldAfter,
    copied, created]

open SolarTV.Machine SolarTV.MIR.Lowered in
/-- make's block 2 keeps the storage. -/
theorem step_make2_sto (o : Oracle) (call : SolarTV.Call) (p : Nat) (env : Env)
    (s : SolarTV.Machine.State) :
    ∃ r, moduleBlock o call AssembleTraceCreateMir2.stage0 ([], .enter 0 p 2, env, s) = some (.inl r) ∧
      r.2.storage = s.storage := by
  simp [moduleBlock, AssembleTraceCreateMir2.stage0, segment, splitCall, bindPhis, execInsts,
    Effect.apply, Operand.eval, halt]

open SolarTV.Machine SolarTV.MIR.Lowered in
/-- make's block 1 keeps the storage. -/
theorem step_make1_sto (o : Oracle) (call : SolarTV.Call) (p : Nat) (env : Env)
    (s : SolarTV.Machine.State) :
    ∃ r, moduleBlock o call AssembleTraceCreateMir2.stage0 ([], .enter 0 p 1, env, s) = some (.inl r) ∧
      r.2.storage = s.storage := by
  simp [moduleBlock, AssembleTraceCreateMir2.stage0, segment, splitCall, bindPhis, execInsts,
    Effect.apply, Operand.eval, Env.set, halt]

open SolarTV.Machine SolarTV.MIR.Lowered in
/-- **The MIR run of make ends with the oracle's storage after its one creation.** -/
theorem make_storage (o : Oracle) (call : SolarTV.Call) (hv : call.callvalue = 0)
    (hsel : evalPure .shr [224, calldataWord call 0] = some 0x516517ab)
    (hsize : evalPure .lt [BitVec.ofNat 256 call.calldata.size, 36] = some 0) :
    (Module.run o AssembleTraceCreateMir2.stage0 call 7).map (fun r => r.2.storage) =
      some (o.storageAfter (worldAfter o call (s4 call))) := by
  have hstart : AssembleTraceCreateMir2.stage0.startState (State.initial call) = State.initial call := by
    simp [Module.startState, AssembleTraceCreateMir2.stage0, Function.start]
  have hentry : AssembleTraceCreateMir2.stage0.entry = 1 := rfl
  obtain ⟨e1, h1⟩ := AssembleTraceCreateMir2.step_entry0 o call hv 0 (fun _ => 0) (State.initial call)
  obtain ⟨e5, s5, hx, h5⟩ :=
    AssembleTraceCreateMir2.step_make4 o call 0 (AssembleTraceCreateMir2.env4 call) (s4 call)
  have hw : s5.storage = o.storageAfter (worldAfter o call (s4 call)) := by
    have := bb4_storage o call (AssembleTraceCreateMir2.env4 call) (s4 call)
    rw [hx] at this
    simpa using this
  simp only [s4, AssembleTraceCreateMir2.env4] at h5
  obtain ⟨r1, hr1, hw1⟩ := step_make1_sto o call 4 e5 s5
  obtain ⟨r2, hr2, hw2⟩ := step_make2_sto o call 4 e5 s5
  by_cases hz : e5 9 = 0
  · simp only [hz, ↓reduceIte] at h5
    simp only [Module.run, hstart, hentry, iterate, h1, AssembleTraceCreateMir2.step_entry1 o call hsel,
      AssembleTraceCreateMir2.step_entry2, AssembleTraceCreateMir2.step_make0 o call hsize, h5, hr1,
      Option.map_some, hw1, hw]
  · simp only [hz, ↓reduceIte] at h5
    simp only [Module.run, hstart, hentry, iterate, h1, AssembleTraceCreateMir2.step_entry1 o call hsel,
      AssembleTraceCreateMir2.step_entry2, AssembleTraceCreateMir2.step_make0 o call hsize, h5, hr2,
      Option.map_some, hw2, hw]

open SolarTV.Machine SolarTV.MIR.Lowered in
/-- **The MIR run's observable storage.** The call's storage when the created address is zero (the
revert rolls back), else the oracle's storage after the creation. -/
theorem make_mir_storage (o : Oracle) (call : SolarTV.Call) (hv : call.callvalue = 0)
    (hsel : evalPure .shr [224, calldataWord call 0] = some 0x516517ab)
    (hsize : evalPure .lt [BitVec.ofNat 256 call.calldata.size, 36] = some 0) :
    (Module.run o AssembleTraceCreateMir2.stage0 call 7).map (fun r => (observe call r.2 r.1).storage) =
      some (if addrOf o call = 0#256 then SolarTV.slotValue call.storage
        else fun slot => (o.storageAfter (worldAfter o call (s4 call)) (BitVec.ofNat 256 slot)).toNat) := by
  have h1 := AssembleTraceCreateMir2.make_halt o call hv hsel hsize
  have h2 := make_storage o call hv hsel hsize
  cases hr : Module.run o AssembleTraceCreateMir2.stage0 call 7 with
  | none => simp [hr] at h1
  | some r =>
    simp only [hr, Option.map_some, Option.some.injEq] at h1 h2 ⊢
    rw [h1]
    by_cases hz : addrOf o call = 0#256
    · simp [hz, observe]
    · simp only [hz, ↓reduceIte, observe]
      funext slot
      simp only [SolarTV.Machine.storageOf, h2]

/-! ### The source's storage -/

/-- The source's state after a successful make(w) reads, at every slot, the storage of the world the
strategy answered. -/
theorem makeState_loadSlot (σ : Trace.Strategy) (core : Contract) (base : Context)
    (st0 : SolidCore.Solidity.Source.State) (w : Nat) (r : BindingDecl) (slot : Nat) :
    (makeState σ core base st0 w r).loadSlot slot =
      storageIn (makeResp σ core base st0 w r).postWorld slot := by
  have hself : (makeCtx core base w).self = selfAddress := by
    simp [makeCtx, SolidCore.Solidity.Source.ABI.Contract.callContextAtWithBase,
      SolidCore.Solidity.Shared.norm]
    decide
  simp only [makeState, SolidCore.Solidity.Source.Runtime.recordExternalInteraction,
    SolidCore.Solidity.Source.adoptWorld, hself, SolidCore.Solidity.Source.State.loadSlot, storageIn,
    accountIn]
  cases SolidCore.Solidity.Source.StorageMap.lookup? _ slot <;> rfl

/-- **The source's observable storage.** The call's storage when the answer's address is zero, else
the storage of the world the strategy answered. -/
theorem make_source_storage (σ : Trace.Strategy) (f : Nat) {core : Contract} {base : Context}
    {st0 : SolidCore.Solidity.Source.State} {fn : FunctionDef}
    (hfind : core.findFunctionBySelector? 0x516517ab = some fn)
    (hbody : fn.body = createFnBody2 "Child" "s" true)
    (hparams : fn.params = [{ name := "s", ty := .uint256 }])
    (hcl : fn.paramAbiCleanups = [.uint 256])
    {r : BindingDecl} (hrets : fn.returns = [r]) (hrty : r.ty = .address)
    {w : Nat} (hw : w < 2 ^ 256) (call : SolarTV.Call)
    (hlt : u256ToWord (makeResp σ core base st0 w r).address < 2 ^ 160) :
    (SolidCore.Refinement.Source.ABI.Oracle.callCalldata (Trace.ansOf σ) (f + 3) core base st0
        selfAddress callerAddress 0 (makeCalldata w)).map
        (fun res => (SolidCore.Refinement.Source.observe call res).storage) =
      some (if u256ToWord (makeResp σ core base st0 w r).address = 0 then SolarTV.slotValue call.storage
        else fun slot => storageIn (makeResp σ core base st0 w r).postWorld slot) := by
  have hobs := callCalldata_make2_obs σ f hfind hbody hparams hcl hrets hrty hw (base := base)
    (st0 := st0)
  by_cases hz : u256ToWord (makeResp σ core base st0 w r).address = 0
  · have hs : (decodeCreateResponse (makeResp σ core base st0 w r) "Child" [] 0 (some w)).success =
        false := by
      simp only [decodeCreateResponse, hz, bne_self_eq_false]
    rw [hobs.2 hs]
    simp only [Option.map_some, hz, ↓reduceIte, SolidCore.Refinement.Source.observe]
    rfl
  · have hs : (decodeCreateResponse (makeResp σ core base st0 w r) "Child" [] 0 (some w)).success =
        true := by
      simp only [decodeCreateResponse, bne_iff_ne, ne_eq]
      exact hz
    rw [hobs.1 hs hlt]
    simp only [Option.map_some, hz, ↓reduceIte, SolidCore.Refinement.Source.observe]
    congr 1
    funext slot
    simp [makeState_loadSlot]

/-! ### The state: storage on the three layers -/

/-- The word at `slot` of the storage of the account `a` in an EthLib state, as a number: its key is
the 32 big-endian bytes of the slot read as a word (modulo `2 ^ 256`). -/
def ethStorage (tx : State.TransactionState) (a : Address) (slot : Nat) : Nat :=
  (tx.getStorage a (SolidCore.Refinement.Target.storageKey (slot % 2 ^ 256))).toNat

/-- The storage the bytes run of make shows, as `Target.run` shows it: on success the storage of the
frame's account in the state it halts in; on failure the storage it started from, which the frame's
caller restores. -/
def bytesStore (msg : Message .fusaka) (st : State.TransactionState) (fin : Evm .fusaka Nat) :
    Nat → Nat :=
  if fin.error.isNone then ethStorage fin.state msg.currentTarget else ethStorage st msg.currentTarget

/-- The MIR call's storage is the storage of the message's account in the state the frame starts
from. -/
def SameStore (call : SolarTV.Call) (msg : Message .fusaka) (st : State.TransactionState) : Prop :=
  ∀ slot, ethStorage st msg.currentTarget slot = SolarTV.slotValue call.storage slot

/-- `MakeHalt`, with the state the frame halts in: the state after the CREATE2's child frame was
taken back (`incorporateChild`). -/
def MakeHaltS (msg : Message .fusaka) (caller child fin : Evm .fusaka Nat) : Prop :=
  MakeHalt msg child fin ∧ fin.state = (incorporateChild .fusaka caller child).state

/-- **make on the bytes, to its end, with its state.** `make_halts`, and the frame halts in the
state the CREATE2's child frame left. -/
theorem make_halts_state (callee : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop)
    (msg : Message .fusaka) (hv : msg.value = 0)
    (hsel : bytesToNat (bufferRead msg.data 0 4) = 0x516517ab)
    (hsize : 36 ≤ msg.data.size) (hsz : msg.data.size < 2 ^ 256)
    (hstatic : msg.isStatic = false) {st : State.TransactionState}
    (hnonce : (st.getAccount msg.currentTarget).nonce ≠ MAX_NONCE)
    (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hdeploy : st.accountDeployable (made msg) = true)
    {g : Nat} (hg : 35000 ≤ g) (ss : Substate)
    (hcopy : ∀ caller cmsg child, callee caller cmsg child → createdWord (made msg) child = 0 →
      CopyGas g child) :
    SpecUnder .fusaka callee (At factoryCode msg 0 [] .empty g st ss .empty)
      (fun fin => ∃ caller cmsg child, callee caller cmsg child ∧
        Sent msg st ss (loadWord msg.data 4 32) (g - 131) caller cmsg child ∧
        MakeHaltS msg caller child fin) := by
  refine HoareUnder.seq
    (make_run callee msg hv hsel hsize hsz hstatic hnonce hdepth hdeploy hg ss) ?_
  refine HoareUnder.of_exists (α := Evm .fusaka Nat × Message .fusaka × Evm .fusaka Nat)
    (R := fun x e => callee x.1 x.2.1 x.2.2 ∧
      Sent msg st ss (loadWord msg.data 4 32) (g - 131) x.1 x.2.1 x.2.2 ∧
      ((createdWord (made msg) x.2.2 ≠ 0 ∧
          ReturnedWith (wordBytes (createdWord (made msg) x.2.2))
            (incorporateChild .fusaka x.1 x.2.2).state
            (incorporateChild .fusaka x.1 x.2.2).substate e) ∨
        (createdWord (made msg) x.2.2 = 0 ∧
          At factoryCode msg 66
            [0, 0, BitVec.ofNat 256 (childData x.2.2).size, 0, 128#256, selWord] memAtCreate
            (gasAfter g x.2.2 - 26) (incorporateChild .fusaka x.1 x.2.2).state
            (incorporateChild .fusaka x.1 x.2.2).substate (childData x.2.2) e)))
    (fun e ⟨c, m, ch, h⟩ => ⟨(c, m, ch), h⟩) ?_
  rintro ⟨caller, cmsg, child⟩
  apply HoareUnder.of_hoare
  rintro e ⟨hc, hs, ⟨hw, hr⟩ | ⟨hw, hat⟩⟩
  · exact ⟨e, .refl e, hr.1, caller, cmsg, child, hc, hs,
      ⟨⟨hr.1, .inl ⟨hw, hr.2.1, hr.2.2.1⟩⟩, hr.2.2.2.1⟩⟩
  · obtain ⟨after, hreach, hrun, hrev⟩ :=
      tail_copy memAtCreate_size (hcopy caller cmsg child hc hw) e hat
    exact ⟨after, hreach, hrun, caller, cmsg, child, hc, hs,
      ⟨⟨hrun, .inr ⟨hw, hrev.2.1, hrev.2.2.1⟩⟩, hrev.2.2.2.1⟩⟩

/-- `BytesAgree`, and the oracle's storage after make's creation (`storageAfter` on the world after
it) is the storage of the message's account in the state the CREATE2's child frame left. -/
structure BytesAgreeS (o : SolarTV.Machine.Oracle) (call : SolarTV.Call) (msg : Message .fusaka)
    (caller child : Evm .fusaka Nat) : Prop extends BytesAgree o call msg child where
  storage : ∀ slot, (o.storageAfter (worldAfter o call (s4 call)) (BitVec.ofNat 256 slot)).toNat =
    ethStorage (incorporateChild .fusaka caller child).state msg.currentTarget slot

/-- `SourceAgree`, and when the answer created an address, the storage of the world it answered is the
storage of the message's account in the state the CREATE2's child frame left. -/
structure SourceAgreeS (resp : CreateResponse) (msg : Message .fusaka) (caller child : Evm .fusaka Nat) :
    Prop extends SourceAgree resp msg child where
  storage : u256ToWord resp.address ≠ 0 → ∀ slot,
    storageIn resp.postWorld slot = ethStorage (incorporateChild .fusaka caller child).state
      msg.currentTarget slot

/-- **The MIR run's storage is the bytes run's.** -/
theorem mir_storage_agree {o : SolarTV.Machine.Oracle} {call : SolarTV.Call} {msg : Message .fusaka}
    {st : State.TransactionState} {caller child fin : Evm .fusaka Nat}
    (hag : BytesAgreeS o call msg caller child) (hst : SameStore call msg st)
    (hfin : MakeHaltS msg caller child fin) (hv : call.callvalue = 0)
    (hsel : SolarTV.MIR.Lowered.evalPure .shr [224, SolarTV.Machine.calldataWord call 0] =
      some 0x516517ab)
    (hsize : SolarTV.MIR.Lowered.evalPure .lt [BitVec.ofNat 256 call.calldata.size, 36] = some 0) :
    (SolarTV.MIR.Lowered.Module.run o AssembleTraceCreateMir2.stage0 call 7).map
        (fun r => (SolarTV.Machine.observe call r.2 r.1).storage) = some (bytesStore msg st fin) := by
  rw [make_mir_storage o call hv hsel hsize]
  obtain ⟨⟨-, ⟨hw, he, -⟩ | ⟨hw, he, -⟩⟩, hstate⟩ := hfin
  · have hne : addrOf o call ≠ 0#256 := by rw [hag.addr]; exact hw
    simp only [hne, ↓reduceIte, bytesStore, he, Option.isNone_none, hstate]
    congr 1
    funext slot
    exact hag.storage slot
  · have h0 : addrOf o call = 0#256 := by rw [hag.addr, hw]; rfl
    simp only [h0, ↓reduceIte, bytesStore, he, Option.isNone_some, Bool.false_eq_true]
    congr 1
    funext slot
    exact (hst slot).symm

/-- **The source's storage is the bytes run's**, for an answer that agrees with the run. -/
theorem source_storage_agree {resp : CreateResponse} {call : SolarTV.Call} {msg : Message .fusaka}
    {st : State.TransactionState} {caller child fin : Evm .fusaka Nat}
    (hsa : SourceAgreeS resp msg caller child) (hst : SameStore call msg st)
    (hfin : MakeHaltS msg caller child fin) :
    (if u256ToWord resp.address = 0 then SolarTV.slotValue call.storage
      else fun slot => storageIn resp.postWorld slot) = bytesStore msg st fin := by
  obtain ⟨⟨-, ⟨hw, he, -⟩ | ⟨hw, he, -⟩⟩, hstate⟩ := hfin
  · have hne : u256ToWord resp.address ≠ 0 := by
      rw [hsa.addr]
      intro h
      exact hw (BitVec.eq_of_toNat_eq h)
    simp only [hne, ↓reduceIte, bytesStore, he, Option.isNone_none, hstate]
    funext slot
    exact hsa.storage hne slot
  · have h0 : u256ToWord resp.address = 0 := by rw [hsa.addr, hw]; rfl
    simp only [h0, ↓reduceIte, bytesStore, he, Option.isNone_some, Bool.false_eq_true]
    funext slot
    exact (hst slot).symm

/-! ### A failed creation rolls back -/

/-- A child frame that ended with an error leaves every storage word as its caller had it. -/
def RollsBack (caller : Evm .fusaka Nat) (_ : Message .fusaka) (child : Evm .fusaka Nat) : Prop :=
  child.error.isSome = true → ∀ a k, child.state.getStorage a k = caller.state.getStorage a k

/-- A creation message that ends with an error leaves every storage word as it was in the state it
was sent from: the snapshot is restored (`processCreateMessage_outcome`) on the same block. -/
theorem getStorage_processCreateMessage_of_error {message : Message .fusaka}
    {state : State.TransactionState} {substate : Substate} {meter : Nat}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {after : { evm : Evm .fusaka Nat // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (h : processCreateMessage .fusaka message state substate meter held = .ok after)
    (herr : after.1.error.isSome = true) (a : Address) (k : Bytes32) :
    after.1.state.getStorage a k = state.getStorage a k := by
  obtain ⟨evm, ⟨-, he, -⟩ | ⟨-, hst⟩⟩ := AssembleTraceCreateMsg.processCreateMessage_outcome h
  · rw [he] at herr
    exact absurd herr (by decide)
  · have hp := parent_processCreateMessage h
    rw [hst] at hp ⊢
    exact (State.TransactionState.sameOutside_restoreTxState hp a List.not_mem_nil).2.1 k

/-- **The real runner rolls back.** The runner of a frame's messages (calls and creations, under any
bound) meets `RollsBack`. -/
theorem meets_rollsBack (bound : Nat) :
    Meets (bound := bound) RollsBack (processRunner .fusaka (Meter := Nat) bound) := by
  refine ⟨fun caller message _ ended h he a k => ?_, (meets_process .fusaka bound).aborts⟩
  unfold processRunner at h
  split at h
  · exact getStorage_processMessage_of_error h he a k
  · exact getStorage_processCreateMessage_of_error h he a k

/-- Raising a nonce changes no storage word. -/
theorem getStorage_incrementNonce {tx tx' : State.TransactionState} {a : Address}
    (h : tx.incrementNonce .fusaka a = .ok tx') (b : Address) (k : Bytes32) :
    tx'.getStorage b k = tx.getStorage b k := by
  rw [State.TransactionState.getStorage_modifyState h]
  refine ite_eq_right_iff.mpr fun hc => absurd hc.2 ?_
  intro hn
  have h1 := (State.TransactionState.getAccount_incrementNonce h).1
  have h2 : tx'.getAccount a = State.EMPTY_ACCOUNT := by
    simp [State.TransactionState.getAccount, hn]
  rw [h2] at h1
  have := congrArg State.Account.nonce h1
  simp [State.EMPTY_ACCOUNT] at this

/-- **After a failed CREATE2 the state is rolled back.** When the child frame of make's CREATE2 ended
with an error and rolled back, the state the creator resumes in reads every storage word as the
state the frame started from. -/
theorem post_rollback {msg : Message .fusaka} {st : State.TransactionState} {ss : Substate}
    {salt : U256} {g : Nat} {caller : Evm .fusaka Nat} {cmsg : Message .fusaka}
    {child : Evm .fusaka Nat} (hs : Sent msg st ss salt g caller cmsg child)
    (hr : RollsBack caller cmsg child) (he : child.error.isSome = true) (a : Address) (k : Bytes32) :
    (incorporateChild .fusaka caller child).state.getStorage a k = st.getStorage a k := by
  have hinc : (incorporateChild .fusaka caller child).state = child.state := by
    unfold incorporateChild
    split <;> rfl
  rw [hinc, hr he a k, getStorage_incrementNonce hs.2.1]
  rfl

/-- **The MIR oracle rolls back too.** After a failed CREATE2 that rolled back, an oracle that agrees
with the run shows, after the creation, the storage the call started with. -/
theorem mir_rollback {o : SolarTV.Machine.Oracle} {call : SolarTV.Call} {msg : Message .fusaka}
    {st : State.TransactionState} {ss : Substate} {salt : U256} {g : Nat}
    {caller : Evm .fusaka Nat} {cmsg : Message .fusaka} {child : Evm .fusaka Nat}
    (hag : BytesAgreeS o call msg caller child) (hst : SameStore call msg st)
    (hs : Sent msg st ss salt g caller cmsg child) (hr : RollsBack caller cmsg child)
    (he : child.error.isSome = true) (slot : Nat) :
    (o.storageAfter (worldAfter o call (s4 call)) (BitVec.ofNat 256 slot)).toNat =
      SolarTV.slotValue call.storage slot := by
  rw [hag.storage, ← hst slot, ethStorage, ethStorage, post_rollback hs hr he]

/-! ### Source = MIR = bytes, bound to one call -/

theorem map_triple {α β γ δ : Type} {x : Option α} {f : α → β} {g : α → γ} {h : α → δ}
    {b : β} {c : γ} {d : δ} (hfg : x.map (fun a => (f a, g a)) = some (b, c))
    (hh : x.map h = some d) : x.map (fun a => (f a, g a, h a)) = some (b, c, d) := by
  cases x with
  | none => simp at hh
  | some a =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfg hh ⊢
    exact ⟨hfg.1, hfg.2, hh⟩

/-- **Factory.make, source = MIR = bytes, for one call.** The three layers run the same call: the
MIR `Call` of make(w) (calldata `Abi.calldata 0x516517ab [w]`, no value), the EthLib message with the
same bytes and no value (`SameCall`), whose account's storage is the call's (`SameStore`), and the
source on those bytes, `makeCalldata w`. Under `make_halts`' hypotheses on the frame and a runner
whose failed children roll back (`RollsBack`, which the real runner meets, `meets_rollsBack`): the
salt is `w` on all three layers; every run halts after one CREATE2 of Child with salt `w` (`Sent`) in
a frame `fin` (`MakeHaltS`); the MIR run's one event and that CREATE2 are the source's request
(`SameCreate`, under every oracle that reads the second runtime as its code); after a failed child
the state is the opening one; and under every oracle and every strategy that agree with the run,
storage included (`BytesAgreeS`, `SourceAgreeS`), MIR and source show `fin`'s success, returned or
reverted bytes and storage (`bytesStore`). -/
theorem make_end_bound (callee : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop)
    (msg : Message .fusaka) (hstatic : msg.isStatic = false) {st : State.TransactionState}
    (hnonce : (st.getAccount msg.currentTarget).nonce ≠ MAX_NONCE)
    (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hdeploy : st.accountDeployable (made msg) = true)
    {g : Nat} (hg : 35000 ≤ g) (ss : Substate)
    (hcopy : ∀ caller cmsg child, callee caller cmsg child → createdWord (made msg) child = 0 →
      CopyGas g child)
    (hroll : ∀ caller cmsg child, callee caller cmsg child → RollsBack caller cmsg child)
    {core : Contract} {base : Context} {st0 : SolidCore.Solidity.Source.State} {fn : FunctionDef}
    (hfind : core.findFunctionBySelector? 0x516517ab = some fn)
    (hbody : fn.body = createFnBody2 "Child" "s" true)
    (hparams : fn.params = [{ name := "s", ty := .uint256 }])
    (hcl : fn.paramAbiCleanups = [.uint 256])
    {r : BindingDecl} (hrets : fn.returns = [r]) (hrty : r.ty = .address)
    {w : Nat} (hw : w < 2 ^ 256) (call : SolarTV.Call)
    (hcd : call.calldata = Abi.calldata 0x516517ab [w]) (hvc : call.callvalue = 0)
    (hsame : SameCall call msg) (hsto : SameStore call msg st) :
    call.calldata.data.toList.map (·.toNat) = makeCalldata w ∧
    SolarTV.Machine.calldataWord call 4 = BitVec.ofNat 256 w ∧
    loadWord msg.data 4 32 = BitVec.ofNat 256 w ∧
    (Trace.TReq.ofCreate (buildCreateRequest (makeCtx core base w) "Child" [] 0 (some w))).salt =
      some w ∧
    SpecUnder .fusaka callee (At factoryCode msg 0 [] .empty g st ss .empty)
      (fun fin => ∃ caller cmsg child, callee caller cmsg child ∧
        Sent msg st ss (BitVec.ofNat 256 w) (g - 131) caller cmsg child ∧
        MakeHaltS msg caller child fin ∧
        (∀ o : SolarTV.Machine.Oracle,
          AssembleCodeCopy.CodeOk o AssembleTraceCreateMir2.factoryCode2 →
          ∃ ev, (SolarTV.MIR.Lowered.Module.run o AssembleTraceCreateMir2.stage0 call 7).map
              (fun r => r.2.world) = some [ev] ∧
            SameCreate
              (Trace.TReq.ofCreate (buildCreateRequest (makeCtx core base w) "Child" [] 0 (some w)))
              ev msg.currentTarget cmsg) ∧
        (child.error.isSome = true → ∀ slot,
          ethStorage (incorporateChild .fusaka caller child).state msg.currentTarget slot =
            SolarTV.slotValue call.storage slot) ∧
        (∀ o : SolarTV.Machine.Oracle, BytesAgreeS o call msg caller child →
          (SolarTV.MIR.Lowered.Module.run o AssembleTraceCreateMir2.stage0 call 7).map
              (fun r => ((SolarTV.Machine.observe call r.2 r.1).success,
                (SolarTV.Machine.observe call r.2 r.1).output,
                (SolarTV.Machine.observe call r.2 r.1).storage)) =
            some (fin.error.isNone, byteArrayToBytes fin.output, bytesStore msg st fin)) ∧
        (∀ (σ : Trace.Strategy) (f : Nat), SourceAgreeS (createAns σ [] (makeCtx core base w)
            (makeEntry (makeCtx core base w) st0 w r) "Child" w) msg caller child →
          (SolidCore.Refinement.Source.ABI.Oracle.callCalldata (Trace.ansOf σ) (f + 3) core base st0
              selfAddress callerAddress 0 (makeCalldata w)).map
              (fun res => ((SolidCore.Refinement.Source.observe call res).success,
                (SolidCore.Refinement.Source.observe call res).output,
                (SolidCore.Refinement.Source.observe call res).storage)) =
            some (fin.error.isNone, byteArrayToBytes fin.output, bytesStore msg st fin))) := by
  have hdata : msg.data = Abi.calldata 0x516517ab [w] := hsame.data ▸ hcd
  have hv : msg.value = 0 := BitVec.eq_of_toNat_eq (by rw [← hsame.value, hvc]; rfl)
  have hsalt : loadWord msg.data 4 32 = BitVec.ofNat 256 w := by rw [hdata]; exact calldata_salt hw
  have hsel : bytesToNat (bufferRead msg.data 0 4) = 0x516517ab := by
    rw [hdata]; exact calldata_sel hw
  have hsize : 36 ≤ msg.data.size := by rw [hdata, calldata_size hw]
  have hsz : msg.data.size < 2 ^ 256 := by rw [hdata, calldata_size hw]; decide
  have hmsel := AssembleTraceCreateCompose.make_sel hw hcd
  have hmsize := AssembleTraceCreateCompose.make_size hw hcd
  refine ⟨AssembleTraceCreateCompose.make_calldata_list hcd, mir_salt hw hcd, hsalt,
    (source_req core base hw).2.2.1, ?_⟩
  refine HoareUnder.consequence
    (make_halts_state callee msg hv hsel hsize hsz hstatic hnonce hdepth hdeploy hg ss hcopy)
    (fun _ h => h) ?_
  rintro fin ⟨hrun, caller, cmsg, child, hc, hs, hfin⟩
  rw [hsalt] at hs
  refine ⟨hrun, caller, cmsg, child, hc, hs, hfin, fun o hco => same_create hw hco hcd hvc hs,
    fun he slot => ?_, fun o hag => ?_, fun σ f hsa => ?_⟩
  · rw [ethStorage, post_rollback hs (hroll _ _ _ hc) he, ← hsto slot]
    rfl
  · refine map_triple ?_ (mir_storage_agree hag hsto hfin hvc hmsel hmsize)
    rw [mir_bytes_core hag.toBytesAgree hvc hmsel hmsize, frame_obs hfin.1]
  · refine map_triple ?_ ?_
    · rw [← AssembleTraceCreateCompose.make_calldata_list hcd]
      exact make_source_frame σ f hfind hbody hparams hcl hrets hrty hw call hcd hvc
        hsa.toSourceAgree hfin.1
    · have hlt : u256ToWord (makeResp σ core base st0 w r).address < 2 ^ 160 := by
        rw [show makeResp σ core base st0 w r = createAns σ [] (makeCtx core base w)
          (makeEntry (makeCtx core base w) st0 w r) "Child" w from rfl, hsa.addr]
        exact createdWord_lt _ _
      rw [make_source_storage σ f hfind hbody hparams hcl hrets hrty hw call hlt]
      exact congrArg some (source_storage_agree hsa hsto hfin)

/-! ### Non-vacuity -/

/-- The runner whose children all end with no error rolls back (vacuously). -/
theorem calleeOk_rolls : ∀ caller cmsg child, calleeOk caller cmsg child → RollsBack caller cmsg child :=
  fun _ _ child hc he => by
    rw [show child.error = none from hc] at he
    exact absurd he (by decide)

/-- No account of the example state holds a storage word. -/
theorem ethStorage_emptyTx (a : Address) (slot : Nat) : ethStorage emptyTx a slot = 0 := by
  simp [ethStorage, emptyTx, State.TransactionState.ofBlock, State.TransactionState.getStorage,
    State.StorageMap.slot, State.State.getStorage]

/-- The MIR call of make(7) has the example state's storage. -/
theorem exSameStore : SameStore (AssembleTraceCreateCompose.makeCall 7) (exMsg 7) emptyTx := by
  intro slot
  rw [ethStorage_emptyTx]
  rfl

/-- The oracle of a bytes run, with its storage after the creation: `bytesOracle`, and the storage of
the current target in the state the child frame left. -/
def bytesOracleS (msg : Message .fusaka) (caller child : Evm .fusaka Nat) : SolarTV.Machine.Oracle :=
  AssembleCodeCopy.codeOracle AssembleTraceCreateMir2.factoryCode2
    { rdOracle (byteArrayToBytes (bubbled child)) (createdWord (made msg) child) with
      storageAfter := fun _ k => BitVec.ofNat 256
        (ethStorage (incorporateChild .fusaka caller child).state msg.currentTarget k.toNat) }

/-- It reads the second runtime as its code. -/
theorem bytesOracleS_code (msg : Message .fusaka) (caller child : Evm .fusaka Nat) :
    AssembleCodeCopy.CodeOk (bytesOracleS msg caller child) AssembleTraceCreateMir2.factoryCode2 :=
  AssembleCodeCopy.codeOracle_ok _ _

/-- **Non-vacuity of `BytesAgreeS`.** Every bytes run has an oracle that agrees with it, storage
included. -/
theorem bytesOracleS_agree (call : SolarTV.Call) (msg : Message .fusaka)
    (caller child : Evm .fusaka Nat) : BytesAgreeS (bytesOracleS msg caller child) call msg caller child where
  addr := by
    show BitVec.ofNat 256 ((createdWord (made msg) child).toNat % 2 ^ 160) = _
    rw [Nat.mod_eq_of_lt (createdWord_lt _ _)]
    simp
  data := fun _ => by
    have h1 : "returndatasize" ≠ "code" := by decide
    have h2 : "returndata" ≠ "code" := by decide
    simp only [SolarTV.Machine.returndataSize, SolarTV.Machine.returndataByte, bytesOracleS,
      AssembleCodeCopy.codeOracle_env _ _ h1, AssembleCodeCopy.codeOracle_env _ _ h2, rdOracle]
    have h3 : ¬ ("returndata" = "returndatasize") := by decide
    simp only [h3, ↓reduceIte]
    exact rd_list _ (bytes_lt _) (bubbled_len _)
  storage := fun slot => by
    show (BitVec.ofNat 256 (ethStorage (incorporateChild .fusaka caller child).state msg.currentTarget
      (BitVec.ofNat 256 slot).toNat)).toNat = _
    have hlt : ∀ n, ethStorage (incorporateChild .fusaka caller child).state msg.currentTarget n <
        2 ^ 256 := fun n => BitVec.isLt _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt _), BitVec.toNat_ofNat]
    unfold ethStorage
    rw [Nat.mod_mod]

/-- The strategy that answers every request as one bytes run of make did, with the world `post` after
a successful creation. -/
def σOfS (msg : Message .fusaka) (child : Evm .fusaka Nat) (post : SolidCore.Solidity.Shared.OpenWorld) :
    Trace.Strategy := fun _ _ sent =>
  if createdWord (made msg) child = 0 then
    Trace.TOut.child false (byteArrayToBytes (bubbled child)) sent none
  else Trace.TOut.child true [] post (some (createdWord (made msg) child).toNat)

/-- **Non-vacuity of `SourceAgreeS`.** For every run and every world whose storage is the post-child
state's, `σOfS`'s answer to every creation agrees with the run. -/
theorem σOfS_agree (msg : Message .fusaka) (caller child : Evm .fusaka Nat)
    (post : SolidCore.Solidity.Shared.OpenWorld)
    (hpost : ∀ slot, storageIn post slot =
      ethStorage (incorporateChild .fusaka caller child).state msg.currentTarget slot)
    (h ctx rt name w) :
    SourceAgreeS (createAns (σOfS msg child post) h ctx rt name w) msg caller child := by
  by_cases hz : createdWord (made msg) child = 0
  · refine ⟨⟨?_, fun _ => ?_⟩, fun hne => absurd ?_ hne⟩
    · simp only [createAns, σOfS, hz, ↓reduceIte, Trace.TOut.toCreateResponse, Option.getD_none]
      decide
    · simp only [createAns, σOfS, hz, ↓reduceIte, Trace.TOut.toCreateResponse, Bool.false_eq_true]
      exact bytes_roundtrip _ (bytes_lt _)
    · simp only [createAns, σOfS, hz, ↓reduceIte, Trace.TOut.toCreateResponse, Option.getD_none]
      decide
  · refine ⟨⟨?_, fun _ => ?_⟩, fun _ slot => ?_⟩
    · simp only [createAns, σOfS, hz, ↓reduceIte, Trace.TOut.toCreateResponse, Option.getD_some,
        SolidCore.Solidity.Source.u256ToWord_wordToU256, SolidCore.Solidity.Shared.norm]
      exact Nat.mod_eq_of_lt (BitVec.isLt _)
    · simp only [createAns, σOfS, hz, ↓reduceIte, Trace.TOut.toCreateResponse, bubbled_of_ne hz]
    · simp only [createAns, σOfS, hz, ↓reduceIte, Trace.TOut.toCreateResponse]
      exact hpost slot

/-- The empty world holds no storage word. -/
theorem storageIn_default (slot : Nat) :
    storageIn (default : SolidCore.Solidity.Shared.OpenWorld) slot = 0 := by
  show (SolidCore.Solidity.Source.StorageMap.lookup? ({} : SolidCore.Solidity.Source.StorageMap)
    slot).getD 0 = 0
  simp [SolidCore.Solidity.Source.StorageMap.lookup?]

/-- A child frame that ended with no error, in the example state. -/
def exOkChild : Evm .fusaka Nat := startFrame (exMsg 7) emptyTx Substate.empty 0

/-- `SourceAgreeS`'s hypotheses hold for the successful example child and the empty world. -/
example (caller : Evm .fusaka Nat) (h ctx rt name w) :
    SourceAgreeS (createAns (σOfS (exMsg 7) exOkChild default) h ctx rt name w) (exMsg 7) caller
      exOkChild :=
  σOfS_agree _ _ _ _ (fun slot => by
    rw [storageIn_default]
    have : (incorporateChild .fusaka caller exOkChild).state = emptyTx := by
      unfold incorporateChild
      split <;> rfl
    rw [this, ethStorage_emptyTx]) _ _ _ _ _

open SolidCore.Refinement.TraceCreate in
/-- **Non-vacuity of `make_end_bound`**: all its hypotheses hold at once, for the example message, a
runner whose children end with no error, `factoryCore`, the MIR call of make(7) (the same call as the
message, `makeCall_same`) and the example state's empty storage. -/
example := make_end_bound calleeOk (exMsg 7) rfl (by rw [emptyTx_account]; decide)
    (by show 0 + 1 ≤ STACK_DEPTH_LIMIT; decide) (exDeploy 7) le_rfl Substate.empty
    (calleeOk_copy (exMsg 7) le_rfl) calleeOk_rolls (st0 := SolidCore.Solidity.Source.State.empty)
    (base := factoryCore.context) factoryCore_find rfl rfl rfl rfl rfl (w := 7) (by decide)
    (AssembleTraceCreateCompose.makeCall 7) rfl rfl makeCall_same exSameStore

/-- **Non-vacuity of the quantified agreements of `make_end_bound`**: every run (caller and child
frame) has an oracle that reads the second runtime and agrees with it, storage included. -/
example (call : SolarTV.Call) (msg : Message .fusaka) (caller child : Evm .fusaka Nat) :
    ∃ o, AssembleCodeCopy.CodeOk o AssembleTraceCreateMir2.factoryCode2 ∧
      BytesAgreeS o call msg caller child :=
  ⟨_, bytesOracleS_code msg caller child, bytesOracleS_agree call msg caller child⟩

end Bound

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.bubbled_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bubbled_eq

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.frame_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms frame_obs

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.make_halts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_halts

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.mir_sel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mir_sel

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.mir_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mir_size

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.memWordBytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms memWordBytes

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.mir_bytes_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mir_bytes_core

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.make_mir_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_mir_bytes

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.make_mir_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_mir_frame

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.bytesOracle_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bytesOracle_code

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.createdWord_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms createdWord_lt

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.bytes_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bytes_lt

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.bubbled_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bubbled_len

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.rd_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rd_list

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.bytesOracle_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bytesOracle_agree

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.makeAgree_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms makeAgree_of

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.make_source_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_source_bytes

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.make_source_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_source_frame

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.bubbled_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bubbled_of_ne

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.σOf_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms σOf_agree

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.make_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_end

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.exCallOf_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms exCallOf_same

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.gasAfter_ge33' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms gasAfter_ge33

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.calleeOk_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms calleeOk_copy

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.exDeploy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exDeploy

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.exChild_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exChild_word

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.exFin_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exFin_halt

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.makeCall_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms makeCall_same

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.calldata_sel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms calldata_sel

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.calldata_salt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms calldata_salt

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.calldata_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms calldata_size

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.mir_salt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mir_salt

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.source_req' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms source_req

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.same_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms same_create

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.bb4_storage' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bb4_storage

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.step_make2_sto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_make2_sto

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.step_make1_sto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_make1_sto

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.make_storage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_storage

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.make_mir_storage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_mir_storage

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.makeState_loadSlot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms makeState_loadSlot

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.make_source_storage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_source_storage

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.make_halts_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_halts_state

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.mir_storage_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mir_storage_agree

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.source_storage_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms source_storage_agree

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.getStorage_processCreateMessage_of_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms getStorage_processCreateMessage_of_error

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.meets_rollsBack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms meets_rollsBack

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.getStorage_incrementNonce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms getStorage_incrementNonce

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.post_rollback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms post_rollback

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.mir_rollback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mir_rollback

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.map_triple' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms map_triple

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.make_end_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_end_bound

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.calleeOk_rolls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms calleeOk_rolls

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.ethStorage_emptyTx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ethStorage_emptyTx

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.exSameStore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exSameStore

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.bytesOracleS_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bytesOracleS_code

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.bytesOracleS_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bytesOracleS_agree

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.σOfS_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms σOfS_agree

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateEnd.storageIn_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms storageIn_default

end SolidCore.Refinement.Solar.AssembleTraceCreateEnd
