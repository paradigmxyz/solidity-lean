import SolidCore.Refinement.Solar.AssembleTraceCreateConcrete

/-!
# Factory.make: source = MIR = bytes on the real Fusaka run of make(7)

`make_end_bound` (AssembleTraceCreateEnd) binds the three layers to one call, but its non-vacuity
example takes a synthetic callee. Here it is instantiated on ONE execution: the call `cMsg` of
`AssembleTraceCreateConcrete` (`make(7)`, an empty state, 100000 gas), run by EthLib's real runner
`processRunner .fusaka` (the CREATE2 of Child through `processCreateMessage`).

* The callee. `make_end_bound` asks `CopyGas` of every frame its callee allows whose created word is
  zero, which is false of the bare real runner (a child given much gas may revert with a large
  output). `WitCallee` is the real runner's relation `RealCallee` with `RollsBack` and that gas fact;
  `childRun` runs Child's creation messages (`ChildMsg`) as `processRunner` does and aborts on every
  other message, and meets `WitCallee` (`meets_wit`).
* `make_both`: on `cMsg`, `childRun` and `processRunner` end in the same frame, so the SpecUnder
  triple of `make_end_bound` (under `childRun`) speaks of the real run's final frame.
* `child_create_zero`: Child's creation keeps every zero storage word zero (its init code writes no
  storage; the deposit and the new account's preparation leave storage words zero).
* `make_witness_real` (headline): for that frame `fin` of the real run, with the caller and the
  child frame of its CREATE2 (the real runner's frame: `RealCallee`), the MIR run of `stage0` on the
  call of `Abi.calldata 0x516517ab [7]` under the oracle `bytesOracleS` of that run, and SolidCore's
  call of `make(7)` (`makeCalldata 7`, the same bytes) under the strategy `σOfS` of that run, both
  show `fin`'s success, returned bytes and storage, which are `true`, the 32-byte word of
  `0xb4c4fa8dcebde7307daa48c9c6de65e5c3d11843` (`made_word`) and all-zero storage; and the source's
  request, the MIR run's one creation event and the EthLib CREATE2 message are one creation
  (`SameCreate`).

The checked contract stays a parameter (`core` with `make_end_bound`'s premises on its `make`
function); `factoryCore` meets them (the example at the end).
-/

namespace SolidCore.Refinement.Solar.AssembleTraceCreateWitness

open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic GasCosts
open SolidCore.Refinement.Evm SolidCore.Refinement.Evm.Logic
open SolidCore.Refinement.Solar.AssembleTraceCreateBytes
open SolidCore.Refinement.Solar.AssembleTraceCreateEnd
open SolidCore.Refinement.Solar.AssembleTraceCreateConcrete
open SolidCore.Solidity.Source (byteArrayToBytes u256ToWord)

/-! ## Storage words that stay zero -/

/-- A change of an account keeps a zero storage word zero. -/
theorem zero_modifyState {tx tx' : State.TransactionState} {x : Address} {f}
    (h : tx.modifyState .fusaka x f = .ok tx') {a : Address} {k : Bytes32}
    (h0 : tx.getStorage a k = 0) : tx'.getStorage a k = 0 := by
  rw [State.TransactionState.getStorage_modifyState h]
  split
  · rfl
  · exact h0

/-- Setting code keeps a zero storage word zero. -/
theorem zero_setCode {tx tx' : State.TransactionState} {x : Address} {c : ByteArray}
    (h : tx.setCode .fusaka x c = .ok tx') {a : Address} {k : Bytes32}
    (h0 : tx.getStorage a k = 0) : tx'.getStorage a k = 0 := by
  dsimp only [State.TransactionState.setCode] at h
  split at h
  · exact zero_modifyState h h0
  · exact zero_modifyState h h0

/-- Preparing a new account keeps a zero storage word zero. -/
theorem zero_prepareCreation {st prepared : State.TransactionState} {x : Address}
    (h : prepareCreation .fusaka st x = .ok prepared) {a : Address} {k : Bytes32}
    (h0 : st.getStorage a k = 0) : prepared.getStorage a k = 0 := by
  unfold prepareCreation at h
  have hs : Fork.fusaka ≥ Fork.spuriousDragon := by decide
  simp only [hs, ↓reduceIte] at h
  cases hi : ((st.destroyStorage x).markAccountCreated x).incrementNonce .fusaka x with
  | error e => simp [hi, Except.mapError] at h
  | ok tx' =>
    simp only [hi, Except.mapError, Except.ok.injEq] at h
    subst h
    refine zero_modifyState hi ?_
    show (st.destroyStorage x).getStorage a k = 0
    by_cases hax : a = x
    · subst hax
      exact State.TransactionState.getStorage_destroyStorage _ _ _
    · rw [State.TransactionState.getStorage_destroyStorage_of_ne _ hax]
      exact h0

/-- The example state holds no storage word. -/
theorem emptyTx_getStorage (a : Address) (k : Bytes32) : emptyTx.getStorage a k = 0 := by
  simp [emptyTx, State.TransactionState.ofBlock, State.TransactionState.getStorage,
    State.StorageMap.slot, State.State.getStorage]

/-- **Child's creation, with its storage.** `child_create`, and the creation keeps every zero
storage word of the state it starts from zero. -/
theorem child_create_zero {cmsg : Message .fusaka} (st : State.TransactionState) (ss : Substate)
    (hcode : cmsg.code = childCode) (hv : cmsg.value = 0) (hca : cmsg.codeAddress = none)
    (hg : 6237 ≤ cmsg.gas) :
    ∃ r, processCreateMessage (Meter := Nat) .fusaka cmsg st ss = .ok r ∧ r.1.error = none ∧
      ∀ a k, st.getStorage a k = 0 → r.1.state.getStorage a k = 0 := by
  obtain ⟨prepared, hp⟩ : ∃ p, prepareCreation .fusaka st cmsg.currentTarget = .ok p := by
    obtain ⟨t, ht⟩ := State.TransactionState.incrementNonce_isOk .fusaka
      ((st.destroyStorage cmsg.currentTarget).markAccountCreated cmsg.currentTarget)
      cmsg.currentTarget
    have hsd : Fork.spuriousDragon ≤ Fork.fusaka := by decide
    exact ⟨t, by simp only [prepareCreation, ge_iff_le, hsd, ↓reduceIte, ht, Except.mapError]⟩
  have hss : startState .fusaka cmsg prepared = prepared := by
    simp [startState, show ¬ (Fork.fusaka < Fork.paris) by decide]
  have hstart : At childCodeN cmsg 0 [] .empty cmsg.gas prepared ss .empty
      (startFrame cmsg (startState .fusaka cmsg prepared) ss
        (GasMeter.start cmsg.gas cmsg.reservoir)) := by
    rw [hss]
    have hc : cmsg.code = childCodeN := hcode.trans childCode_eq
    exact ⟨hc, by show validJumpDestinations cmsg.code = _; rw [hc], rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨stopped, ⟨_, herr, hout, hgas, hst, _⟩, hpm⟩ :=
    processMessage_of_spec' (child_init hv (by omega)) (by simp [hv])
      (by simp [precompileAddress, hca]) hstart
  have herr' : stopped.error = none := by simpa using herr
  have hrb : rollbackOnError prepared stopped = stopped := by simp [rollbackOnError, herr']
  rw [hrb] at hpm
  obtain ⟨after, hdep, hae, -, -⟩ := deposit_ok (snap := st) herr' hout (by omega)
  have hzero : ∀ a k, st.getStorage a k = 0 → after.state.getStorage a k = 0 := by
    intro a k h0
    rcases SolidCore.Refinement.Solar.AssembleTraceCreate.depositCode_cases hdep with
      ⟨-, -, hsc⟩ | ⟨he, -⟩
    · exact zero_setCode hsc (by rw [hst]; exact zero_prepareCreation hp h0)
    · simp [hae] at he
  cases hpmr : processMessage (Meter := Nat) .fusaka cmsg prepared ss with
  | error e => rw [hpmr] at hpm; cases hpm
  | ok r =>
    rw [hpmr] at hpm
    obtain ⟨ev, hev⟩ := r
    simp only [Except.map, Except.ok.injEq] at hpm
    subst hpm
    rw [processCreateMessage]
    simp only [hp, hpmr, bind, Except.bind]
    split
    · rename_i e he
      rw [hdep] at he
      cases he
    · rename_i a ha
      rw [hdep] at ha
      cases ha
      exact ⟨_, rfl, hae, hzero⟩

/-! ## A runner of Child's creations that meets make_end_bound's callee -/

/-- The messages of make's CREATE2: creations of Child's init code with no value, no code address
and at least 6237 gas. -/
def ChildMsg (m : Message .fusaka) : Prop :=
  m.target = none ∧ m.code = childCode ∧ m.value = 0 ∧ m.codeAddress = none ∧ 6237 ≤ m.gas

open Classical in
/-- EthLib's runner on Child's creations (`processRunner`, so `processCreateMessage` at Fusaka),
aborting on every other message. -/
noncomputable def childRun (bound : Nat) : MessageRunner .fusaka Nat bound := fun caller m lt =>
  if ChildMsg m then processRunner .fusaka bound caller m lt else .error (.unspecifiedOpcode 0)

/-- The callee of the witness: the real runner's frames (`RealCallee`), which roll back a failure
(`RollsBack`), and give the bubbling path of `cMsg` its gas when the created word is zero. -/
def WitCallee (caller : Evm .fusaka Nat) (m : Message .fusaka) (child : Evm .fusaka Nat) : Prop :=
  RealCallee caller m child ∧ RollsBack caller m child ∧
    (createdWord (made cMsg) child = 0 → CopyGas cMsg.gas child)

/-- **`childRun` meets `WitCallee`** at every bound: on Child's creations it is the real runner,
whose frames meet `RealCallee` and `RollsBack` and end with no error (so the created word is the
nonzero address); on other messages it aborts. -/
theorem meets_wit (bound : Nat) : Meets (bound := bound) WitCallee (childRun bound) := by
  refine ⟨fun caller m lt ended h => ?_, fun caller m lt e h => ?_⟩
  · unfold childRun at h
    split at h
    · rename_i hm
      obtain ⟨ht, hc, hv, hca, hg⟩ := hm
      have hr := (meets_real bound).ok caller m lt ended h
      refine ⟨hr, (meets_rollsBack bound).ok caller m lt ended h, fun hz => absurd ?_ made_ne⟩
      have hce := hr.2 ht hc hv hca hg
      have hw : createdWord (made cMsg) ended.1 = (made cMsg).toU256 := by
        simp [createdWord, hce]
      exact hw.symm.trans hz
    · cases h
  · unfold childRun at h
    split at h
    · exact (meets_process .fusaka bound).aborts _ _ _ _ h
    · cases h
      rfl

/-! ## The two runners end the run of cMsg in the same frame -/

/-- `create2_real`, for both `processRunner` and `childRun`, with the same frame after the CREATE2:
the message it sends is one of Child's creations, on which the two runners agree. -/
theorem create2_both {msg : Message .fusaka} {salt : U256} {g : Nat}
    {st : State.TransactionState} {ss : Substate} {rd : ByteArray}
    (hstatic : msg.isStatic = false)
    (hnonce : (st.getAccount msg.currentTarget).nonce ≠ MAX_NONCE)
    (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hdeploy : st.accountDeployable (create2Address msg.currentTarget salt childCode) = true)
    (hg : 32016 + 6400 ≤ g) {bound : Nat} {evm : Evm .fusaka Nat}
    (hat : At factoryCode msg 46 [0, 128#256, 48#256, salt, 128#256, selWord] memAtCreate g st ss rd
      evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    ∃ (child after : Evm .fusaka Nat) (st' : State.TransactionState) (ss' : Substate)
      (within' : GasMeter.gasHeld after.gas ≤ bound),
      child.error = none ∧
      At factoryCode msg 47 [(create2Address msg.currentTarget salt childCode).toU256, 128#256,
        selWord] memAtCreate (g - 32016 - createMessageGas .fusaka (g - 32016) + child.gas) st' ss'
        .empty after ∧
      runFrame (step .fusaka) (step_decreases .fusaka) bound (processRunner .fusaka bound) evm
          within =
        runFrame (step .fusaka) (step_decreases .fusaka) bound (processRunner .fusaka bound) after
          within' ∧
      runFrame (step .fusaka) (step_decreases .fusaka) bound (childRun bound) evm within =
        runFrame (step .fusaka) (step_decreases .fusaka) bound (childRun bound) after within' := by
  obtain ⟨hc, hj, hm, hpc, hst, hmem, hgs, hrun, herr, hout, hs, hss, -⟩ := hat
  subst hm hs hss
  have hst' : evm.stack.val = 0 :: 128#256 :: 48#256 ::
      ((if true then [salt] else []) ++ [128#256, selWord]) := by rw [hst]; rfl
  have haddr : creationAddress evm.message.currentTarget
      (evm.state.getAccount evm.message.currentTarget).nonce (if true then some salt else none)
      (memoryReadBytes (memoryExtend evm.memory
        (extendMemory evm.memory.size [(128#256, 48#256)]).expandBy) (128#256).toNat
        (48#256).toNat) = .ok (create2Address evm.message.currentTarget salt childCode) := by
    rw [hmem, create2_read]; rfl
  have hcost : createBaseCost .fusaka +
      (if true then OPCODE_KECCAK256_PER_WORD * wordCount (48#256).toNat else 0) +
      (if Fork.fusaka ≥ .shapella then initCodeCost (48#256).toNat else 0) +
      (extendMemory evm.memory.size [(128#256, 48#256)]).cost = 32016 := by
    rw [hmem]; simp only [↓reduceIte]; exact create2_cost
  obtain ⟨caller, cmsg, hstep, c1, c2, c3, c4, c5, c6, c7, c8, c9, co, c10, c11, m1, m2, m3, m4,
      m5, m6, m7, m8, m9, m10⟩ :=
    createStep_child (fork := .fusaka) (create2 := true) (by decide) (by decide) hst' hstatic
      (fun _ => by decide) (by simp [BitVec.le_def]) hnonce hdepth haddr hdeploy
      (by rw [hcost, hgs]; omega)
  rw [hcost] at c7 m1
  have hbyte : factoryCode[46]'(by evm_code [factoryCode, factoryNat]) = 0xf5 := by
    evm_code [factoryCode, factoryNat]
  have hsent : step .fusaka evm = .ok (.child caller cmsg
      (resumeCreate .fusaka caller 0 (create2Address evm.message.currentTarget salt childCode))) := by
    rw [step_of_messageInstruction (by rw [hc, hpc]; evm_code [factoryCode, factoryNat])
      (by simp only [hc, hpc, hbyte]; exact ofByte_of_decode (op := .create2) rfl (by decide))
      instruction_create2 (messageInstruction_create2 (by decide))]
    exact hstep
  have hcode : cmsg.code = childCode := by rw [m6, hmem, create2_read]
  have hcg : 6237 ≤ cmsg.gas := by
    rw [m1, hgs, createMessageGas_of_tangerineWhistle (by decide)]
    omega
  obtain ⟨r, hr, hre, -⟩ := child_create caller.state caller.substate.child hcode m8 m5 hcg
  have lt : cmsg.gas < bound := by
    have := (step_decreases .fusaka hrun hsent).1
    simp only [GasMeter.gasHeld] at within this
    omega
  have hran : processRunner .fusaka bound caller cmsg lt = .ok r := by
    simp only [processRunner, m3]
    exact hr
  have hran' : childRun bound caller cmsg lt = .ok r := by
    unfold childRun
    simp only [show ChildMsg cmsg from ⟨m3, hcode, m8, m5, hcg⟩, ↓reduceIte]
    exact hran
  have hlen : caller.stack.val.length < STACK_LIMIT := by rw [c5]; decide
  obtain ⟨after, hres, a1, a2, a3, a4, a5, a6, a7, a8, a9, ao, a10, a11, a12⟩ :=
    resumeCreate_eq (child := r.1)
      (address := create2Address evm.message.currentTarget salt childCode) hlen
  have hnone : r.1.error.isNone = true := by rw [hre]; rfl
  refine ⟨r.1, after, _, _, _, hre, ⟨by rw [a1, c1, hc], by rw [a2, c2, hj], by rw [a3, c3],
    by rw [a4, c4, hpc], by rw [a5, c5, hnone]; rfl, by rw [a6, c6, hmem, create2_expand,
      memoryExtend_zero], by rw [a7, c7, hgs], by rw [a8, c8, hrun], by rw [a9, c9, herr],
    by rw [ao, co, hout], a10, a11, by rw [a12, hnone]; rfl⟩,
    runFrame_of_step_eq_child hrun hsent lt hran hres,
    runFrame_of_step_eq_child hrun hsent lt hran' hres⟩

/-- The start frame of `cMsg` holds its gas. -/
theorem cWithin : GasMeter.gasHeld (startFrame cMsg emptyTx Substate.empty cMsg.gas).gas ≤ cMsg.gas :=
  Nat.le_refl _

/-- **The two runners end the run of `cMsg` in the same frame.** -/
theorem make_both :
    ∃ fin, runFrame (step .fusaka) (step_decreases .fusaka) cMsg.gas (processRunner .fusaka cMsg.gas)
        (startFrame cMsg emptyTx Substate.empty cMsg.gas) cWithin = .ok fin ∧
      runFrame (step .fusaka) (step_decreases .fusaka) cMsg.gas (childRun cMsg.gas)
        (startFrame cMsg emptyTx Substate.empty cMsg.gas) cWithin = .ok fin := by
  obtain ⟨f46, hr1, hat46⟩ := reaches_create2 cMsg rfl (exMsg_sel 7) (by rw [cMsg_size])
    (by rw [cMsg_size]; decide) (g := cMsg.gas) (by decide) emptyTx Substate.empty _
    (at_start (m := cMsg) rfl emptyTx Substate.empty)
  rw [runFrame_eq_of_reaches Step.gasHeld_le Step.runFrame_eq hr1,
    runFrame_eq_of_reaches Step.gasHeld_le Step.runFrame_eq hr1]
  obtain ⟨child, after, st', ss', within', -, hat47, heq1, heq2⟩ := create2_both (msg := cMsg) rfl
    (by rw [emptyTx_account]; decide) (by show 0 + 1 ≤ STACK_DEPTH_LIMIT; decide) cMsg_deploy
    (by decide) hat46 (Nat.le_trans (hr1.gasHeld_le Step.gasHeld_le) cWithin)
  rw [heq1, heq2]
  have hg29 : 29 ≤ cMsg.gas - 131 - 32016 - createMessageGas .fusaka (cMsg.gas - 131 - 32016) +
      child.gas := by
    rw [createMessageGas_of_tangerineWhistle (by decide)]
    show 29 ≤ 100000 - 131 - 32016 - (100000 - 131 - 32016 - (100000 - 131 - 32016) / 64) + _
    omega
  obtain ⟨fin, hr2, hrun, -⟩ := tail_return made_ne memAtCreate_size hg29 after hat47
  exact ⟨fin, runFrame_of_reaches hr2 hrun _, runFrame_of_reaches hr2 hrun _⟩

/-! ## The witness -/

section Witness

open SolidCore.Refinement.TraceCreate
open SolidCore.Solidity.Source (Contract Context FunctionDef BindingDecl buildCreateRequest)
open EvmCompiler.Simulation
open SolidCore.Refinement.Solar.AssembleTraceCreateCompose (makeCall)

/-- The MIR call of make(7) is `cMsg`'s call: the same bytes, no value. -/
theorem cSame : SameCall (makeCall 7) cMsg := ⟨makeCall_same.data, rfl⟩

/-- The MIR call's empty storage is the empty state's storage of `cMsg`'s account. -/
theorem cSameStore : SameStore (makeCall 7) cMsg emptyTx := by
  intro slot
  rw [ethStorage_emptyTx]
  rfl

/-- **Factory.make(7), source = MIR = bytes, on the real Fusaka run.** Let `fin` be the frame
EthLib's interpreter ends `cMsg` in (`runFrame` at Fusaka with the real runner `processRunner`,
which runs the CREATE2 through `processCreateMessage`), and `caller`, `cmsg`, `child` the creator,
the message and the child frame of its CREATE2 (`child` is the real runner's frame, `RealCallee`).
For a checked contract whose `make` function is Factory's (`make_end_bound`'s premises on `core`),
the MIR run of `stage0` on the call of `Abi.calldata 0x516517ab [7]` (the bytes of `cMsg`, which
SolidCore reads as `makeCalldata 7`) under the oracle `bytesOracleS` of that run, and SolidCore's
call under the strategy `σOfS` of that run, show `fin`'s success, returned bytes and storage
(`bytesStore`), which are `true`, the 32-byte word of the CREATE2 address
`0xb4c4fa8dcebde7307daa48c9c6de65e5c3d11843` and the zero storage; and the source's request, the MIR
run's one creation event and `cmsg` are one creation (`SameCreate`). -/
theorem make_witness_real {core : Contract} {base : Context} {st0 : SolidCore.Solidity.Source.State}
    {fn : FunctionDef}
    (hfind : core.findFunctionBySelector? 0x516517ab = some fn)
    (hbody : fn.body = createFnBody2 "Child" "s" true)
    (hparams : fn.params = [{ name := "s", ty := .uint256 }])
    (hcl : fn.paramAbiCleanups = [.uint 256])
    {r : BindingDecl} (hrets : fn.returns = [r]) (hrty : r.ty = .address) :
    cMsg.data = Abi.calldata 0x516517ab [7] ∧
    (makeCall 7).calldata = Abi.calldata 0x516517ab [7] ∧
    (makeCall 7).calldata.data.toList.map (·.toNat) = makeCalldata 7 ∧
    ∃ fin caller cmsg child,
      runFrame (step .fusaka) (step_decreases .fusaka) cMsg.gas (processRunner .fusaka cMsg.gas)
        (startFrame cMsg emptyTx Substate.empty cMsg.gas) cWithin = .ok fin ∧
      RealCallee caller cmsg child ∧
      Sent cMsg emptyTx Substate.empty (BitVec.ofNat 256 7) (cMsg.gas - 131) caller cmsg child ∧
      MakeHaltS cMsg caller child fin ∧
      (fin.running, fin.error, fin.output) =
        (false, none, wordBytes 0xb4c4fa8dcebde7307daa48c9c6de65e5c3d11843#256) ∧
      (fin.error.isNone, byteArrayToBytes fin.output, bytesStore cMsg emptyTx fin) =
        (true, byteArrayToBytes (wordBytes 0xb4c4fa8dcebde7307daa48c9c6de65e5c3d11843#256),
          fun _ => 0) ∧
      (∃ ev, (SolarTV.MIR.Lowered.Module.run (bytesOracleS cMsg caller child)
          AssembleTraceCreateMir2.stage0 (makeCall 7) 7).map (fun r => r.2.world) = some [ev] ∧
        SameCreate
          (Trace.TReq.ofCreate (buildCreateRequest (makeCtx core base 7) "Child" [] 0 (some 7)))
          ev cMsg.currentTarget cmsg) ∧
      (SolarTV.MIR.Lowered.Module.run (bytesOracleS cMsg caller child)
          AssembleTraceCreateMir2.stage0 (makeCall 7) 7).map
          (fun r => ((SolarTV.Machine.observe (makeCall 7) r.2 r.1).success,
            (SolarTV.Machine.observe (makeCall 7) r.2 r.1).output,
            (SolarTV.Machine.observe (makeCall 7) r.2 r.1).storage)) =
        some (fin.error.isNone, byteArrayToBytes fin.output, bytesStore cMsg emptyTx fin) ∧
      ∀ f : Nat,
        (SolidCore.Refinement.Source.ABI.Oracle.callCalldata
            (Trace.ansOf (σOfS cMsg child default)) (f + 3) core base st0 selfAddress
            callerAddress 0 (makeCalldata 7)).map
            (fun res => ((SolidCore.Refinement.Source.observe (makeCall 7) res).success,
              (SolidCore.Refinement.Source.observe (makeCall 7) res).output,
              (SolidCore.Refinement.Source.observe (makeCall 7) res).storage)) =
          some (fin.error.isNone, byteArrayToBytes fin.output, bytesStore cMsg emptyTx fin) := by
  obtain ⟨hcdl, -, -, -, hspec⟩ := make_end_bound WitCallee cMsg rfl (st := emptyTx)
    (by rw [emptyTx_account]; decide) (by show 0 + 1 ≤ STACK_DEPTH_LIMIT; decide) cMsg_deploy
    (g := cMsg.gas) (by decide) Substate.empty (fun _ _ _ h => h.2.2) (fun _ _ _ h => h.2.1)
    hfind hbody hparams hcl hrets hrty (w := 7) (by decide) (makeCall 7) rfl rfl cSame cSameStore
  refine ⟨cSame.data.symm, rfl, hcdl, ?_⟩
  obtain ⟨fin, hP, hW⟩ := make_both
  rcases SpecUnder.runFrame hspec (meets_wit cMsg.gas)
      (at_start (m := cMsg) rfl emptyTx Substate.empty) cWithin with
    ⟨fin', h', hq⟩ | ⟨e, h', -⟩
  swap
  · rw [hW] at h'
    cases h'
  have hff : fin = fin' := by
    rw [hW] at h'
    exact Except.ok.inj h'
  subst hff
  obtain ⟨caller, cmsg, child, hc, hs, hfin, hcreate, -, hmir, hsrc⟩ := hq
  obtain ⟨fin2, h2, hrun2, he2, ho2⟩ := make_concrete cWithin
  have hf2 : fin = fin2 := by
    rw [hP] at h2
    exact Except.ok.inj h2
  subst hf2
  rw [made_word] at ho2
  have hzero : ∀ slot,
      ethStorage (incorporateChild .fusaka caller child).state cMsg.currentTarget slot = 0 := by
    have hinc : (incorporateChild .fusaka caller child).state = child.state := by
      unfold incorporateChild
      split <;> rfl
    obtain ⟨⟨bnd, lt, ended, hran, hval⟩, -⟩ := hc.1
    have hs' := hs
    obtain ⟨-, hcs, -, hmg, -, htg, -, hca, hcode, -, hv, -, -⟩ := hs'
    have hcg : 6237 ≤ cmsg.gas := by
      rw [hmg, createMessageGas_of_tangerineWhistle (by decide)]
      show 6237 ≤ 100000 - 131 - 32016 - (100000 - 131 - 32016) / 64
      omega
    have hpc : processCreateMessage (Meter := Nat) .fusaka cmsg caller.state
        caller.substate.child = .ok ended := by
      simp only [processRunner, htg] at hran
      exact hran
    obtain ⟨r', hr', -, hz⟩ := child_create_zero caller.state caller.substate.child hcode hv hca hcg
    have her : ended = r' := Except.ok.inj (hpc.symm.trans hr')
    subst her
    have h0 : ∀ k, caller.state.getStorage cMsg.currentTarget k = 0 :=
      fun k => zero_modifyState hcs (emptyTx_getStorage _ _)
    intro slot
    unfold ethStorage
    rw [hinc, ← hval, hz _ _ (h0 _)]
    rfl
  have hstore : bytesStore cMsg emptyTx fin = fun _ => 0 := by
    funext slot
    simp only [bytesStore, he2, Option.isNone_none, ↓reduceIte, hfin.2]
    exact hzero slot
  refine ⟨fin, caller, cmsg, child, hP, hc.1, hs, hfin, by rw [hrun2, he2, ho2],
    by rw [he2, ho2, hstore]; rfl, hcreate _ (bytesOracleS_code cMsg caller child),
    hmir _ (bytesOracleS_agree (makeCall 7) cMsg caller child), fun f => ?_⟩
  exact hsrc _ f (σOfS_agree cMsg caller child default
    (fun slot => (storageIn_default slot).trans (hzero slot).symm) _ _ _ _ _)

/-- **Non-vacuity of `make_witness_real`**: SolidCore's `factoryCore` meets its premises. -/
example := make_witness_real (st0 := SolidCore.Solidity.Source.State.empty)
  (base := factoryCore.context) factoryCore_find rfl rfl rfl rfl rfl

end Witness

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateWitness.zero_modifyState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms zero_modifyState

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateWitness.zero_setCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms zero_setCode

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateWitness.zero_prepareCreation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms zero_prepareCreation

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateWitness.emptyTx_getStorage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms emptyTx_getStorage

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateWitness.child_create_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms child_create_zero

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateWitness.meets_wit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms meets_wit

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateWitness.create2_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms create2_both

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateWitness.cWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cWithin

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateWitness.make_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_both

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateWitness.cSame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cSame

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateWitness.cSameStore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cSameStore

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateWitness.make_witness_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_witness_real

end SolidCore.Refinement.Solar.AssembleTraceCreateWitness
