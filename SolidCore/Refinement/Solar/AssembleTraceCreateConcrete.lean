import SolidCore.Refinement.Solar.AssembleTraceCreateEnd

/-!
# Factory.make run by EthLib's real runner of messages

`AssembleTraceCreateBytes` and `AssembleTraceCreateEnd` state the run of Factory's runtime under an
arbitrary assumption `callee` on the frames that end its CREATE2 (`HoareUnder`/`SpecUnder`). Here
the child frame is EthLib's own: the interpreter's runner `processRunner`, which runs the CREATE2
message with `processCreateMessage` at Fusaka, and one concrete call is run to its end.

* `child_init`: Child's 48-byte init code (`childCodeN`, the bytes of `childCode`) with no value
  returns its 31-byte runtime `childRuntime` for 37 gas.
* `child_create`: every creation message of Child's init code with no value, no code address and at
  least 6237 gas succeeds under `processCreateMessage` (prepare, run the init code, deposit 31 bytes
  for 6200 gas), with no error and the runtime as output.
* `create2_real`: from Factory's frame at byte 46, the loop under `processRunner` sends that message,
  which succeeds, and goes on at byte 47 with the created address: no abort at the CREATE2.
* `cMsg`: `make(7)` (selector `0x516517ab`, one word, value 0, 100000 gas) from an empty state.
  `made_word`: its CREATE2 address is `0xb4c4fa8dcebde7307daa48c9c6de65e5c3d11843`, computed by the
  kernel (`decide +kernel`, Keccak-256 of the init code and of the EIP-1014 preimage).
* `make_concrete` (headline): `runFrame` of Factory's runtime on `cMsg` with the real runner ends in a
  stopped frame with no error whose output is the 32-byte word of the CREATE2 address;
  `make_concrete_msg`: the same for EthLib's `processMessage` of `cMsg`.
* `meets_real`, `make_halts_real`, `make_halts_real_run`: the real runner meets the assumption
  `RealCallee` (its frames, with `child_create`), under which `make_run`'s run of `cMsg` halts
  returning the created word (the bubbling path is unreachable), and the loop reaches that frame.

`make_halts` itself is not instantiated: its `hcopy` asks `CopyGas` of every frame the runner could
return for every message whose created word is zero, which need not hold of a callee the real
runner meets (a message with much gas may revert with a large output); `make_halts_real` states its
conclusion for `cMsg` without it. `processMessage_map_val'` and `processMessage_of_spec'` restate
EthLib's `Logic.Callee` lemmas, whose module is not built in this workspace.
-/

namespace SolidCore.Refinement.Solar.AssembleTraceCreateConcrete

open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic GasCosts
open SolidCore.Refinement.Evm SolidCore.Refinement.Evm.Logic
open SolidCore.Refinement.Solar.AssembleTraceCreateBytes
open SolidCore.Refinement.Solar.AssembleTraceCreateEnd (made MakeHalt)

/-- Child's init code as one number, first byte highest. -/
def childNat : Nat := 0x34600d57601f8060115f395ff35b5f5ffd34601b575f3560e01c806378710d3703601b5760075f5260205ff35b5f5ffd

/-- Child's init code as EthLib runs it. -/
def childCodeN : ByteArray := NatCode.ofNat childNat 48

theorem childCode_eq : childCode = childCodeN := by decide +kernel

/-- Child's runtime: the 31 bytes its init code returns. -/
def childRuntime : ByteArray := NatCode.ofNat 0x34601b575f3560e01c806378710d3703601b5760075f5260205ff35b5f5ffd 31

/-- One step of Child's init code. -/
macro "c_step" : tactic => `(tactic| first
  | (refine' Triple.seq (push0 (by decide) ?lt ?op ?gas ?room) ?next
     case lt => evm_code [childCodeN, childNat]
     case op => evm_code [childCodeN, childNat]
     case gas => evm_gas
     case room => evm_room
     all_goals evm_tidy)
  | evm_step [childCodeN, childNat])

theorem child_mem :
    memoryReadBytes (memoryExtend (memoryWrite (memoryExtend ByteArray.empty 32) 0
      ⟨(bufferRead childCodeN 17 31).toArray⟩) 0) 0 31 = childRuntime := by decide +kernel

/-- **Child's init code** with no value returns its 31-byte runtime, for 37 gas. -/
theorem child_init {m : Message .fusaka} (hv : m.value = 0) {g : Nat} (hg : 37 ≤ g)
    {st : State.TransactionState} {ss : Substate} :
    Spec .fusaka (At childCodeN m 0 [] .empty g st ss .empty)
      (Halted false childRuntime (g - 37) st ss) := by
  have hf : Fork.shapella ≤ Fork.fusaka := by decide
  unfold Spec
  c_step; c_step; c_step; c_step; c_step; c_step; c_step
  have hext : extendMemory ByteArray.empty.size [((0 : U256), 31#256)] = ⟨3, 32⟩ := by decide
  have hwc : wordCount (31#256).toNat = 1 := by decide
  refine' Triple.seq (codecopy ?lt ?op ?gas) ?_
  case lt => evm_code [childCodeN, childNat]
  case op => evm_code [childCodeN, childNat]
  case gas => rw [hext, hwc]; show 3 + 3 * 1 + 3 ≤ _; omega
  have hwc' : wordCount 31 = 1 := by decide
  simp only [hext, hwc', BitVec.reduceToNat, Nat.sub_sub, Nat.reduceAdd, Nat.reduceMul]
  c_step
  have hsz : (memoryWrite (memoryExtend ByteArray.empty 32) 0
      ⟨(bufferRead childCodeN 17 31).toArray⟩).size = 32 := by decide +kernel
  have hext' : extendMemory (memoryWrite (memoryExtend ByteArray.empty 32) 0
      ⟨(bufferRead childCodeN 17 31).toArray⟩).size [((0 : U256), 31#256)] = ⟨0, 0⟩ := by
    rw [hsz]; decide
  refine Spec.consequence (Logic.«return» ?lt ?op ?gas) (fun _ h => h) ?_
  case lt => evm_code [childCodeN, childNat]
  case op => evm_code [childCodeN, childNat]
  case gas => rw [hext']; exact Nat.zero_le _
  rintro e ⟨hr, herr, hout, hgas, hs, hss⟩
  refine ⟨hr, herr, ?_, ?_, hs, hss⟩
  · rw [hout, hext']; exact child_mem
  · rw [hgas, hext']; show g - 35 - 2 - 0 = g - 37; omega

theorem childRuntime_size : childRuntime.size = 31 := by decide +kernel

/-- The deposit of Child's runtime: 6200 gas, no 0xef prefix, under the size limit. -/
theorem deposit_ok {snap : State.TransactionState} {evm : Evm .fusaka Nat} (herr : evm.error = none)
    (hout : evm.output = childRuntime) (hg : 6200 ≤ evm.gas) :
    ∃ after, depositCode .fusaka snap evm = .ok after ∧ after.error = none ∧
      after.output = childRuntime ∧ after.running = evm.running := by
  obtain ⟨st', hsc⟩ : ∃ st', evm.state.setCode .fusaka evm.message.currentTarget evm.output =
      .ok st' := by
    unfold State.TransactionState.setCode
    exact State.TransactionState.modifyState_isOk rfl
  have h0 : ¬ (childRuntime[0]? = some 0xef) := by decide +kernel
  have hglam : ¬ (Fork.glamsterdam ≤ Fork.fusaka) := by decide
  have hcharge : chargeCodeDeposit .fusaka evm.gas 31 = .ok (evm.gas - 6200) := by
    have : ¬ evm.gas < 31 * 200 := by omega
    simp only [chargeCodeDeposit, GasMeter.charge, CODE_DEPOSIT_PER_BYTE, ge_iff_le, hglam,
      ↓reduceIte, this]
  refine ⟨{ evm with gas := evm.gas - 6200, state := st' }, ?_, herr, hout, rfl⟩
  rw [hout] at hsc
  unfold depositCode
  have hsd : Fork.spuriousDragon ≤ Fork.fusaka := by decide
  have hany : Option.any (fun x => decide (x < 31)) (some 24576) = false := by decide
  simp only [herr, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hout, h0, and_false,
    ge_iff_le, hglam, maxCodeSize, childRuntime_size, hcharge, hsd, hany, hsc,
    Except.mapError, bind, Except.bind, pure, Except.pure]

/-- A message with no value and no precompile ends as the run of its code from its frame ends
(EthLib's `Logic.processMessage_map_val`, whose module this file does not import). -/
theorem processMessage_map_val' {message : Message .fusaka} {state : State.TransactionState}
    {substate : Substate} {result : Except EvmError (Evm .fusaka Nat)}
    (noValue : ¬(message.shouldTransferValue = true ∧ message.value ≠ 0))
    (noPrecompile : precompileAddress .fusaka message = none)
    (ran : runFrame (step .fusaka) (step_decreases .fusaka) message.gas
      (processRunner .fusaka message.gas)
      (startFrame message (startState .fusaka message state) substate
        (GasMeter.start (Meter := Nat) message.gas message.reservoir)) (Nat.le_refl _) = result) :
    (processMessage (Meter := Nat) .fusaka message state substate).map Subtype.val =
      result.map (rollbackOnError state) := by
  have ran' : ∀ within, runFrame (step .fusaka) (step_decreases .fusaka) message.gas
      (processRunner .fusaka message.gas)
      (startFrame message (startState .fusaka message state)
        (if message.shouldTransferValue = true ∧ message.value ≠ 0 then
          { substate with
            logs := pushTransferLog .fusaka substate.logs message.caller message.currentTarget
              message.value } else substate)
        (GasMeter.start (Meter := Nat) message.gas message.reservoir)) within = result := by
    intro within
    simp only [noValue, ite_false]
    exact ran
  rw [processMessage]
  simp only [Except.map, noPrecompile, noValue, ite_false, bind, pure, Except.bind, Except.pure]
  split <;> rename_i heq
  · split at heq <;> rename_i heq'
    · split at heq' <;> rename_i h3
      · cases heq'
        cases heq
        have hr := (ran' _).symm.trans h3
        subst hr
        rfl
      · cases heq'
    · cases heq
  · split at heq <;> rename_i heq'
    · cases heq
    · split at heq' <;> rename_i h3
      · cases heq'
      · cases heq'
        cases heq
        have hr := (ran' _).symm.trans h3
        subst hr
        rfl

/-- A message with no value and no precompile runs its code to a stopped frame of a specification
(EthLib's `Logic.processMessage_of_spec`). -/
theorem processMessage_of_spec' {message : Message .fusaka} {state : State.TransactionState}
    {substate : Substate} {P Q : Evm .fusaka Nat → Prop} (h : Spec .fusaka P Q)
    (noValue : ¬(message.shouldTransferValue = true ∧ message.value ≠ 0))
    (noPrecompile : precompileAddress .fusaka message = none)
    (start : P (startFrame message (startState .fusaka message state) substate
      (GasMeter.start (Meter := Nat) message.gas message.reservoir))) :
    ∃ stopped, Q stopped ∧
      (processMessage (Meter := Nat) .fusaka message state substate).map Subtype.val =
        .ok (rollbackOnError state stopped) := by
  obtain ⟨stopped, ran, hq⟩ := h.runFrame (bound := message.gas)
    (runChild := processRunner .fusaka message.gas) start (Nat.le_refl _)
  exact ⟨stopped, hq, processMessage_map_val' noValue noPrecompile ran⟩

/-- **The creation message of Child, run by EthLib.** Every creation message that runs Child's init
code with no value and at least 6237 gas succeeds under EthLib's `processCreateMessage`: the init
code returns Child's runtime and the deposit of its 31 bytes succeeds. -/
theorem child_create {cmsg : Message .fusaka} (st : State.TransactionState) (ss : Substate)
    (hcode : cmsg.code = childCode) (hv : cmsg.value = 0) (hca : cmsg.codeAddress = none)
    (hg : 6237 ≤ cmsg.gas) :
    ∃ r, processCreateMessage (Meter := Nat) .fusaka cmsg st ss = .ok r ∧ r.1.error = none ∧
      r.1.output = childRuntime := by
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
  obtain ⟨stopped, ⟨_, herr, hout, hgas, _, _⟩, hpm⟩ :=
    processMessage_of_spec' (child_init hv (by omega)) (by simp [hv])
      (by simp [precompileAddress, hca]) hstart
  have herr' : stopped.error = none := by simpa using herr
  have hrb : rollbackOnError prepared stopped = stopped := by simp [rollbackOnError, herr']
  rw [hrb] at hpm
  obtain ⟨after, hdep, hae, hao, -⟩ := deposit_ok (snap := st) herr' hout (by omega)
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
      exact ⟨_, rfl, hae, hao⟩

/-- **Factory's CREATE2 under EthLib's runner of messages.** From the frame at byte 46 with enough
gas, the interpreter's loop under `processRunner` sends Child's creation, which succeeds
(`child_create`), and goes on from a frame at byte 47 holding the created address: the run never
aborts at this step. -/
theorem create2_real {msg : Message .fusaka} {salt : U256} {g : Nat}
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
          within' := by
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
  have hlen : caller.stack.val.length < STACK_LIMIT := by rw [c5]; decide
  obtain ⟨after, hres, a1, a2, a3, a4, a5, a6, a7, a8, a9, ao, a10, a11, a12⟩ :=
    resumeCreate_eq (child := r.1)
      (address := create2Address evm.message.currentTarget salt childCode) hlen
  have hnone : r.1.error.isNone = true := by rw [hre]; rfl
  refine ⟨r.1, after, _, _, _, hre, ⟨by rw [a1, c1, hc], by rw [a2, c2, hj], by rw [a3, c3],
    by rw [a4, c4, hpc], by rw [a5, c5, hnone]; rfl, by rw [a6, c6, hmem, create2_expand,
      memoryExtend_zero], by rw [a7, c7, hgs], by rw [a8, c8, hrun], by rw [a9, c9, herr],
    by rw [ao, co, hout], a10, a11, by rw [a12, hnone]; rfl⟩,
    runFrame_of_step_eq_child hrun hsent lt hran hres⟩

/-! ## The concrete call -/

/-- The concrete call: `make(7)` to Factory (selector `0x516517ab`, the word 7), no value, 100000
gas, from and at address 0, depth 0, not static (`exMsg 7` with more gas). -/
def cMsg : Message .fusaka := { exMsg 7 with gas := 100000 }

theorem cMsg_size : cMsg.data.size = 36 := exMsg_size 7

/-- The CREATE2 address of the concrete call, computed by the kernel (two Keccak-256 hashes). -/
theorem made_word : (made cMsg).toU256 = 0xb4c4fa8dcebde7307daa48c9c6de65e5c3d11843#256 := by
  decide +kernel

theorem made_ne : (made cMsg).toU256 ≠ 0 := by rw [made_word]; decide

theorem cMsg_deploy : emptyTx.accountDeployable (made cMsg) = true := by
  unfold State.TransactionState.accountDeployable
  rw [emptyTx_account]
  simp [State.EMPTY_ACCOUNT]

/-- **Factory's `make(7)` under EthLib's real runner, end to end.** The interpreter's loop
(`runFrame` at Fusaka, with `processRunner`: `processCreateMessage` for the CREATE2 of Child)
runs Factory's runtime on `cMsg` from an empty state to a stopped frame with no error (no
exceptional halt, no revert, no abort) whose output is the 32-byte word of the CREATE2 address. -/
theorem make_concrete
    (within : GasMeter.gasHeld (startFrame cMsg emptyTx Substate.empty cMsg.gas).gas ≤ cMsg.gas) :
    ∃ fin, runFrame (step .fusaka) (step_decreases .fusaka) cMsg.gas (processRunner .fusaka cMsg.gas)
        (startFrame cMsg emptyTx Substate.empty cMsg.gas) within = .ok fin ∧
      fin.running = false ∧ fin.error = none ∧ fin.output = wordBytes (made cMsg).toU256 := by
  obtain ⟨f46, hr1, hat46⟩ := reaches_create2 cMsg rfl (exMsg_sel 7) (by rw [cMsg_size])
    (by rw [cMsg_size]; decide) (g := cMsg.gas) (by decide) emptyTx Substate.empty _
    (at_start (m := cMsg) rfl emptyTx Substate.empty)
  rw [runFrame_eq_of_reaches Step.gasHeld_le Step.runFrame_eq hr1]
  obtain ⟨child, after, st', ss', within', -, hat47, heq⟩ := create2_real (msg := cMsg) rfl
    (by rw [emptyTx_account]; decide) (by show 0 + 1 ≤ STACK_DEPTH_LIMIT; decide) cMsg_deploy
    (by decide) hat46 (Nat.le_trans (hr1.gasHeld_le Step.gasHeld_le) within)
  rw [heq]
  have hg29 : 29 ≤ cMsg.gas - 131 - 32016 - createMessageGas .fusaka (cMsg.gas - 131 - 32016) +
      child.gas := by
    rw [createMessageGas_of_tangerineWhistle (by decide)]
    show 29 ≤ 100000 - 131 - 32016 - (100000 - 131 - 32016 - (100000 - 131 - 32016) / 64) + _
    omega
  obtain ⟨fin, hr2, hrun, hret⟩ := tail_return made_ne memAtCreate_size hg29 after hat47
  rw [runFrame_of_reaches hr2 hrun]
  exact ⟨fin, rfl, hrun, hret.2.1, hret.2.2.1⟩

/-- **The message, end to end.** EthLib's `processMessage` of `cMsg` (the frame and its CREATE2,
run by the real runner) ends with no error and returns the 32-byte word of the CREATE2 address,
`0xb4c4fa8dcebde7307daa48c9c6de65e5c3d11843`. -/
theorem make_concrete_msg :
    ∃ r, processMessage (Meter := Nat) .fusaka cMsg emptyTx Substate.empty = .ok r ∧
      r.1.running = false ∧ r.1.error = none ∧
      r.1.output = wordBytes 0xb4c4fa8dcebde7307daa48c9c6de65e5c3d11843#256 := by
  obtain ⟨fin, hrf, hrun, herr, hout⟩ := make_concrete (Nat.le_refl _)
  have hss : startState .fusaka cMsg emptyTx = emptyTx := by
    simp [startState, show ¬ (Fork.fusaka < Fork.paris) by decide]
  have hm := processMessage_map_val' (message := cMsg) (state := emptyTx)
    (substate := Substate.empty) (result := .ok fin) (by decide) (by decide)
    (by rw [hss]; exact hrf)
  have hrb : rollbackOnError emptyTx fin = fin := by simp [rollbackOnError, herr]
  cases hpm : processMessage (Meter := Nat) .fusaka cMsg emptyTx Substate.empty with
  | error e => rw [hpm] at hm; cases hm
  | ok r =>
    rw [hpm] at hm
    simp only [Except.map, Except.ok.injEq, hrb] at hm
    rw [← made_word]
    exact ⟨r, rfl, hm ▸ hrun, hm ▸ herr, hm ▸ hout⟩

/-! ## The runner meets an assumption that makes Child's creation succeed -/

/-- The frames EthLib's runner returns, at some bound, with what `child_create` proves of them: a
creation of Child's init code with no value, no code address and at least 6237 gas ends with no
error. -/
def RealCallee (caller : Evm .fusaka Nat) (m : Message .fusaka) (child : Evm .fusaka Nat) : Prop :=
  (∃ bound lt ended, processRunner .fusaka (Meter := Nat) bound caller m lt = .ok ended ∧
    ended.val = child) ∧
  (m.target = none → m.code = childCode → m.value = 0 → m.codeAddress = none → 6237 ≤ m.gas →
    child.error = none)

/-- **EthLib's runner meets `RealCallee`** at every bound. -/
theorem meets_real (bound : Nat) :
    Meets (bound := bound) RealCallee (processRunner .fusaka (Meter := Nat) bound) := by
  refine ⟨fun caller m lt ended h => ⟨⟨bound, lt, ended, h, rfl⟩, fun ht hc hv hca hg => ?_⟩,
    (meets_process .fusaka bound).aborts⟩
  obtain ⟨r, hr, hre, -⟩ := child_create caller.state caller.substate.child hc hv hca hg
  have h' : processCreateMessage (Meter := Nat) .fusaka m caller.state caller.substate.child =
      .ok ended := by
    simp only [processRunner, ht] at h
    exact h
  rw [hr] at h'
  cases h'
  exact hre

/-- **`make_run` under the real runner's assumption, to its end.** With the callee `RealCallee`
(which EthLib's runner meets, `meets_real`), every run of Factory's runtime on `cMsg` that does not
abort halts returning the created word: the bubbling path (where `make_halts` needs `CopyGas`) is
unreachable, since Child's creation succeeds and its address is nonzero. -/
theorem make_halts_real :
    SpecUnder .fusaka RealCallee
      (At factoryCode cMsg 0 [] .empty cMsg.gas emptyTx Substate.empty .empty)
      (fun fin => ∃ caller cmsg child, RealCallee caller cmsg child ∧
        Sent cMsg emptyTx Substate.empty (loadWord cMsg.data 4 32) (cMsg.gas - 131) caller cmsg
          child ∧ child.error = none ∧ MakeHalt cMsg child fin ∧
        fin.output = wordBytes (made cMsg).toU256) := by
  refine HoareUnder.consequence (make_run RealCallee cMsg rfl (exMsg_sel 7) (by rw [cMsg_size])
    (by rw [cMsg_size]; decide) rfl (by rw [emptyTx_account]; decide)
    (by show 0 + 1 ≤ STACK_DEPTH_LIMIT; decide) cMsg_deploy (by decide) Substate.empty)
    (fun _ h => h) ?_
  rintro fin ⟨caller, cmsg, child, hc, hs, hend⟩
  have hs' := hs
  obtain ⟨-, -, -, hmg, -, h2, -, h4, h5, -, h7, -, -⟩ := hs'
  have hce : child.error = none := by
    refine hc.2 h2 h5 h7 h4 ?_
    rw [hmg, createMessageGas_of_tangerineWhistle (by decide)]
    show 6237 ≤ 100000 - 131 - 32016 - (100000 - 131 - 32016) / 64
    omega
  have hw : createdWord (made cMsg) child = (made cMsg).toU256 := by
    simp [createdWord, hce]
  rcases hend with ⟨hne, hr, he, ho, -, -⟩ | ⟨hz, -⟩
  · have ho' : fin.output = wordBytes (made cMsg).toU256 := by
      rw [ho]; exact congrArg wordBytes hw
    exact ⟨hr, caller, cmsg, child, hc, hs, hce, ⟨hr, .inl ⟨hne, he, ho⟩⟩, ho'⟩
  · exact absurd (hw.symm.trans hz) made_ne

/-- **`make_halts_real` under the real runner**: the loop under `processRunner` reaches a frame of
its postcondition (the abort its `SpecUnder` leaves open is ruled out by `make_concrete`). -/
theorem make_halts_real_run
    (within : GasMeter.gasHeld (startFrame cMsg emptyTx Substate.empty cMsg.gas).gas ≤ cMsg.gas) :
    ∃ fin, runFrame (step .fusaka) (step_decreases .fusaka) cMsg.gas (processRunner .fusaka cMsg.gas)
        (startFrame cMsg emptyTx Substate.empty cMsg.gas) within = .ok fin ∧
      ∃ caller cmsg child, RealCallee caller cmsg child ∧
        Sent cMsg emptyTx Substate.empty (loadWord cMsg.data 4 32) (cMsg.gas - 131) caller cmsg
          child ∧ child.error = none ∧ MakeHalt cMsg child fin ∧
        fin.output = wordBytes (made cMsg).toU256 := by
  rcases SpecUnder.runFrame make_halts_real (meets_real cMsg.gas)
      (at_start (m := cMsg) rfl emptyTx Substate.empty) within with ⟨fin, h, hq⟩ | ⟨e, h, -⟩
  · exact ⟨fin, h, hq⟩
  · obtain ⟨fin, h', -⟩ := make_concrete within
    rw [h] at h'
    cases h'

/-! ## Non-vacuity -/

/-- A creation message of Child's init code, as Factory's CREATE2 sends it for `cMsg`. -/
def cChildMsg : Message .fusaka :=
  { cMsg with
    target := none
    currentTarget := made cMsg
    codeAddress := none
    code := childCode
    data := ByteArray.empty
    gas := createMessageGas .fusaka (cMsg.gas - 131 - 32016)
    depth := 1 }

/-- **Non-vacuity of `child_create`**: its hypotheses hold for the message Factory's CREATE2 sends. -/
example : ∃ r, processCreateMessage (Meter := Nat) .fusaka cChildMsg emptyTx Substate.empty = .ok r ∧
    r.1.error = none ∧ r.1.output = childRuntime :=
  child_create emptyTx Substate.empty rfl rfl rfl (by decide)

/-- **Non-vacuity of `create2_real`**: the run of `cMsg` reaches a frame of its precondition. -/
example : ∃ evm, At factoryCode cMsg 46 [0, 128#256, 48#256, loadWord cMsg.data 4 32, 128#256, selWord]
    memAtCreate (cMsg.gas - 131) emptyTx Substate.empty .empty evm :=
  let ⟨e, _, h⟩ := reaches_create2 cMsg rfl (exMsg_sel 7) (by rw [cMsg_size])
    (by rw [cMsg_size]; decide) (g := cMsg.gas) (by decide) emptyTx Substate.empty _
    (at_start (m := cMsg) rfl emptyTx Substate.empty)
  ⟨e, h⟩

/-- **Non-vacuity of `child_init`**: its precondition holds of the frame Child's creation starts. -/
example : At childCodeN cChildMsg 0 [] .empty cChildMsg.gas emptyTx Substate.empty .empty
    (startFrame cChildMsg emptyTx Substate.empty cChildMsg.gas) :=
  ⟨childCode_eq, by show validJumpDestinations childCode = _; rw [childCode_eq], rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The 32 bytes the run returns: twelve zero bytes, then the 20 bytes of the address. -/
example : (wordBytes 0xb4c4fa8dcebde7307daa48c9c6de65e5c3d11843#256).data.toList.map UInt8.toNat =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xb4, 0xc4, 0xfa, 0x8d, 0xce, 0xbd, 0xe7, 0x30, 0x7d, 0xaa,
      0x48, 0xc9, 0xc6, 0xde, 0x65, 0xe5, 0xc3, 0xd1, 0x18, 0x43] := by decide +kernel

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateConcrete.childCode_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms childCode_eq

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateConcrete.child_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms child_mem

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateConcrete.child_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms child_init

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateConcrete.childRuntime_size' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms childRuntime_size

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateConcrete.deposit_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_ok

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateConcrete.processMessage_map_val'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms processMessage_map_val'

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateConcrete.processMessage_of_spec'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms processMessage_of_spec'

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateConcrete.child_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms child_create

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateConcrete.create2_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms create2_real

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateConcrete.cMsg_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cMsg_size

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateConcrete.made_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms made_word

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateConcrete.made_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms made_ne

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateConcrete.cMsg_deploy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cMsg_deploy

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateConcrete.make_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_concrete

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateConcrete.make_concrete_msg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_concrete_msg

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateConcrete.meets_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms meets_real

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateConcrete.make_halts_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_halts_real

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateConcrete.make_halts_real_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_halts_real_run


end SolidCore.Refinement.Solar.AssembleTraceCreateConcrete
