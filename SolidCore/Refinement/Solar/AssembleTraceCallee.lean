import SolidCore.Refinement.Solar.AssembleTraceRunIn
import SolidCore.Refinement.Solar.AssembleCallOutput
import EthLib.Execution.Proofs.Evm.Call.Nonce

/-!
# What slice 1 still assumes of callees: only that they log nothing

`AssembleTraceRunR.SitesRunR`, the named premise of `AssembleTraceCompose.trace_source_bytes`, asks at
each CALL of the run that every frame EthLib's runner of messages returns (`AssembleCreateRunF.RunOut`)
meet `AssembleCallValueSeg.CallOk`: (a) the contract's account still exists after it, (b) a callee that
succeeds added no log, (c) its output has fewer than `2 ^ 256` bytes; at a CALL with value, that the
callee's code is found and is no EIP-7702 delegation; and at a CREATE2, `AssembleCreateSeg.CreateOk`
of the creation's frames.

This file proves (a) and (c) from EthLib's semantics, so the premise shrinks to (b):

* (a) no message lowers a nonce (`EthLib.Execution.Evm.nonce_le_processMessage`,
  `nonce_le_processCreateMessage`), so an account whose nonce is at least 1 before the callee runs is
  still an account after it (`isSome_of_nonce`, `nonce_le_runOut`). EIP-6780's SELFDESTRUCT, Paris's
  deletion of an empty account and a rolled-back frame all keep this: EthLib's nonce theorem already
  covers them. The contract's nonce is at least 1 at every CALL the run reaches: the pre-state gives it
  nonce 1 (`AssembleTraceRunR.nonce_start`, `AssembleTraceRunIn.nonce_start_in`) and no step, call or
  creation of the run lowers it (`AssembleTraceCutQN`), so the bytes reader asks (a) only at frames with
  that nonce (`AssembleTraceCutQN.SitesOkN`). At a CREATE2 the creation raises the contract's nonce
  before the init code runs, so (a) needs nothing there.
* (c) EthLib's runner gives an output a word can size to a message whose call data a word can size
  (`EthLib.Execution.Evm.OutputBound.meets_outputFitsIn`), and a CALL's data is a range of memory whose
  size is a word (`AssembleCallCut.data_lt_of_read`).

What remains is one named premise on the run, `NoCalleeLogsRun` (`NoCalleeLogsRunIn` in an open
environment): (b) at each CALL, the found, undelegated callee code at a CALL with value, and at a
CREATE2 the creation's frames log nothing when they succeed and have outputs below `2 ^ 256` bytes
(slice 1 refuses creation at MIR, `Generic.modNoCreate`, but the bytecode checker's sites name CREATE2,
so the part stays as it was). `sitesRunRN_of_noCalleeLogs` proves the bytes reader's premise
`SitesRunRN` from it, and `trace_source_bytes_callee`, `trace_source_bytes_calleeE` and
`trace_source_bytes_in_callee` are the composed slice-1 theorems under it.
-/

namespace SolidCore.Refinement.Solar.AssembleTraceCallee

open SolarTV SolarTV.Machine SolidCore.Refinement SolidCore.Refinement.Final SolidCore.Refinement.Generic
open SolidCore.Refinement.Solar.Assemble SolidCore.Refinement.Solar.AssembleLoop
open SolidCore.Refinement.Solar.RunOracle SolidCore.Refinement.Solar.AssembleRun
open SolidCore.Refinement.Solar.AssembleRunLoop SolidCore.Refinement.Solar.AssembleCut
open SolidCore.Refinement.Solar.AssembleEffects
open SolidCore.Refinement.Solar.AssembleCreateSeg SolidCore.Refinement.Solar.AssembleCreateRun
open SolidCore.Refinement.Solar.AssembleCall
open SolidCore.Refinement.Solar.AssembleCallValue SolidCore.Refinement.Solar.AssembleCallValueEffect
open SolidCore.Refinement.Solar.AssembleCallValueZero SolidCore.Refinement.Solar.AssembleCallValueSeg
open SolidCore.Refinement.Solar.AssembleCallValueZeroSeg SolidCore.Refinement.Solar.AssembleCreate
open SolidCore.Refinement.Solar.AssembleCreateBack SolidCore.Refinement.Solar.AssembleCreateCutQ
open SolidCore.Refinement.Solar.AssembleCreateSegF SolidCore.Refinement.Solar.AssembleCreateRunF
open SolidCore.Refinement.Solar.AssembleRevertCut SolidCore.Refinement.Solar.AssembleTraceRunR
open SolidCore.Refinement.Solar.AssembleCallCut SolidCore.Refinement.Solar.AssembleTraceCutQN
open SolidCore.Refinement.Solar.AssembleTraceRunIn SolidCore.Refinement.Solar.AssembleTraceCompose
open SolidCore.Refinement.Shapes (TargetEnv)
open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic GasCosts

/-! ## The frames EthLib's runner returns -/

/-- **No message lowers a nonce**: a frame EthLib's runner of messages returns has, at every address,
a nonce at least the caller's, whether it ends with an error or not. -/
theorem nonce_le_runOut {bound : Nat} {caller child : Evm .fusaka Nat} {m : Message .fusaka}
    (h : RunOut (processRunner .fusaka (Meter := Nat) bound) caller m child) (a : Address) :
    (caller.state.getAccount a).nonce ≤ (child.state.getAccount a).nonce := by
  obtain ⟨lt, ended, hrun, rfl⟩ := h
  unfold processRunner at hrun
  split at hrun
  · exact nonce_le_processMessage hrun a
  · exact nonce_le_processCreateMessage hrun a

/-- An address with a nonzero nonce has an account. -/
theorem isSome_of_nonce {st : State.TransactionState} {a : Address}
    (h : 1 ≤ (st.getAccount a).nonce) : (st.getAccountOptional a).isSome = true := by
  unfold State.TransactionState.getAccount at h
  cases hx : st.getAccountOptional a with
  | none =>
    rw [hx] at h
    exact absurd h (by decide)
  | some _ => rfl

/-- **The contract's account survives a callee**: a frame EthLib's runner returns keeps the account
of every address whose nonce in the caller's state is nonzero. -/
theorem isSome_runOut {bound : Nat} {caller child : Evm .fusaka Nat} {m : Message .fusaka}
    (h : RunOut (processRunner .fusaka (Meter := Nat) bound) caller m child) {a : Address}
    (hn : 1 ≤ (caller.state.getAccount a).nonce) :
    (child.state.getAccountOptional a).isSome = true :=
  isSome_of_nonce (Nat.le_trans hn (nonce_le_runOut h a))

/-- **A callee's output fits a word**: a frame EthLib's runner returns for a message whose data a word
can size has an output a word can size. -/
theorem output_lt_runOut {bound : Nat} {caller child : Evm .fusaka Nat} {m : Message .fusaka}
    (h : RunOut (processRunner .fusaka (Meter := Nat) bound) caller m child)
    (hd : m.data.size < 2 ^ 256) : child.output.size < 2 ^ 256 := by
  obtain ⟨lt, ended, hrun, rfl⟩ := h
  exact (EthLib.Execution.Evm.OutputBound.meets_outputFitsIn bound).ok caller m lt ended hrun hd

/-- **`CallOk` from (b) alone**: a frame EthLib's runner returns, from a caller in whose state the
contract's account has a nonzero nonce, for a message whose data a word can size, meets `CallOk`
once it logs nothing when it succeeds. -/
theorem callOk_of_runOut {bound : Nat} {msg : Message .fusaka} {caller child : Evm .fusaka Nat}
    {m : Message .fusaka}
    (h : RunOut (processRunner .fusaka (Meter := Nat) bound) caller m child)
    (hn : 1 ≤ (caller.state.getAccount msg.currentTarget).nonce) (hd : m.data.size < 2 ^ 256)
    (hlogs : child.error.isNone = true → child.substate.logs.toList = []) : CallOk msg child :=
  ⟨isSome_runOut h hn, hlogs, output_lt_runOut h hd⟩

/-- The creation's raise of the creator's nonce leaves it nonzero. -/
theorem one_le_nonce_incrementNonce {tx tx' : State.TransactionState} {a : Address}
    (h : tx.incrementNonce .fusaka a = .ok tx') : 1 ≤ (tx'.getAccount a).nonce := by
  obtain ⟨account, hf, hself, -⟩ := State.TransactionState.modifyState_eq_ok h
  cases hf
  rw [hself]
  exact Nat.succ_pos _

/-! ## The premises on a frame -/

/-- **(b) at a CALL with no value**: every frame the runner returns for its message, as in
`AssembleCreateCutQ.Call0Q`, logs nothing when it succeeds. -/
def Call0L (msg : Message .fusaka) (P : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop)
    (st : State.TransactionState) (M : ByteArray) (addr inOff inSize outOff outSize : U256) : Prop :=
  ∀ caller m child, P caller m child → m.currentTarget = toAddressMasked addr → m.value = 0 →
    m.isStatic = false →
    m.data = memoryReadBytes (memoryExtend M
      (extendMemory M.size [(inOff, inSize), (outOff, outSize)]).expandBy) inOff.toNat inSize.toNat →
    (∃ calleeCode route, st.getCode (st.getAccount (toAddressMasked addr)).codeHash = .ok calleeCode ∧
      caller.state = (routeState (st.recordAccountRead (toAddressMasked addr)) route).recordAccountRead
        msg.currentTarget ∧ m.code = routeCode calleeCode route) →
    child.error.isNone = true → child.substate.logs.toList = []

/-- **(b) at a CALL with value**: every frame the runner returns for its message, as in
`AssembleCreateCutQ.CallVQ`, logs nothing when it succeeds. -/
def CallVL (msg : Message .fusaka) (P : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop)
    (g : Nat) (st : State.TransactionState) (ss : Substate) (M : ByteArray)
    (asked dst v i isz o osz : U256) (calleeCode : ByteArray) : Prop :=
  ∀ caller m child, P caller m child →
    caller.state = (st.recordAccountRead (toAddressMasked dst)).recordAccountRead msg.currentTarget →
    m.gas = (mcgV g st ss M.size asked dst v i isz o osz).subCall →
    m.caller = msg.currentTarget → m.currentTarget = toAddressMasked dst → m.code = calleeCode →
    m.data = memoryReadBytes (memoryExtend M (extendMemory M.size [(i, isz), (o, osz)]).expandBy)
      i.toNat isz.toNat → m.value = v →
    child.error.isNone = true → child.substate.logs.toList = []

/-- **(b) and (c) at a CREATE2**: every frame the runner returns for the creation's message, as in
`AssembleCreateCutQ.Create2Q`, logs nothing when it succeeds and has an output below `2 ^ 256` bytes.
(The creation's message fixes no call data, so EthLib's bound on outputs does not apply.) -/
def Create2L (msg : Message .fusaka) (P : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop)
    (g : Nat) (st : State.TransactionState) (M : ByteArray) (value start size salt : U256) : Prop :=
  ∀ caller m child, P caller m child →
    ((st.recordAccountRead msg.currentTarget).recordAccountRead (create2Address msg.currentTarget salt
      (memoryReadBytes (memoryExtend M (extendMemory M.size [(start, size)]).expandBy) start.toNat
        size.toNat))).incrementNonce .fusaka msg.currentTarget = .ok caller.state →
    m.caller = msg.currentTarget →
    m.currentTarget = create2Address msg.currentTarget salt (memoryReadBytes (memoryExtend M
      (extendMemory M.size [(start, size)]).expandBy) start.toNat size.toNat) →
    m.code = memoryReadBytes (memoryExtend M (extendMemory M.size [(start, size)]).expandBy)
      start.toNat size.toNat → m.value = value →
    m.gas = createMessageGas .fusaka (g - cost2 M.size start size) →
    (child.error.isNone = true → child.substate.logs.toList = []) ∧ child.output.size < 2 ^ 256

/-- **Named hypothesis: callees log nothing**, `SitesOk` with (a) and (c) of each CALL dropped: at
each CALL of the frame that runs to `fin`, the frames the runner returns log nothing when they succeed
(`Call0L`, `CallVL`), at a CALL with value the callee's code is found and is no EIP-7702 delegation,
and at each CREATE2 the creation's frames meet `Create2L`. -/
structure NoCalleeLogs (code : ByteArray) (msg : Message .fusaka)
    (P : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop) (bound : Nat)
    (runChild : MessageRunner .fusaka Nat bound) (fin : Evm .fusaka Nat) : Prop where
  call0 : ∀ {e : Evm .fusaka Nat} {within : GasMeter.gasHeld e.gas ≤ bound} {pc : Nat}
    {asked addr inOff inSize outOff outSize : U256} {Tr : List U256} {M : ByteArray} {g : Nat}
    {st : State.TransactionState} {ss : Substate} {rd : ByteArray},
    At code msg pc (asked :: addr :: 0 :: inOff :: inSize :: outOff :: outSize :: Tr) M g st ss rd e →
    (hlt : pc < code.size) → code[pc] = 0xf1 →
    runFrame (step .fusaka) (step_decreases .fusaka) bound runChild e within = .ok fin →
    Call0L msg P st M addr inOff inSize outOff outSize
  callV : ∀ {e : Evm .fusaka Nat} {within : GasMeter.gasHeld e.gas ≤ bound} {pc : Nat}
    {asked dst v i isz o osz : U256} {Tr : List U256} {M : ByteArray} {g : Nat}
    {st : State.TransactionState} {ss : Substate} {rd : ByteArray},
    At code msg pc (asked :: dst :: v :: i :: isz :: o :: osz :: Tr) M g st ss rd e →
    (hlt : pc < code.size) → code[pc] = 0xf1 → v ≠ 0 →
    runFrame (step .fusaka) (step_decreases .fusaka) bound runChild e within = .ok fin →
    ∃ calleeCode, st.getCode (st.getAccount (toAddressMasked dst)).codeHash = .ok calleeCode ∧
      delegatedAddress calleeCode = none ∧ CallVL msg P g st ss M asked dst v i isz o osz calleeCode
  create2 : ∀ {e : Evm .fusaka Nat} {within : GasMeter.gasHeld e.gas ≤ bound} {pc : Nat}
    {value start size salt : U256} {Tr : List U256} {M : ByteArray} {g : Nat}
    {st : State.TransactionState} {ss : Substate} {rd : ByteArray},
    At code msg pc (value :: start :: size :: salt :: Tr) M g st ss rd e →
    (hlt : pc < code.size) → code[pc] = 0xf5 →
    runFrame (step .fusaka) (step_decreases .fusaka) bound runChild e within = .ok fin →
    Create2L msg P g st M value start size salt

/-- **`SitesOkN` from callees that log nothing**, for the frames EthLib's runner returns with their
nonces (`AssembleTraceCutQN.RunOutN`): (a) by the nonce theorem at a frame whose state gives the
contract a nonzero nonce, which is all `SitesOkN` asks it at, (c) by EthLib's bound on outputs. -/
theorem sitesOkN_of_noCalleeLogs {code : ByteArray} {msg : Message .fusaka} {bound : Nat}
    {fin : Evm .fusaka Nat}
    (hl : NoCalleeLogs code msg (RunOut (processRunner .fusaka (Meter := Nat) bound)) bound
      (processRunner .fusaka (Meter := Nat) bound) fin) :
    SitesOkN code msg (RunOutN (processRunner .fusaka (Meter := Nat) bound)) bound
      (processRunner .fusaka (Meter := Nat) bound) fin where
  call0 {e within pc asked addr inOff inSize outOff outSize Tr M g st ss rd} hat hlt hop hrun hn := by
    intro caller m child hP htgt hval hstat hdata hroute
    refine callOk_of_runOut hP.1 ?_ (by rw [hdata]; exact data_lt_of_read _ _ _)
      (hl.call0 hat hlt hop hrun caller m child hP.1 htgt hval hstat hdata hroute)
    obtain ⟨calleeCode, route, -, hcs, -⟩ := hroute
    rw [hcs]
    cases route with
    | none => exact hn
    | some r => exact hn
  callV {e within pc asked dst v i isz o osz Tr M g st ss rd} hat hlt hop hv hrun hn := by
    obtain ⟨calleeCode, hcode, hdel, hL⟩ := hl.callV hat hlt hop hv hrun
    refine ⟨calleeCode, hcode, hdel, fun caller m child hP hcs hgas hcal htgt hmc hdata hval => ?_⟩
    refine callOk_of_runOut hP.1 ?_ (by rw [hdata]; exact data_lt_of_read _ _ _)
      (hL caller m child hP.1 hcs hgas hcal htgt hmc hdata hval)
    rw [hcs]
    exact hn
  create2 {e within pc value start size salt Tr M g st ss rd} hat hlt hop hrun := by
    intro caller m child hP hinc hcal htgt hmc hval hgas
    obtain ⟨hlogs, hout⟩ := hl.create2 hat hlt hop hrun caller m child hP.1 hinc hcal htgt hmc hval hgas
    exact ⟨isSome_runOut hP.1 (one_le_nonce_incrementNonce hinc), hlogs, hout⟩

/-! ## The premises on a run -/

open EthLib.Execution.State in
/-- **Named hypothesis on a run: callees log nothing**, `NoCalleeLogs` for every run of the message's
frame that ends with no error or reverts, as `SitesRunR` quantifies. -/
def NoCalleeLogsRun (gas : Nat) (code : ByteArray) (call : Call) : Prop :=
  ∀ (st' : TransactionState) (ss' : Substate)
    (within : GasMeter.gasHeld (startFrame (Final.Target.messageWith gas code call) st' ss'
      (Final.Target.messageWith gas code call).gas).gas ≤ (Final.Target.messageWith gas code call).gas)
    (fr : Evm .fusaka Nat),
    runFrame (step .fusaka) (step_decreases .fusaka) (Final.Target.messageWith gas code call).gas
      (processRunner .fusaka (Final.Target.messageWith gas code call).gas)
      (startFrame (Final.Target.messageWith gas code call) st' ss'
        (Final.Target.messageWith gas code call).gas) within = .ok fr → OkR fr →
    NoCalleeLogs code (Final.Target.messageWith gas code call)
      (RunOut (processRunner .fusaka (Meter := Nat) gas)) gas (processRunner .fusaka (Meter := Nat) gas)
      fr

/-- **The run premise from callees that log nothing**: `SitesRunRN` follows from (b)
(`NoCalleeLogsRun`) alone; (a) and (c) are EthLib's, (a) at the frames with the contract's nonce. -/
theorem sitesRunRN_of_noCalleeLogs {gas : Nat} {code : ByteArray} {call : Call}
    (hl : NoCalleeLogsRun gas code call) : SitesRunRN gas code call :=
  fun st' ss' within fr hrun hok => sitesOkN_of_noCalleeLogs (hl st' ss' within fr hrun hok)

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCallee.sitesRunRN_of_noCalleeLogs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sitesRunRN_of_noCalleeLogs

open EthLib.Execution.State in
/-- **Named hypothesis on a run in the environment `env`: callees log nothing**, `NoCalleeLogs` for
every run of the message's frame from `env`'s state (`AssembleTraceRunIn.StartsIn`) that ends with no
error or reverts, as `SitesRunRIn` quantifies. -/
def NoCalleeLogsRunIn (env : TargetEnv) (gas : Nat) (code : ByteArray) (call : Call) : Prop :=
  ∀ (st' : TransactionState) (ss' : Substate), StartsIn env gas code call st' ss' →
  ∀ (within : GasMeter.gasHeld (startFrame (Final.Target.messageWith gas code call) st' ss'
      (Final.Target.messageWith gas code call).gas).gas ≤ (Final.Target.messageWith gas code call).gas)
    (fr : Evm .fusaka Nat),
    runFrame (step .fusaka) (step_decreases .fusaka) (Final.Target.messageWith gas code call).gas
      (processRunner .fusaka (Final.Target.messageWith gas code call).gas)
      (startFrame (Final.Target.messageWith gas code call) st' ss'
        (Final.Target.messageWith gas code call).gas) within = .ok fr → OkR fr →
    NoCalleeLogs code (Final.Target.messageWith gas code call)
      (RunOut (processRunner .fusaka (Meter := Nat) gas)) gas (processRunner .fusaka (Meter := Nat) gas)
      fr

/-- **The run premise in `env` from callees that log nothing**: `SitesRunRInN` from (b) alone. -/
theorem sitesRunRInN_of_noCalleeLogs {env : TargetEnv} {gas : Nat} {code : ByteArray} {call : Call}
    (hl : NoCalleeLogsRunIn env gas code call) : SitesRunRInN env gas code call :=
  fun st' ss' hs within fr hrun hok => sitesOkN_of_noCalleeLogs (hl st' ss' hs within fr hrun hok)

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCallee.sitesRunRInN_of_noCalleeLogs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sitesRunRInN_of_noCalleeLogs

/-! ## Slice 1 under the smaller premise -/

open SolidCore.Refinement.Solar.AssembleTraceCompose SolidCore.Refinement.Solar.AssembleTraceTable in
/-- **Slice 1, source to bytecode, on one run, assuming only that callees log nothing, for a program
that ends at `E`**: `AssembleTraceCompose.trace_source_bytesE` with `SitesRunRN` replaced by
`NoCalleeLogsRun`. -/
theorem trace_source_bytes_calleeE {fuel mirFuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    {d : SolidCore.Solidity.Source.State} {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s)
    (hsw : ∀ p ∈ s, p.1 < 2 ^ 256 ∧ p.2 < 2 ^ 256) {m : SolarTV.MIR.Lowered.Module} {abi : List Nat}
    {fns : List TFn} {env : EnvFlags} (hchk1 : checkT1 fuel mirFuel c.core m abi fns env = true)
    {p : Assemble.Program} {bc : ByteArray} {cert : SolidCore.Refinement.Solar.Assemble.Cert} {mx : List Nat}
    {E : Nat} (hc : AssembleTraceSimE.checkCFE p bc cert mx E = true) (hcr : cert.creates = true)
    {S : Call → Prop}
    (back : ∀ o, Certified SolarTV.EVM.Program.layer SolarTV.MIR.Lowered.moduleLayer o p m S)
    (henv : ∀ T, SourceAsk env (callOracle (baseF bc) T)) (w : Trace.W0) (code : List SolidCore.Solidity.Byte)
    (gas : Nat) (hgas : gas < 2 ^ 256) (call : Call) (hv : TValid fns s call) (hS : S call)
    (hl : NoCalleeLogsRun gas bc call) (obs : Observable)
    (hrun : Final.Target.runWith gas bc call = some obs) :
    (∃ σS : Trace.Strategy, Trace.Lawful code σS ∧ Trace.Source.runS w σS fuel c call = some obs) ∨
      (HaltsExceptionally gas bc call ∧ obs.success = false ∧ obs.storage = slotValue call.storage ∧
        obs.logs = []) :=
  trace_source_bytesE hd hsw hchk1 hc hcr back henv w code gas hgas call hv hS
    (sitesRunRN_of_noCalleeLogs hl) obs hrun

open SolidCore.Refinement.Solar.AssembleTraceCompose SolidCore.Refinement.Solar.AssembleTraceTable in
/-- **Slice 1, source to bytecode, on one run, assuming only that callees log nothing**:
`AssembleTraceCompose.trace_source_bytes` with `SitesRunR` replaced by `NoCalleeLogsRun`;
`trace_source_bytes_calleeE` at `E = bc.size`. -/
theorem trace_source_bytes_callee {fuel mirFuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    {d : SolidCore.Solidity.Source.State} {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s)
    (hsw : ∀ p ∈ s, p.1 < 2 ^ 256 ∧ p.2 < 2 ^ 256) {m : SolarTV.MIR.Lowered.Module} {abi : List Nat}
    {fns : List TFn} {env : EnvFlags} (hchk1 : checkT1 fuel mirFuel c.core m abi fns env = true)
    {p : Assemble.Program} {bc : ByteArray} {cert : SolidCore.Refinement.Solar.Assemble.Cert} {mx : List Nat}
    (hc : checkCF p bc cert mx = true) (hcr : cert.creates = true) {S : Call → Prop}
    (back : ∀ o, Certified SolarTV.EVM.Program.layer SolarTV.MIR.Lowered.moduleLayer o p m S)
    (henv : ∀ T, SourceAsk env (callOracle (baseF bc) T)) (w : Trace.W0) (code : List SolidCore.Solidity.Byte)
    (gas : Nat) (hgas : gas < 2 ^ 256) (call : Call) (hv : TValid fns s call) (hS : S call)
    (hl : NoCalleeLogsRun gas bc call) (obs : Observable)
    (hrun : Final.Target.runWith gas bc call = some obs) :
    (∃ σS : Trace.Strategy, Trace.Lawful code σS ∧ Trace.Source.runS w σS fuel c call = some obs) ∨
      (HaltsExceptionally gas bc call ∧ obs.success = false ∧ obs.storage = slotValue call.storage ∧
        obs.logs = []) :=
  trace_source_bytes_calleeE hd hsw hchk1 (E := bc.size)
    (by rw [AssembleTraceSimE.checkCFE_size]; exact hc) hcr back henv w code gas hgas call hv hS hl obs hrun

open SolidCore.Refinement.Solar.AssembleTraceCompose SolidCore.Refinement.Solar.AssembleTraceTable in
/-- **Slice 1, source to bytecode, on one run in an open environment, assuming only that callees log
nothing**: `AssembleTraceRunIn.trace_source_bytes_inE` with `SitesRunRInN` replaced by
`NoCalleeLogsRunIn`. -/
theorem trace_source_bytes_in_callee {fuel mirFuel : Nat}
    {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    {d : SolidCore.Solidity.Source.State} {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s)
    (hsw : ∀ p ∈ s, p.1 < 2 ^ 256 ∧ p.2 < 2 ^ 256) {m : SolarTV.MIR.Lowered.Module} {abi : List Nat}
    {fns : List TFn} {envF : EnvFlags} (hchk1 : checkT1 fuel mirFuel c.core m abi fns envF = true)
    {p : Assemble.Program} {bc : ByteArray} {cert : SolidCore.Refinement.Solar.Assemble.Cert} {mx : List Nat}
    {E : Nat} (hc : AssembleTraceSimE.checkCFE p bc cert mx E = true) (hcr : cert.creates = true)
    {S : Call → Prop}
    (back : ∀ o, Certified SolarTV.EVM.Program.layer SolarTV.MIR.Lowered.moduleLayer o p m S)
    (henv : ∀ T, SourceAsk envF (callOracle (baseF bc) T)) (w : Trace.W0) (code : List SolidCore.Solidity.Byte)
    {env : TargetEnv} (hwf : env.WF)
    (gas : Nat) (hgas : gas < 2 ^ 256) (call : Call) (hv : TValid fns s call) (hS : S call)
    (hl : NoCalleeLogsRunIn env gas bc call) (obs : Observable)
    (hrun : Shapes.Target.runWithIn env gas bc call = some obs) :
    (∃ σS : Trace.Strategy, Trace.Lawful code σS ∧ Trace.Source.runS w σS fuel c call = some obs) ∨
      (HaltsExceptionallyIn env gas bc call ∧ obs.success = false ∧
        obs.storage = slotValue call.storage ∧ obs.logs = []) :=
  trace_source_bytes_inE hd hsw hchk1 hc hcr back henv w code hwf gas hgas call hv hS
    (sitesRunRInN_of_noCalleeLogs hl) obs hrun

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCallee.trace_source_bytes_callee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trace_source_bytes_callee

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCallee.trace_source_bytes_in_callee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trace_source_bytes_in_callee

/-! ## The premise can hold -/

/-- Code with no CALL and no CREATE2 byte meets the premise on every run. -/
theorem premises_of_noSites {code : ByteArray}
    (h : ∀ (pc : Nat) (hlt : pc < code.size), code[pc] ≠ 0xf1 ∧ code[pc] ≠ 0xf5) (gas : Nat)
    (call : Call) : NoCalleeLogsRun gas code call := by
  refine fun _ _ _ _ _ _ => ⟨?_, ?_, ?_⟩
  · intro _ _ pc _ _ _ _ _ _ _ _ _ _ _ _ _ hlt hop _
    exact absurd hop (h pc hlt).1
  · intro _ _ pc _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlt hop _ _
    exact absurd hop (h pc hlt).1
  · intro _ _ pc _ _ _ _ _ _ _ _ _ _ _ hlt hop _
    exact absurd hop (h pc hlt).2

/-- The one-byte code STOP. -/
def stopCode : ByteArray := ⟨#[0x00]⟩

/-- **Non-vacuity**: the premise of `sitesRunRN_of_noCalleeLogs` holds, for STOP at every gas and
call. -/
theorem premises_stopCode (gas : Nat) (call : Call) : NoCalleeLogsRun gas stopCode call :=
  premises_of_noSites (fun pc hlt => by
    have h0 : pc = 0 := by simp [stopCode, ByteArray.size] at hlt; omega
    subst h0
    revert hlt
    decide) gas call

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCallee.premises_stopCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms premises_stopCode

/-! ## Slice 1 on a run that logs nothing

`NoCalleeLogsRunIn` asks (b) of every frame EthLib's runner may return at each CALL of every frame that
runs to the run's end, including frames the run never reaches. Here (b) is read off the run itself
instead: a run whose last frame has logged nothing took back no callee that logged
(`AssembleTraceCutQV.child_logs_of_fin`), so the premise is `RunLogsNoneIn`, a fact of the run's
end that a single run can show. A program whose CALLs all send the `0` a PUSH put right before them
(`AssembleTraceValue.patOk`) makes no value call, and code with no CREATE2 byte (`NoCreate2Byte`) no
creation, so nothing else is asked. -/

/-- **No CREATE2 byte in the code.** -/
def NoCreate2Byte (code : ByteArray) : Prop :=
  ∀ (pc : Nat) (hlt : pc < code.size), code[pc] ≠ 0xf5

/-- `NoCreate2Byte` as a check the kernel evaluates. -/
def noCreate2B (code : ByteArray) : Bool :=
  (List.finRange code.size).all fun i => code[i] != 0xf5

theorem noCreate2Byte_of {code : ByteArray} (h : noCreate2B code = true) : NoCreate2Byte code := by
  intro pc hlt
  have := List.all_eq_true.mp h ⟨pc, hlt⟩ (List.mem_finRange _)
  simpa using this

/-- **`AssembleTraceCutQV.SitesOkV` from EthLib alone**, for code with no CREATE2 byte: at a CALL, the
contract's account survives the callee (the nonce theorem, at a frame whose state gives the contract a
nonzero nonce) and the callee's output fits a word (EthLib's bound on outputs). -/
theorem sitesOkV_of {code : ByteArray} {msg : Message .fusaka} {bound : Nat} {fin : Evm .fusaka Nat}
    (hc2 : NoCreate2Byte code) :
    AssembleTraceCutQV.SitesOkV code msg (RunOutN (processRunner .fusaka (Meter := Nat) bound)) bound
      (processRunner .fusaka (Meter := Nat) bound) fin where
  call0 {e within pc asked addr inOff inSize outOff outSize Tr M g st ss rd} hat hlt hop hrun hn := by
    intro caller m child hP htgt hval hstat hdata hroute
    refine ⟨isSome_runOut hP.1 ?_, output_lt_runOut hP.1 (by rw [hdata]; exact data_lt_of_read _ _ _)⟩
    obtain ⟨calleeCode, route, -, hcs, -⟩ := hroute
    rw [hcs]
    cases route with
    | none => exact hn
    | some r => exact hn
  create2 {e within pc value start size salt Tr M g st ss rd} hat hlt hop hrun := absurd hop (hc2 pc hlt)

open EthLib.Execution.State in
/-- **Named hypothesis on a run in `env`: it logs nothing**. Every run of the message's frame from
`env`'s state that ends with no error or reverts ends with no log, before any rollback: neither the
contract nor a callee it took back logged. A single run shows it. -/
def RunLogsNoneIn (env : TargetEnv) (gas : Nat) (code : ByteArray) (call : Call) : Prop :=
  ∀ (st' : TransactionState) (ss' : Substate), StartsIn env gas code call st' ss' →
  ∀ (within : GasMeter.gasHeld (startFrame (Final.Target.messageWith gas code call) st' ss'
      (Final.Target.messageWith gas code call).gas).gas ≤ (Final.Target.messageWith gas code call).gas)
    (fr : Evm .fusaka Nat),
    runFrame (step .fusaka) (step_decreases .fusaka) (Final.Target.messageWith gas code call).gas
      (processRunner .fusaka (Final.Target.messageWith gas code call).gas)
      (startFrame (Final.Target.messageWith gas code call) st' ss'
        (Final.Target.messageWith gas code call).gas) within = .ok fr → OkR fr →
    fr.substate.logs.toList = []

/-- `RunLogsNoneIn` gives `AssembleTraceRunIn.SitesRunRInV`, for code with no CREATE2 byte. -/
theorem sitesRunRInV_of {env : TargetEnv} {gas : Nat} {code : ByteArray} {call : Call}
    (hc2 : NoCreate2Byte code) (hl : RunLogsNoneIn env gas code call) : SitesRunRInV env gas code call :=
  fun st' ss' hs within fr hrun hok => ⟨sitesOkV_of hc2, hl st' ss' hs within fr hrun hok⟩

open SolidCore.Refinement.Solar.AssembleTraceCompose SolidCore.Refinement.Solar.AssembleTraceTable in
/-- **Slice 1, source to bytecode, on one run in an open environment that logs nothing, for a program
that ends at `E`**: every result of the exact bytecode on a call in scope, run in a well-formed
environment `env` (whose other accounts may hold any code, so a callee may reenter the contract),
whose run logs nothing (`RunLogsNoneIn`), is SolidCore's result under a lawful strategy, or a failure
of a run that halted exceptionally, which changes nothing. The program's CALLs send no value
(`AssembleTraceValue.patOk`) and the code has no CREATE2 byte. -/
theorem trace_source_bytes_in_logsE {fuel mirFuel : Nat}
    {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    {d : SolidCore.Solidity.Source.State} {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s)
    (hsw : ∀ p ∈ s, p.1 < 2 ^ 256 ∧ p.2 < 2 ^ 256) {m : SolarTV.MIR.Lowered.Module} {abi : List Nat}
    {fns : List TFn} {envF : EnvFlags} (hchk1 : checkT1 fuel mirFuel c.core m abi fns envF = true)
    {p : Assemble.Program} {bc : ByteArray} {cert : SolidCore.Refinement.Solar.Assemble.Cert} {mx : List Nat}
    {E : Nat} (hc : AssembleTraceSimE.checkCFE p bc cert mx E = true)
    (hpo : AssembleTraceValue.patOk p = true) (hc2 : NoCreate2Byte bc) (hcr : cert.creates = true)
    {S : Call → Prop}
    (back : ∀ o, Certified SolarTV.EVM.Program.layer SolarTV.MIR.Lowered.moduleLayer o p m S)
    (henv : ∀ T, SourceAsk envF (callOracle (baseF bc) T)) (w : Trace.W0) (code : List SolidCore.Solidity.Byte)
    {env : TargetEnv} (hwf : env.WF)
    (gas : Nat) (hgas : gas < 2 ^ 256) (call : Call) (hv : TValid fns s call) (hS : S call)
    (hl : RunLogsNoneIn env gas bc call) (obs : Observable)
    (hrun : Shapes.Target.runWithIn env gas bc call = some obs) :
    (∃ σS : Trace.Strategy, Trace.Lawful code σS ∧ Trace.Source.runS w σS fuel c call = some obs) ∨
      (HaltsExceptionallyIn env gas bc call ∧ obs.success = false ∧
        obs.storage = slotValue call.storage ∧ obs.logs = []) :=
  trace_source_bytes_inEV hd hsw hchk1 hc hpo hcr back henv w code hwf gas hgas call hv hS
    (sitesRunRInV_of hc2 hl) obs hrun

/-- Control: code with a CREATE2 byte fails `noCreate2B`. -/
theorem noCreate2B_refused : noCreate2B ⟨#[0x5f, 0xf5]⟩ = false := by decide +kernel

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCallee.trace_source_bytes_in_logsE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trace_source_bytes_in_logsE

end SolidCore.Refinement.Solar.AssembleTraceCallee
