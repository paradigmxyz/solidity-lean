import SolidCore.Refinement.Solar.AssembleTraceCallR
import SolidCore.Refinement.Solar.AssembleCreateCutQ

/-!
# CALL cuts from what the run gives the callee, for runs that succeed or revert

`AssembleCreateCutQ.callValue_cutQ` and `call0_cutQ` (and `AssembleCallValue.callValue_back`) read a
CALL back from a run whose frame ends with no error. These are the same theorems for a run that ends
with no error or with REVERT (`AssembleRevertCut.OkR`): each used the run's success only to rule out a
failing CALL step, which `AssembleRevertCall.error_ne_none_of_stepFailsR` does for such runs (the CALL
byte is no REVERT). The nonzero-value cut is here because the bytes reader must cover every CALL the
checked code may make; slice 1's source and MIR send no value.
-/

namespace SolidCore.Refinement.Solar.AssembleTraceCutQR

open SolarTV SolarTV.Machine
open SolidCore.Refinement.Solar.Assemble SolidCore.Refinement.Solar.RunOracle
open SolidCore.Refinement.Solar.AssembleEffects SolidCore.Refinement.Solar.AssembleLoop
open SolidCore.Refinement.Solar.AssembleCreateSeg SolidCore.Refinement.Solar.AssembleCall
open SolidCore.Refinement.Solar.AssembleCallValue SolidCore.Refinement.Solar.AssembleCallValueEffect
open SolidCore.Refinement.Solar.AssembleCallValueZero SolidCore.Refinement.Solar.AssembleCallValueSeg
open SolidCore.Refinement.Solar.AssembleCallValueZeroSeg SolidCore.Refinement.Solar.AssembleCreate
open SolidCore.Refinement.Solar.AssembleCreateBack SolidCore.Refinement.Solar.AssembleCreateCutQ
open SolidCore.Refinement.Solar.AssembleRevertCut SolidCore.Refinement.Solar.AssembleRevertCall
open SolidCore.Refinement.Solar.AssembleTraceCallR SolidCore.Refinement.Solar.AssembleCodeCopy
open SolidCore.Refinement.Solar.AssembleDyn SolarTV.Assembly SolidCore.Refinement.Evm.Wide
open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic GasCosts

/-- **CALL with value in a run that succeeds or reverts**: the frame had its price, and the run goes on with
no message when the current account lacks the value, or from the frame after the callee's message
otherwise, under any runner of messages meeting `P`. -/
theorem callValue_backR {code : ByteArray} {msg : Message .fusaka} {pc g : Nat} {M : ByteArray}
    {st : State.TransactionState} {ss : Substate} {rd : ByteArray}
    {asked tgt v i isz o osz : U256} {rest : List U256} {evm : Evm .fusaka Nat}
    {calleeCode : ByteArray}
    (hat : At code msg pc (asked :: tgt :: v :: i :: isz :: o :: osz :: rest) M g st ss rd evm)
    (hlt : pc < code.size) (hbyte : code[pc] = 0xf1) (hv : v ≠ 0)
    (hstatic : msg.isStatic = false)
    (hcode : st.getCode (st.getAccount (toAddressMasked tgt)).codeHash = .ok calleeCode)
    (hdel : delegatedAddress calleeCode = none) (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT)
    {bound : Nat} {runChild : MessageRunner .fusaka Nat bound}
    {P : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop} (meets : Meets P runChild)
    (within : GasMeter.gasHeld evm.gas ≤ bound) {fin : Evm .fusaka Nat}
    (hrun : runFrame (step .fusaka) (step_decreases .fusaka) bound runChild evm within = .ok fin)
    (hok : OkR fin) :
    priceV st ss M.size tgt v i isz o osz ≤ g ∧
    (((st.getAccount msg.currentTarget).balance < v ∧
      ∃ (m : Evm .fusaka Nat) (within' : GasMeter.gasHeld m.gas ≤ bound),
        At code msg (pc + 1) (0 :: rest)
          (memoryExtend M (extendMemory M.size [(i, isz), (o, osz)]).expandBy)
          (g - ((mcgV g st ss M.size asked tgt v i isz o osz).cost +
            (extendMemory M.size [(i, isz), (o, osz)]).cost) +
            (mcgV g st ss M.size asked tgt v i isz o osz).subCall)
          ((st.recordAccountRead (toAddressMasked tgt)).recordAccountRead msg.currentTarget)
          { ss with accessedAddresses := ss.accessedAddresses.insert (toAddressMasked tgt) }
          .empty m ∧
        runFrame (step .fusaka) (step_decreases .fusaka) bound runChild m within' = .ok fin) ∨
    (v ≤ (st.getAccount msg.currentTarget).balance ∧
      ∃ (caller : Evm .fusaka Nat) (m : Message .fusaka) (child after : Evm .fusaka Nat)
        (within' : GasMeter.gasHeld after.gas ≤ bound),
        P caller m child ∧ child.gas ≤ m.gas ∧
        caller.state = (st.recordAccountRead (toAddressMasked tgt)).recordAccountRead
          msg.currentTarget ∧
        caller.substate = { ss with
          accessedAddresses := ss.accessedAddresses.insert (toAddressMasked tgt) } ∧
        m.gas = (mcgV g st ss M.size asked tgt v i isz o osz).subCall ∧
        m.caller = msg.currentTarget ∧ m.currentTarget = toAddressMasked tgt ∧
        m.code = calleeCode ∧
        m.data = memoryReadBytes (memoryExtend M
          (extendMemory M.size [(i, isz), (o, osz)]).expandBy) i.toNat isz.toNat ∧
        m.value = v ∧ m.isStatic = false ∧
        At code msg (pc + 1) ((if child.error.isNone then 1 else 0) :: rest)
          (memoryWrite (memoryExtend M (extendMemory M.size [(i, isz), (o, osz)]).expandBy)
            o.toNat (child.output.extract 0 (min osz.toNat child.output.size)))
          (g - ((mcgV g st ss M.size asked tgt v i isz o osz).cost +
            (extendMemory M.size [(i, isz), (o, osz)]).cost) + child.gas)
          (incorporateChild .fusaka caller child).state
          (incorporateChild .fusaka caller child).substate child.output after ∧
        runFrame (step .fusaka) (step_decreases .fusaka) bound runChild after within' = .ok fin)) := by
  have hat0 := hat
  obtain ⟨hc, hj, hm, hpc, hst, hmem, hgas, hrunning, herr, hout, hs, hss, hrd⟩ := hat0
  have hlt' : evm.pc < evm.code.size := by rw [hc, hpc]; exact hlt
  have decoded : Op.ofByte .fusaka (evm.code[evm.pc]'hlt') = some .call := by
    have he : evm.code[evm.pc]'hlt' = code[pc]'hlt := by subst hc hpc; rfl
    rw [he, hbyte]
    exact ofByte_of_decode rfl (Fork.frontier_le _)
  have hstep : step .fusaka evm = callStep .call evm :=
    step_of_messageInstruction hlt' decoded instruction_call messageInstruction_call
  have hg : priceV st ss M.size tgt v i isz o osz ≤ g := by
    refine Nat.le_of_not_lt fun hlow => ?_
    have fails := callValue_oog (evm := evm) hst hv (by rw [hs]; exact hcode) hdel
      (by rw [hs, hss, hmem, hgas]; exact hlow)
    exact error_ne_none_of_stepFailsR hrunning (by rw [hstep]; exact fails) hrun hok herr ⟨hlt', decoded⟩ (by decide)
  refine ⟨hg, ?_⟩
  rcases Nat.lt_or_ge (st.getAccount msg.currentTarget).balance.toNat v.toNat with hb | hb
  · -- The current account lacks the value: no message.
    have hbal : (st.getAccount msg.currentTarget).balance < v := BitVec.lt_def.mpr hb
    obtain ⟨m, hr, hq⟩ := callValueLow (fork := .fusaka) (cold := _) (by decide) (by decide) hlt
      hbyte hv hstatic hbal hcode (fun _ => hdel) rfl hg evm hat
    have := runFrame_eq_of_reaches (runChild := runChild) Step.gasHeld_le Step.runFrame_eq hr within
    rw [this] at hrun
    exact .inl ⟨hbal, m, _, hq, hrun⟩
  · have hbal : v ≤ (st.getAccount msg.currentTarget).balance := BitVec.le_def.mpr hb
    have H := callValue (fork := .fusaka) (callee := P) (asked := asked) (rest := rest)
      (returnData := rd)
      (cold := _) (by decide) (by decide) hlt hbyte hv hstatic hbal hcode (fun _ => hdel) hdepth rfl hg
    obtain ⟨after, hr, hq⟩ := H bound runChild meets evm hat within
    have within' := Nat.le_trans (hr.gasHeld_le StepBy.gasHeld_le) within
    have hrun' := hrun
    rw [runFrame_eq_of_reaches StepBy.gasHeld_le StepBy.runFrame_eq hr within] at hrun'
    rcases hq with ⟨caller, m, child, hk, hcg, c1, c2, m1, m2, m3, -, -, m6, m7, m8, -, -, m11,
      hat'⟩ | aborted
    · exact .inr ⟨hbal, caller, m, child, after, within', hk, hcg, c1, c2, m1, m2, m3, m6, m7, m8,
        m11, hat', hrun'⟩
    · obtain ⟨e, he, -⟩ := runFrame_of_abortsBy meets.aborts aborted within'
      rw [he] at hrun'
      cases hrun'


/-- A frame the caller takes back that logs nothing when it succeeds leaves the caller's logs. -/
private theorem logs_incorporate {caller child : Evm .fusaka Nat} {ss : Substate}
    (hcsub : caller.substate.logs = ss.logs)
    (hlogs : child.error.isNone = true → child.substate.logs.toList = []) :
    (incorporateChild .fusaka caller child).substate.logs.toList = ss.logs.toList := by
  unfold incorporateChild
  split
  · rename_i hn
    simp [Array.toList_append, hcsub, hlogs (by simpa using hn)]
  · simp [hcsub]

/-- The log relation reads only the substate's logs. -/
private theorem logsRel_of_logs {a : Address} {ss0 ss ss' : Substate} {w : List Event}
    (h : ss'.logs.toList = ss.logs.toList) (R : LogsRel a ss0 ss w) : LogsRel a ss0 ss' w :=
  let ⟨L, h1, h2⟩ := R
  ⟨L, h.trans h1, h2⟩

/-- Writing return data into memory already grown for its range keeps the budget. -/
private theorem budget_writeOut {G g : Nat} {M : ByteArray} {o osz : U256} {out : ByteArray}
    (hb : MemBudget G M g) (hfit : osz ≠ 0 → o.toNat + osz.toNat ≤ M.size) :
    MemBudget G (memoryWrite M o.toNat (out.extract 0 (min osz.toNat out.size))) g := by
  unfold MemBudget at *
  rw [size_memoryWrite_of_fit]
  · exact hb
  · intro h
    simp only [ByteArray.size_extract] at h ⊢
    have hz : osz ≠ 0 := by
      intro hz
      simp [hz] at h
    have := hfit hz
    have := Nat.min_le_left osz.toNat out.size
    omega

/-- **CALL with value as a cut of a run that succeeds**, from what the run gives the frame its
message ends with (`CallVQ`, at the caller state and callee code the CALL makes). -/
theorem callValue_cutQR {code : ByteArray} {msg : Message .fusaka} {call : Call} {pc g G : Nat}
    {M : ByteArray} {st : State.TransactionState} {ss ss0 : Substate} {rd : ByteArray}
    {asked dst v i isz o osz : U256} {Tr : List U256} {s : State} {evm : Evm .fusaka Nat}
    (base : Oracle) (T : RunTable)
    (hm : MemRel s.memory M) (R : Rel msg ss0 st ss s) (hb : MemBudget G M g) (hG : G < 2 ^ 300)
    (hat : At code msg pc (asked :: dst :: v :: i :: isz :: o :: osz :: Tr) M g st ss rd evm)
    (hlt : pc < code.size) (hbyte : code[pc] = 0xf1) (hv : v ≠ 0)
    (hstatic : msg.isStatic = false) {calleeCode : ByteArray}
    (hcode : st.getCode (st.getAccount (toAddressMasked dst)).codeHash = .ok calleeCode)
    (hdel : delegatedAddress calleeCode = none) (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT)
    {bound : Nat} {runChild : MessageRunner .fusaka Nat bound}
    {P : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop} (meets : Meets P runChild)
    (hq : CallVQ msg P g st ss M asked dst v i isz o osz calleeCode)
    (within : GasMeter.gasHeld evm.gas ≤ bound) {fin : Evm .fusaka Nat}
    (hrun : runFrame (step .fusaka) (step_decreases .fusaka) bound runChild evm within = .ok fin)
    (hok : OkR fin)
    (hoks : T.oks.length = sent s.world) (houts : T.outs.length = sent s.world)
    (hsts : T.stores.length = sent s.world) (htrs : T.transients.length = sent s.world) :
    ∃ (ok : Bool) (out : ByteArray) (s' : State) (st' : State.TransactionState) (ss' : Substate)
      (M' : ByteArray) (g' : Nat) (m : Evm .fusaka Nat) (within' : GasMeter.gasHeld m.gas ≤ bound),
      (∀ T'', (pushCall T ok out (storeOf st' msg.currentTarget)).Le T'' →
        Effect.apply (tableOracle base T'') call (.call .call) [asked, dst, v, i, isz, o, osz] s =
            some (some (if ok then 1 else 0), s') ∧ RdRel (tableOracle base T'') s'.world out) ∧
      s'.world = callWorld s asked dst v i isz o osz ∧
      MemRel s'.memory M' ∧ Rel msg ss0 st' ss' s' ∧ MemBudget G M' g' ∧ g' ≤ g ∧
      At code msg (pc + 1) ((if ok then 1 else 0) :: Tr) M' g' st' ss' out m ∧
      runFrame (step .fusaka) (step_decreases .fusaka) bound runChild m within' = .ok fin := by
  have hmod : M.size % 32 = 0 := by rw [hm.1]; omega
  obtain ⟨hp, hcase⟩ := callValue_backR hat hlt hbyte hv hstatic hcode hdel hdepth meets within hrun hok
  have hp' : (callBaseCost .fusaka (decide (toAddressMasked dst ∉ ss.accessedAddresses)) +
      callNewAccountCost .fusaka st (toAddressMasked dst) v + callValueCost .fusaka v) +
      (extendMemory M.size [(i, isz), (o, osz)]).cost ≤ g := hp
  obtain ⟨hb1, hb2, hbud, hfit⟩ := AssembleCallCut.budget_grow2 hmod hb hG hp'
  have hbud0 : MemBudget G (memoryExtend M (extendMemory M.size [(i, isz), (o, osz)]).expandBy)
      (g - (extendMemory M.size [(i, isz), (o, osz)]).cost) := by
    have hc := extendMemory_cost M.size [(i, isz), (o, osz)]
    rw [ceil32_of_mod hmod] at hc
    have hmono := memoryGasCost_mono
      (Nat.le_add_right M.size (extendMemory M.size [(i, isz), (o, osz)]).expandBy)
    unfold MemBudget at hb ⊢
    rw [size_memoryExtend]
    omega
  have hsent : sent (callWorld s asked dst v i isz o osz) = T.oks.length + 1 := by
    simp [callWorld, hoks]
  -- SolarTV's CALL under every extension of the table with the call's answers.
  have heff := call_answers (base := base) (call := call) hm hb1 hb2 hsent (by omega) (by omega)
    (by omega)
  rcases hcase with ⟨-, m, within', hat', hrun'⟩ |
    ⟨-, caller, mm, child, after, within', hP, hcg, hcs, hcsub, hmg, hmc, hmt, hmcode, hmd, hmv, -,
      hat', hrun'⟩
  · -- The frame lacks the value: no message.
    obtain ⟨s', hall, hsto, hw, hmem⟩ := heff false .empty
      (storeOf ((st.recordAccountRead (toAddressMasked dst)).recordAccountRead msg.currentTarget)
        msg.currentTarget) (by simp)
    have hw0 : memoryWrite (memoryExtend M (extendMemory M.size [(i, isz), (o, osz)]).expandBy)
        o.toNat (ByteArray.empty.extract 0 (min osz.toNat ByteArray.empty.size)) =
        memoryExtend M (extendMemory M.size [(i, isz), (o, osz)]).expandBy := by
      simp [memoryWrite, ByteArray.size_extract]
    rw [hw0] at hmem
    refine ⟨false, .empty, s', _, { ss with
        accessedAddresses := ss.accessedAddresses.insert (toAddressMasked dst) }, _,
      g - ((mcgV g st ss M.size asked dst v i isz o osz).cost +
        (extendMemory M.size [(i, isz), (o, osz)]).cost) +
        (mcgV g st ss M.size asked dst v i isz o osz).subCall, m, within',
      hall, hw, hmem, ⟨fun k => by rw [hsto]; rfl, by simpa using R.account, ?_⟩,
      MemBudget.spend hbud0 (gas_after_le (asked := asked) hv hp le_rfl),
      le_trans (gas_after_le (asked := asked) hv hp le_rfl) (Nat.sub_le _ _),
      by simpa using hat', hrun'⟩
    rw [hw]
    exact logsRel_call _ _ _ _ _ R.logs
  · -- The callee ran.
    obtain ⟨hacc, hlogs, hout⟩ := hq caller mm child hP hcs hmg hmc hmt hmcode hmd hmv
    obtain ⟨s', hall, hsto, hw, hmem⟩ := heff child.error.isNone child.output
      (storeOf (incorporateChild .fusaka caller child).state msg.currentTarget) hout
    have hg2 := gas_after_le (asked := asked) hv hp (c := child.gas) (by rw [← hmg]; exact hcg)
    refine ⟨child.error.isNone, child.output, s', _, _, _,
      g - ((mcgV g st ss M.size asked dst v i isz o osz).cost +
        (extendMemory M.size [(i, isz), (o, osz)]).cost) + child.gas, after, within',
      hall, hw, hmem, ⟨fun k => by rw [hsto]; rfl, ?_, ?_⟩, ?_, by omega, hat', hrun'⟩
    · rw [incorporateChild_state]
      exact hacc
    · rw [hw]
      exact logsRel_of_logs (logs_incorporate (by simp [hcsub]) hlogs) (logsRel_call _ _ _ _ _ R.logs)
    · exact budget_writeOut (MemBudget.spend hbud0 (by omega))
        (fun hz => by rw [size_memoryExtend]; exact hfit hz)

/-- **CALL with no value as a cut of a run that succeeds**, from what the run gives the frame its
message ends with (`Call0Q`, at the caller state and code the CALL makes). -/
theorem call0_cutQR {code : ByteArray} {msg : Message .fusaka} {call : Call} {pc g G : Nat}
    {M : ByteArray} {st : State.TransactionState} {ss ss0 : Substate} {rd : ByteArray}
    {asked addr inOff inSize outOff outSize : U256} {Tr : List U256} {s : State}
    {evm : Evm .fusaka Nat} (base : Oracle) (T : RunTable)
    (hm : MemRel s.memory M) (R : Rel msg ss0 st ss s) (hb : MemBudget G M g) (hG : G < 2 ^ 300)
    (hat : At code msg pc (asked :: addr :: 0 :: inOff :: inSize :: outOff :: outSize :: Tr) M g st
      ss rd evm)
    (hlt : pc < code.size) (hbyte : code[pc] = 0xf1) (hstatic : msg.isStatic = false)
    (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT)
    {bound : Nat} {runChild : MessageRunner .fusaka Nat bound}
    {P : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop} (meets : Meets P runChild)
    (hq : Call0Q msg P st M addr inOff inSize outOff outSize)
    (within : GasMeter.gasHeld evm.gas ≤ bound) {fin : Evm .fusaka Nat}
    (hrun : runFrame (step .fusaka) (step_decreases .fusaka) bound runChild evm within = .ok fin)
    (hok : OkR fin)
    (hoks : T.oks.length = sent s.world) (houts : T.outs.length = sent s.world)
    (hsts : T.stores.length = sent s.world) (htrs : T.transients.length = sent s.world) :
    ∃ (ok : Bool) (out : ByteArray) (s' : State) (st' : State.TransactionState) (ss' : Substate)
      (M' : ByteArray) (g' : Nat) (m : Evm .fusaka Nat) (within' : GasMeter.gasHeld m.gas ≤ bound),
      (∀ T'', (pushCall T ok out (storeOf st' msg.currentTarget)).Le T'' →
        Effect.apply (tableOracle base T'') call (.call .call)
            [asked, addr, 0, inOff, inSize, outOff, outSize] s =
          some (some (if ok then 1 else 0), s') ∧ RdRel (tableOracle base T'') s'.world out) ∧
      s'.world = callWorld s asked addr 0 inOff inSize outOff outSize ∧
      MemRel s'.memory M' ∧ Rel msg ss0 st' ss' s' ∧ MemBudget G M' g' ∧ g' ≤ g ∧
      At code msg (pc + 1) ((if ok then 1 else 0) :: Tr) M' g' st' ss' out m ∧
      runFrame (step .fusaka) (step_decreases .fusaka) bound runChild m within' = .ok fin := by
  have hmod : M.size % 32 = 0 := by rw [hm.1]; omega
  obtain ⟨calleeCode, route, hgc, -, hgp, caller, mm, child, after, within', g', hP, -, hcst, hcsub, hms,
    hmv, hmc, hmt, -, hmd, -, -, -, hg', hat', hrun'⟩ :=
    call0_backR hat hlt hbyte hstatic hdepth meets within hrun hok
  obtain ⟨hb1, hb2, hbud, hfit⟩ := AssembleCallCut.budget_grow2 hmod hb hG hgp
  obtain ⟨hacc, hlogs, hout⟩ := hq caller mm child hP hmt hmv hms hmd ⟨calleeCode, route, hgc, hcst, hmc⟩
  have hsent : sent (callWorld s asked addr 0 inOff inSize outOff outSize) = T.oks.length + 1 := by
    simp [callWorld, hoks]
  obtain ⟨s', hall, hsto, hw, hmem⟩ := call_answers (base := base) (call := call) hm hb1 hb2 hsent
    (by omega) (by omega) (by omega) child.error.isNone child.output
    (storeOf (incorporateChild .fusaka caller child).state msg.currentTarget) hout
  refine ⟨child.error.isNone, child.output, s', _, _, _, g', after, within', hall, hw, hmem,
    ⟨fun k => by rw [hsto]; rfl, ?_, ?_⟩, ?_, by omega, hat', hrun'⟩
  · rw [incorporateChild_state]
    exact hacc
  · rw [hw]
    exact logsRel_of_logs (logs_incorporate (by rcases route with _ | ⟨d, c'⟩ <;> simp [hcsub, routeSub])
      hlogs) (logsRel_call _ _ _ _ _ R.logs)
  · exact budget_writeOut (by unfold MemBudget; rw [size_memoryExtend]; omega)
      (fun hz => by rw [size_memoryExtend]; exact hfit hz)




/-- **CREATE2 in a run that succeeds.** -/
theorem create2_backR {code : ByteArray} {msg : Message .fusaka} {pc g : Nat} {M : ByteArray}
    {st : State.TransactionState} {ss : Substate} {rd : ByteArray}
    {value start size salt : U256} {rest : List U256} {evm : Evm .fusaka Nat}
    (hat : At code msg pc (value :: start :: size :: salt :: rest) M g st ss rd evm)
    (hmod : M.size % 32 = 0) (hlt : pc < code.size) (hbyte : code[pc] = 0xf5)
    (hstatic : msg.isStatic = false)
    {bound : Nat} {runChild : MessageRunner .fusaka Nat bound}
    {P : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop} (meets : Meets P runChild)
    (within : GasMeter.gasHeld evm.gas ≤ bound) {fin : Evm .fusaka Nat}
    (hrun : runFrame (step .fusaka) (step_decreases .fusaka) bound runChild evm within = .ok fin)
    (hok : OkR fin) :
    cost2 M.size start size ≤ g ∧ size.toNat ≤ maxInitCodeSize .fusaka ∧
    ((((st.getAccount msg.currentTarget).balance < value ∨
        (st.getAccount msg.currentTarget).nonce = MAX_NONCE ∨ STACK_DEPTH_LIMIT < msg.depth + 1) ∧
      ∃ (m : Evm .fusaka Nat) (within' : GasMeter.gasHeld m.gas ≤ bound),
        At code msg (pc + 1) (0 :: rest)
          (memoryExtend M (extendMemory M.size [(start, size)]).expandBy)
          (g - cost2 M.size start size) (st.recordAccountRead msg.currentTarget) ss .empty m ∧
        runFrame (step .fusaka) (step_decreases .fusaka) bound runChild m within' = .ok fin) ∨
    (value ≤ (st.getAccount msg.currentTarget).balance ∧
      (st.getAccount msg.currentTarget).nonce ≠ MAX_NONCE ∧ msg.depth + 1 ≤ STACK_DEPTH_LIMIT ∧
      st.accountDeployable (create2Address msg.currentTarget salt (memoryReadBytes
        (memoryExtend M (extendMemory M.size [(start, size)]).expandBy) start.toNat size.toNat)) =
        false ∧
      ∃ (st' : State.TransactionState) (m : Evm .fusaka Nat)
        (within' : GasMeter.gasHeld m.gas ≤ bound),
        ((st.recordAccountRead msg.currentTarget).recordAccountRead (create2Address
          msg.currentTarget salt (memoryReadBytes (memoryExtend M
            (extendMemory M.size [(start, size)]).expandBy) start.toNat size.toNat))).incrementNonce
          .fusaka msg.currentTarget = .ok st' ∧
        At code msg (pc + 1) (0 :: rest)
          (memoryExtend M (extendMemory M.size [(start, size)]).expandBy)
          (g - cost2 M.size start size - createMessageGas .fusaka (g - cost2 M.size start size))
          st' { ss with accessedAddresses := ss.accessedAddresses.insert (create2Address
            msg.currentTarget salt (memoryReadBytes (memoryExtend M
              (extendMemory M.size [(start, size)]).expandBy) start.toNat size.toNat)) }
          .empty m ∧
        runFrame (step .fusaka) (step_decreases .fusaka) bound runChild m within' = .ok fin) ∨
    (value ≤ (st.getAccount msg.currentTarget).balance ∧
      (st.getAccount msg.currentTarget).nonce ≠ MAX_NONCE ∧ msg.depth + 1 ≤ STACK_DEPTH_LIMIT ∧
      st.accountDeployable (create2Address msg.currentTarget salt (memoryReadBytes
        (memoryExtend M (extendMemory M.size [(start, size)]).expandBy) start.toNat size.toNat)) =
        true ∧
      ∃ (caller : Evm .fusaka Nat) (m : Message .fusaka) (child after : Evm .fusaka Nat)
        (within' : GasMeter.gasHeld after.gas ≤ bound),
        P caller m child ∧ child.gas ≤ m.gas ∧
        ((st.recordAccountRead msg.currentTarget).recordAccountRead (create2Address
          msg.currentTarget salt (memoryReadBytes (memoryExtend M
            (extendMemory M.size [(start, size)]).expandBy) start.toNat size.toNat))).incrementNonce
          .fusaka msg.currentTarget = .ok caller.state ∧
        caller.substate = { ss with accessedAddresses := ss.accessedAddresses.insert (create2Address
          msg.currentTarget salt (memoryReadBytes (memoryExtend M
            (extendMemory M.size [(start, size)]).expandBy) start.toNat size.toNat)) } ∧
        m.gas = createMessageGas .fusaka (g - cost2 M.size start size) ∧
        m.caller = msg.currentTarget ∧
        m.currentTarget = create2Address msg.currentTarget salt (memoryReadBytes (memoryExtend M
          (extendMemory M.size [(start, size)]).expandBy) start.toNat size.toNat) ∧
        m.code = memoryReadBytes (memoryExtend M
          (extendMemory M.size [(start, size)]).expandBy) start.toNat size.toNat ∧
        m.value = value ∧ m.isStatic = false ∧
        At code msg (pc + 1) ((if child.error.isNone then (create2Address msg.currentTarget salt
            (memoryReadBytes (memoryExtend M (extendMemory M.size [(start, size)]).expandBy)
              start.toNat size.toNat)).toU256 else 0) :: rest)
          (memoryExtend M (extendMemory M.size [(start, size)]).expandBy)
          (g - cost2 M.size start size - createMessageGas .fusaka (g - cost2 M.size start size) +
            child.gas)
          (incorporateChild .fusaka caller child).state
          (incorporateChild .fusaka caller child).substate
          (if child.error.isNone then .empty else child.output) after ∧
        runFrame (step .fusaka) (step_decreases .fusaka) bound runChild after within' = .ok fin)) := by
  have hat0 := hat
  obtain ⟨hc, hj, hm, hpc, hst, hmem, hgas, hrunning, herr, hout, hs, hss, hrd⟩ := hat0
  have hlt' : evm.pc < evm.code.size := by rw [hc, hpc]; exact hlt
  have decoded : Op.ofByte .fusaka (evm.code[evm.pc]'hlt') = some .create2 := by
    have he : evm.code[evm.pc]'hlt' = code[pc]'hlt := by subst hc hpc; rfl
    rw [he, hbyte]
    exact ofByte_of_decode rfl (by decide)
  have hstep : step .fusaka evm = createStep true evm :=
    step_of_messageInstruction hlt' decoded instruction_create2
      (messageInstruction_create2 (by decide))
  have hmod' : evm.memory.size % 32 = 0 := by rw [hmem]; exact hmod
  have hst2 : evm.message.isStatic = false := by rw [hm]; exact hstatic
  -- The price, from the run's success.
  have hg : cost2 M.size start size ≤ g := by
    refine Nat.le_of_not_lt fun hlow => ?_
    obtain ⟨e, he⟩ := createStep2_oog (evm := evm) hst (by rw [hmem, hgas]; exact hlow)
    exact error_ne_none_of_stepFailsR hrunning (by rw [hstep]; exact .inl ⟨e, he⟩) hrun hok herr ⟨hlt', decoded⟩ (by decide)
  have hgE : cost2 evm.memory.size start size ≤ evm.gas := by rw [hmem, hgas]; exact hg
  have hinit : size.toNat ≤ maxInitCodeSize .fusaka := by
    refine Nat.le_of_not_lt fun hbig => ?_
    obtain ⟨e, he⟩ := createStep2_big (evm := evm) hst hmod' hgE hbig
    exact error_ne_none_of_stepFailsR hrunning (by rw [hstep]; exact .inl ⟨e, he⟩) hrun hok herr ⟨hlt', decoded⟩ (by decide)
  refine ⟨hg, hinit, ?_⟩
  by_cases hsk : (st.getAccount msg.currentTarget).balance < value ∨
      (st.getAccount msg.currentTarget).nonce = MAX_NONCE ∨ STACK_DEPTH_LIMIT < msg.depth + 1
  · -- No message.
    obtain ⟨after, h1, a1, a2, a3, a4, a5, a6, a7, a8, a9, ao, ar, as, ass⟩ :=
      createStep2_skip (evm := evm) hst hst2 hinit hgE (by rw [hs, hm]; exact hsk)
    have hS : Step .fusaka evm after := .next hrunning (by rw [hstep]; exact h1)
    have hrun' := hrun
    rw [runFrame_eq_of_reaches Step.gasHeld_le Step.runFrame_eq (.single hS) within] at hrun'
    refine .inl ⟨hsk, after, _, ⟨by rw [a1, hc], by rw [a2, hj], by rw [a3, hm],
      by rw [a4, hpc], a5, by rw [a6, hmem], by rw [a7, hmem, hgas], by rw [a8, hrunning],
      by rw [a9, herr], by rw [ao, hout], by rw [as, hs, hm], by rw [ass, hss], ar⟩, hrun'⟩
  have hbal : value ≤ (st.getAccount msg.currentTarget).balance := by
    rcases Nat.lt_or_ge (st.getAccount msg.currentTarget).balance.toNat value.toNat with h | h
    · exact absurd (.inl (BitVec.lt_def.mpr h)) hsk
    · exact BitVec.le_def.mpr h
  have hnonce : (st.getAccount msg.currentTarget).nonce ≠ MAX_NONCE := fun h =>
    hsk (.inr (.inl h))
  have hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT := Nat.le_of_not_lt fun h => hsk (.inr (.inr h))
  by_cases hdep : st.accountDeployable (create2Address msg.currentTarget salt (memoryReadBytes
      (memoryExtend M (extendMemory M.size [(start, size)]).expandBy) start.toNat size.toNat)) = true
  · -- The init code runs as a callee.
    have H := (create2With (fork := .fusaka) (callee := P) (rest := rest) (returnData := rd)
      (substate := ss) (state := st) (memory := M) (gas := g) (by decide) (by decide) hlt hbyte hstatic
      (fun _ => hinit) hbal hnonce hdepth rfl hdep (by
        have := hg
        unfold cost2 at this
        simpa [show Fork.fusaka ≥ .shapella by decide] using this))
    obtain ⟨after, hr, hq⟩ := H bound runChild meets evm hat within
    have within' := Nat.le_trans (hr.gasHeld_le StepBy.gasHeld_le) within
    have hrun' := hrun
    rw [runFrame_eq_of_reaches StepBy.gasHeld_le StepBy.runFrame_eq hr within] at hrun'
    rcases hq with ⟨caller, m, child, hk, hcg, c1, c2, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10,
      hat'⟩ | aborted
    · refine .inr (.inr ⟨hbal, hnonce, hdepth, hdep, caller, m, child, after, within', hk, hcg, c1,
        c2, ?_, m2, m4, m6, m8, m10, ?_, hrun'⟩)
      · rw [m1]; unfold cost2; simp [show Fork.fusaka ≥ .shapella by decide]
      · unfold cost2
        simpa [show Fork.fusaka ≥ .shapella by decide] using hat'
    · obtain ⟨e, he, -⟩ := runFrame_of_abortsBy meets.aborts aborted within'
      rw [he] at hrun'
      cases hrun'
  · -- A collision: no message.
    have hdep' : st.accountDeployable (create2Address msg.currentTarget salt (memoryReadBytes
        (memoryExtend M (extendMemory M.size [(start, size)]).expandBy) start.toNat size.toNat)) =
        false := by simpa using hdep
    obtain ⟨after, st', h1, hinc, a1, a2, a3, a4, a5, a6, a7, a8, a9, ao, ar, as, ass⟩ :=
      createStep2_collision (evm := evm) hst hst2 hinit hgE (by rw [hs, hm]; exact hbal)
        (by rw [hs, hm]; exact hnonce) (by rw [hm]; exact hdepth)
        (by rw [hs, hm, hmem]; exact hdep')
    have hS : Step .fusaka evm after := .next hrunning (by rw [hstep]; exact h1)
    have hrun' := hrun
    rw [runFrame_eq_of_reaches Step.gasHeld_le Step.runFrame_eq (.single hS) within] at hrun'
    rw [hs, hm, hmem] at hinc
    refine .inr (.inl ⟨hbal, hnonce, hdepth, hdep', st', after, _, hinc,
      ⟨by rw [a1, hc], by rw [a2, hj], by rw [a3, hm], by rw [a4, hpc], a5, by rw [a6, hmem],
        by rw [a7, hmem, hgas], by rw [a8, hrunning], by rw [a9, herr], by rw [ao, hout], as,
        by rw [ass, hss, hm, hmem], ar⟩, hrun'⟩)

/-- **CREATE2 as a cut of a run that succeeds**: the creation had the gas for its price, and the run
goes on from the frame after it, pushing the word `r` (the EIP-1014 address on success, 0 otherwise),
with return data `out` and the storage of the frame's account after it. Under the oracle of every
extension of the table with these answers, SolarTV's CREATE2 pushes `r`, leaves `out` and that storage,
and every relation of a block entry holds again, at no more gas than the frame had. -/
theorem create2_cutQR {code : ByteArray} {msg : Message .fusaka} {call : Call} {pc g G : Nat}
    {M : ByteArray} {st : State.TransactionState} {ss ss0 : Substate} {rd : ByteArray}
    {value start size salt : U256} {Tr : List U256} {s : State} {evm : Evm .fusaka Nat}
    (o : Oracle) (A : CreateTable)
    (hm : MemRel s.memory M) (R : Rel msg ss0 st ss s) (hb : MemBudget G M g) (hG : G < 2 ^ 256)
    (hat : At code msg pc (value :: start :: size :: salt :: Tr) M g st ss rd evm)
    (hlt : pc < code.size) (hbyte : code[pc] = 0xf5) (hstatic : msg.isStatic = false)
    {bound : Nat} {runChild : MessageRunner .fusaka Nat bound}
    {P : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop} (meets : Meets P runChild)
    (hq : Create2Q msg P g st M value start size salt)
    (within : GasMeter.gasHeld evm.gas ≤ bound) {fin : Evm .fusaka Nat}
    (hrun : runFrame (step .fusaka) (step_decreases .fusaka) bound runChild evm within = .ok fin)
    (hok : OkR fin)
    (hA : A.addrs.length = creates s.world) (hAo : A.outs.length = creates s.world)
    (hAs : A.stores.length = creates s.world) :
    ∃ (r : Word) (out : ByteArray) (st' : State.TransactionState) (ss' : Substate) (M' : ByteArray)
      (g' : Nat) (m : Evm .fusaka Nat) (within' : GasMeter.gasHeld m.gas ≤ bound),
      (∀ A'', (A.push r out (storeOf st' msg.currentTarget)).Le A'' →
        Effect.apply (createOracle o A'') call .create2 [value, start, size, salt] s =
            some (some r, postCreate o s (storeOf st' msg.currentTarget) value start size salt) ∧
          RdRel (createOracle o A'') (createWorld s value start size salt) out) ∧
      MemRel (postCreate o s (storeOf st' msg.currentTarget) value start size salt).memory M' ∧
      Rel msg ss0 st' ss' (postCreate o s (storeOf st' msg.currentTarget) value start size salt) ∧
      MemBudget G M' g' ∧ g' ≤ g ∧
      At code msg (pc + 1) (r :: Tr) M' g' st' ss' out m ∧
      runFrame (step .fusaka) (step_decreases .fusaka) bound runChild m within' = .ok fin := by
  have hmod : M.size % 32 = 0 := by rw [hm.1]; omega
  obtain ⟨hg, -, hcase⟩ := create2_backR hat hmod hlt hbyte hstatic meets within hrun hok
  have hg' : createBaseCost .fusaka + OPCODE_KECCAK256_PER_WORD * wordCount size.toNat +
      initCodeCost size.toNat + (extendMemory M.size [(start, size)]).cost ≤ g := hg
  have hbnd : size = 0 ∨ (start.toNat + size.toNat + 31) / 32 < 2 ^ 251 := by
    by_cases hz : size = 0
    · exact .inl hz
    · have := AssembleCodeCopy.size_le_of_budget hmod hz hb hG hg'
      exact .inr (by omega)
  have hm1 := memRel_expandW hm hbnd
  have hb1 : MemBudget G (memoryExtend M (extendMemory M.size [(start, size)]).expandBy)
      (g - cost2 M.size start size) :=
    MemBudget.grow hmod hb hg' (size_memoryExtend _ _)
  rcases hcase with ⟨-, m, within', hat', hrun'⟩ |
    ⟨-, -, -, -, st', m, within', hinc, hat', hrun'⟩ |
    ⟨-, -, -, -, caller, mm, child, after, within', hP, hcg, hinc2, hcsub, hmg, hmc, hmt, hmcode, hmv, -,
      hat', hrun'⟩
  · -- No message: 0 pushed, no return data.
    refine ⟨0, .empty, _, ss, memoryExtend M (extendMemory M.size [(start, size)]).expandBy,
      g - cost2 M.size start size, m, within', fun A'' hle =>
      create2_apply hA hAo hAs hle (by simp) (by simp), hm1, ⟨fun k => rfl, ?_, ?_⟩, hb1,
      by omega, hat', hrun'⟩
    · simpa using R.account
    · exact logsRel_create _ _ _ _ R.logs
  · -- A collision: 0 pushed, the creator's nonce grows.
    refine ⟨0, .empty, st', { ss with
        accessedAddresses := ss.accessedAddresses.insert (create2Address msg.currentTarget salt
          (memoryReadBytes (memoryExtend M (extendMemory M.size [(start, size)]).expandBy)
            start.toNat size.toNat)) },
      memoryExtend M (extendMemory M.size [(start, size)]).expandBy,
      g - cost2 M.size start size - createMessageGas .fusaka (g - cost2 M.size start size), m,
      within', fun A'' hle =>
      create2_apply hA hAo hAs hle (by simp) (by simp), hm1,
      ⟨fun k => rfl, account_incrementNonce hinc, logsRel_create _ _ _ _ R.logs⟩,
      MemBudget.spend hb1 (by omega), by omega, hat', hrun'⟩
  · -- The init code ran as a callee.
    obtain ⟨hacc, hlogs, hfit⟩ := hq caller mm child hP hinc2 hmc hmt hmcode hmv hmg
    have hle1 := createMessageGas_le (g - cost2 M.size start size)
    have hgas : g - cost2 M.size start size - createMessageGas .fusaka (g - cost2 M.size start size) +
        child.gas ≤ g - cost2 M.size start size := by omega
    refine ⟨if child.error.isNone then (create2Address msg.currentTarget salt (memoryReadBytes
        (memoryExtend M (extendMemory M.size [(start, size)]).expandBy) start.toNat size.toNat)).toU256
        else 0, if child.error.isNone then .empty else child.output, _, _,
      memoryExtend M (extendMemory M.size [(start, size)]).expandBy,
      g - cost2 M.size start size - createMessageGas .fusaka (g - cost2 M.size start size) +
        child.gas, after, within',
      fun A'' hle => create2_apply hA hAo hAs hle ?_ ?_, hm1, ⟨fun k => rfl, ?_, ?_⟩,
      MemBudget.spend hb1 hgas, by omega, hat', hrun'⟩
    · split
      · exact toU256_lt _
      · simp
    · split
      · simp
      · exact hfit
    · rw [incorporateChild_state]
      exact hacc
    · exact logsRel_of_logs (logs_incorporate (by simp [hcsub]) hlogs) (logsRel_create _ _ _ _ R.logs)

/-- **CODECOPY in a run that succeeds**: the frame had the gas for the copy and the growth of
memory, and the run goes on from the frame after it. -/
theorem codecopy_backR {code : ByteArray} {msg : Message .fusaka} {pc : Nat} {d off sz : Word}
    {T : List Word} {M : ByteArray} {g : Nat} {st : State.TransactionState} {ss : Substate}
    {evm : Evm .fusaka Nat} (hat : At code msg pc (d :: off :: sz :: T) M g st ss rd evm)
    (hlt : pc < code.size) (hbyte : code[pc] = 0x39) {bound : Nat}
    {runChild : MessageRunner .fusaka Nat bound} (within : GasMeter.gasHeld evm.gas ≤ bound)
    {fin : Evm .fusaka Nat}
    (hrun : runFrame (step .fusaka) (step_decreases .fusaka) bound runChild evm within = .ok fin)
    (hok : OkR fin) :
    3 + 3 * wordCount sz.toNat + (extendMemory M.size [(d, sz)]).cost ≤ g ∧
    ∃ (m : Evm .fusaka Nat) (within' : GasMeter.gasHeld m.gas ≤ bound),
      At code msg (pc + 1) T
        (memoryWrite (memoryExtend M (extendMemory M.size [(d, sz)]).expandBy)
          d.toNat ⟨(bufferRead code off.toNat sz.toNat).toArray⟩)
        (g - (3 + 3 * wordCount sz.toNat + (extendMemory M.size [(d, sz)]).cost)) st ss rd m ∧
      runFrame (step .fusaka) (step_decreases .fusaka) bound runChild m within' = .ok fin := by
  by_cases hg : 3 + 3 * wordCount sz.toNat + (extendMemory M.size [(d, sz)]).cost ≤ g
  · obtain ⟨m, hr, hm⟩ := Logic.codecopy (fork := .fusaka) hlt hbyte hg evm hat
    have := runFrame_eq_of_reaches (runChild := runChild) Step.gasHeld_le Step.runFrame_eq hr within
    rw [this] at hrun
    exact ⟨hg, m, _, hm, hrun⟩
  · exfalso
    have hspec : Spec .fusaka (At code msg pc (d :: off :: sz :: T) M g st ss rd)
        (Faulted .outOfGas st ss) := by
      refine At.fault rfl fun e hat' => ?_
      obtain ⟨hcode, -, -, hpc, hst, hmem, hgas, -⟩ := hat'
      subst hcode hpc
      have decoded : Op.ofByte .fusaka e.code[e.pc] = some .codecopy := by
        rw [hbyte]
        exact ofByte_of_decode rfl (Fork.frontier_le _)
      rw [step_of_instruction hlt decoded instruction_codecopy]
      rw [copyToMemory_cons hst]
      have hlt' : g < 3 + 3 * wordCount sz.toNat + (extendMemory M.size [(d, sz)]).cost :=
        Nat.lt_of_not_le hg
      have hc : GasMeter.charge e.gas (OPCODE_CODECOPY_BASE + OPCODE_COPY_PER_WORD *
          wordCount sz.toNat + (extendMemory e.memory.size [(d, sz)]).cost) = .error .outOfGas := by
        rw [hgas, hmem, show OPCODE_CODECOPY_BASE = 3 from rfl,
          show OPCODE_COPY_PER_WORD = 3 from rfl]
        simp only [GasMeter.charge]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hlt')]
      simp only [hc]
      rfl
    obtain ⟨z, hr, hstop, hf⟩ := hspec evm hat
    rw [runFrame_of_reaches hr hstop within] at hrun
    cases hrun
    rcases hok with h | h <;> rw [hf.2.1] at h <;> cases h

/-- **CODECOPY of any range, in a run that succeeds**: with the budget of a frame below `2 ^ 256`
gas and the code offset below `2 ^ 32`, under an oracle that reads the frame's code, SolarTV's copy
agrees with EthLib's memory after it, the budget holds at the gas left, and the run goes on. -/
theorem codecopy_dynR {code : ByteArray} {msg : Message .fusaka} {o : Oracle} (hc : CodeOk o code)
    {pc : Nat} {d off sz : Word} (hoff : off.toNat < 2 ^ 32) {T : List Word} {M : ByteArray}
    {g G : Nat} {st : State.TransactionState} {ss : Substate} {m0 : SolarTV.Machine.Mem}
    (hm : MemRel m0 M) (hb : MemBudget G M g) (hG : G < 2 ^ 256) {evm : Evm .fusaka Nat}
    (hat : At code msg pc (d :: off :: sz :: T) M g st ss rd evm)
    (hlt : pc < code.size) (hbyte : code[pc] = 0x39) {bound : Nat}
    {runChild : MessageRunner .fusaka Nat bound} (within : GasMeter.gasHeld evm.gas ≤ bound)
    {fin : Evm .fusaka Nat}
    (hrun : runFrame (step .fusaka) (step_decreases .fusaka) bound runChild evm within = .ok fin)
    (hok : OkR fin) :
    ∃ (M' : ByteArray) (g' : Nat) (m : Evm .fusaka Nat) (within' : GasMeter.gasHeld m.gas ≤ bound),
      MemRel (m0.write d.toNat sz.toNat (fun i => codeByte o (off.toNat + i))) M' ∧
      MemBudget G M' g' ∧ g' ≤ g ∧ At code msg (pc + 1) T M' g' st ss rd m ∧
      runFrame (step .fusaka) (step_decreases .fusaka) bound runChild m within' = .ok fin := by
  obtain ⟨hg, m, within', hat', hrun'⟩ := codecopy_backR hat hlt hbyte within hrun hok
  have hmod : M.size % 32 = 0 := by rw [hm.1]; omega
  have hsmall : sz = 0 ∨ d.toNat + sz.toNat ≤ 2 ^ 140 := by
    by_cases hz : sz = 0
    · exact .inl hz
    · exact .inr (size_le_of_budget hmod hz hb hG hg)
  obtain ⟨hR, hB⟩ := AssembleDynCopy.copy_dyn (src := fun i => codeByte o (off.toNat + i)) hm hb
    (by omega) hg (size_bufferRead code off.toNat _) fun i hi => by
      have := hsmall.resolve_left (by rintro rfl; simp at hi)
      rw [byteAt_bufferRead, ite_eq_left_of_eq_true _ _ (eq_true hi), codeByte_eq hc (by omega)]
  exact ⟨_, _, m, within', hR, hB, by omega, hat', hrun'⟩

/-- **CODECOPY as a cut of a run that succeeds**: with a code offset below `2 ^ 32` and an oracle that
reads the frame's code, the copy had its price, SolarTV's copy writes the bytes EthLib's does, and
every relation of a block entry holds again (memory is all it changes). -/
theorem codecopy_cutR {code : ByteArray} {msg : Message .fusaka} {call : Call} {o : Oracle}
    (hc : AssembleCodeCopy.CodeOk o code) {pc g G : Nat} {M : ByteArray}
    {st : State.TransactionState} {ss ss0 : Substate} {rd : ByteArray} {d off sz : U256}
    {Tr : List U256} {s : State} {evm : Evm .fusaka Nat} (hoff : off.toNat < 2 ^ 32)
    (hm : MemRel s.memory M) (R : Rel msg ss0 st ss s) (hb : MemBudget G M g) (hG : G < 2 ^ 256)
    (hat : At code msg pc (d :: off :: sz :: Tr) M g st ss rd evm)
    (hlt : pc < code.size) (hbyte : code[pc] = 0x39) {bound : Nat}
    {runChild : MessageRunner .fusaka Nat bound} (within : GasMeter.gasHeld evm.gas ≤ bound)
    {fin : Evm .fusaka Nat}
    (hrun : runFrame (step .fusaka) (step_decreases .fusaka) bound runChild evm within = .ok fin)
    (hok : OkR fin) :
    ∃ (M' : ByteArray) (g' : Nat) (m : Evm .fusaka Nat) (within' : GasMeter.gasHeld m.gas ≤ bound),
      Effect.apply o call .codecopy [d, off, sz] s = some (none, codeCopied o s d off sz) ∧
      MemRel (codeCopied o s d off sz).memory M' ∧ Rel msg ss0 st ss (codeCopied o s d off sz) ∧
      MemBudget G M' g' ∧ g' ≤ g ∧ At code msg (pc + 1) Tr M' g' st ss rd m ∧
      runFrame (step .fusaka) (step_decreases .fusaka) bound runChild m within' = .ok fin := by
  obtain ⟨M', g', m, within', hmem, hb', hg', hat', hrun'⟩ :=
    codecopy_dynR hc hoff hm hb hG hat hlt hbyte within hrun hok
  exact ⟨M', g', m, within', AssembleCodeCopy.codecopy_effect o call d off sz s, hmem,
    ⟨R.storage, R.account, R.logs⟩, hb', hg', hat', hrun'⟩

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCutQR.callValue_cutQR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms callValue_cutQR

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCutQR.call0_cutQR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms call0_cutQR

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCutQR.create2_cutQR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms create2_cutQR

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCutQR.codecopy_cutR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms codecopy_cutR

end SolidCore.Refinement.Solar.AssembleTraceCutQR
