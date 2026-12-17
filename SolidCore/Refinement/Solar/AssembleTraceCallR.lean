import SolidCore.Refinement.Solar.AssembleCallValueZeroSeg
import SolidCore.Refinement.Solar.AssembleRevertCall

/-!
# CALL with no value, read back from a run that succeeds or reverts

`AssembleCallValueZero.call0_back` and `AssembleCallValueZeroSeg.call0_cut` read a CALL with value 0
back from a run whose frame ends with no error. A function that calls out and then reverts ends its
frame with EthLib's revert error, so they do not cover it. Here the same two theorems hold for a run
that ends with no error or with REVERT (`AssembleRevertCut.OkR`), as
`AssembleRevertCall.staticcall_backR` and `staticcall_cutR` do for STATICCALL: a failing CALL step
ends no such run (`AssembleRevertCall.error_ne_none_of_stepFailsR`, the CALL byte being no REVERT).

* `call0_backR`: the CALL step's gas, route and callee message, and the run from after the callee.
* `call0_cutR`: the cut of the run, the table growing by the call's flag, output and storage.
-/

namespace SolidCore.Refinement.Solar.AssembleTraceCallR

open SolarTV SolidCore.Refinement
open SolidCore.Refinement.Solar.AssembleCall SolidCore.Refinement.Solar.AssembleCallValueZero
open SolidCore.Refinement.Solar.AssembleRevertCut SolidCore.Refinement.Solar.AssembleRevertCall
open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic GasCosts

/-- **CALL with value 0 in a run that succeeds or reverts**, at the frame's own gas: the state held the callee's
code (and its delegate's, `Routes`), the gas paid for the access, the route and the growth of memory,
and the run goes on from the frame after the callee's frame ended. -/
theorem call0_backR {code : ByteArray} {msg : Message .fusaka} {pc g : Nat} {M : ByteArray}
    {st : State.TransactionState} {ss : Substate} {rd : ByteArray}
    {asked addr inOff inSize outOff outSize : U256} {rest : List U256}
    {evm : Evm .fusaka Nat}
    (hat : At code msg pc (asked :: addr :: 0 :: inOff :: inSize :: outOff :: outSize :: rest) M g st ss
      rd evm)
    (hlt : pc < code.size) (hbyte : code[pc] = 0xf1) (hstatic : msg.isStatic = false)
    (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT)
    {bound : Nat} {runChild : MessageRunner .fusaka Nat bound}
    {P : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop} (meets : Meets P runChild)
    (within : GasMeter.gasHeld evm.gas ≤ bound) {fin : Evm .fusaka Nat}
    (hrun : runFrame (step .fusaka) (step_decreases .fusaka) bound runChild evm within = .ok fin)
    (hok : OkR fin) :
    ∃ (calleeCode : ByteArray) (route : Route),
      st.getCode (st.getAccount (toAddressMasked addr)).codeHash = .ok calleeCode ∧
      Routes .fusaka st calleeCode route ∧
    (if decide (toAddressMasked addr ∉ ss.accessedAddresses) then 2600 else 100) +
        routeCost .fusaka (ss.accessedAddresses.insert (toAddressMasked addr)) route +
        (extendMemory M.size [(inOff, inSize), (outOff, outSize)]).cost ≤ g ∧
    ∃ (caller : Evm .fusaka Nat) (m : Message .fusaka) (child after : Evm .fusaka Nat)
      (within' : GasMeter.gasHeld after.gas ≤ bound) (g' : Nat),
      P caller m child ∧ child.gas ≤ m.gas ∧
      caller.state = (routeState (st.recordAccountRead (toAddressMasked addr)) route).recordAccountRead
        msg.currentTarget ∧
      caller.substate = routeSub { ss with
        accessedAddresses := ss.accessedAddresses.insert (toAddressMasked addr) } route ∧
      m.isStatic = false ∧ m.value = 0 ∧ m.code = routeCode calleeCode route ∧
      m.currentTarget = toAddressMasked addr ∧ m.target = some (toAddressMasked addr) ∧
      m.data = memoryReadBytes (memoryExtend M
        (extendMemory M.size [(inOff, inSize), (outOff, outSize)]).expandBy) inOff.toNat
        inSize.toNat ∧
      m.codeAddress = some (routeAddr (toAddressMasked addr) route) ∧
      m.disablePrecompiles = route.isSome ∧
      m.gas = (messageCallGas .fusaka 0 asked.toNat g
        (extendMemory M.size [(inOff, inSize), (outOff, outSize)]).cost
        ((if decide (toAddressMasked addr ∉ ss.accessedAddresses) then 2600 else 100) +
          routeCost .fusaka (ss.accessedAddresses.insert (toAddressMasked addr)) route)).subCall ∧
      g' + (if decide (toAddressMasked addr ∉ ss.accessedAddresses) then 2600 else 100) +
        routeCost .fusaka (ss.accessedAddresses.insert (toAddressMasked addr)) route +
        (extendMemory M.size [(inOff, inSize), (outOff, outSize)]).cost ≤ g ∧
      At code msg (pc + 1) ((if child.error.isNone then 1 else 0) :: rest)
        (memoryWrite (memoryExtend M
            (extendMemory M.size [(inOff, inSize), (outOff, outSize)]).expandBy)
          outOff.toNat (child.output.extract 0 (min outSize.toNat child.output.size)))
        g' (incorporateChild .fusaka caller child).state
        (incorporateChild .fusaka caller child).substate child.output after ∧
      runFrame (step .fusaka) (step_decreases .fusaka) bound runChild after within' = .ok fin := by
  have hat0 := hat
  have herr0 : evm.error = none := hat.2.2.2.2.2.2.2.2.1
  obtain ⟨hc, hv, hm, hpc, hst, hmem, hgas, hrunning, -, -, hst', hss, -⟩ := hat0
  have hlt' : evm.pc < evm.code.size := by rw [hc, hpc]; exact hlt
  have decoded : Op.ofByte .fusaka (evm.code[evm.pc]'hlt') = some .call := by
    have he : evm.code[evm.pc]'hlt' = code[pc]'hlt := by subst hc hpc; rfl
    rw [he, hbyte]
    exact ofByte_of_decode rfl (by decide)
  have hstep : step .fusaka evm = callStep .call evm :=
    step_of_messageInstruction hlt' decoded instruction_call
      messageInstruction_call
  have hnf : ¬ StepFails (callStep .call evm) := fun hf =>
    error_ne_none_of_stepFailsR hrunning (by rw [hstep]; exact hf) hrun hok herr0 ⟨hlt', decoded⟩ (by decide)
  obtain ⟨calleeCode, route, hcode, hroute⟩ := call0_routes_of_ok hst hnf
  rw [hst'] at hcode hroute
  refine ⟨calleeCode, route, hcode, hroute, ?_⟩
  have hcost := callBaseCost_of_berlin (fork := .fusaka) (by decide) (by decide)
    (decide (toAddressMasked addr ∉ ss.accessedAddresses))
  generalize hcold : decide (toAddressMasked addr ∉ ss.accessedAddresses) = cold at hcost
  generalize hdc : routeCost .fusaka (ss.accessedAddresses.insert (toAddressMasked addr)) route = dc
  by_cases hg : (if cold then 2600 else 100) + dc +
      (extendMemory M.size [(inOff, inSize), (outOff, outSize)]).cost ≤ g
  · refine ⟨hg, ?_⟩
    have H := (callKindRoute (fork := .fusaka) (kind := .call) (callee := P)
      (asked := asked) (rest := rest) (returnData := rd) (gas := g) (memory := M) (substate := ss)
      (inputStart := inOff) (inputSize := inSize) (outputStart := outOff) (outputSize := outSize)
      (by decide) hlt hbyte (ofByte_of_decode rfl (by decide)) instruction_call
      messageInstruction_call hcode hroute hdepth
      (by rw [← hcold] at hcost; rw [hcost, hcold, hdc]; exact hg)).toUnder
    obtain ⟨after, hr, hq⟩ := H bound runChild meets evm hat within
    have within' := Nat.le_trans (hr.gasHeld_le StepBy.gasHeld_le) within
    have hrun' := hrun
    rw [runFrame_eq_of_reaches StepBy.gasHeld_le StepBy.runFrame_eq hr within] at hrun'
    rcases hq with ⟨caller, m, child, ⟨s1, s2, m1, -, -, mt, mtg, mca, mc, mdp, md, mv, -, -, ms, -, -⟩,
      hk, hcg, hat'⟩ | aborted
    · rw [← hcold] at hcost
      rw [hcost, hdc, hcold] at m1 hat'
      obtain ⟨hc1, hc2⟩ := staticcall_gas (asked := asked.toNat)
        (memc := (extendMemory M.size [(inOff, inSize), (outOff, outSize)]).cost)
        (extra := (if cold then 2600 else 100) + dc) (g := g) (by omega)
      refine ⟨caller, m, child, after, within', _, hk, hcg, s1, s2, by rw [ms, hstatic]; decide,
        by simpa using mv, mc, by simpa using mt, by simpa using mtg, md, mca, mdp, m1, ?_, hat', hrun'⟩
      rw [m1] at hcg
      rw [hc1]
      omega
    · obtain ⟨e, he, -⟩ := runFrame_of_abortsBy meets.aborts aborted within'
      rw [he] at hrun'
      cases hrun'
  · exfalso
    have fails : StepFails (step .fusaka evm) := by
      rw [hstep]
      refine callStep_fails_of_routes (route := route) (by decide) (a := addr) (i := inOff)
        (isz := inSize) (o := outOff) (osz := outSize) (g := asked) (rest := rest)
        (by rw [hst]; rfl) (by rw [hst']; exact hcode) (by rw [hst']; exact hroute) ?_
      rw [callBaseCost_of_berlin (by decide) (by decide), hgas, hmem, hss, hcold, hdc]
      omega
    exact error_ne_none_of_stepFailsR hrunning fails hrun hok herr0 ⟨hlt', decoded⟩ (by decide)

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCallR.call0_backR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms call0_backR

open SolarTV.Machine
open SolidCore.Refinement.Solar.Assemble SolidCore.Refinement.Solar.RunOracle
open SolidCore.Refinement.Solar.AssembleEffects SolidCore.Refinement.Solar.AssembleLoop
open SolidCore.Refinement.Solar.AssembleCallValueEffect SolidCore.Refinement.Solar.AssembleCallValueSeg
open SolidCore.Refinement.Solar.AssembleCreateSeg SolidCore.Refinement.Solar.AssembleCallValueZeroSeg

/-- **CALL with no value as a cut of a run that succeeds or reverts.** -/
theorem call0_cutR {code : ByteArray} {msg : Message .fusaka} {call : Call} {pc g G : Nat}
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
    (hq : ∀ caller m child, P caller m child → m.currentTarget = toAddressMasked addr →
      m.value = 0 → m.isStatic = false →
      m.data = memoryReadBytes (memoryExtend M
        (extendMemory M.size [(inOff, inSize), (outOff, outSize)]).expandBy) inOff.toNat inSize.toNat →
      CallOk msg child)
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
  obtain ⟨calleeCode, route, -, -, hgp, caller, mm, child, after, within', g', hP, -, -, hcsub, hms,
    hmv, -, hmt, -, hmd, -, -, -, hg', hat', hrun'⟩ :=
    call0_backR hat hlt hbyte hstatic hdepth meets within hrun hok
  obtain ⟨hb1, hb2, hbud, hfit⟩ := AssembleCallCut.budget_grow2 hmod hb hG hgp
  obtain ⟨hacc, hlogs, hout⟩ := hq caller mm child hP hmt hmv hms hmd
  have hsent : sent (callWorld s asked addr 0 inOff inSize outOff outSize) = T.oks.length + 1 := by
    simp [callWorld, hoks]
  obtain ⟨s', hall, hsto, hw, hmem⟩ := call_answers (base := base) (call := call) hm hb1 hb2 hsent
    (by omega) (by omega) (by omega) child.error.isNone child.output
    (storeOf (incorporateChild .fusaka caller child).state msg.currentTarget) hout
  refine ⟨child.error.isNone, child.output, s', _, _, _, g', after, within', hall, hw, hmem,
    ⟨fun k => by rw [hsto]; rfl, ?_, ?_⟩, ?_, by omega, hat', hrun'⟩
  · rw [incorporateChild_state]
    exact hacc
  · have hl : (incorporateChild .fusaka caller child).substate.logs.toList = ss.logs.toList := by
      unfold incorporateChild
      split
      · rename_i hn
        have h0 := hlogs (by simpa using hn)
        rcases route with _ | ⟨d, c'⟩ <;> simp [Array.toList_append, h0, hcsub, routeSub]
      · rcases route with _ | ⟨d, c'⟩ <;> simp [hcsub, routeSub]
    obtain ⟨L, h1, h2⟩ := R.logs
    refine ⟨L, by rw [hl, h1], ?_⟩
    rw [hw, callWorld, List.filter_append]
    simpa [isLogE] using h2
  · unfold MemBudget
    rw [size_memoryWrite_of_fit, size_memoryExtend]
    · omega
    · intro h
      simp only [ByteArray.size_extract] at h ⊢
      have hz : outSize ≠ 0 := by
        intro hz
        simp [hz] at h
      have := hfit hz
      rw [size_memoryExtend]
      have := Nat.min_le_left outSize.toNat child.output.size
      omega

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCallR.call0_cutR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms call0_cutR


end SolidCore.Refinement.Solar.AssembleTraceCallR
