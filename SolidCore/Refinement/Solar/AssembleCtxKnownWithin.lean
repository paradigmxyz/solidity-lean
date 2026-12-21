import SolidCore.Refinement.Solar.AssembleCtxKnown

/-!
# EVM IR to bytecode at every gas, through the checker with contexts and constants known across blocks

`AssembleCtxKnown.forward_of_checkXK` is the forward direction: from `gasBoundL cx.base n` gas on,
EthLib runs the exact bytecode to SolarTV's result when SolarTV's run ends within `n` blocks. A shape
also needs the other direction at every gas, below the bound included (`Shapes.Equiv`): every result
EthLib gives is SolarTV's, or a failure that changes nothing. It is `AssembleCtxGas.within_of_checkXL`'s
argument with `run_simXK` as the simulation: a run that succeeds at some gas is the same run with
`gasBoundL cx.base n` more gas, which `run_simXK` follows to SolarTV's result; a run that fails
changes nothing.

* `observe_of_checkXK`: a message whose run succeeds gives SolarTV's observable;
* `within_of_checkXK`: at every gas, EthLib's result for the exact bytecode is SolarTV's or an
  inert failure.
-/

namespace SolidCore.Refinement.Solar.AssembleCtxKnown

open SolarTV SolarTV.Machine SolidCore.Refinement SolidCore.Refinement.Final
open SolidCore.Refinement.Solar.Assemble SolidCore.Refinement.Solar.AssembleLoop
open SolidCore.Refinement.Solar.AssembleCtx SolidCore.Refinement.Solar.AssembleCtxGas
open SolarTV.Assembly
open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic GasCosts
open SolidCore.Refinement.Evm.Wide

open SolidCore.Refinement.Evm.Symex in
/-- **The run that succeeds, over the message**, for the checker with known contexts: a message
`msg` of `call` from the account `a`, whose pre-state `st0` relates to SolarTV's initial state once
its value moves (`hR`), and which EthLib runs from `st0` without error: its result is SolarTV's run
of `p` when that ends within `n` blocks (`AssembleCtxGas.observe_of_checkXL` with `run_simXK`). -/
theorem observe_of_checkXK {p : Assemble.Program} {code : ByteArray} {cx : CtxCert} {kn : List Known}
    (hc : checkXK p code cx kn = true) {o : SolarTV.Machine.Oracle} {call : SolarTV.Call}
    {msg : Message .fusaka} {a : Nat} (hcode : msg.code = code) (hdata : msg.data = call.calldata)
    (hvalue : msg.value = BitVec.ofNat 256 call.callvalue) (hstatic : msg.isStatic = false)
    (hself : msg.currentTarget = Target.address selfAddress) (hcaller : msg.caller = Target.address a)
    (hpre : precompileAddress .fusaka msg = none) (ho : cx.base.env = true → OracleOkAt a o)
    (hbenv : msg.blockEnv = Target.blockEnv) (htx : cx.base.reads = true → msg.txEnv = Target.txEnv)
    (he : cx.base.reads = true → EnvOk o) {st0 : State.TransactionState}
    (hR : ∀ {st' : State.TransactionState} (ss' : Substate),
      (¬ (msg.shouldTransferValue = true ∧ msg.value ≠ 0) → st' = st0) →
      ((msg.shouldTransferValue = true ∧ msg.value ≠ 0) →
        st0.moveEther .fusaka msg.caller msg.currentTarget msg.value = .ok st') →
      Rel msg ss' st' ss' (SolarTV.Machine.State.initial call))
    (n : Nat) (r : SolarTV.Machine.Halt × SolarTV.Machine.State)
    (hit : SolarTV.Machine.iterate (SolarTV.EVM.Program.block o call p) n
      (0, [], SolarTV.Machine.State.initial call) = some r) {evm}
    (hpm : processMessage (Meter := Nat) .fusaka msg st0 Substate.empty = .ok evm)
    (hok : evm.1.error = none) :
    evmObservable call evm.1 = SolarTV.Machine.observe call r.2 r.1 := by
  obtain ⟨G, hseg, hcount, hneed0, hk0⟩ := globXK_of_checkXK hc
  obtain ⟨st', ss', runChild, within, hcases, hmove, hrf⟩ := processMessage_ok hpre hpm hok
  have R := hR ss' (fun h => (hcases h).1) (fun h => (hmove h).1)
  have hm0 : memoryGasCost (ByteArray.empty).size = 0 := by decide
  have h0n : 0 < p.blocks.length + 1 := by omega
  have hsame := certAt_same cx (p.blocks.length + 1) 0 0
  have hn0 : (certAt cx (p.blocks.length + 1) 0 0).need 0 = (cx.at 0 0).need := by
    rw [certAt_need h0n, pick_of_exit (exitCtx_self cx 0 0)]
  have hsim := run_simXK (ss0 := ss') G hdata hvalue hstatic hself hcaller ho hbenv htx he n 0 [] [] _ 0
    .empty (msg.gas + gasBoundL cx.base n) st' ss'
    ⟨certAt cx (p.blocks.length + 1) 0 0, maxsAt cx (p.blocks.length + 1) 0 0, hsame, Nat.zero_le _,
      fun _ => ⟨by simp [hn0, hneed0], by simp⟩, SR.nil _ _, KR.of_le (KR.nil _) hk0,
      ⟨by rw [hsame.offset, lowerFrom_congr hsame.2.1, List.drop_zero]; exact hseg,
        by
          rw [hm0]
          show 22100 * (n * bmax cx.base) + (memoryGasCost (certAt cx (p.blocks.length + 1) 0 0).top - 0) ≤ _
          have : memoryGasCost (certAt cx (p.blocks.length + 1) 0 0).top - 0 ≤ memoryGasCost cx.base.top := by
            rw [hsame.2.2]; exact Nat.sub_le _ _
          unfold gasBoundL; omega,
        by simp, memRel_initial⟩,
      fun _ => ⟨0, hcount, hn0, by rw [maxsAt_max h0n, pick_of_exit (exitCtx_self cx 0 0)],
        by rw [certAt_entry h0n, pick_of_exit (exitCtx_self cx 0 0)], LabOk.empty _⟩⟩ R r hit
  have hl : At code msg 0 [] .empty msg.gas st' ss' .empty (startFrame msg st' ss' msg.gas) :=
    ⟨by simp [startFrame, hcode], by simp [startFrame, hcode], rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩
  have hp := hl.addGas (gasBoundL cx.base n)
  rcases r with ⟨halt, sF⟩
  obtain ⟨ssF, ⟨herr, hout, hlogsF, hst⟩, L, hL1, hL2⟩ := SpecG.low hsim hp within hrf hok
  have hss' : ss'.logs.toList = [] := by
    by_cases htr : msg.shouldTransferValue = true ∧ msg.value ≠ 0
    · rw [(hmove htr).2]
      simp [pushTransferLog, show ¬ (Fork.fusaka ≥ Fork.glamsterdam) by decide, Substate.empty]
    · rw [(hcases htr).2]
      simp [Substate.empty]
  rw [hself] at hL2
  exact observe_of_msgOut hss' ⟨ssF, ⟨L, hL1, hL2⟩, herr, hout, fun h => ⟨hlogsF, hst h⟩⟩

/-- **EVM IR to bytecode at every gas, for the checker with known contexts.** When SolarTV's run of
`p` ends within `n` blocks, every result EthLib gives for the exact bytecode at any gas is that run's
result, or a failure that changes nothing: a run that succeeds is `observe_of_checkXK`'s. With
`forward_of_checkXK` it gives a shape's equivalence and resources. -/
theorem within_of_checkXK {p : Assemble.Program} {code : ByteArray} {cx : CtxCert} {kn : List Known}
    (hc : checkXK p code cx kn = true) (o : SolarTV.Machine.Oracle) (ho : cx.base.env = true → OracleOk o)
    (he : cx.base.reads = true → EnvOk o) (call : SolarTV.Call) (n : Nat)
    (r : SolarTV.Machine.Halt × SolarTV.Machine.State)
    (hit : SolarTV.Machine.iterate (SolarTV.EVM.Program.block o call p) n
      (0, [], SolarTV.Machine.State.initial call) = some r) (gas : Nat) (obs : Observable)
    (hrun : Final.Target.runWith gas code call = some obs) :
    obs = SolarTV.Machine.observe call r.2 r.1 ∨
      (obs.success = false ∧ obs.storage = slotValue call.storage ∧ obs.logs = []) := by
  unfold Target.runWith Target.runMsg at hrun
  split at hrun
  · cases hrun
  rename_i evm hev hpm
  cases hrun
  by_cases hok : evm.error = none
  · exact Or.inl (observe_of_checkXK hc (msg := Final.Target.messageWith gas code call)
      (st0 := Target.preState code call) rfl rfl (by simp [Final.Target.messageWith, Target.message]) rfl rfl rfl
      (Evm.Symex.precompileAddress_message code call) ho rfl (fun _ => rfl) he (rel_start code call gas)
      n r hit hpm hok)
  · exact Or.inr (by simp [hok, Option.ne_none_iff_isSome.mp hok])

/-- info: 'SolidCore.Refinement.Solar.AssembleCtxKnown.observe_of_checkXK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms observe_of_checkXK

/-- info: 'SolidCore.Refinement.Solar.AssembleCtxKnown.within_of_checkXK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms within_of_checkXK

end SolidCore.Refinement.Solar.AssembleCtxKnown
