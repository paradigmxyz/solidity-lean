import SolidCore.Refinement.Solar.AssembleTraceCompose
import SolidCore.Refinement.Solar.AssembleCallOpen
import SolidCore.Refinement.Solar.AssembleCreateExample

/-!
# Slice 1's bytes edge in an open environment

`AssembleTraceRunR.runs_of_checkCFR` reads back runs of `Final.Target.runWith gas code call`, whose
pre-state (`Target.preState`) holds only the contract and its caller: every callee of a CALL has no
code, so a callee can never run code, let alone call back into the contract. Here the bytecode
runs in `Shapes.Target.preStateIn env` instead, as `AssembleCallOpen` does for STATICCALL code: any
other accounts, with any code, storage, balance and nonce (`TargetEnv.WF`). The callee of each CALL
is arbitrary code, and reentrancy is a run of that code. The observable of such a run
(`Shapes.Target.runWithIn`) keeps only the logs at the contract's own address.

* `StartsIn`: the start states of the message's frame from `preStateIn env` (after the value moves,
  when it moves), as `processMessage` runs it.
* `SitesRunRIn`: `AssembleTraceRunR.SitesRunR` for the frames that start there
  (`sitesRunRIn_of`: `SitesRunR`, which asks it of every start state, gives it).
* `HaltsExceptionallyIn`, `WithinRIn`: `AssembleLoop.HaltsExceptionally` and `AssembleLoop.WithinR`
  for the run in `env`; `WithinRIn.within` gives `Final.Within` against `AssembleCallOpen.ethLibIn`.
* `within_of_advancesFR_in`: `AssembleTraceRunR.within_of_advancesFR` from `preStateIn env`: the
  three ends of a run (exceptional halt, success, REVERT), with the logs of other addresses dropped
  (`AssembleCallOpen.address_of_match`: every log the simulation matches is the contract's).
* `runs_of_checkCFR_in`: the per-run theorem under `SitesRunRIn`, with
  `runs_of_checkCFR_in_nonvacuous` a kernel-checked instance of its premises (a program `checkCF`
  accepts with `creates = true`, in an environment holding another account with code).
* `trace_source_bytes_in`: `AssembleTraceCompose.trace_source_bytes` for the run in `env`.
* `runs_of_checkCFR_inE`, `trace_source_bytes_inE`: the same for a program whose walk ends at
  `E ≤ code.size` (`AssembleTraceSimE.checkCFE`), the code past `E` being data; the theorems
  without `E` are them at `E = code.size`, and the theorems with `E` take `SitesRunRInN`
  (`SitesRunRIn` at the frames with the contract's nonce, `nonce_start_in`; `sitesRunRInN_of`). `runs_of_checkCFR_inE_nonvacuous` instantiates the
  premises with `E < code.size` (`dynKD_ok`).
-/

namespace SolidCore.Refinement.Solar.AssembleTraceRunIn

open SolarTV SolarTV.Machine SolidCore.Refinement SolidCore.Refinement.Witness SolidCore.Refinement.Final
open SolidCore.Refinement.Solar.Assemble SolidCore.Refinement.Solar.RunOracle
open SolidCore.Refinement.Solar.AssembleCut SolidCore.Refinement.Solar.AssembleEffects
open SolidCore.Refinement.Solar.AssembleLoop SolidCore.Refinement.Solar.AssembleRun
open SolidCore.Refinement.Solar.AssembleRunLoop
open SolidCore.Refinement.Solar.AssembleCall SolidCore.Refinement.Solar.AssembleCallSeg
open SolidCore.Refinement.Solar.AssembleCreateSeg SolidCore.Refinement.Solar.AssembleCreateRun
open SolidCore.Refinement.Solar.AssembleCreateSegF SolidCore.Refinement.Solar.AssembleCreateRunF
open SolidCore.Refinement.Solar.AssembleRevertCut
open SolidCore.Refinement.Solar.AssembleRevertCall SolidCore.Refinement.Solar.AssembleTraceSegR
open SolidCore.Refinement.Solar.AssembleTraceRunR SolidCore.Refinement.Solar.AssembleTraceSimE
open SolidCore.Refinement.Solar.AssembleTraceCutQN SolidCore.Refinement.Solar.AssembleTraceCutQV
open SolidCore.Refinement.Shapes (TargetEnv EnvAccount)
open SolarTV.Assembly
open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic GasCosts
open EthLib.Execution.State

/-! ## Runs from the environment's state -/

/-- **The start states of the message's frame in `env`**: the environment's state and the empty
substate, or, when the message moves value, the state after the move and the substate with its
transfer log, as `processMessage` starts the frame from `preStateIn env`. -/
def StartsIn (env : TargetEnv) (gas : Nat) (code : ByteArray) (call : Call) (st' : TransactionState)
    (ss' : Substate) : Prop :=
  (¬ ((Final.Target.messageWith gas code call).shouldTransferValue = true ∧
      (Final.Target.messageWith gas code call).value ≠ 0) →
    st' = Shapes.Target.preStateIn env code call ∧ ss' = Substate.empty) ∧
  (((Final.Target.messageWith gas code call).shouldTransferValue = true ∧
      (Final.Target.messageWith gas code call).value ≠ 0) →
    (Shapes.Target.preStateIn env code call).moveEther .fusaka
        (Final.Target.messageWith gas code call).caller
        (Final.Target.messageWith gas code call).currentTarget
        (Final.Target.messageWith gas code call).value = .ok st' ∧
      ss' = { Substate.empty with logs := (pushTransferLog .fusaka Substate.empty.logs
        (Final.Target.messageWith gas code call).caller
        (Final.Target.messageWith gas code call).currentTarget
        (Final.Target.messageWith gas code call).value) })

/-- **Named hypothesis on a run in the environment `env`**: `SitesRunR` for the frames of the
message that start from `env`'s state (`StartsIn`): every run of such a frame that ends with no
error or reverts meets `SitesOk` at each of its CALLs, CREATE2s and CODECOPYs, for the frames
EthLib's runner returns. The callees run whatever code `env` gives them. -/
def SitesRunRIn (env : TargetEnv) (gas : Nat) (code : ByteArray) (call : Call) : Prop :=
  ∀ (st' : TransactionState) (ss' : Substate), StartsIn env gas code call st' ss' →
  ∀ (within : GasMeter.gasHeld (startFrame (Final.Target.messageWith gas code call) st' ss'
      (Final.Target.messageWith gas code call).gas).gas ≤ (Final.Target.messageWith gas code call).gas)
    (fr : Evm .fusaka Nat),
    runFrame (step .fusaka) (step_decreases .fusaka) (Final.Target.messageWith gas code call).gas
      (processRunner .fusaka (Final.Target.messageWith gas code call).gas)
      (startFrame (Final.Target.messageWith gas code call) st' ss'
        (Final.Target.messageWith gas code call).gas) within = .ok fr → OkR fr →
    SitesOk code (Final.Target.messageWith gas code call)
      (RunOut (processRunner .fusaka (Meter := Nat) gas)) gas (processRunner .fusaka (Meter := Nat) gas) fr

/-- `SitesRunR`, which asks `SitesOk` of the frames from every start state, gives `SitesRunRIn` in
every environment. -/
theorem sitesRunRIn_of {gas : Nat} {code : ByteArray} {call : Call} (h : SitesRunR gas code call)
    (env : TargetEnv) : SitesRunRIn env gas code call :=
  fun st' ss' _ => h st' ss'

/-- **Named hypothesis on a run in the environment `env`, at the frames with the contract's
nonce**: `SitesRunRIn` with `AssembleTraceCutQN.SitesOkN` for `SitesOk` and the frames EthLib's
runner returns with their nonces (`RunOutN`). -/
def SitesRunRInN (env : TargetEnv) (gas : Nat) (code : ByteArray) (call : Call) : Prop :=
  ∀ (st' : TransactionState) (ss' : Substate), StartsIn env gas code call st' ss' →
  ∀ (within : GasMeter.gasHeld (startFrame (Final.Target.messageWith gas code call) st' ss'
      (Final.Target.messageWith gas code call).gas).gas ≤ (Final.Target.messageWith gas code call).gas)
    (fr : Evm .fusaka Nat),
    runFrame (step .fusaka) (step_decreases .fusaka) (Final.Target.messageWith gas code call).gas
      (processRunner .fusaka (Final.Target.messageWith gas code call).gas)
      (startFrame (Final.Target.messageWith gas code call) st' ss'
        (Final.Target.messageWith gas code call).gas) within = .ok fr → OkR fr →
    SitesOkN code (Final.Target.messageWith gas code call)
      (RunOutN (processRunner .fusaka (Meter := Nat) gas)) gas (processRunner .fusaka (Meter := Nat) gas) fr

/-- `SitesRunRIn` gives `SitesRunRInN`. -/
theorem sitesRunRInN_of {env : TargetEnv} {gas : Nat} {code : ByteArray} {call : Call}
    (h : SitesRunRIn env gas code call) : SitesRunRInN env gas code call :=
  fun st' ss' hs within fr hrun hok => SitesOk.toN (h st' ss' hs within fr hrun hok) fun _ _ _ hp => hp.1

/-- **The contract's nonce at the start of its frame in `env` is nonzero**: `preStateIn env` gives
it nonce 1, and moving the call's value lowers no nonce. -/
theorem nonce_start_in {env : TargetEnv} (hwf : env.WF) (code : ByteArray) (call : SolarTV.Call)
    (gas : Nat) {st' : TransactionState}
    (h : ¬ ((Final.Target.messageWith gas code call).shouldTransferValue = true ∧
        (Final.Target.messageWith gas code call).value ≠ 0) → st' = Shapes.Target.preStateIn env code call)
    (hm : ((Final.Target.messageWith gas code call).shouldTransferValue = true ∧
        (Final.Target.messageWith gas code call).value ≠ 0) →
      (Shapes.Target.preStateIn env code call).moveEther .fusaka
        (Final.Target.messageWith gas code call).caller
        (Final.Target.messageWith gas code call).currentTarget
        (Final.Target.messageWith gas code call).value = .ok st') :
    1 ≤ (st'.getAccount (Final.Target.messageWith gas code call).currentTarget).nonce := by
  have h1 : ((Shapes.Target.preStateIn env code call).getAccount (Target.address selfAddress)).nonce =
      1 := by
    rw [AssembleCallOpen.getAccount_preStateIn_self hwf, getAccount_preState_self]
  have htgt : (Final.Target.messageWith gas code call).currentTarget = Target.address selfAddress := rfl
  by_cases htr : (Final.Target.messageWith gas code call).shouldTransferValue = true ∧
      (Final.Target.messageWith gas code call).value ≠ 0
  · have := nonceLe_moveEther (hm htr) (Target.address selfAddress)
    rw [htgt]
    omega
  · rw [h htr, htgt, h1]

/-- The run of `code` on `call` with `gas` gas in the environment `env` halts exceptionally: it
ends with an error that is no REVERT (out of gas, a stack error, an invalid jump, ...). -/
def HaltsExceptionallyIn (env : TargetEnv) (gas : Nat) (code : ByteArray) (call : SolarTV.Call) :
    Prop :=
  ∃ evm, processMessage (Meter := Nat) .fusaka (Final.Target.messageWith gas code call)
      (Shapes.Target.preStateIn env code call) Substate.empty = .ok evm ∧
    ∃ e, e ≠ .revert ∧ evm.1.error = some e

/-- **Refinement that relates reverts, in the environment `env`**: every result of `code` with
`gas` gas in `env` on the scope is the result of `p`, or the run halted exceptionally
(`HaltsExceptionallyIn`) and failed, leaving the storage and logging nothing. -/
def WithinRIn (A : Sem) (env : TargetEnv) (gas : Nat) (p : A.Prog) (code : ByteArray)
    (scope : SolarTV.Call → Prop) : Prop :=
  ∀ call, scope call → ∀ obs, Shapes.Target.runWithIn env gas code call = some obs →
    A.run p call = some obs ∨
      (HaltsExceptionallyIn env gas code call ∧ obs.success = false ∧
        obs.storage = slotValue call.storage ∧ obs.logs = [])

/-- `WithinRIn` is `Within` against EthLib in the environment, with the failures that may stand
for themselves narrowed to exceptional halts. -/
theorem WithinRIn.within {A : Sem} {env : TargetEnv} {gas : Nat} {p : A.Prog} {code : ByteArray}
    {scope : SolarTV.Call → Prop} (h : WithinRIn A env gas p code scope) :
    Within A (AssembleCallOpen.ethLibIn env gas) p code scope := by
  intro call hc obs hrun
  rcases h call hc obs hrun with h | ⟨-, hs, hst, hl⟩
  · exact Or.inl h
  · exact Or.inr ⟨hs, hst, hl⟩

/-! ## The three ends of a run in the environment -/

open SolarTV.EVM.Program SolidCore.Refinement.Evm.Wide SolidCore.Refinement.Evm.Symex in
/-- **`AssembleTraceRunR.within_of_advancesFR` in the environment `env`**: when every frame related
to a block state advances in a run that ends with no error or reverts, the oracle of the run's two
tables makes every result of the bytecode run from `preStateIn env` the EVM IR's, unless the run
halted exceptionally. `hQ` is asked only of the frames that start from `env`'s state. -/
theorem within_of_advancesFR_in {env : TargetEnv} (hwf : env.WF) {p : Assemble.Program}
    {code : ByteArray} {call : Call} {gas : Nat}
    (O : Tabs → Oracle) (P : (bound : Nat) → MessageRunner .fusaka Nat bound → Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop)
    (Q : (bound : Nat) → MessageRunner .fusaka Nat bound → Evm .fusaka Nat → Prop)
    (E : Substate → Tabs → Nat × List Word × Machine.State → Evm .fusaka Nat → Prop)
    (meas : Nat × List Word × Machine.State → Evm .fusaka Nat → Nat)
    (hP : Meets (P _ (processRunner .fusaka (Meter := Nat) (Final.Target.messageWith gas code call).gas)) (processRunner .fusaka (Meter := Nat) (Final.Target.messageWith gas code call).gas))
    (hQ : ∀ (st' : TransactionState) (ss' : Substate), StartsIn env gas code call st' ss' →
      ∀ (within : GasMeter.gasHeld (startFrame (Final.Target.messageWith gas code call) st' ss'
        (Final.Target.messageWith gas code call).gas).gas ≤
          (Final.Target.messageWith gas code call).gas) (fr : Evm .fusaka Nat),
      runFrame (step .fusaka) (step_decreases .fusaka) (Final.Target.messageWith gas code call).gas
        (processRunner .fusaka (Final.Target.messageWith gas code call).gas)
        (startFrame (Final.Target.messageWith gas code call) st' ss'
          (Final.Target.messageWith gas code call).gas) within = .ok fr → OkR fr →
      Q _ (processRunner .fusaka (Meter := Nat) (Final.Target.messageWith gas code call).gas) fr)
    (start : ∀ st' ss', Rel (Final.Target.messageWith gas code call) ss' st' ss'
        (Machine.State.initial call) →
      1 ≤ (st'.getAccount (Final.Target.messageWith gas code call).currentTarget).nonce →
      E ss' {} (0, [], Machine.State.initial call)
        (startFrame (Final.Target.messageWith gas code call) st' ss' gas))
    (adv : ∀ ss0 T x evm, E ss0 T x evm → AdvancesFR (fun o => block o call p) O P Q (E ss0)
      (fun res => PostL call (Final.Target.messageWith gas code call).currentTarget ss0 res.2 res.1)
      meas T x evm) :
    ∃ T, FinStores T.run ∧ WithinRIn (evmirSem (O T)) env gas p code (· = call) := by
  cases hrunE : Shapes.Target.runWithIn env gas code call with
  | none =>
    refine ⟨{}, FinStores.empty, fun call' hc obs h => ?_⟩
    subst hc
    rw [hrunE] at h
    cases h
  | some obs =>
  have hrun0 := hrunE
  unfold Shapes.Target.runWithIn at hrunE
  split at hrunE
  · cases hrunE
  rename_i evm hev hpm
  simp only [Option.some.injEq] at hrunE
  by_cases hex : ∃ e, e ≠ EvmError.revert ∧ evm.error = some e
  · obtain ⟨e, hne, he'⟩ := hex
    have hs : obs.success = false := by rw [← hrunE]; simp [he']
    have hfail := AssembleCallOpen.runWithIn_failure hrun0 hs
    have hh : HaltsExceptionallyIn env gas code call := ⟨⟨evm, hev⟩, hpm, e, hne, he'⟩
    refine ⟨{}, FinStores.empty, fun call' hc obs' h => ?_⟩
    subst hc
    rw [hrun0] at h
    cases h
    exact Or.inr ⟨hh, hs, hfail⟩
  rcases herrc : evm.error with _ | e
  · have hok : evm.error = none := herrc
    obtain ⟨st', ss', within, hcases, hmove, hrf⟩ :=
      AssembleRun.processMessage_ok' (message := Final.Target.messageWith gas code call) (evm := ⟨evm, hev⟩)
        (precompileAddress_message code call) hpm hok
    simp only at hrf
    have R := AssembleCallOpen.rel_start_in hwf code call gas ss' (fun h => (hcases h).1)
      (fun h => (hmove h).1)
    obtain ⟨T, ⟨halt, sF⟩, -, hfinT, hit, hpost⟩ := run_of_advancesFR (fun o => block o call p) O (adv ss')
      hP _ {} _ _ within evm (start st' ss' R (nonce_start_in hwf code call gas (fun h => (hcases h).1)
        (fun h => (hmove h).1))) (Nat.lt_succ_self _) hrf (.inl hok)
      (hQ st' ss' ⟨hcases, hmove⟩ within evm hrf (.inl hok))
    obtain ⟨k, hk⟩ := hit T (Tabs.Le.refl T)
    have hres : (evmirSem (O T)).run p call = some (observe call sF halt) := by
      change (SolarTV.EVM.Program.layer.result (O T) p call).map _ = _
      rw [SolarTV.EVM.Program.layer.result_of_ends ⟨k, hk⟩]
      rfl
    have hfinal : (evmirSem (O T)).run p call = some obs := by
      rw [hres, ← hrunE]
      set msg := Final.Target.messageWith gas code call with hmsg
      obtain ⟨ssF, ⟨herr, hout, hlogsF, hst⟩, L, hL1, hL2⟩ := hpost
      have hss' : ss'.logs.toList = [] := by
        by_cases htr : msg.shouldTransferValue = true ∧ msg.value ≠ 0
        · rw [(hmove htr).2]
          simp [pushTransferLog, show ¬ (Fork.fusaka ≥ Fork.glamsterdam) by decide, Substate.empty]
        · rw [(hcases htr).2]
          simp [Substate.empty]
      have hlogs := logs_of_match hL2
      have hown : L.filter (fun log => log.address == Target.address selfAddress) = L := by
        rw [List.filter_eq_self]
        intro l hl
        have := AssembleCallOpen.address_of_match hL2 l hl
        simp [this, msg, Final.Target.messageWith, Target.message]
      have hL1' : ssF.logs.toList = L := by rw [hL1, hss', List.nil_append]
      have herr' : evm.error = errorOf (observe call sF halt) := herr
      have hout' : evm.output.toList.map (·.toNat) = (observe call sF halt).output := hout
      have hst' : (observe call sF halt).success = true →
          evm.substate.logs = ssF.logs ∧ ∀ slot,
            (evm.state.getStorage (Target.address selfAddress) (Target.storageKey slot)).toNat =
              (observe call sF halt).storage slot :=
        fun h => ⟨hlogsF, hst h⟩
      have hfail : (observe call sF halt).success = false →
          (observe call sF halt).logs = [] ∧
          (observe call sF halt).storage = slotValue call.storage := by
        cases halt <;> simp [observe]
      have hok2 : (observe call sF halt).success = true →
          (observe call sF halt).logs = logs sF := by
        cases halt <;> simp [observe]
      clear herr hout hst hres hit hk
      generalize observe call sF halt = X at *
      have hsucc' : evm.error.isNone = X.success := by
        rw [herr']; cases hX : X.success <;> simp [errorOf, hX]
      symm
      congr 1
      cases X with
      | mk success output logs storage =>
        simp only at hsucc' hout' hfail hok2 hst' ⊢
        rw [SolarTV.Observable.mk.injEq]
        refine ⟨hsucc', hout', ?_, ?_⟩
        · rw [hsucc']
          cases hs : success
          · simp [hok, hs] at hsucc'
          · simp only [ite_true]
            rw [(hst' hs).1, hL1', hown, hlogs, hok2 hs]
            rfl
        · funext slot
          rw [hsucc']
          cases hs : success
          · simp [hok, hs] at hsucc'
          · simp only [ite_true]
            exact (hst' hs).2 slot
    refine ⟨T, hfinT, fun call' hc obs' h => ?_⟩
    subst hc
    rw [hrun0] at h
    cases h
    exact .inl hfinal
  have hrev : e = .revert := by
    by_contra hne
    exact hex ⟨e, hne, herrc⟩
  subst hrev
  obtain ⟨st', ss', within, fr, hcases, hmove, hrf, herrfr, houtfr⟩ :=
    processMessage_frameP (message := Final.Target.messageWith gas code call) (evm := ⟨evm, hev⟩)
      (precompileAddress_message code call) hpm
  simp only at herrfr houtfr
  have hfrrev : fr.error = some .revert := by rw [← herrfr, herrc]
  have R := AssembleCallOpen.rel_start_in hwf code call gas ss' (fun h => (hcases h).1)
    (fun h => (hmove h).1)
  obtain ⟨T, ⟨halt, sF⟩, -, hfinT, hit, hpost⟩ := run_of_advancesFR (fun o => block o call p) O (adv ss')
    hP _ {} _ _ within fr (start st' ss' R (nonce_start_in hwf code call gas (fun h => (hcases h).1)
        (fun h => (hmove h).1))) (Nat.lt_succ_self _) hrf (.inr hfrrev)
    (hQ st' ss' ⟨hcases, hmove⟩ within fr hrf (.inr hfrrev))
  obtain ⟨k, hk⟩ := hit T (Tabs.Le.refl T)
  have hres : (evmirSem (O T)).run p call = some (observe call sF halt) := by
    change (SolarTV.EVM.Program.layer.result (O T) p call).map _ = _
    rw [SolarTV.EVM.Program.layer.result_of_ends ⟨k, hk⟩]
    rfl
  obtain ⟨ssF, ⟨herr, hout, -, -⟩, -⟩ := hpost
  have hfinal : (evmirSem (O T)).run p call = some obs := by
    rw [hres, ← hrunE]
    have herr' : fr.error = errorOf (observe call sF halt) := herr
    have hout' : fr.output.toList.map (·.toNat) = (observe call sF halt).output := hout
    have hfail : (observe call sF halt).success = false →
        (observe call sF halt).logs = [] ∧
        (observe call sF halt).storage = slotValue call.storage := by
      cases halt <;> simp [observe]
    clear herr hout hres hit hk
    generalize observe call sF halt = X at *
    have hsucc : fr.error.isNone = X.success := by
      rw [herr']; cases hX : X.success <;> simp [errorOf, hX]
    rw [hfrrev] at hsucc
    simp only [Option.isNone_some] at hsucc
    obtain ⟨hlogs, hst⟩ := hfail hsucc.symm
    congr 1
    cases X with
    | mk success output logs storage =>
      simp only at hsucc hout' hlogs hst ⊢
      subst hsucc hlogs hst
      rw [SolarTV.Observable.mk.injEq]
      refine ⟨by simp [herrc], ?_, by simp [herrc], by funext slot; simp [herrc]⟩
      rw [houtfr]
      exact hout'.symm
  refine ⟨T, hfinT, fun call' hc obs' h => ?_⟩
  subst hc
  rw [hrun0] at h
  cases h
  exact .inl hfinal

/-! ## The checker with calls and creations in the environment -/

/-- **EVM IR to bytecode, run by run, in the environment `env`, for code with loops, GAS, memory at
any offset, CALLs, CREATE2s and CODECOPYs, with the revert data related, for a program that ends at
`E`**: for every program the checker with calls and creations accepts with the program's walk
ending at `E ≤ code.size` (`AssembleTraceSimE.checkCFE`; the code past `E` is data), in every
well-formed environment (whose other accounts may hold any code, so a callee may call back into the
contract), at every gas below `2 ^ 256` and every call whose run in `env` meets `SitesRunRInN`, the
oracle of the run's two tables makes every result of the bytecode the EVM IR's, or a failure of a
run that halted exceptionally, which changes nothing. -/
theorem runs_of_checkCFR_inE {env : TargetEnv} (hwf : env.WF) {p : Assemble.Program}
    {code : ByteArray} {c : Cert} {mx : List Nat} {E : Nat} (hc : checkCFE p code c mx E = true)
    (hcr : c.creates = true) (gas : Nat) (hgas : gas < 2 ^ 256) (call : Call)
    (hQ : SitesRunRInN env gas code call) :
    ∃ T : Tabs, FinStores T.run ∧
      WithinRIn (evmirSem (FO code T.run T.cre)) env gas p code (· = call) := by
  obtain ⟨G, hseg, hneed0, -⟩ := globCE_of_checkCFE hc
  refine within_of_advancesFR_in hwf (fun T => FO code T.run T.cre) (fun _ runChild => RunOutN runChild)
    (fun bound runChild fin => SitesOkN code (Final.Target.messageWith gas code call) (RunOutN runChild)
      bound runChild fin)
    (fun ss0 T x evm => EntFE p c mx code E (Final.Target.messageWith gas code call) ss0 T x evm ∧
      FinStores T.run ∧ 1 ≤ (evm.state.getAccount (Final.Target.messageWith gas code call).currentTarget).nonce)
    (fun y e => AssembleLoop.meas p c e.gas y.1) (meets_runOutN _) hQ (fun st' ss' R hN => ?_)
    (fun ss0 T x evm hE => advances_checkCFR G hcr rfl
      (by simp [Final.Target.messageWith, SolidCore.Refinement.Target.message]) rfl rfl rfl rfl rfl
      hgas (by show 0 + 1 ≤ 1024; decide) (fun _ runChild => RunOutN runChild)
      (fun _ runChild => keepsN_runOutN runChild) T x evm hE)
  refine ⟨⟨⟨[], 0, .empty, st', ss', .empty, Nat.zero_le _, fun _ => ⟨by simp [hneed0], by simp⟩,
    G.start, SR.nil c _, by rw [List.drop_zero]; exact hseg, by simp, memRel_initial, R, ?_⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, RdF.nil code _ _, ?_⟩, FinStores.empty, hN⟩
  have hcode : (Final.Target.messageWith gas code call).code = code := rfl
  · exact ⟨by simp [startFrame, hcode], by simp [startFrame, hcode], rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩
  · have h0 : memoryGasCost 0 = 0 := by rw [memoryGasCost_eq]; simp [wordCount, ceil32, WORD_BYTES]
    simp only [startFrame, ByteArray.size_empty, h0, Nat.zero_add]
    exact le_refl _

open EthLib.Execution.State in
/-- **Named hypothesis on a run in `env`, without value calls and the callees' logs**: every run of the
message's frame from `env`'s state that ends with no error or reverts meets
`AssembleTraceCutQV.SitesOkV` for the frames EthLib's runner returns with their nonces, and ends
with no log. -/
def SitesRunRInV (env : TargetEnv) (gas : Nat) (code : ByteArray) (call : Call) : Prop :=
  ∀ (st' : TransactionState) (ss' : Substate), StartsIn env gas code call st' ss' →
  ∀ (within : GasMeter.gasHeld (startFrame (Final.Target.messageWith gas code call) st' ss'
      (Final.Target.messageWith gas code call).gas).gas ≤ (Final.Target.messageWith gas code call).gas)
    (fr : Evm .fusaka Nat),
    runFrame (step .fusaka) (step_decreases .fusaka) (Final.Target.messageWith gas code call).gas
      (processRunner .fusaka (Final.Target.messageWith gas code call).gas)
      (startFrame (Final.Target.messageWith gas code call) st' ss'
        (Final.Target.messageWith gas code call).gas) within = .ok fr → OkR fr →
    SitesOkV code (Final.Target.messageWith gas code call)
      (RunOutN (processRunner .fusaka (Meter := Nat) gas)) gas (processRunner .fusaka (Meter := Nat) gas)
      fr ∧ fr.substate.logs.toList = []

/-- **`runs_of_checkCFR_inE` for runs that log nothing and a program whose CALLs send no value**:
`SitesRunRInV` for `SitesRunRInN`, with `AssembleTraceValue.patOk` of the program. -/
theorem runs_of_checkCFR_inEV {env : TargetEnv} (hwf : env.WF) {p : Assemble.Program}
    {code : ByteArray} {c : Cert} {mx : List Nat} {E : Nat} (hc : checkCFE p code c mx E = true)
    (hpo : AssembleTraceValue.patOk p = true)
    (hcr : c.creates = true) (gas : Nat) (hgas : gas < 2 ^ 256) (call : Call)
    (hQ : SitesRunRInV env gas code call) :
    ∃ T : Tabs, FinStores T.run ∧
      WithinRIn (evmirSem (FO code T.run T.cre)) env gas p code (· = call) := by
  obtain ⟨G, hseg, hneed0, -⟩ := globCE_of_checkCFE hc
  refine within_of_advancesFR_in hwf (fun T => FO code T.run T.cre) (fun _ runChild => RunOutN runChild)
    (fun bound runChild fin => SitesOkV code (Final.Target.messageWith gas code call) (RunOutN runChild)
      bound runChild fin ∧ fin.substate.logs.toList = [])
    (fun ss0 T x evm => EntFE p c mx code E (Final.Target.messageWith gas code call) ss0 T x evm ∧
      FinStores T.run ∧ 1 ≤ (evm.state.getAccount (Final.Target.messageWith gas code call).currentTarget).nonce)
    (fun y e => AssembleLoop.meas p c e.gas y.1) (meets_runOutN _) hQ (fun st' ss' R hN => ?_)
    (fun ss0 T x evm hE => advances_checkCFRV G hpo hcr rfl
      (by simp [Final.Target.messageWith, SolidCore.Refinement.Target.message]) rfl rfl rfl rfl rfl
      hgas (by show 0 + 1 ≤ 1024; decide) (fun _ runChild => RunOutN runChild)
      (fun _ runChild => keepsN_runOutN runChild) T x evm hE)
  refine ⟨⟨⟨[], 0, .empty, st', ss', .empty, Nat.zero_le _, fun _ => ⟨by simp [hneed0], by simp⟩,
    G.start, SR.nil c _, by rw [List.drop_zero]; exact hseg, by simp, memRel_initial, R, ?_⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, RdF.nil code _ _, ?_⟩, FinStores.empty, hN⟩
  have hcode : (Final.Target.messageWith gas code call).code = code := rfl
  · exact ⟨by simp [startFrame, hcode], by simp [startFrame, hcode], rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩
  · have h0 : memoryGasCost 0 = 0 := by rw [memoryGasCost_eq]; simp [wordCount, ceil32, WORD_BYTES]
    simp only [startFrame, ByteArray.size_empty, h0, Nat.zero_add]
    exact le_refl _

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceRunIn.runs_of_checkCFR_inEV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runs_of_checkCFR_inEV

/-- **EVM IR to bytecode, run by run, in the environment `env`, for code with loops, GAS, memory at
any offset, CALLs, CREATE2s and CODECOPYs, with the revert data related**: for every program the
checker with calls and creations accepts, in every well-formed environment (whose other accounts
may hold any code, so a callee may call back into the contract), at every gas below `2 ^ 256` and
every call whose run in `env` meets `SitesRunRIn`, the oracle of the run's two tables makes every
result of the bytecode the EVM IR's, or a failure of a run that halted exceptionally, which changes
nothing. `runs_of_checkCFR_inE` at `E = code.size`. -/
theorem runs_of_checkCFR_in {env : TargetEnv} (hwf : env.WF) {p : Assemble.Program} {code : ByteArray}
    {c : Cert} {mx : List Nat} (hc : checkCF p code c mx = true) (hcr : c.creates = true) (gas : Nat)
    (hgas : gas < 2 ^ 256) (call : Call) (hQ : SitesRunRIn env gas code call) :
    ∃ T : Tabs, FinStores T.run ∧
      WithinRIn (evmirSem (FO code T.run T.cre)) env gas p code (· = call) :=
  runs_of_checkCFR_inE (E := code.size) hwf (by rw [checkCFE_size]; exact hc) hcr gas hgas call
    (sitesRunRInN_of hQ)

/-! ## Non-vacuity -/

/-- An environment with one other account holding code: a contract at `0x1234` whose code makes a
CALL (any code would do; it is never run by the example below). -/
def envCode : TargetEnv :=
  [{ addr := 0x1234, code := ⟨#[0x33, 0x5a, 0xf1, 0x00]⟩, storage := [(0, 7)], balance := 5,
     nonce := 1 }]

theorem envCode_wf : envCode.WF := by
  refine ⟨by decide, fun a ha => ?_⟩
  simp only [envCode, List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha
  refine ⟨by decide, ?_, ?_⟩ <;> simp [selfAddress, callerAddress]

/-- A code with no CALL and no CREATE2 byte meets `SitesRunRIn` in every environment. -/
theorem sitesRunRIn_of_noSites {code : ByteArray}
    (hno : ∀ pc (h : pc < code.size), code[pc] ≠ 0xf1 ∧ code[pc] ≠ 0xf5)
    (env : TargetEnv) (gas : Nat) (call : Call) : SitesRunRIn env gas code call :=
  fun _ _ _ _ _ _ _ =>
    { call0 := fun _ hlt h _ => absurd h (hno _ hlt).1
      callV := fun _ hlt h _ _ => absurd h (hno _ hlt).1
      create2 := fun _ hlt h _ => absurd h (hno _ hlt).2 }

/-- **The premises of `runs_of_checkCFR_in` hold together**: a program the checker with calls and
creations accepts under a certificate with `creates = true` (`AssembleCreateExample.dynK_ok`), an
environment holding another account with code (`envCode`), a gas below `2 ^ 256`, and
`SitesRunRIn` on every call. -/
theorem runs_of_checkCFR_in_nonvacuous (call : Call) :
    ∃ T : Tabs, FinStores T.run ∧
      WithinRIn (evmirSem (FO AssembleCreateExample.codeDynK T.run T.cre)) envCode 100000
        AssembleCreateExample.progDynK AssembleCreateExample.codeDynK (· = call) :=
  runs_of_checkCFR_in envCode_wf AssembleCreateExample.dynK_ok rfl 100000 (by decide) call
    (sitesRunRIn_of_noSites (by decide) envCode 100000 call)

/-- `AssembleCreateExample.codeDynK` with two bytes of data after the program: its walk ends at 11 of
13 bytes. -/
def codeDynKD : ByteArray :=
  ⟨#[0x60, 0x80, 0x60, 0x08, 0x60, 0x04, 0x82, 0x39, 0x5f, 0x5f, 0xf3, 0x00, 0xfe]⟩

/-- The checker for a program that ends at `E` accepts `progDynK` on `codeDynKD` with the program
ending at 11, before the data: its one block ends with RETURN. -/
theorem dynKD_ok : checkCFE AssembleCreateExample.progDynK codeDynKD
    { AssembleCreateExample.cert with costs := [8] } AssembleCreateExample.maxs 11 = true := by
  decide +kernel

/-- **The premises of `runs_of_checkCFR_inE` hold together with `E < code.size`**: `progDynK` on code
with data after it (`dynKD_ok`), in an environment holding another account with code. -/
theorem runs_of_checkCFR_inE_nonvacuous (call : Call) :
    ∃ T : Tabs, FinStores T.run ∧
      WithinRIn (evmirSem (FO codeDynKD T.run T.cre)) envCode 100000
        AssembleCreateExample.progDynK codeDynKD (· = call) :=
  runs_of_checkCFR_inE envCode_wf dynKD_ok rfl 100000 (by decide) call
    (sitesRunRInN_of (sitesRunRIn_of_noSites (by decide) envCode 100000 call))

/-! ## Slice 1, source to bytecode, in the environment -/

open SolidCore.Refinement.Generic SolidCore.Refinement.Solar.AssembleTraceTable
  SolidCore.Refinement.Solar.AssembleTraceBridge SolidCore.Refinement.Solar.AssembleTraceWorld
  SolidCore.Refinement.Solar.AssembleTraceCompose in
/-- **Slice 1, source to bytecode, on one run in an open environment, for a program that ends at
`E`**: every result of the exact bytecode on a call in scope, run in a well-formed environment `env`
(whose other accounts may hold any code, so a CALL's callee may reenter the contract) whose run meets
`SitesRunRInN`, is SolidCore's result under a lawful strategy, or a failure of a run that halted
exceptionally, which changes nothing; the checker's walk of the program ends at `E ≤ bc.size`
(`AssembleTraceSimE.checkCFE`), the code past it being data. -/
theorem trace_source_bytes_inE {fuel mirFuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    {d : SolidCore.Solidity.Source.State} {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s)
    (hsw : ∀ p ∈ s, p.1 < 2 ^ 256 ∧ p.2 < 2 ^ 256) {m : SolarTV.MIR.Lowered.Module} {abi : List Nat}
    {fns : List TFn} {envF : EnvFlags} (hchk1 : checkT1 fuel mirFuel c.core m abi fns envF = true)
    {p : Assemble.Program} {bc : ByteArray} {cert : SolidCore.Refinement.Solar.Assemble.Cert} {mx : List Nat}
    {E : Nat} (hc : checkCFE p bc cert mx E = true) (hcr : cert.creates = true) {S : Call → Prop}
    (back : ∀ o, Certified SolarTV.EVM.Program.layer SolarTV.MIR.Lowered.moduleLayer o p m S)
    (henv : ∀ T, SourceAsk envF (callOracle (baseF bc) T)) (w : Trace.W0) (code : List SolidCore.Solidity.Byte)
    {env : TargetEnv} (hwf : env.WF)
    (gas : Nat) (hgas : gas < 2 ^ 256) (call : Call) (hv : TValid fns s call) (hS : S call)
    (hQ : SitesRunRInN env gas bc call) (obs : Observable)
    (hrun : Shapes.Target.runWithIn env gas bc call = some obs) :
    (∃ σS : Trace.Strategy, Trace.Lawful code σS ∧ Trace.Source.runS w σS fuel c call = some obs) ∨
      (HaltsExceptionallyIn env gas bc call ∧ obs.success = false ∧
        obs.storage = slotValue call.storage ∧ obs.logs = []) := by
  obtain ⟨hchk, hmnc⟩ := checkT1_parts hchk1
  obtain ⟨T, hfin, hW⟩ := runs_of_checkCFR_inE hwf hc hcr gas hgas call hQ
  rcases hW call rfl obs hrun with h | h
  · have hm := stage_of_certified (back (FO bc T.run T.cre)) call hS obs h
    change (SolarTV.MIR.Lowered.moduleSem _).run m call = some obs at hm
    rw [mir_FO_eq bc T.run T.cre hmnc call] at hm
    have hcode : ∀ k sent, Trace.CodeView.of (postOf T.run hfin k sent) selfAddress =
        Trace.CodeView.of sent selfAddress := fun k sent => codeView_setSelfStorage _ _
    obtain ⟨obs', hsrc, hmir⟩ := stageT_run (code := code) hd hsw hchk w call hv (baseF bc) T.run
      (postOf T.run hfin) hfin.2.1 (fit_of_finStores hfin) hcode (postOf_sto T.run hfin) (henv T.run)
    rw [hm] at hmir
    cases hmir
    exact Or.inl ⟨_, tableStrategy_lawful code T.run (postOf T.run hfin) (fit_of_finStores hfin) hcode, hsrc⟩
  · exact Or.inr h

open SolidCore.Refinement.Generic SolidCore.Refinement.Solar.AssembleTraceTable
  SolidCore.Refinement.Solar.AssembleTraceBridge SolidCore.Refinement.Solar.AssembleTraceWorld
  SolidCore.Refinement.Solar.AssembleTraceCompose in
/-- **`trace_source_bytes_inE` for runs that log nothing and a program whose CALLs send no value**:
`SitesRunRInV` for `SitesRunRInN` (`runs_of_checkCFR_inEV`). -/
theorem trace_source_bytes_inEV {fuel mirFuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    {d : SolidCore.Solidity.Source.State} {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s)
    (hsw : ∀ p ∈ s, p.1 < 2 ^ 256 ∧ p.2 < 2 ^ 256) {m : SolarTV.MIR.Lowered.Module} {abi : List Nat}
    {fns : List TFn} {envF : EnvFlags} (hchk1 : checkT1 fuel mirFuel c.core m abi fns envF = true)
    {p : Assemble.Program} {bc : ByteArray} {cert : SolidCore.Refinement.Solar.Assemble.Cert} {mx : List Nat}
    {E : Nat} (hc : checkCFE p bc cert mx E = true) (hpo : AssembleTraceValue.patOk p = true)
    (hcr : cert.creates = true) {S : Call → Prop}
    (back : ∀ o, Certified SolarTV.EVM.Program.layer SolarTV.MIR.Lowered.moduleLayer o p m S)
    (henv : ∀ T, SourceAsk envF (callOracle (baseF bc) T)) (w : Trace.W0) (code : List SolidCore.Solidity.Byte)
    {env : TargetEnv} (hwf : env.WF)
    (gas : Nat) (hgas : gas < 2 ^ 256) (call : Call) (hv : TValid fns s call) (hS : S call)
    (hQ : SitesRunRInV env gas bc call) (obs : Observable)
    (hrun : Shapes.Target.runWithIn env gas bc call = some obs) :
    (∃ σS : Trace.Strategy, Trace.Lawful code σS ∧ Trace.Source.runS w σS fuel c call = some obs) ∨
      (HaltsExceptionallyIn env gas bc call ∧ obs.success = false ∧
        obs.storage = slotValue call.storage ∧ obs.logs = []) := by
  obtain ⟨hchk, hmnc⟩ := checkT1_parts hchk1
  obtain ⟨T, hfin, hW⟩ := runs_of_checkCFR_inEV hwf hc hpo hcr gas hgas call hQ
  rcases hW call rfl obs hrun with h | h
  · have hm := stage_of_certified (back (FO bc T.run T.cre)) call hS obs h
    change (SolarTV.MIR.Lowered.moduleSem _).run m call = some obs at hm
    rw [mir_FO_eq bc T.run T.cre hmnc call] at hm
    have hcode : ∀ k sent, Trace.CodeView.of (postOf T.run hfin k sent) selfAddress =
        Trace.CodeView.of sent selfAddress := fun k sent => codeView_setSelfStorage _ _
    obtain ⟨obs', hsrc, hmir⟩ := stageT_run (code := code) hd hsw hchk w call hv (baseF bc) T.run
      (postOf T.run hfin) hfin.2.1 (fit_of_finStores hfin) hcode (postOf_sto T.run hfin) (henv T.run)
    rw [hm] at hmir
    cases hmir
    exact Or.inl ⟨_, tableStrategy_lawful code T.run (postOf T.run hfin) (fit_of_finStores hfin) hcode, hsrc⟩
  · exact Or.inr h

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceRunIn.trace_source_bytes_inEV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trace_source_bytes_inEV

open SolidCore.Refinement.Generic SolidCore.Refinement.Solar.AssembleTraceTable
  SolidCore.Refinement.Solar.AssembleTraceBridge SolidCore.Refinement.Solar.AssembleTraceWorld
  SolidCore.Refinement.Solar.AssembleTraceCompose in
/-- **Slice 1, source to bytecode, on one run in an open environment**: every result of the exact
bytecode on a call in scope, run in a well-formed environment `env` (whose other accounts may hold
any code, so a CALL's callee may reenter the contract) whose run meets `SitesRunRIn`, is SolidCore's
result under a lawful strategy, or a failure of a run that halted exceptionally, which changes
nothing. `trace_source_bytes_inE` at `E = bc.size`. -/
theorem trace_source_bytes_in {fuel mirFuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    {d : SolidCore.Solidity.Source.State} {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s)
    (hsw : ∀ p ∈ s, p.1 < 2 ^ 256 ∧ p.2 < 2 ^ 256) {m : SolarTV.MIR.Lowered.Module} {abi : List Nat}
    {fns : List TFn} {envF : EnvFlags} (hchk1 : checkT1 fuel mirFuel c.core m abi fns envF = true)
    {p : Assemble.Program} {bc : ByteArray} {cert : SolidCore.Refinement.Solar.Assemble.Cert} {mx : List Nat}
    (hc : checkCF p bc cert mx = true) (hcr : cert.creates = true) {S : Call → Prop}
    (back : ∀ o, Certified SolarTV.EVM.Program.layer SolarTV.MIR.Lowered.moduleLayer o p m S)
    (henv : ∀ T, SourceAsk envF (callOracle (baseF bc) T)) (w : Trace.W0) (code : List SolidCore.Solidity.Byte)
    {env : TargetEnv} (hwf : env.WF)
    (gas : Nat) (hgas : gas < 2 ^ 256) (call : Call) (hv : TValid fns s call) (hS : S call)
    (hQ : SitesRunRIn env gas bc call) (obs : Observable)
    (hrun : Shapes.Target.runWithIn env gas bc call = some obs) :
    (∃ σS : Trace.Strategy, Trace.Lawful code σS ∧ Trace.Source.runS w σS fuel c call = some obs) ∨
      (HaltsExceptionallyIn env gas bc call ∧ obs.success = false ∧
        obs.storage = slotValue call.storage ∧ obs.logs = []) :=
  trace_source_bytes_inE hd hsw hchk1 (E := bc.size) (by rw [checkCFE_size]; exact hc) hcr back henv w
    code hwf gas hgas call hv hS (sitesRunRInN_of hQ) obs hrun

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceRunIn.within_of_advancesFR_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms within_of_advancesFR_in

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceRunIn.runs_of_checkCFR_inE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runs_of_checkCFR_inE

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceRunIn.runs_of_checkCFR_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runs_of_checkCFR_in

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceRunIn.runs_of_checkCFR_in_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runs_of_checkCFR_in_nonvacuous

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceRunIn.runs_of_checkCFR_inE_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runs_of_checkCFR_inE_nonvacuous

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceRunIn.trace_source_bytes_inE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trace_source_bytes_inE

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceRunIn.trace_source_bytes_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trace_source_bytes_in

end SolidCore.Refinement.Solar.AssembleTraceRunIn
