import SolidCore.Refinement.Solar.AssembleTraceSegR
import SolidCore.Refinement.Solar.AssembleCreateRunF
import SolidCore.Refinement.Solar.AssembleTraceStorage

/-!
# EVM IR to bytecode, run by run, for code with CALLs, with the revert data related

`AssembleCreateRunF.runs_of_checkCF` reads back a run of code with CALLs that succeeds and gives `Within`, whose
failure case lets every failed run with unchanged storage and no logs stand for itself, so a revert's
data is never related. `runs_of_checkCFR` gives `AssembleLoop.WithinR` instead, as
`AssembleRevertCall.runs_of_checkCBR` does for STATICCALL: a run that succeeds or reverts is the EVM IR's
result (output, logs and storage), and only a run that halted exceptionally (out of gas, a stack or
jump error) may fail, with nothing changed, which EthLib's run itself shows.

* `AdvancesFR`, `run_of_advancesFR`: `AssembleCreateRunF.AdvancesF` and its run over runs that end with no error or
  REVERT (`AssembleRevertCut.OkR`);
* `within_of_advancesFR`: the three ends of a run (exceptional halt, success through
  `AssembleCreateRunF.within_of_advancesF`, REVERT through `AssembleRevertCut.processMessage_frameP`);
* `advances_checkCFR`: a block, by `AssembleTraceSegR.segTR`, over the walk of the program ending at
  `E` (`EntFE`, `AssembleTraceSimE.GlobCE`);
* `runs_of_checkCFRE`: the per-run theorem under the named hypothesis `SitesRunRN` (`SitesRunR`
  asked only at the CALLs of frames that give the contract a nonzero nonce, which every frame of the
  run does: `nonce_start`, `AssembleTraceCutQN`; `sitesRunRN_of`), for a program the checker
  accepts with its walk ending at `E ≤ code.size` (`AssembleTraceSimE.checkCFE`): code that creates
  carries the child's init code as data after the program;
* `runs_of_checkCFR`: `runs_of_checkCFRE` at `E = code.size`, for `AssembleCut.checkCF`.
-/

namespace SolidCore.Refinement.Solar.AssembleTraceRunR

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
open SolidCore.Refinement.Solar.AssembleTraceSimE SolidCore.Refinement.Solar.AssembleTraceCutQN
open SolidCore.Refinement.Solar.AssembleTraceCutQV
open SolarTV.Assembly
open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic GasCosts

/-! ## Runs that succeed or revert, over two tables -/

section BlocksFR

variable {σ : Type} (blk : Oracle → σ → Option ((Halt × Machine.State) ⊕ σ))
  (O : Tabs → Oracle)

/-- **One block of the simulation, read back from a run that succeeds or reverts**, as
`AdvancesF` for the runs that end with no error or REVERT. -/
def AdvancesFR (P : (bound : Nat) → MessageRunner .fusaka Nat bound → Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop)
    (Q : (bound : Nat) → MessageRunner .fusaka Nat bound → Evm .fusaka Nat → Prop)
    (E : Tabs → σ → Evm .fusaka Nat → Prop)
    (Post : Halt × Machine.State → Evm .fusaka Nat → Prop) (meas : σ → Evm .fusaka Nat → Nat)
    (T : Tabs) (x : σ) (evm : Evm .fusaka Nat) : Prop :=
  ∀ (bound : Nat) (runChild : MessageRunner .fusaka Nat bound), Meets (P bound runChild) runChild →
    ∀ (within : GasMeter.gasHeld evm.gas ≤ bound) (fin : Evm .fusaka Nat),
      runFrame (step .fusaka) (step_decreases .fusaka) bound runChild evm within = .ok fin →
      OkR fin → Q bound runChild fin →
      ∃ T' r, Tabs.Le T T' ∧ FinStores T'.run ∧ (∀ T'', T'.Le T'' → blk (O T'') x = some r) ∧
        (∀ res, r = .inl res → Post res fin) ∧
        (∀ y, r = .inr y → ∃ after within', E T' y after ∧ meas y after < meas x evm ∧
          runFrame (step .fusaka) (step_decreases .fusaka) bound runChild after within' = .ok fin)

/-- A run of EthLib that ends with no error or REVERT and meets the hypothesis is SolarTV's, for every
pair of tables extending the last the run grew. -/
theorem run_of_advancesFR {P : (bound : Nat) → MessageRunner .fusaka Nat bound → Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop}
    {Q : (bound : Nat) → MessageRunner .fusaka Nat bound → Evm .fusaka Nat → Prop}
    {E : Tabs → σ → Evm .fusaka Nat → Prop}
    {Post : Halt × Machine.State → Evm .fusaka Nat → Prop} {meas : σ → Evm .fusaka Nat → Nat}
    (adv : ∀ T x evm, E T x evm → AdvancesFR blk O P Q E Post meas T x evm)
    {bound : Nat} {runChild : MessageRunner .fusaka Nat bound}
    (meets : Meets (P bound runChild) runChild) :
    ∀ (n : Nat) (T : Tabs) (x : σ) (evm : Evm .fusaka Nat)
      (within : GasMeter.gasHeld evm.gas ≤ bound) (fin : Evm .fusaka Nat),
      E T x evm → meas x evm < n →
      runFrame (step .fusaka) (step_decreases .fusaka) bound runChild evm within = .ok fin →
      OkR fin → Q bound runChild fin →
      ∃ T' res, Tabs.Le T T' ∧ FinStores T'.run ∧
        (∀ T'', T'.Le T'' → ∃ k, SolarTV.Machine.iterate (blk (O T'')) k x = some res) ∧
        Post res fin
  | 0, _, _, _, _, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, T, x, evm, within, fin, hE, hm, hrun, hok, hq => by
    obtain ⟨T', r, hle, hfT, hstep, hinl, hinr⟩ :=
      adv T x evm hE bound runChild meets within fin hrun hok hq
    cases r with
    | inl res =>
      exact ⟨T', res, hle, hfT, fun T'' h => ⟨1, by simp [SolarTV.Machine.iterate, hstep T'' h]⟩,
        hinl res rfl⟩
    | inr y =>
      obtain ⟨after, within', hE', hm', hrun'⟩ := hinr y rfl
      obtain ⟨T2, res, hle2, hfT2, hit, hpost⟩ :=
        run_of_advancesFR adv meets n T' y after within' fin hE' (by omega) hrun' hok hq
      refine ⟨T2, res, hle.trans hle2, hfT2, fun T'' h => ?_, hpost⟩
      obtain ⟨k, hk⟩ := hit T'' h
      exact ⟨k + 1, by simp [SolarTV.Machine.iterate, hstep T'' (hle2.trans h), hk]⟩

end BlocksFR

/-- **The contract's nonce at the start of its frame is nonzero**: the pre-state gives it nonce 1,
and moving the call's value lowers no nonce. -/
theorem nonce_start (code : ByteArray) (call : SolarTV.Call) (gas : Nat)
    {st' : EthLib.Execution.State.TransactionState}
    (h : ¬ ((Final.Target.messageWith gas code call).shouldTransferValue = true ∧
        (Final.Target.messageWith gas code call).value ≠ 0) → st' = Target.preState code call)
    (hm : ((Final.Target.messageWith gas code call).shouldTransferValue = true ∧
        (Final.Target.messageWith gas code call).value ≠ 0) →
      (Target.preState code call).moveEther .fusaka (Final.Target.messageWith gas code call).caller
        (Final.Target.messageWith gas code call).currentTarget
        (Final.Target.messageWith gas code call).value = .ok st') :
    1 ≤ (st'.getAccount (Final.Target.messageWith gas code call).currentTarget).nonce := by
  have h1 : ((Target.preState code call).getAccount (Target.address selfAddress)).nonce = 1 := by
    rw [getAccount_preState_self]
  have htgt : (Final.Target.messageWith gas code call).currentTarget = Target.address selfAddress := rfl
  by_cases htr : (Final.Target.messageWith gas code call).shouldTransferValue = true ∧
      (Final.Target.messageWith gas code call).value ≠ 0
  · have := nonceLe_moveEther (hm htr) (Target.address selfAddress)
    rw [htgt]
    omega
  · rw [h htr, htgt, h1]

open SolarTV.EVM.Program SolidCore.Refinement.Evm.Wide SolidCore.Refinement.Evm.Symex in
/-- **`within_of_advancesF` with the revert data related.** -/
theorem within_of_advancesFR {p : Assemble.Program} {code : ByteArray} {call : Call} {gas : Nat}
    (O : Tabs → Oracle) (P : (bound : Nat) → MessageRunner .fusaka Nat bound → Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop)
    (Q : (bound : Nat) → MessageRunner .fusaka Nat bound → Evm .fusaka Nat → Prop)
    (E : Substate → Tabs → Nat × List Word × Machine.State → Evm .fusaka Nat → Prop)
    (meas : Nat × List Word × Machine.State → Evm .fusaka Nat → Nat)
    (hP : Meets (P _ (processRunner .fusaka (Meter := Nat) (Final.Target.messageWith gas code call).gas)) (processRunner .fusaka (Meter := Nat) (Final.Target.messageWith gas code call).gas))
    (hQ : ∀ (st' : EthLib.Execution.State.TransactionState) (ss' : Substate)
      (within : GasMeter.gasHeld (startFrame (Final.Target.messageWith gas code call) st' ss'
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
    ∃ T, FinStores T.run ∧ WithinR (evmirSem (O T)) gas p code (· = call) := by
  cases hrunE : Target.runWith gas code call with
  | none =>
    refine ⟨{}, FinStores.empty, fun call' hc obs h => ?_⟩
    subst hc
    rw [hrunE] at h
    cases h
  | some obs =>
  have hrun0 := hrunE
  unfold Target.runWith Target.runMsg at hrunE
  split at hrunE
  · cases hrunE
  rename_i evm hev hpm
  simp only [Option.some.injEq] at hrunE
  by_cases hex : ∃ e, e ≠ EvmError.revert ∧ evm.error = some e
  · obtain ⟨e, hne, he'⟩ := hex
    have hs : obs.success = false := by rw [← hrunE]; simp [he']
    have hfail := Target.runWith_failure hrun0 hs
    have hh : HaltsExceptionally gas code call := ⟨⟨evm, hev⟩, hpm, e, hne, he'⟩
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
    have R := AssembleLoop.rel_start code call gas ss' (fun h => (hcases h).1) (fun h => (hmove h).1)
    obtain ⟨T, ⟨halt, sF⟩, -, hfinT, hit, hpost⟩ := run_of_advancesFR (fun o => block o call p) O (adv ss')
      hP _ {} _ _ within evm (start st' ss' R (nonce_start code call gas (fun h => (hcases h).1) (fun h => (hmove h).1))) (Nat.lt_succ_self _) hrf (.inl hok)
      (hQ st' ss' within evm hrf (.inl hok))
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
            rw [(hst' hs).1, hL1', hlogs, hok2 hs]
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
  have R := AssembleLoop.rel_start code call gas ss' (fun h => (hcases h).1) (fun h => (hmove h).1)
  obtain ⟨T, ⟨halt, sF⟩, -, hfinT, hit, hpost⟩ := run_of_advancesFR (fun o => block o call p) O (adv ss')
    hP _ {} _ _ within fr (start st' ss' R (nonce_start code call gas (fun h => (hcases h).1) (fun h => (hmove h).1))) (Nat.lt_succ_self _) hrf (.inr hfrrev)
    (hQ st' ss' within fr hrf (.inr hfrrev))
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

/-- `AssembleCreateRunF.EntF` with the walk of the program ending at `E` (`AssembleTraceSimE.EntCE`). -/
def EntFE (p : Assemble.Program) (c : Cert) (mx : List Nat) (code : ByteArray) (E : Nat)
    (msg : Message .fusaka) (ss0 : Substate) (T : Tabs) (x : Nat × List Word × State)
    (evm : Evm .fusaka Nat) : Prop :=
  EntCE p c mx code E msg ss0 x evm ∧ TabF T.run T.cre x.2.2.world ∧
    RdF code T.run T.cre x.2.2.world evm.returnData ∧
    memoryGasCost evm.memory.size + evm.gas ≤ msg.gas

/-- **A block of code with loops, GAS, CALLs, CREATE2s and CODECOPYs, read back from a run that
succeeds or reverts**, under every runner meeting `P`, whose frames keep every nonce, for the runs
meeting `SitesOkN`, over the walk of the program ending at `E`, from a frame whose state gives the
contract a nonzero nonce. -/
theorem advances_checkCFR {p : Assemble.Program} {c : Cert} {mx : List Nat} {code : ByteArray}
    {E : Nat} (G : GlobCE p c mx code E) (hcr : c.creates = true) {call : Call} {msg : Message .fusaka}
    {ss0 : Substate}
    (hdata : msg.data = call.calldata) (hvalue : msg.value = BitVec.ofNat 256 call.callvalue)
    (hstatic : msg.isStatic = false) (hself : msg.currentTarget = Target.address selfAddress)
    (hcaller : msg.caller = Target.address callerAddress)
    (hbenv : msg.blockEnv = Target.blockEnv) (htx : msg.txEnv = Target.txEnv)
    (hgas : msg.gas < 2 ^ 256) (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (P : (bound : Nat) → MessageRunner .fusaka Nat bound → Evm .fusaka Nat → Message .fusaka →
      Evm .fusaka Nat → Prop) (hPn : ∀ bound runChild, KeepsN (P bound runChild))
    (T0 : Tabs) (x : Nat × List Word × State) (evm : Evm .fusaka Nat)
    (hE : EntFE p c mx code E msg ss0 T0 x evm ∧ FinStores T0.run ∧
      1 ≤ (evm.state.getAccount msg.currentTarget).nonce) :
    AdvancesFR (fun o => SolarTV.EVM.Program.block o call p) (fun T => FO code T.run T.cre) P
      (fun bound runChild fin => SitesOkN code msg (P bound runChild) bound runChild fin)
      (fun T x evm => EntFE p c mx code E msg ss0 T x evm ∧ FinStores T.run ∧
        1 ≤ (evm.state.getAccount msg.currentTarget).nonce)
      (fun res => PostL call msg.currentTarget ss0 res.2 res.1)
      (fun y e => AssembleLoop.meas p c e.gas y.1) T0 x evm := by
  intro bound runChild meets within fin hrun hok hsites
  obtain ⟨b, S, s⟩ := x
  obtain ⟨⟨⟨Tw, pc, M, st, ss, rd, hle, hneed, hlive, hR, hseg, htop, hmem, R, hat⟩, hTab, hRd, hbud⟩,
    hfin0, hnon0⟩ := hE
  simp only at hle hneed hlive hR hseg hmem R hTab hRd
  have hRd' : RdF code T0.run T0.cre s.world rd := by
    rw [hat.2.2.2.2.2.2.2.2.2.2.2.2] at hRd
    exact hRd
  by_cases hb : b < p.blocks.length
  · obtain ⟨hL, hnm, hstk, hblock⟩ := G.block b hb
    obtain ⟨hn, hm⟩ := hneed hb
    have hblk : p.blocks[b]? = some p.blocks[b] := List.getElem?_eq_getElem hb
    rw [lowerFrom_drop p c hb, lowerBlock, List.append_assoc] at hseg
    obtain ⟨pc1, m1, within1, hat1, hseg1, hg1, hrun1⟩ : ∃ (pc1 : Nat) (m1 : Evm .fusaka Nat)
        (within1 : GasMeter.gasHeld m1.gas ≤ bound),
        At code msg pc1 Tw M m1.gas st ss rd m1 ∧
        Seg (bytesOf code) c.offset pc1 (lowerInstrs p c b p.blocks[b] ++
          lowerFrom p c (b + 1) (p.blocks.drop (b + 1))) E ∧
        m1.gas + (if isTarget p c b then 1 else 0) ≤ evm.gas ∧
        runFrame (step .fusaka) (step_decreases .fusaka) bound runChild m1 within1 = .ok fin := by
      by_cases ht : isTarget p c b = true
      · simp only [ht, ite_true, List.singleton_append, List.cons_append] at hseg
        obtain ⟨next, hd, hseg'⟩ := hseg.head
        simp only [Item.expected] at hd
        obtain ⟨hlt, hcode, rfl⟩ := op_item hd
        have hp := hat.addGas 1
        obtain ⟨e1, r1, he1⟩ := Logic.jumpdestG hlt hcode (show 1 ≤ evm.gas + 1 by omega) _ hp
        obtain ⟨m, within', hz, hrm⟩ := reaches_lowAt r1 1 evm rfl hat within hrun hok
        rw [hz] at he1
        obtain ⟨hatm, hgm⟩ := at_of_addGasR he1
        exact ⟨pc + 1, m, within', hatm, hseg', by simp only [ht, ite_true]; omega, hrm⟩
      · simp only [ht, Bool.false_eq_true, ite_false, List.nil_append] at hseg
        exact ⟨pc, evm, within, hat, hseg, by simp only [ht, Bool.false_eq_true, ite_false]; omega,
          hrun⟩
    obtain ⟨T', A', r, hle', hA', hfT, hex, hpost, hnext⟩ := segTR (G0 := msg.gas) G.toGlobTE hcr hdata
      hvalue hstatic hself hcaller hbenv htx hb hok hgas hdepth meets (hPn bound runChild) hsites
      (fun st a => AssembleTraceStorage.storage_of_tx st a)
      (p.blocks[b].length + 1) p.blocks[b] (c.need b) [] (c.entry b)
      (budget c b - labelItems p c b) S Tw s pc1 M m1.gas st ss rd T0.run T0.cre m1 within1
      (Nat.lt_succ_self _) hblock hn (by omega) (KR.nil _) hR hseg1 (by omega) htop hmem R hat1
      hTab hRd' (by unfold MemBudget; rw [← hat.2.2.2.2.2.1]; omega) hrun1 hfin0 (G.close b hb)
      (by rw [At.state_eq hat1, ← At.state_eq hat]; exact hnon0)
    refine ⟨⟨T', A'⟩, r, ⟨hle', hA'⟩, hfT, fun T'' h => ?_, fun res hres => hpost res hres, fun y hy => ?_⟩
    · simp only [SolarTV.EVM.Program.block, hblk]
      rw [hex T''.run T''.cre h.1 h.2]
    · obtain ⟨t, S', s'⟩ := y
      obtain ⟨⟨htle, -, hj⟩, after, within', hE', hT', hrdy, hga, hbud', hra, hna⟩ := hnext _ hy
      refine ⟨after, within', ⟨⟨hE', hT', hrdy, hbud'⟩, hfT, hna⟩, ?_, hra⟩
      have := meas_step (c := c) (g := evm.gas) (g' := after.gas) hb htle (by omega) hj
      dsimp only at this ⊢
      omega
  · obtain rfl : b = p.blocks.length := by omega
    -- Past the last block: the program ends where the code does.
    have hEs : E = code.size := hlive.resolve_left (by omega)
    have hblk : p.blocks[p.blocks.length]? = none := List.getElem?_eq_none (by omega)
    have hbl : ∀ o, SolarTV.EVM.Program.block o call p (p.blocks.length, S, s) =
        some (.inl (.stop, s)) := by
      intro o
      simp only [SolarTV.EVM.Program.block, hblk, ite_true]
    refine ⟨T0, _, Tabs.Le.refl T0, hfin0, fun _ _ => hbl _, ?_, ?_⟩
    · intro res hres
      cases hres
      have hseg' := hseg
      rw [lowerFrom_nil p c (by omega)] at hseg'
      have hpc := hseg'.nil_end
      exact lowAt (SpecG.consequence (stop_of_size_leG (by omega))
        (fun _ h => h) fun evm h => postL_stop R hself evm h) (hat.addGas 0) within hrun hok
    · intro y hy
      cases hy

/-- **`advances_checkCFR` for a run that logs nothing and a program whose CALLs send no value**
(`AssembleTraceSegR.segTV`): `SitesOkV` and the last frame's empty logs for `SitesOkN`. -/
theorem advances_checkCFRV {p : Assemble.Program} {c : Cert} {mx : List Nat} {code : ByteArray}
    {E : Nat} (G : GlobCE p c mx code E) (hpo : AssembleTraceValue.patOk p = true)
    (hcr : c.creates = true) {call : Call} {msg : Message .fusaka}
    {ss0 : Substate}
    (hdata : msg.data = call.calldata) (hvalue : msg.value = BitVec.ofNat 256 call.callvalue)
    (hstatic : msg.isStatic = false) (hself : msg.currentTarget = Target.address selfAddress)
    (hcaller : msg.caller = Target.address callerAddress)
    (hbenv : msg.blockEnv = Target.blockEnv) (htx : msg.txEnv = Target.txEnv)
    (hgas : msg.gas < 2 ^ 256) (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (P : (bound : Nat) → MessageRunner .fusaka Nat bound → Evm .fusaka Nat → Message .fusaka →
      Evm .fusaka Nat → Prop) (hPn : ∀ bound runChild, KeepsN (P bound runChild))
    (T0 : Tabs) (x : Nat × List Word × State) (evm : Evm .fusaka Nat)
    (hE : EntFE p c mx code E msg ss0 T0 x evm ∧ FinStores T0.run ∧
      1 ≤ (evm.state.getAccount msg.currentTarget).nonce) :
    AdvancesFR (fun o => SolarTV.EVM.Program.block o call p) (fun T => FO code T.run T.cre) P
      (fun bound runChild fin => SitesOkV code msg (P bound runChild) bound runChild fin ∧
        fin.substate.logs.toList = [])
      (fun T x evm => EntFE p c mx code E msg ss0 T x evm ∧ FinStores T.run ∧
        1 ≤ (evm.state.getAccount msg.currentTarget).nonce)
      (fun res => PostL call msg.currentTarget ss0 res.2 res.1)
      (fun y e => AssembleLoop.meas p c e.gas y.1) T0 x evm := by
  intro bound runChild meets within fin hrun hok ⟨hsites, hfinL⟩
  obtain ⟨b, S, s⟩ := x
  obtain ⟨⟨⟨Tw, pc, M, st, ss, rd, hle, hneed, hlive, hR, hseg, htop, hmem, R, hat⟩, hTab, hRd, hbud⟩,
    hfin0, hnon0⟩ := hE
  simp only at hle hneed hlive hR hseg hmem R hTab hRd
  have hRd' : RdF code T0.run T0.cre s.world rd := by
    rw [hat.2.2.2.2.2.2.2.2.2.2.2.2] at hRd
    exact hRd
  by_cases hb : b < p.blocks.length
  · obtain ⟨hL, hnm, hstk, hblock⟩ := G.block b hb
    obtain ⟨hn, hm⟩ := hneed hb
    have hblk : p.blocks[b]? = some p.blocks[b] := List.getElem?_eq_getElem hb
    rw [lowerFrom_drop p c hb, lowerBlock, List.append_assoc] at hseg
    obtain ⟨pc1, m1, within1, hat1, hseg1, hg1, hrun1⟩ : ∃ (pc1 : Nat) (m1 : Evm .fusaka Nat)
        (within1 : GasMeter.gasHeld m1.gas ≤ bound),
        At code msg pc1 Tw M m1.gas st ss rd m1 ∧
        Seg (bytesOf code) c.offset pc1 (lowerInstrs p c b p.blocks[b] ++
          lowerFrom p c (b + 1) (p.blocks.drop (b + 1))) E ∧
        m1.gas + (if isTarget p c b then 1 else 0) ≤ evm.gas ∧
        runFrame (step .fusaka) (step_decreases .fusaka) bound runChild m1 within1 = .ok fin := by
      by_cases ht : isTarget p c b = true
      · simp only [ht, ite_true, List.singleton_append, List.cons_append] at hseg
        obtain ⟨next, hd, hseg'⟩ := hseg.head
        simp only [Item.expected] at hd
        obtain ⟨hlt, hcode, rfl⟩ := op_item hd
        have hp := hat.addGas 1
        obtain ⟨e1, r1, he1⟩ := Logic.jumpdestG hlt hcode (show 1 ≤ evm.gas + 1 by omega) _ hp
        obtain ⟨m, within', hz, hrm⟩ := reaches_lowAt r1 1 evm rfl hat within hrun hok
        rw [hz] at he1
        obtain ⟨hatm, hgm⟩ := at_of_addGasR he1
        exact ⟨pc + 1, m, within', hatm, hseg', by simp only [ht, ite_true]; omega, hrm⟩
      · simp only [ht, Bool.false_eq_true, ite_false, List.nil_append] at hseg
        exact ⟨pc, evm, within, hat, hseg, by simp only [ht, Bool.false_eq_true, ite_false]; omega,
          hrun⟩
    obtain ⟨T', A', r, hle', hA', hfT, hex, hpost, hnext⟩ := segTV (G0 := msg.gas) G.toGlobTE hcr hdata
      hvalue hstatic hself hcaller hbenv htx hb hok hgas hdepth meets (hPn bound runChild) hsites hfinL
      (fun st a => AssembleTraceStorage.storage_of_tx st a)
      (p.blocks[b].length + 1) p.blocks[b] (c.need b) [] (c.entry b)
      (budget c b - labelItems p c b) S Tw s pc1 M m1.gas st ss rd T0.run T0.cre m1 within1 none none none
      (Nat.lt_succ_self _) hblock hn (by omega) (KR.nil _) hR hseg1 (by omega) htop hmem R hat1
      hTab hRd' (by unfold MemBudget; rw [← hat.2.2.2.2.2.1]; omega) hrun1 hfin0 (G.close b hb)
      (by rw [At.state_eq hat1, ← At.state_eq hat]; exact hnon0)
      (List.all_eq_true.mp hpo _ (List.getElem_mem hb)) (AssembleTraceValue.inv_none _)
    refine ⟨⟨T', A'⟩, r, ⟨hle', hA'⟩, hfT, fun T'' h => ?_, fun res hres => hpost res hres, fun y hy => ?_⟩
    · simp only [SolarTV.EVM.Program.block, hblk]
      rw [hex T''.run T''.cre h.1 h.2]
    · obtain ⟨t, S', s'⟩ := y
      obtain ⟨⟨htle, -, hj⟩, after, within', hE', hT', hrdy, hga, hbud', hra, hna⟩ := hnext _ hy
      refine ⟨after, within', ⟨⟨hE', hT', hrdy, hbud'⟩, hfT, hna⟩, ?_, hra⟩
      have := meas_step (c := c) (g := evm.gas) (g' := after.gas) hb htle (by omega) hj
      dsimp only at this ⊢
      omega
  · obtain rfl : b = p.blocks.length := by omega
    -- Past the last block: the program ends where the code does.
    have hEs : E = code.size := hlive.resolve_left (by omega)
    have hblk : p.blocks[p.blocks.length]? = none := List.getElem?_eq_none (by omega)
    have hbl : ∀ o, SolarTV.EVM.Program.block o call p (p.blocks.length, S, s) =
        some (.inl (.stop, s)) := by
      intro o
      simp only [SolarTV.EVM.Program.block, hblk, ite_true]
    refine ⟨T0, _, Tabs.Le.refl T0, hfin0, fun _ _ => hbl _, ?_, ?_⟩
    · intro res hres
      cases hres
      have hseg' := hseg
      rw [lowerFrom_nil p c (by omega)] at hseg'
      have hpc := hseg'.nil_end
      exact lowAt (SpecG.consequence (stop_of_size_leG (by omega))
        (fun _ h => h) fun evm h => postL_stop R hself evm h) (hat.addGas 0) within hrun hok
    · intro y hy
      cases hy

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceRunR.advances_checkCFRV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms advances_checkCFRV

open EthLib.Execution.State in
/-- **Named hypothesis on a run of the bytecode with calls**: `SitesRun` for every run of the message's
frame that ends with no error or reverts (`SitesOk` at each of its CALLs, CREATE2s and CODECOPYs, for the
frames EthLib's runner returns). -/
def SitesRunR (gas : Nat) (code : ByteArray) (call : Call) : Prop :=
  ∀ (st' : TransactionState) (ss' : Substate)
    (within : GasMeter.gasHeld (startFrame (Final.Target.messageWith gas code call) st' ss'
      (Final.Target.messageWith gas code call).gas).gas ≤ (Final.Target.messageWith gas code call).gas)
    (fr : Evm .fusaka Nat),
    runFrame (step .fusaka) (step_decreases .fusaka) (Final.Target.messageWith gas code call).gas
      (processRunner .fusaka (Final.Target.messageWith gas code call).gas)
      (startFrame (Final.Target.messageWith gas code call) st' ss'
        (Final.Target.messageWith gas code call).gas) within = .ok fr → OkR fr →
    SitesOk code (Final.Target.messageWith gas code call)
      (RunOut (processRunner .fusaka (Meter := Nat) gas)) gas (processRunner .fusaka (Meter := Nat) gas) fr

open EthLib.Execution.State in
/-- **Named hypothesis on a run, at the frames with the contract's nonce**: `SitesRunR` with
`AssembleTraceCutQN.SitesOkN` for `SitesOk` and the frames EthLib's runner returns with their nonces
(`RunOutN`): at each CALL of a frame that gives the contract a nonzero nonce, at each CREATE2, the
same asks. -/
def SitesRunRN (gas : Nat) (code : ByteArray) (call : Call) : Prop :=
  ∀ (st' : TransactionState) (ss' : Substate)
    (within : GasMeter.gasHeld (startFrame (Final.Target.messageWith gas code call) st' ss'
      (Final.Target.messageWith gas code call).gas).gas ≤ (Final.Target.messageWith gas code call).gas)
    (fr : Evm .fusaka Nat),
    runFrame (step .fusaka) (step_decreases .fusaka) (Final.Target.messageWith gas code call).gas
      (processRunner .fusaka (Final.Target.messageWith gas code call).gas)
      (startFrame (Final.Target.messageWith gas code call) st' ss'
        (Final.Target.messageWith gas code call).gas) within = .ok fr → OkR fr →
    SitesOkN code (Final.Target.messageWith gas code call)
      (RunOutN (processRunner .fusaka (Meter := Nat) gas)) gas (processRunner .fusaka (Meter := Nat) gas) fr

/-- `SitesRunR` gives `SitesRunRN`. -/
theorem sitesRunRN_of {gas : Nat} {code : ByteArray} {call : Call} (h : SitesRunR gas code call) :
    SitesRunRN gas code call :=
  fun st' ss' within fr hrun hok => SitesOk.toN (h st' ss' within fr hrun hok) fun _ _ _ hp => hp.1

/-- **EVM IR to bytecode, run by run, for code with loops, GAS, memory at any offset, CALLs,
CREATE2s and CODECOPYs, with the revert data related, for a program that ends at `E`**: for every
program the checker with calls and creations accepts with the program's walk ending at `E ≤ code.size`
(`AssembleTraceSimE.checkCFE`; the code past `E`, such as a child's init code, is data that
`CODECOPY` reads), at every gas below `2 ^ 256` and every call whose run meets `SitesRunRN`, the
oracle of the run's two tables makes every result of the bytecode the EVM IR's or a failure that
changes nothing. -/
theorem runs_of_checkCFRE {p : Assemble.Program} {code : ByteArray} {c : Cert} {mx : List Nat}
    {E : Nat} (hc : checkCFE p code c mx E = true) (hcr : c.creates = true) (gas : Nat)
    (hgas : gas < 2 ^ 256) (call : Call) (hQ : SitesRunRN gas code call) :
    ∃ T : Tabs, FinStores T.run ∧ WithinR (evmirSem (FO code T.run T.cre)) gas p code (· = call) := by
  obtain ⟨G, hseg, hneed0, -⟩ := globCE_of_checkCFE hc
  refine within_of_advancesFR (fun T => FO code T.run T.cre) (fun _ runChild => RunOutN runChild)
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

/-- **EVM IR to bytecode, run by run, for code with loops, GAS, memory at any offset, CALLs,
CREATE2s and CODECOPYs, with the revert data related**: for every program the checker with calls and creations accepts, at every
gas below `2 ^ 256` and every call whose run meets `SitesRun`, the oracle of the run's two tables makes
every result of the bytecode the EVM IR's or a failure that changes nothing. `runs_of_checkCFRE` at
`E = code.size`. -/
theorem runs_of_checkCFR {p : Assemble.Program} {code : ByteArray} {c : Cert} {mx : List Nat}
    (hc : checkCF p code c mx = true) (hcr : c.creates = true) (gas : Nat) (hgas : gas < 2 ^ 256)
    (call : Call) (hQ : SitesRunR gas code call) :
    ∃ T : Tabs, FinStores T.run ∧ WithinR (evmirSem (FO code T.run T.cre)) gas p code (· = call) :=
  runs_of_checkCFRE (E := code.size) (by rw [checkCFE_size]; exact hc) hcr gas hgas call
    (sitesRunRN_of hQ)

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceRunR.runs_of_checkCFRE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runs_of_checkCFRE

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceRunR.runs_of_checkCFR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runs_of_checkCFR

end SolidCore.Refinement.Solar.AssembleTraceRunR
