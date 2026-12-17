import SolidCore.Refinement.Universal.Assembly
import SolidCore.Refinement.Solar.AssembleCtxGasFrom

/-!
# From an arbitrary non-self account

For the forward direction, recover the block count of each terminating execution.
For the backward direction, derive a finite execution from a success of the bytes,
even for an arbitrary cyclic program. No source fuel bound or loop invariant enters
this assembly edge.
No restriction on the address beyond the EthLib model (160 bits and not self);
do not use the fixed transaction ORIGIN for a symbolic sender.
-/

namespace SolidCore.Refinement.Universal
open SolidCore.Refinement.Solar SolidCore.Refinement.Solar.Assemble
open SolidCore.Refinement.Solar.AssembleLoop SolarTV.Assembly
open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic GasCosts
open SolidCore.Refinement.Evm.Wide

/-- Use the same hash and environment as the default instance, changing the caller.
The all-caller route does not allow reads of a fixed transaction environment. -/
def oracleFrom (a : Nat) : SolarTV.Machine.Oracle :=
  { Shapes.oracle with caller := BitVec.ofNat 160 a }

theorem oracleFrom_default : oracleFrom callerAddress = Shapes.oracle := by rfl

theorem oracleFrom_ok {a : Nat} (ha : a < 2 ^ 160) : OracleOkAt a (oracleFrom a) := by
  refine ⟨?_, Shapes.oracle_ok.1.2⟩
  apply BitVec.eq_of_toNat_eq
  rw [Assemble.address_toNat ha]
  show ((BitVec.ofNat 160 a).setWidth 256).toNat = a
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)]

theorem fromOk {a : Nat} (ha : a < 2 ^ 160) : Generic.FromOk a (oracleFrom a) where
  caller := by rw [(oracleFrom_ok ha).1]; exact Assemble.address_toNat ha
  hash := Shapes.oracle_sourceEnvOk.hash

namespace Assembly
variable {a : Nat} {w : Assembly} {p : Assemble.Program} {code : ByteArray}
    {call : SolarTV.Call} {n : Nat} {r : SolarTV.Machine.Halt × SolarTV.Machine.State}

/-- A reserve for the actual run, independently of the gas encoded in the message. -/
theorem simulation (ha : a < 2 ^ 160) (noReads : w.cert.reads = false)
    (hc : w.check p code = true)
    {g : Nat} (hg : w.bound n ≤ g)
    {gas : Nat} {st : State.TransactionState} {ss : Substate}
    (R : Rel (Target.messageFromWith a gas code call) ss st ss (SolarTV.Machine.State.initial call)) :
    (∀ r, SolarTV.EVM.Program.run (oracleFrom a) (Layout.view w.retained p) call n = some r →
      SpecG .fusaka (At code (Target.messageFromWith a gas code call) 0 [] .empty g st ss .empty)
        (PostL call (Target.address selfAddress) ss r.2 r.1)) ∧
    (SolarTV.EVM.Program.run (oracleFrom a) (Layout.view w.retained p) call n = none →
      Triple (StepG .fusaka)
        (At code (Target.messageFromWith a gas code call) 0 [] .empty g st ss .empty)
        (fun z => 2 * (((Layout.view w.retained p).blocks.length + 2) * z.gas) + n ≤
          meas (Layout.view w.retained p) w.cert g 0)) := by
  have hm0 : memoryGasCost (ByteArray.empty).size = 0 := by decide
  let q := Layout.view w.retained p
  let c := w.cert
  change gasBoundL c n ≤ g at hg
  rw [check_eq] at hc
  unfold reference at hc
  split at hc
  · obtain ⟨G, hseg, h0⟩ := globL_of_checkL hc
    have e : EntryL c code call (lowerFrom q c 0 (q.blocks.drop 0)) (n * bmax c) 0
        (SolarTV.Machine.State.initial call) .empty g :=
      ⟨by rw [List.drop_zero]; exact hseg, by rw [hm0]; unfold gasBoundL at hg; omega, by simp,
        memRel_initial⟩
    exact (run_simLAt (a := a) (o := oracleFrom a) (msg := Target.messageFromWith a gas code call)
      G rfl (by simp [Target.messageFromWith]) rfl rfl rfl (fun _ => oracleFrom_ok ha) rfl
      (by simp [noReads]) (by simp [noReads]) n 0 [] [] _ 0 .empty g st ss (Nat.zero_le _)
      (fun _ => ⟨by simp [h0], by simp⟩) (SR.nil _ _) e R)
  · obtain ⟨G, hseg, h0, hk⟩ := globK_of_checkK hc
    have e : EntryL c code call (lowerFrom q c 0 (q.blocks.drop 0)) (n * bmax c) 0
        (SolarTV.Machine.State.initial call) .empty g :=
      ⟨by rw [List.drop_zero]; exact hseg, by rw [hm0]; unfold gasBoundL at hg; omega, by simp,
        memRel_initial⟩
    exact (run_simKAt (a := a) (o := oracleFrom a) (msg := Target.messageFromWith a gas code call)
      G rfl (by simp [Target.messageFromWith]) rfl rfl rfl (fun _ => oracleFrom_ok ha) rfl
      (by simp [noReads]) (by simp [noReads]) n 0 [] [] _ 0 .empty g st ss (Nat.zero_le _)
      (fun _ => ⟨by simp [h0], by simp⟩) (SR.nil _ _) (KR.of_le (KR.nil _) hk) e R)

theorem forward_from (ha : a < 2 ^ 160) (hne : a ≠ selfAddress)
    (noReads : w.cert.reads = false) (hc : w.check p code = true)
    (hit : SolarTV.EVM.Program.run (oracleFrom a) p call n = some r)
    {gas : Nat} (hg : w.bound n ≤ gas) :
    Final.Target.runWithFrom a gas code call = some (SolarTV.Machine.observe call r.2 r.1) := by
  apply run_of_rel_withFrom _ _ (address_ne_self ha hne) _ _ _ _
  have hit' := (Layout.run_view (oracleFrom a) call p w.retained n).trans hit
  exact fun _ h => SpecG.toSpec ((simulation ha noReads hc hg h).1 r hit')

open EthLib.Execution.State SolidCore.Refinement.Evm.Symex

/-- At less than the reserve, only successes need a simulation. A failed EthLib
frame is explicitly observed with rolled-back storage and no logs. -/
theorem within_from (ha : a < 2 ^ 160) (hne : a ≠ selfAddress)
    (noReads : w.cert.reads = false) (hc : w.check p code = true)
    {gas : Nat} {obs : SolarTV.Observable}
    (hrun : Final.Target.runWithFrom a gas code call = some obs) :
    (SolarTV.evmirSem (oracleFrom a)).run p call = some obs ∨ Shapes.Inert call obs := by
  unfold Final.Target.runWithFrom at hrun
  split at hrun
  · contradiction
  rename_i evm hev hpm
  simp only [Option.some.injEq] at hrun
  subst hrun
  by_cases hok : evm.error = none
  case neg =>
    right
    have failed : evm.error.isNone = false := by
      cases herr : evm.error with
      | none => exact absurd herr hok
      | some _ => rfl
    simp [Shapes.Inert, failed]
  left
  obtain ⟨st', ss', runChild, within, hcases, hmove, hrf⟩ :=
    processMessage_ok (message := Target.messageFromWith a gas code call) (evm := ⟨evm, hev⟩)
      (precompileAddress_messageFromWith a gas code call) hpm hok
  simp only at hrf
  set msg := Target.messageFromWith a gas code call
  have hcode : msg.code = code := rfl
  have hAB := address_ne_self ha hne
  have R0 := rel_initialFrom a gas hAB code call
  have R : Rel msg ss' st' ss' (SolarTV.Machine.State.initial call) := by
    by_cases htr : msg.shouldTransferValue = true ∧ msg.value ≠ 0
    · have move := (hmove htr).1
      have hn : ((Target.preStateFrom a code call).getAccount (Target.address selfAddress)).nonce ≠ 0 := by
        rw [getAccount_preStateFrom_self a hAB]; simp
      exact ⟨fun k => ((moveEther_recipient move hAB hn _).1).trans (R0.storage k),
        (moveEther_recipient move hAB hn (Target.storageKey 0)).2, ⟨[], by simp, .nil⟩⟩
    · obtain rfl := (hcases htr).1
      exact ⟨R0.storage, R0.account, ⟨[], by simp, .nil⟩⟩
  let q := Layout.view w.retained p
  let W := q.blocks.length + 2
  let n := 2 * (W * gas) + W + q.blocks.length + 1
  let K := w.bound n
  have hsim := simulation ha noReads hc (Nat.le_add_left (w.bound n) gas) R
  have hl : At code msg 0 [] .empty gas st' ss' .empty (startFrame msg st' ss' msg.gas) :=
    ⟨by simp [startFrame, hcode], by simp [startFrame, hcode], rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩
  have hp := hl.addGas K
  obtain ⟨⟨halt, sF⟩, hit⟩ : ∃ r, SolarTV.EVM.Program.run (oracleFrom a) q call n = some r := by
    cases hit : SolarTV.EVM.Program.run (oracleFrom a) q call n with
    | some r => exact ⟨r, rfl⟩
    | none =>
      exfalso
      obtain ⟨z, hz, hmeas⟩ := hsim.2 hit _ hp
      obtain ⟨m, -, rfl, -⟩ := reaches_low hz K _ rfl within hrf hok
      have h1 : W * K ≤ W * (m.gas + K) := Nat.mul_le_mul_left _ (by simp)
      simp only [gas_addGas] at hmeas
      change 2 * (W * (m.gas + K)) + n ≤ meas q w.cert (gas + K) 0 at hmeas
      unfold meas at hmeas
      have h2 : W * (gas + K) = W * gas + W * K := Nat.mul_add _ _ _
      dsimp only [n, W] at hmeas h1 h2
      split at hmeas <;> omega
  have hres : (SolarTV.evmirSem (oracleFrom a)).run q call =
      some (SolarTV.Machine.observe call sF halt) := by
    change (SolarTV.EVM.Program.layer.result (oracleFrom a) q call).map _ = _
    rw [SolarTV.EVM.Program.layer.result_of_ends ⟨n, hit⟩]
    rfl
  refine ((Layout.sem_view (oracleFrom a) call p w.retained).symm.trans hres).trans ?_
  apply congrArg some
  symm
  obtain ⟨ssF, ⟨herr, hout, hlogsF, hst⟩, L, hL1, hL2⟩ :=
    SpecG.low (hsim.1 _ hit) hp within hrf hok
  have hss' : ss'.logs.toList = [] := by
    by_cases htr : msg.shouldTransferValue = true ∧ msg.value ≠ 0
    · rw [(hmove htr).2]
      simp [pushTransferLog, show ¬ (Fork.fusaka ≥ Fork.glamsterdam) by decide, Substate.empty]
    · rw [(hcases htr).2]
      simp [Substate.empty]
  have hlogs := logs_of_match hL2
  have hL1' : ssF.logs.toList = L := by rw [hL1, hss', List.nil_append]
  have herr' : evm.error = errorOf (SolarTV.Machine.observe call sF halt) := herr
  have hout' : evm.output.toList.map (·.toNat) = (SolarTV.Machine.observe call sF halt).output := hout
  have hst' : (SolarTV.Machine.observe call sF halt).success = true →
      evm.substate.logs = ssF.logs ∧ ∀ slot,
        (evm.state.getStorage (Target.address selfAddress) (Target.storageKey slot)).toNat =
          (SolarTV.Machine.observe call sF halt).storage slot :=
    fun h => ⟨hlogsF, hst h⟩
  have hok2 : (SolarTV.Machine.observe call sF halt).success = true →
      (SolarTV.Machine.observe call sF halt).logs = SolarTV.Machine.logs sF := by
    cases halt <;> simp [SolarTV.Machine.observe]
  clear herr hout hst hsim hit hres
  generalize SolarTV.Machine.observe call sF halt = x at *
  have hsucc : evm.error.isNone = x.success := by
    rw [herr']; cases hx : x.success <;> simp [errorOf, hx]
  cases x with
  | mk success output logs storage =>
    simp only at hsucc hout' hok2 hst' ⊢
    obtain rfl : success = true := by rw [← hsucc, hok]; rfl
    rw [SolarTV.Observable.mk.injEq]
    refine ⟨hsucc, hout', ?_, funext fun slot => ?_⟩
    · simp only [hsucc, ↓reduceIte]
      rw [(hst' rfl).1, hL1', hlogs, hok2 rfl]
      rfl
    · simp only [hsucc, ↓reduceIte]
      exact (hst' rfl).2 slot

/-- The finite-run version, with the same low-gas behavior. -/
theorem backward_from (ha : a < 2 ^ 160) (hne : a ≠ selfAddress)
    (noReads : w.cert.reads = false) (hc : w.check p code = true)
    (hit : SolarTV.EVM.Program.run (oracleFrom a) p call n = some r)
    {gas : Nat} {obs : SolarTV.Observable}
    (hrun : Final.Target.runWithFrom a gas code call = some obs) :
    obs = SolarTV.Machine.observe call r.2 r.1 ∨ Shapes.Inert call obs := by
  refine (within_from ha hne noReads hc hrun).imp (fun eq => ?_) id
  change (SolarTV.EVM.Program.layer.result (oracleFrom a) p call).map _ = _ at eq
  rw [SolarTV.EVM.Program.layer.result_of_ends ⟨n, hit⟩] at eq
  exact (Option.some.inj eq).symm

/-- info: 'SolidCore.Refinement.Universal.Assembly.within_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms within_from

/-- info: 'SolidCore.Refinement.Universal.Assembly.forward_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forward_from

/-- info: 'SolidCore.Refinement.Universal.Assembly.backward_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms backward_from

end Assembly
end SolidCore.Refinement.Universal
