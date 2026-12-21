import Verify.Shapes
import SolidCore.Refinement.Evm.WideStorage
import SolidCore.Refinement.Solar.AssembleLoopWithin
import EthLib.Execution.Proofs.Evm.Logic.LessGas
import EthLib.Execution.Proofs.Evm.Logic.Steps
import Verify.Gas.Path.Budget

namespace Verify.Gas.Path.W4
open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic GasCosts
open EthLib.Execution.State
open SolidCore.Refinement SolidCore.Refinement.Evm SolidCore.Refinement.Evm.Logic

set_option autoImplicit false

def codeNat : Nat := 0x346020575f3560e01c806360fe47b103602057602436106020576004355f55005b5f5ffd
def codeSize : Nat := 36
def code : ByteArray := NatCode.ofNat codeNat codeSize
def setSel : Nat := 0x60fe47b1
def cd (v : U256) : ByteArray := cdOf (selectorOf setSel) [v]

theorem size_cd (v : U256) : (cd v).size = 36 := by simp [cd, size_cdOf, size_selectorOf]
theorem shr_cd (v : U256) : bitwiseShr 224#256 (loadWord (cd v) 0 32) = BitVec.ofNat 256 setSel :=
  shr_cdOf_selectorOf _ _ (by decide)
theorem load4_cd (v : U256) : loadWord (cd v) 4 32 = v := by
  have h := loadWord_cdOf (selectorOf setSel) [v] 0 (by simp)
  simpa [cd, size_selectorOf] using h

macro "g_step" : tactic => `(tactic| ((try unfold SpecG) <;> (first
  | (refine' Triple.seq ((push0GA (by decide) ?lt ?op ?gas ?room).toG) ?next
     case lt => evm_code [code, codeNat, codeSize]
     case op => evm_code [code, codeNat, codeSize]
     case gas => evm_gas
     case room => evm_room)
  | (refine' Triple.seq (push_of_decodeG ?lt ?op ?dec ?n ?word ?gas ?room) ?next
     case lt => evm_code [code, codeNat, codeSize]
     case op => evm_code [code, codeNat, codeSize]
     case dec => rfl
     case n => decide
     case word => evm_code [code, codeNat, codeSize]
     case gas => evm_gas
     case room => evm_room)
  | (refine' Triple.seq (binaryG ?lt ?op ?dec ?run ?gas) ?next
     case lt => evm_code [code, codeNat, codeSize]
     case op => evm_code [code, codeNat, codeSize]
     case dec => refine ofByte_of_decode rfl ?_; evm_fork
     case run => exact instruction_of_stackOnlyStep rfl
     case gas => evm_gas)
  | (refine' Triple.seq (dup_of_decodeG ?lt ?op ?dec ?x ?gas ?room) ?next
     case lt => evm_code [code, codeNat, codeSize]
     case op => evm_code [code, codeNat, codeSize]
     case dec => rfl
     case x => rfl
     case gas => evm_gas
     case room => evm_room)
  | (refine' Triple.seq (jumpdestG ?lt ?op ?gas) ?next
     case lt => evm_code [code, codeNat, codeSize]
     case op => evm_code [code, codeNat, codeSize]
     case gas => evm_gas)
  | (refine' Triple.seq (calldataloadG ?lt ?op ?gas) ?next
     case lt => evm_code [code, codeNat, codeSize]
     case op => evm_code [code, codeNat, codeSize]
     case gas => evm_gas)
  | (refine' Triple.seq (jumpi_takenG ?lt ?op ?gas ?nz ?dest) ?next
     case lt => evm_code [code, codeNat, codeSize]
     case op => evm_code [code, codeNat, codeSize]
     case gas => evm_gas
     case nz => first | assumption | decide
     case dest => evm_dest [code, codeNat, codeSize])
  | (refine' Triple.seq (jumpi_of_eq_zeroG ?lt ?op ?gas ?zero) ?next
     case lt => evm_code [code, codeNat, codeSize]
     case op => evm_code [code, codeNat, codeSize]
     case gas => evm_gas
     case zero => first | assumption | decide)
  | (refine' Triple.seq (push_of_readFrameG ?lt ?op ?dec ?run ?word ?gas ?room) ?next
     case lt => evm_code [code, codeNat, codeSize]
     case op => evm_code [code, codeNat, codeSize]
     case dec => refine ofByte_of_decode rfl ?_; evm_fork
     case run => rfl
     case word => intro _ hc hm hp hmem; (try simp only [hc, hm, hp, hmem]); rfl
     case gas => evm_gas
     case room => evm_room)
  | fail "no gas-monotone rule applies") <;> evm_tidy))

section
variable (msg : Message .fusaka) (v : U256) (st : TransactionState) (ss : Substate)

/-- The slot-0 key SSTORE writes. -/
abbrev key0 : Bytes32 := U256.toBeBytes (0 : U256)

/-- The price of the write at slot 0 of v, from the state's words and the cold flag. -/
abbrev price (cold : Bool) : Nat :=
  sstoreCost .fusaka (st.getStorageOriginal msg.currentTarget key0)
    (st.getStorage msg.currentTarget key0) v cold

/-- The substate SSTORE leaves: slot 0 accessed, its refund added. -/
def written : Substate :=
  { ss with
    accessedStorageKeys := ss.accessedStorageKeys.insert msg.currentTarget
      ((ss.accessedStorageKeys.getD msg.currentTarget ∅).insert key0)
    refundCounter := ss.refundCounter + sstoreRefund .fusaka
      (st.getStorageOriginal msg.currentTarget key0) (st.getStorage msg.currentTarget key0) v }
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **set(v), the path that writes**, from pc 0 with g gas: 77 gas of dispatch, then SSTORE,
then STOP. Over gas-monotone steps, with at least 2378 gas (77 + the 2301 the sentry needs) and
at least 77 + the write's price, it halts with exactly g - (77 + price) left. -/
theorem set_spec (msg : Message .fusaka) (v : U256) (hv : msg.value = 0) (hd : msg.data = cd v)
    (hstatic : msg.isStatic = false) (st : TransactionState) (ss : Substate) (cold : Bool)
    (hcold : decide (key0 ∉ ss.accessedStorageKeys.getD msg.currentTarget ∅) = cold)
    {st' : TransactionState}
    (hset : (st.recordStorageRead msg.currentTarget key0).setStorage msg.currentTarget key0 v =
      .ok st')
    (g : Nat) (hB : 2378 ≤ g) (hC : 77 + price msg v st cold ≤ g) :
    SpecG .fusaka (At code msg 0 [] .empty g st ss .empty)
      (Halted false .empty (g - (77 + price msg v st cold)) st' (written msg v st ss)) := by
  g_step; g_step; g_step; g_step; g_step; g_step
  refine' Triple.seq (binaryG (byte := 0x1c) (op := .shr) ?xlt ?xop ?xdec ?xrun ?xgas) ?xnext
  case xlt => evm_code [code, codeNat, codeSize]
  case xop => evm_code [code, codeNat, codeSize]
  case xdec => rfl
  case xrun => exact instruction_of_stackOnlyStep rfl
  case xgas => evm_gas
  all_goals evm_tidy
  rw [hd, shr_cd]
  g_step; g_step; g_step; g_step; g_step
  g_step; g_step
  rw [hd, size_cd]
  g_step; g_step; g_step
  g_step; g_step
  rw [hd, load4_cd]
  g_step
  refine' Triple.seq (sstoreG (by decide) (by decide) ?slt ?sop hstatic hcold ?sstip ?sgas hset) ?snext
  case slt => evm_code [code, codeNat, codeSize]
  case sop => evm_code [code, codeNat, codeSize]
  case sstip => simp only [CALL_STIPEND]; omega
  case sgas => simp only [price, key0] at hC ⊢; omega
  refine' Triple.consequence (stopG ?tlt ?top) (fun _ h => h) ?tpost
  case tlt => evm_code [code, codeNat, codeSize]
  case top => evm_code [code, codeNat, codeSize]
  rintro e ⟨hr, h1, h2, h3, h4, h5, h6⟩
  exact ⟨hr, h1, h2, h3, by rw [h4]; simp only [price, key0]; omega, h5, h6⟩

set_option hygiene false in
/-- The 20 steps of the dispatch to SSTORE at pc 0x1e, 77 gas, over gas-monotone rules. -/
macro "w4_prefix" : tactic => `(tactic| (
  g_step; g_step; g_step; g_step; g_step; g_step
  refine' Triple.seq (binaryG (byte := 0x1c) (op := .shr) ?xlt ?xop ?xdec ?xrun ?xgas) ?xnext
  case xlt => evm_code [code, codeNat, codeSize]
  case xop => evm_code [code, codeNat, codeSize]
  case xdec => rfl
  case xrun => exact instruction_of_stackOnlyStep rfl
  case xgas => evm_gas
  all_goals evm_tidy
  rw [hd, shr_cd]
  g_step; g_step; g_step; g_step; g_step
  g_step; g_step
  rw [hd, size_cd]
  g_step; g_step; g_step
  g_step; g_step
  rw [hd, load4_cd]
  g_step))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **Below the sentry, set(v) is stuck.** With 77 to 2377 gas the dispatch reaches SSTORE with
at most 2300 left, where the step fails with any less gas too (EIP-2200). -/
theorem set_stuck (msg : Message .fusaka) (v : U256) (hv : msg.value = 0) (hd : msg.data = cd v)
    (st : TransactionState) (ss : Substate) (g : Nat) (h77 : 77 ≤ g) (hlow : g - 77 ≤ 2300) :
    HoareG .fusaka (At code msg 0 [] .empty g st ss .empty) Stuck := by
  w4_prefix
  exact sstore_low_stuck (by decide) (by evm_code [code, codeNat, codeSize])
    (by evm_code [code, codeNat, codeSize]) (by simp only [CALL_STIPEND]; omega)

/-- **The frame of set(v), exactly.** A run of the frame from pc 0 with g gas that ends with no
error had at least 2378 gas (the sentry's minimum plus the dispatch) and at least 77 + price,
and it ends stopped, with empty output, exactly g - (77 + price) gas left, the written state and
the written substate. -/
theorem frame_exact (msg : Message .fusaka) (v : U256) (hv : msg.value = 0) (hd : msg.data = cd v)
    (hstatic : msg.isStatic = false) (st : TransactionState) (ss : Substate) (cold : Bool)
    (hcold : decide (key0 ∉ ss.accessedStorageKeys.getD msg.currentTarget ∅) = cold)
    {st' : TransactionState}
    (hset : (st.recordStorageRead msg.currentTarget key0).setStorage msg.currentTarget key0 v =
      .ok st')
    (g : Nat) {bound : Nat} {runChild : MessageRunner .fusaka Nat bound} {evm s : Evm .fusaka Nat}
    (start : At code msg 0 [] .empty g st ss .empty evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    (hs : runFrame (step .fusaka) (step_decreases .fusaka) bound runChild evm within = .ok s)
    (hok : s.error = none) :
    2378 ≤ g ∧ 77 + price msg v st cold ≤ g ∧ s.running = false ∧ s.output = .empty ∧
      s.gas = g - (77 + price msg v st cold) ∧ s.state = st' ∧ s.substate = written msg v st ss := by
  obtain ⟨hC, hr, ho, hg, hst, hss⟩ := halted_of_specG (B := 2378) (cost := 77 + price msg v st cold)
    (fun g hB hC => set_spec msg v hv hd hstatic st ss cold hcold hset g hB hC) start within hs hok
  refine ⟨?_, hC, hr, ho, hg, hst, hss⟩
  refine Nat.le_of_not_lt fun hlt => ?_
  exact no_ok_stuck_at (set_stuck msg v hv hd st ss g (by simp only [price] at hC; omega) (by omega))
    start within hs hok

/-! ## The price of the write from the call's storage -/

/-- From Istanbul to before Glamsterdam, a cold SSTORE whose slot holds its original word o:
2200 for a no-op rewrite, 22100 for a fresh write of a zero slot, 5000 for a reset. -/
theorem cost_cold (o n : U256) :
    sstoreCost .fusaka o o n true = if o = n then 2200 else if o = 0 then 22100 else 5000 := by
  unfold sstoreCost sstoreResetCost sstoreReadCost
  simp only [show ¬ (Fork.fusaka ≥ Fork.glamsterdam) by decide, show Fork.fusaka ≥ Fork.istanbul by decide,
    show Fork.fusaka ≥ Fork.berlin by decide, ite_true, ite_false, true_and]
  simp only [COLD_STORAGE_ACCESS, STORAGE_SET, COLD_STORAGE_WRITE, WARM_ACCESS]
  by_cases h : o = n <;> simp [h] <;> split <;> rfl

/-- The required gas of the write path of set(v) from a slot holding o: the dispatch's 77 and the
SSTORE's admission, max 2301 price. -/
def required (o v : U256) : Nat := 77 + max 2301 (sstoreCost .fusaka o o v true)

/-- The charged gas of the write path: the dispatch's 77 and the SSTORE's price. -/
def charged (o v : U256) : Nat := 77 + sstoreCost .fusaka o o v true

theorem required_eq (o v : U256) :
    required o v = if o = v then 2378 else if o = 0 then 22177 else 5077 := by
  unfold required; rw [cost_cold]; split <;> (try split) <;> rfl

theorem charged_eq (o v : U256) :
    charged o v = if o = v then 2277 else if o = 0 then 22177 else 5077 := by
  unfold charged; rw [cost_cold]; split <;> (try split) <;> rfl

/-- **Required differs from charged** on the no-op rewrite: 2378 against 2277. -/
theorem required_ne_charged (o : U256) : required o o ≠ charged o o := by
  rw [required_eq, charged_eq]; simp

/-- Every path's required gas is at most 22177, against the coarse 22100 · (2 · 22) = 972400 the
checker with contexts states for w4. -/
theorem required_le (o v : U256) : required o v ≤ 22177 ∧ 22177 < 972400 := by
  rw [required_eq]; refine ⟨?_, by decide⟩; split <;> (try split) <;> decide

/-! ## The path's debits, step by step -/

/-- The 22 debits of the write path, in program order, from the bytes: the 20 dispatch steps,
SSTORE (admission max 2301 price, cost price) and STOP. -/
def debits (o v : U256) : List Verify.Gas.Path.Debit :=
  [⟨2, 2⟩, ⟨3, 3⟩, ⟨10, 10⟩, ⟨2, 2⟩, ⟨3, 3⟩, ⟨3, 3⟩, ⟨3, 3⟩, ⟨3, 3⟩, ⟨3, 3⟩, ⟨3, 3⟩, ⟨3, 3⟩,
    ⟨10, 10⟩, ⟨3, 3⟩, ⟨2, 2⟩, ⟨3, 3⟩, ⟨3, 3⟩, ⟨10, 10⟩, ⟨3, 3⟩, ⟨3, 3⟩, ⟨2, 2⟩,
    ⟨max 2301 (sstoreCost .fusaka o o v true), sstoreCost .fusaka o o v true⟩, ⟨0, 0⟩]

theorem required_debits (o v : U256) : Verify.Gas.Path.required (debits o v) = required o v := by
  simp only [debits, Verify.Gas.Path.required, required]; omega

theorem charged_debits (o v : U256) : Verify.Gas.Path.charged (debits o v) = charged o v := by
  simp only [debits, Verify.Gas.Path.charged, charged, List.map, List.sum_cons, List.sum_nil]; omega

/-! ## The call: Final.Target.runWith on solar's bytes -/

open SolidCore.Refinement.Evm.Wide SolidCore.Refinement.Evm.Symex

/-- The call of set(v) from the storage σ, with no value. -/
abbrev setCall (v : U256) (σ : List (Nat × Nat)) : Call := callAt setSel [v] σ

/-- Slot 0's word before the call: the original and the current word SSTORE prices from. -/
abbrev slot0 (σ : List (Nat × Nat)) : U256 := BitVec.ofNat 256 (slotValue σ 0)

/-- What set(v) shows on success: slot 0 holds v, every other slot its word before. -/
def setObs (v : U256) (σ : List (Nat × Nat)) : Observable :=
  { success := true, output := [], logs := [],
    storage := fun slot => if slot % 2 ^ 256 = 0 then v.toNat else slotValue σ slot }

/-- The message runWith sends with gas gas. -/
abbrev msgOf (gas : Nat) (v : U256) (σ : List (Nat × Nat)) : Message .fusaka :=
  Final.Target.messageWith gas code (setCall v σ)

theorem msg_value (gas : Nat) (v : U256) (σ : List (Nat × Nat)) : (msgOf gas v σ).value = 0 := rfl

theorem calldata_set (v : U256) (σ : List (Nat × Nat)) : (setCall v σ).calldata = cd v :=
  calldata_eq_cdOf_words setSel [v]

theorem msg_data (gas : Nat) (v : U256) (σ : List (Nat × Nat)) : (msgOf gas v σ).data = cd v :=
  calldata_set v σ

theorem hpre_set (gas : Nat) (v : U256) (σ : List (Nat × Nat)) :
    precompileAddress .fusaka (msgOf gas v σ) = none :=
  precompileAddress_message code (setCall v σ)

theorem getStorageOriginal_preState (c : Call) (a : Address) (k : Bytes32) :
    (Target.preState code c).getStorageOriginal a k = (Target.preState code c).getStorage a k := by
  simp [Target.preState, TransactionState.getStorageOriginal, TransactionState.getStorage,
    TransactionState.ofBlock, StorageMap.slot]

theorem storage_pre (gas : Nat) (v : U256) (σ : List (Nat × Nat)) :
    (Target.preState code (setCall v σ)).getStorage (msgOf gas v σ).currentTarget key0 = slot0 σ := by
  exact getStorage_preState_toBeBytes code (setCall v σ) (0 : U256)

theorem price_pre (gas : Nat) (v : U256) (σ : List (Nat × Nat)) :
    price (msgOf gas v σ) v (Target.preState code (setCall v σ)) true =
      sstoreCost .fusaka (slot0 σ) (slot0 σ) v true := by
  simp only [price, getStorageOriginal_preState, storage_pre]

theorem cold_pre (gas : Nat) (v : U256) (σ : List (Nat × Nat)) :
    decide (key0 ∉ Substate.empty.accessedStorageKeys.getD (msgOf gas v σ).currentTarget ∅) = true := by
  simp [Substate.empty]

theorem set_pre (gas : Nat) (v : U256) (σ : List (Nat × Nat)) :
    ((Target.preState code (setCall v σ)).recordStorageRead (msgOf gas v σ).currentTarget key0).setStorage
      (msgOf gas v σ).currentTarget key0 v =
    .ok (writeOf ((Target.preState code (setCall v σ)).recordStorageRead
      (Target.address selfAddress) key0) (Target.address selfAddress) key0 v) :=
  setStorage_ok key0 v (account_preState code (setCall v σ))

theorem start_at (msg : Message .fusaka) (hcode : msg.code = code) (st : TransactionState)
    (ss : Substate) : At code msg 0 [] .empty msg.gas st ss .empty (startFrame msg st ss msg.gas) :=
  ⟨by simp [startFrame, hcode], by simp [startFrame, hcode], rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

/-- **Below required, set(v) fails and changes nothing.** At any gas below the write path's
required gas, every result runWith gives on solar's bytes is a failure that keeps the storage and
logs nothing: a success would have needed at least 2378 gas and at least 77 + price. -/
theorem runWith_low (v : U256) (σ : List (Nat × Nat)) (gas : Nat)
    (hlt : gas < required (slot0 σ) v) (obs : Observable)
    (hrun : Final.Target.runWith gas code (setCall v σ) = some obs) :
    Shapes.Inert (setCall v σ) obs := by
  have hf : obs.success = false := by
    unfold Final.Target.runWith Final.Target.runMsg at hrun
    split at hrun
    · cases hrun
    rename_i evm hev hpm
    cases hrun
    by_cases hok : evm.error = none
    · exfalso
      obtain ⟨st', ss', runChild, within, hcases, -, hrf⟩ :=
        SolidCore.Refinement.Solar.AssembleLoop.processMessage_ok
          (hpre_set gas v σ) hpm hok
      obtain ⟨rfl, rfl⟩ := hcases (fun h => h.2 rfl)
      obtain ⟨hB, hC, -⟩ := frame_exact (msgOf gas v σ) v (msg_value gas v σ) (msg_data gas v σ) rfl
        _ _ true (cold_pre gas v σ) (set_pre gas v σ) gas (start_at _ rfl _ _) within hrf hok
      rw [price_pre] at hC
      unfold required at hlt
      omega
    · simp [Option.ne_none_iff_isSome.mp hok]
  exact ⟨hf, Final.Target.runWith_failure hrun hf⟩

/-- **From required on, set(v) gives its result.** At any gas from the write path's required gas
on, runWith on solar's bytes gives setObs: success, slot 0 written, nothing else changed. -/
theorem runWith_high (v : U256) (σ : List (Nat × Nat)) (gas : Nat)
    (hreq : required (slot0 σ) v ≤ gas) :
    Final.Target.runWith gas code (setCall v σ) = some (setObs v σ) := by
  have hB : 2378 ≤ gas := by unfold required at hreq; omega
  have hC : 77 + price (msgOf gas v σ) v (Target.preState code (setCall v σ)) true ≤ gas := by
    rw [price_pre]; unfold required at hreq; omega
  obtain ⟨evm, after, hpm, ⟨-, herr, hout, -, hst, hss⟩, he, ho, hs, hst'⟩ :=
    processMessage_ok_of_spec (message := msgOf gas v σ) rfl (msg_value gas v σ)
      (hpre_set gas v σ)
      (SpecG.toSpec (set_spec (msgOf gas v σ) v (msg_value gas v σ) (msg_data gas v σ) rfl _ _ true
        (cold_pre gas v σ) (set_pre gas v σ) gas hB hC))
  have hE : evm.1.error = none := by rw [he, herr]; rfl
  unfold Final.Target.runWith Final.Target.runMsg
  rw [hpm]
  simp only [hE, Option.isNone_none, ite_true, Option.some.injEq]
  unfold setObs
  congr 1
  · rw [ho, hout]; decide +kernel
  · rw [hs, hss]; rfl
  · funext slot
    rw [hst' (by rw [herr]; rfl), hst, getStorage_writeOf_of, getStorage_recordStorageRead]
    by_cases hk : slot % 2 ^ 256 = 0
    · have : Target.storageKey slot = key0 := (storageKey_eq_toBeBytes slot 0).mpr (by simpa using hk)
      rw [if_pos hk]
      simp [this]
    · have : Target.storageKey slot ≠ key0 := fun e =>
        hk (by simpa using (storageKey_eq_toBeBytes slot 0).mp e)
      rw [if_neg hk]
      simp only [this, and_false, ite_false]
      exact getStorage_preState code (setCall v σ) slot

/-- **The bytes' gas, exactly.** At any gas from required on, the message's frame ends with no
error and exactly gas - charged left: the charged gas, not the required gas, is what it costs. -/
theorem processMessage_exact (v : U256) (σ : List (Nat × Nat)) (gas : Nat)
    (hreq : required (slot0 σ) v ≤ gas) :
    ∃ evm, processMessage (Meter := Nat) .fusaka (msgOf gas v σ) (Target.preState code (setCall v σ))
        Substate.empty = .ok evm ∧ evm.1.error = none ∧ evm.1.gas = gas - charged (slot0 σ) v := by
  have hB : 2378 ≤ gas := by unfold required at hreq; omega
  have hC : 77 + price (msgOf gas v σ) v (Target.preState code (setCall v σ)) true ≤ gas := by
    rw [price_pre]; unfold required at hreq; omega
  obtain ⟨evm, after, hpm, ⟨-, herr, -, -, -, -⟩, he, -⟩ :=
    processMessage_ok_of_spec (message := msgOf gas v σ) rfl (msg_value gas v σ)
      (hpre_set gas v σ)
      (SpecG.toSpec (set_spec (msgOf gas v σ) v (msg_value gas v σ) (msg_data gas v σ) rfl _ _ true
        (cold_pre gas v σ) (set_pre gas v σ) gas hB hC))
  have hE : evm.1.error = none := by rw [he, herr]; rfl
  obtain ⟨st', ss', runChild, within, hcases, -, hrf⟩ :=
    SolidCore.Refinement.Solar.AssembleLoop.processMessage_ok
      (hpre_set gas v σ) hpm hE
  obtain ⟨rfl, rfl⟩ := hcases (fun h => h.2 rfl)
  obtain ⟨-, -, -, -, hg, -⟩ := frame_exact (msgOf gas v σ) v (msg_value gas v σ) (msg_data gas v σ) rfl
    _ _ true (cold_pre gas v σ) (set_pre gas v σ) gas (start_at _ rfl _ _) within hrf hE
  refine ⟨evm, hpm, hE, ?_⟩
  rw [hg, price_pre]; rfl

/-- **The out-of-gas boundary is required, not charged**, on the no-op rewrite (v = slot 0's
word): with charged = 2277 gas the call fails; from 2378 on it succeeds with 101 left over. -/
theorem noop_boundary (σ : List (Nat × Nat)) :
    (∀ obs, Final.Target.runWith 2277 code (setCall (slot0 σ) σ) = some obs → obs.success = false) ∧
      Final.Target.runWith 2378 code (setCall (slot0 σ) σ) = some (setObs (slot0 σ) σ) := by
  refine ⟨fun obs h => (runWith_low _ σ 2277 (by rw [required_eq]; simp) obs h).1,
    runWith_high _ σ 2378 (by rw [required_eq]; simp)⟩

/-! ## The published statement's resources, from the exact gas -/

/-- **Resources at a tighter bound.** When the published resources hold at G0 at most gasLimit,
and from G on the bytecode's run is its run at gasLimit, resources hold at G. -/
theorem resources_of_exact {S : SolidCore.Refinement.Sem} {p : S.Prog} {c : ByteArray}
    {Valid : Call → Prop} {G G0 : Call → Nat}
    (old : Shapes.Resources S p c Valid G0) (hold : ∀ call, Valid call → G0 call ≤ gasLimit)
    (hG : ∀ call, Valid call → G call < 2 ^ 64)
    (exact : ∀ call, Valid call → ∀ gas, G call ≤ gas →
      Final.Target.runWith gas c call = Final.Target.runWith gasLimit c call) :
    Shapes.Resources S p c Valid G := fun call hv =>
  ⟨hG call hv, fun gas h1 _ => (exact call hv gas h1).trans
    ((old call hv).2 gasLimit (hold call hv) (by decide))⟩

/-- The calls of set(v), from any storage. -/
def SetCalls (call : Call) : Prop := ∃ v σ, call = setCall v σ

/-- The write path's required gas, read from the call: slot 0's word and the argument word. -/
def G (call : Call) : Nat :=
  required (BitVec.ofNat 256 (slotValue call.storage 0)) (loadWord call.calldata 4 32)

theorem G_setCall (v : U256) (σ : List (Nat × Nat)) : G (setCall v σ) = required (slot0 σ) v := by
  simp only [G, calldata_set, load4_cd]
  rfl

/-- **Resources of w4 at the exact required gas.** Any published resources for set's calls at a
bound up to gasLimit (972400 today) give resources at G, the write path's required gas: 2378,
22177 or 5077 by slot 0's word and v. -/
theorem resources (S : SolidCore.Refinement.Sem) (p : S.Prog) (G0 : Call → Nat)
    (old : Shapes.Resources S p code SetCalls G0) (hold : ∀ call, SetCalls call → G0 call ≤ gasLimit) :
    Shapes.Resources S p code SetCalls G := by
  refine resources_of_exact old hold (fun call ⟨v, σ, e⟩ => ?_) (fun call ⟨v, σ, e⟩ gas h => ?_)
  · subst e; rw [G_setCall]; exact Nat.lt_of_le_of_lt (required_le _ v).1 (by decide)
  · subst e
    rw [G_setCall] at h
    rw [runWith_high v σ gas h,
      runWith_high v σ gasLimit (Nat.le_trans (required_le _ v).1 (by decide))]

#print axioms set_spec
#print axioms set_stuck
#print axioms frame_exact
#print axioms cost_cold
#print axioms required_eq
#print axioms charged_eq
#print axioms required_ne_charged
#print axioms required_le
#print axioms required_debits
#print axioms charged_debits
#print axioms runWith_low
#print axioms runWith_high
#print axioms processMessage_exact
#print axioms noop_boundary
#print axioms resources_of_exact
#print axioms resources

end Verify.Gas.Path.W4
