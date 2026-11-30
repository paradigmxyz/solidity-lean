import Verify.Gas.Path.W4Value
import EthLib.Execution.Proofs.Evm.Logic.Fault

/-! # Non-vacuity companions of the w4 path theorems

Each <theorem>_nonvacuous exhibits concrete values for every binder of <theorem> that satisfy all
of its hypotheses, together with the per-call fit (the gas below 2 ^ 64), so the theorem is never
true only because its hypotheses cannot hold:

* resources: Final.ethLibWith gasLimit (the bytes' own run at gasLimit), the bytes and the bound
  22177 meet old and hold; set(0) from the empty storage is a call of SetCalls whose G is 2378.
* resources_of_exact: the same semantics, the calls of set, G and the bound 22177 meet old, hold,
  hG and exact; set(0) from the empty storage is valid.
* runWith_high: set(1) from the empty storage (a fresh write) at 22177 gas, its required gas.
* processMessage_exact: set(0) from the empty storage (a no-op rewrite) at 2378 gas.
* frame_value and runWith_value: set(0) with value 1 at 20 gas, the value path's required gas.
* runWith_low: set(0) from the empty storage at 2377 gas, one below its required gas, with the
  observable runWith returns there (runWith_short: the failure that keeps the storage). -/

namespace Verify.Gas.Path.W4
open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.State
open SolidCore.Refinement SolidCore.Refinement.Evm
open EthLib.Execution.Evm.Logic SolidCore.Refinement.Evm.Logic GasCosts

set_option autoImplicit false

/-- The bytes' own run at gasLimit, as a semantics. -/
abbrev bytesSem : Sem := Final.ethLibWith gasLimit

/-- From G on, every set call runs as it does at gasLimit. -/
theorem exact_setCalls (call : Call) (h : SetCalls call) (gas : Nat) (hg : G call ≤ gas) :
    Final.Target.runWith gas code call = Final.Target.runWith gasLimit code call := by
  obtain ⟨v, σ, rfl⟩ := h
  rw [G_setCall] at hg
  rw [runWith_high v σ gas hg, runWith_high v σ gasLimit (Nat.le_trans (required_le _ _).1 (by decide))]

/-- The bytes' own run meets Resources at the bound 22177 on set's calls. -/
theorem bytes_resources : Shapes.Resources bytesSem code code SetCalls (fun _ => 22177) := by
  intro call h
  refine ⟨(by decide : (22177 : Nat) < 2 ^ 64), fun gas h1 _ => ?_⟩
  obtain ⟨v, σ, rfl⟩ := h
  exact exact_setCalls _ ⟨v, σ, rfl⟩ gas (by rw [G_setCall]; exact Nat.le_trans (required_le _ _).1 h1)

theorem setCall_zero_G : G (setCall (BitVec.ofNat 256 0) []) = 2378 := by
  rw [G_setCall]; decide +kernel

/-- **resources is not vacuous.** -/
theorem resources_nonvacuous :
    ∃ (S : Sem) (p : S.Prog) (G0 : Call → Nat),
      Shapes.Resources S p code SetCalls G0 ∧ (∀ call, SetCalls call → G0 call ≤ gasLimit) ∧
      ∃ call, SetCalls call ∧ G0 call < 2 ^ 64 ∧ G call < 2 ^ 64 ∧ G call = 2378 :=
  ⟨bytesSem, code, fun _ => 22177, bytes_resources, fun _ _ => (by decide : (22177 : Nat) ≤ gasLimit),
    setCall (BitVec.ofNat 256 0) [], ⟨_, _, rfl⟩, by decide, by rw [setCall_zero_G]; decide,
    setCall_zero_G⟩

/-- **resources_of_exact is not vacuous.** -/
theorem resources_of_exact_nonvacuous :
    ∃ (S : Sem) (p : S.Prog) (c : ByteArray) (Valid : Call → Prop) (G' G0 : Call → Nat),
      Shapes.Resources S p c Valid G0 ∧ (∀ call, Valid call → G0 call ≤ gasLimit) ∧
      (∀ call, Valid call → G' call < 2 ^ 64) ∧
      (∀ call, Valid call → ∀ gas, G' call ≤ gas →
        Final.Target.runWith gas c call = Final.Target.runWith gasLimit c call) ∧
      ∃ call, Valid call ∧ G' call = 2378 :=
  ⟨bytesSem, code, code, SetCalls, G, fun _ => 22177, bytes_resources, fun _ _ => (by decide : (22177 : Nat) ≤ gasLimit),
    fun call h => by
      obtain ⟨v, σ, rfl⟩ := h
      rw [G_setCall]; exact Nat.lt_of_le_of_lt (required_le _ _).1 (by decide),
    exact_setCalls, setCall (BitVec.ofNat 256 0) [], ⟨_, _, rfl⟩, setCall_zero_G⟩

/-- **runWith_high is not vacuous**: set(1) from the empty storage, a fresh write, at 22177. -/
theorem runWith_high_nonvacuous :
    ∃ (v : U256) (σ : List (Nat × Nat)) (gas : Nat),
      required (slot0 σ) v ≤ gas ∧ gas < 2 ^ 64 ∧ gas = 22177 ∧ required (slot0 σ) v = gas :=
  ⟨BitVec.ofNat 256 1, [], 22177, by decide +kernel, by decide, rfl, by decide +kernel⟩

/-- **processMessage_exact is not vacuous**: set(0) from the empty storage, a no-op rewrite, at
2378, where it charges 2277. -/
theorem processMessage_exact_nonvacuous :
    ∃ (v : U256) (σ : List (Nat × Nat)) (gas : Nat),
      required (slot0 σ) v ≤ gas ∧ gas < 2 ^ 64 ∧ gas = 2378 ∧ charged (slot0 σ) v = 2277 :=
  ⟨BitVec.ofNat 256 0, [], 2378, by decide +kernel, by decide, rfl, by decide +kernel⟩

/-- set(0) with value 1 from the empty storage. -/
abbrev valueCall : Call := { calldata := Abi.calldata setSel [0], callvalue := 1, storage := [] }

/-- **frame_value is not vacuous**: the message runWith sends for set(0) with value 1, from its
pre-state, at 20 gas. -/
theorem frame_value_nonvacuous :
    ∃ (msg : Message .fusaka) (st : TransactionState) (ss : Substate) (g : Nat),
      msg.value ≠ 0 ∧ valueRequired ≤ g ∧ g < 2 ^ 64 ∧ g = 20 :=
  ⟨Final.Target.messageWith 20 code valueCall, Target.preState code valueCall, Substate.empty, 20,
    by decide, by decide, by decide, rfl⟩

/-- **runWith_value is not vacuous**: set(0) with value 1 from the empty storage at 20 gas. -/
theorem runWith_value_nonvacuous :
    ∃ (cd : ByteArray) (v : Nat) (σ : List (Nat × Nat)) (gas : Nat),
      v ≠ 0 ∧ v < 2 ^ 256 ∧ valueRequired ≤ gas ∧ gas < 2 ^ 64 ∧ gas = 20 :=
  ⟨Abi.calldata setSel [0], 1, [], 20, by decide, by decide, by decide, by decide, rfl⟩

/-- The unsatisfiable variant the controls substitute: no gas is at least 2 ^ 256 and below
2 ^ 64. -/
theorem no_gas_from_2_256_below_2_64 : ¬ ∃ gas : Nat, 2 ^ 256 ≤ gas ∧ gas < 2 ^ 64 := by
  rintro ⟨gas, h1, h2⟩
  have : (2 : Nat) ^ 64 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
  omega

#print axioms exact_setCalls
#print axioms bytes_resources
#print axioms resources_nonvacuous
#print axioms resources_of_exact_nonvacuous
#print axioms runWith_high_nonvacuous
#print axioms processMessage_exact_nonvacuous
#print axioms frame_value_nonvacuous
#print axioms runWith_value_nonvacuous
#print axioms no_gas_from_2_256_below_2_64

/-! ## Below the sentry: the run ends out of gas, and runWith returns its result -/

macro "s_step" : tactic => `(tactic| first
  | (refine' Triple.seq (push0 (by decide) ?lt ?op ?gas ?room) ?next
     case lt => evm_code [code, codeNat, codeSize]
     case op => evm_code [code, codeNat, codeSize]
     case gas => evm_gas
     case room => evm_room
     all_goals evm_tidy)
  | evm_step [code, codeNat, codeSize])

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **set(v) short of the sentry**: with 77 to 2377 gas the dispatch runs to SSTORE with at most
2300 left, where the step fails out of gas (EIP-2200) and the frame halts with that error, no
output, no gas and the state and substate it started with. -/
theorem frame_short (msg : Message .fusaka) (v : U256) (hv : msg.value = 0) (hd : msg.data = cd v)
    (st : TransactionState) (ss : Substate) (g : Nat) (h77 : 77 ≤ g) (hlow : g ≤ 2377) :
    Spec .fusaka (At code msg 0 [] .empty g st ss .empty) (Faulted .outOfGas st ss) := by
  s_step; s_step; s_step; s_step; s_step; s_step
  refine' Triple.seq (binary (byte := 0x1c) (op := .shr) ?xlt ?xop ?xdec ?xrun ?xgas) ?xnext
  case xlt => evm_code [code, codeNat, codeSize]
  case xop => evm_code [code, codeNat, codeSize]
  case xdec => rfl
  case xrun => exact instruction_of_stackOnlyStep rfl
  case xgas => evm_gas
  all_goals evm_tidy
  rw [hd, shr_cd]
  s_step; s_step; s_step; s_step; s_step
  s_step; s_step
  rw [hd, size_cd]
  s_step; s_step; s_step
  s_step; s_step
  rw [hd, load4_cd]
  s_step
  refine At.fault (e := .outOfGas) rfl fun evm hat => ?_
  obtain ⟨hcode, -, -, hpc, hst, -, hg, -, -, -, -, -, -⟩ := hat
  have hlt : evm.pc < evm.code.size := by
    rw [hpc, hcode]; evm_code [code, codeNat, codeSize]
  have hbyte : evm.code[evm.pc] = 0x55 := by
    simp only [hpc, hcode]; evm_code [code, codeNat, codeSize]
  rw [step_of_instruction hlt
    (by rw [hbyte]; exact ofByte_of_decode (op := .sstore) rfl (Fork.frontier_le _))
    instruction_sstore]
  rw [sstoreStep_of_gasLeft_le (by decide) hst
    (by simp only [GasMeter.gasLeft, CALL_STIPEND]; omega) (.inl (by decide))]
  rfl

/-- **runWith short of the sentry**: from 77 to 2377 gas, runWith on solar's bytes returns the
failure that keeps the storage and logs nothing. -/
theorem runWith_short (v : U256) (σ : List (Nat × Nat)) (gas : Nat) (h77 : 77 ≤ gas)
    (hlow : gas ≤ 2377) :
    Final.Target.runWith gas code (setCall v σ) = some (Abi.rejected σ) := by
  obtain ⟨evm, after, hpm, ⟨-, herr, hout, -⟩, he, ho, -⟩ :=
    Logic.processMessage_ok_of_spec (message := msgOf gas v σ) rfl (msg_value gas v σ)
      (hpre_set gas v σ)
      (frame_short (msgOf gas v σ) v (msg_value gas v σ) (msg_data gas v σ) _ _ gas h77 hlow)
  unfold Final.Target.runWith Final.Target.runMsg
  rw [hpm]
  simp [he.trans herr, ho.trans hout, Abi.rejected]
  rfl

/-- **runWith_low is not vacuous**: set(0) from the empty storage at 2377 gas, one below its
required 2378, where runWith returns the failure that keeps the empty storage. -/
theorem runWith_low_nonvacuous :
    ∃ (v : U256) (σ : List (Nat × Nat)) (gas : Nat) (obs : Observable),
      gas < required (slot0 σ) v ∧ Final.Target.runWith gas code (setCall v σ) = some obs ∧
      gas < 2 ^ 64 ∧ gas = 2377 ∧ obs = Abi.rejected σ :=
  ⟨BitVec.ofNat 256 0, [], 2377, Abi.rejected [], by decide +kernel,
    runWith_short _ [] 2377 (by decide) (by decide), by decide, rfl, rfl⟩

#print axioms frame_short
#print axioms runWith_short
#print axioms runWith_low_nonvacuous

end Verify.Gas.Path.W4
