import Verify.Gas.Loop.Test.Bump
import Verify.Gas.Loop.Test.BumpGen
import Verify.Gas.Loop.Test.BumpFinal
import Verify.Gas.Loop.Test.Tree
import Verify.Gas.Loop.Family
import Verify.Gas.Loop.Test.NonvacuousCheck
import Verify.Gas.Loop.Test.Refusals

/-!
# Non-vacuity companions of the per-call gas theorems

Every headline theorem of `Verify/Gas/Loop` and of its bump tests has a companion,
`<theorem>_nonvacuous`, of type `∃ <its binders>, <its hypotheses> ∧ ∃ call, <its valid calls>`: one
concrete instance satisfying every hypothesis, each premise binder and the valid-call predicate,
with the per-call fit `callGas < 2 ^ 64` where the theorem has one. The instances are bump's, on the
Counter export this repository tracks: the calls `bump(0)` and `bump(13042098468400)`, the largest whose
gas `13042098468400 * 1414400 + 3536012` is below `2 ^ 64`; the K-tier premise `K ≤ 13042098468400` at
`K = 13042098468400`.

Controls: `not_fits_of_exit` (an exit gas at or above `2 ^ 64` leaves no call in `Fits`, so a copy of
`bump_per_call` with that exit has no companion: `bump_per_call_exit_unsat`); `Bump.not_fits_succ` (one
more iteration than the largest does not fit).
-/

-- A companion binds every data binder of its theorem, also those no hypothesis mentions.
set_option linter.unusedVariables false

open SolarTV SolarTV.Machine SolidCore.Refinement SolidCore.Refinement.Generic
open Verify.Gas.FixedFuel Verify.LoopSource.Interface
open Verify.LoopSource.Equiv.CounterGas (BumpCallBounded bounded_sub)
open Contracts.VerifyCounter.Source Verify.LoopSource.MirLink

namespace Verify.Gas.Loop

/-- An exit gas at or above `2 ^ 64` leaves no call in `Fits`. -/
theorem not_fits_of_exit {V : Nat → Call → Prop} {iters : Call → Nat} {pi ex : Nat}
    (h : 2 ^ 64 ≤ ex) (call : Call) : ¬Fits V iters pi ex call := fun hf => by
  have := hf.2; unfold callGas at this; omega

/-- The call of selector `sel` with one word `a`, no value, empty storage, fits the tier of its word. -/
theorem tier1_fits {sel a pi ex : Nat} (hs : sel < 2 ^ 32) (ha : a < 2 ^ 256)
    (hg : callGas pi ex a < 2 ^ 64) :
    Fits (Tier1 sel) iters1 pi ex
      { calldata := SolidCore.Refinement.Abi.calldata sel [a], callvalue := 0, storage := [] } := by
  refine ⟨?_, ?_⟩ <;> rw [iters1_call hs ha []]
  · exact ⟨[], a, ha, Nat.le_refl a, rfl⟩
  · exact hg

end Verify.Gas.Loop

namespace Verify.Gas.Loop.Test.Bump

theorem gas_kmax_lit : Loop.callGas perIter exit 13042098468400 < 2 ^ 64 := fits_max

theorem gas_zero_lit : Loop.callGas perIter exit 0 < 2 ^ 64 := by unfold Loop.callGas; decide

theorem fits_call {a : Nat} (ha : a < 2 ^ 256) (hg : Loop.callGas perIter exit a < 2 ^ 64) :
    Loop.Fits BumpCallBounded iters perIter exit (bumpCall [] a) := by
  refine ⟨?_, ?_⟩ <;> rw [iters_bumpCall [] ha]
  · exact ⟨[], a, Nat.le_refl a, ha, rfl⟩
  · exact hg

/-- `bump(0)` is a valid call at its own gas. -/
theorem fits_zero : Loop.Fits BumpCallBounded iters perIter exit (bumpCall [] 0) :=
  fits_call (by decide) gas_zero_lit

/-- `bump(13042098468400)` is a valid call at its own gas. -/
theorem fits_kmax : Loop.Fits BumpCallBounded iters perIter exit (bumpCall [] 13042098468400) :=
  fits_call (by decide) gas_kmax_lit

/-- `bump(13042098468400)`'s own gas is below `2 ^ 64`. -/
theorem gas_kmax : Loop.callGas perIter exit (iters (bumpCall [] 13042098468400)) < 2 ^ 64 :=
  fits_kmax.2

theorem valid_kmax :
    Gen.Counter.Valid (iters (bumpCall [] 13042098468400)) (bumpCall [] 13042098468400) := by
  rw [iters_bumpCall [] (by decide)]
  exact ⟨[], _, by decide, Nat.le_refl _, rfl⟩

/-- **Companion of `bump_per_call`**: `bump(13042098468400)` is in its valid calls, at its own gas. -/
theorem bump_per_call_nonvacuous :
    ∃ call, Loop.Fits BumpCallBounded iters perIter exit call ∧
      Loop.callGas perIter exit (iters call) < 2 ^ 64 :=
  ⟨_, fits_kmax, gas_kmax⟩

/-- **Companion of `resources_evmir_per_call`.** -/
theorem resources_evmir_per_call_nonvacuous :
    ∃ call, (Gen.Counter.Valid (iters call) call ∧ Loop.callGas perIter exit (iters call) < 2 ^ 64) ∧
      Loop.callGas perIter exit (iters call) < 2 ^ 64 :=
  ⟨_, ⟨valid_kmax, gas_kmax⟩, gas_kmax⟩

/-- **Companion of `bump_past`**: `bump(2 ^ 256 - 1)` is past the fit. -/
theorem bump_past_nonvacuous :
    ∃ c, contract? = .ok c ∧ ∃ call, Loop.Past BumpCallBounded iters perIter exit call := by
  obtain ⟨c, hc, -⟩ := Gen.CounterJoin.counter_join_generated (K := 0) (by decide)
  exact ⟨c, hc, _, past_max []⟩

/-- **The control**: with an exit gas of `2 ^ 64`, no call fits, so a copy of `bump_per_call` with that
exit has no companion. -/
theorem bump_per_call_exit_unsat :
    ¬∃ call, Loop.Fits BumpCallBounded iters perIter (2 ^ 64) call ∧
      Loop.callGas perIter (2 ^ 64) (iters call) < 2 ^ 64 :=
  fun ⟨call, hf, _⟩ => Loop.not_fits_of_exit (Nat.le_refl _) call hf

end Verify.Gas.Loop.Test.Bump

open Verify.Gas.Loop.Test

/-- **Companion of `Gen.CounterJoin.counter_join_generated`**: its premise at `K = 13042098468400`, with a
call of that tier and the tier's gas below `2 ^ 64`. -/
theorem Verify.Gas.FixedFuel.Gen.CounterJoin.counter_join_generated_nonvacuous :
    ∃ K : Nat, K ≤ Verify.LoopSource.Equiv.CounterResources.Kmax ∧
      ∃ call, BumpCallBounded K call ∧ K * 1414400 + 3536012 < 2 ^ 64 :=
  ⟨13042098468400, by decide, bumpCall [] 13042098468400,
    ⟨[], _, Nat.le_refl _, by decide, rfl⟩, by decide⟩

/-- **Companion of `Gen.Counter.resources_evmir`**: its premise at `K = Kmax`. -/
theorem Verify.Gas.FixedFuel.Gen.Counter.resources_evmir_nonvacuous :
    ∃ K : Nat, K ≤ Verify.Gas.FixedFuel.Gen.Counter.Kmax ∧
      ∃ call, Verify.Gas.FixedFuel.Gen.Counter.Valid K call ∧ K * 1414400 + 3536012 < 2 ^ 64 :=
  ⟨13042098468400, by decide, bumpCall [] 13042098468400,
    ⟨[], _, by decide, Nat.le_refl _, rfl⟩, by decide⟩

/-- **Companion of `BumpGen.resources`** (loop_gas.py's generated module). -/
theorem Verify.Gas.Loop.Test.BumpGen.resources_nonvacuous :
    ∃ call, BumpGen.Valid call ∧ Verify.Gas.Loop.callGas 1414400 3536012 (BumpGen.iters call) < 2 ^ 64 := by
  have hg : Verify.Gas.Loop.callGas 1414400 3536012 13042098468400 < 2 ^ 64 := Bump.gas_kmax_lit
  refine ⟨BumpGen.callOf [] 13042098468400, BumpGen.covers [] (by decide) hg, ?_⟩
  rw [BumpGen.iters_eq [] (by decide)]; exact hg

/-- **Companion of `BumpFinal.single`** (the single mode's per-call statement). -/
theorem Verify.Gas.Loop.Test.BumpFinal.single_nonvacuous :
    ∃ call, Verify.Gas.Loop.Fits BumpCallBounded
        (fun call => (SolarTV.Machine.calldataWord call (BitVec.ofNat 256 4)).toNat) 1414400 3536012 call ∧
      Verify.Gas.Loop.callGas 1414400 3536012
        ((fun call => (SolarTV.Machine.calldataWord call (BitVec.ofNat 256 4)).toNat) call) < 2 ^ 64 :=
  Bump.bump_per_call_nonvacuous

/-- The expected mode's part: the call of selector 0xb20eb4c4 on `13042098468400`, in its tier, fits. -/
theorem Verify.Gas.Loop.Test.BumpFinal.expected_witness :
    ∃ call, Verify.Gas.Loop.Fits (Verify.Gas.Loop.Tier1 2987308228) Verify.Gas.Loop.iters1 1414400 3536012 call ∧
      Verify.Gas.Loop.callGas 1414400 3536012 (Verify.Gas.Loop.iters1 call) < 2 ^ 64 := by
  have h := Verify.Gas.Loop.tier1_fits (sel := 2987308228) (by decide) (by decide) Bump.gas_kmax_lit
  exact ⟨_, h, h.2⟩

/-- **Companion of `BumpFinal.expected_certified`**. -/
theorem Verify.Gas.Loop.Test.BumpFinal.expected_certified_nonvacuous :
    ∃ call, Verify.Gas.Loop.Fits (Verify.Gas.Loop.Tier1 2987308228) Verify.Gas.Loop.iters1 1414400 3536012 call ∧
      Verify.Gas.Loop.callGas 1414400 3536012 (Verify.Gas.Loop.iters1 call) < 2 ^ 64 :=
  BumpFinal.expected_witness

/-- **Companion of `BumpFinal.expected_part`**. -/
theorem Verify.Gas.Loop.Test.BumpFinal.expected_part_nonvacuous :
    ∃ call, Verify.Gas.Loop.Fits (Verify.Gas.Loop.Tier1 2987308228) Verify.Gas.Loop.iters1 1414400 3536012 call ∧
      Verify.Gas.Loop.callGas 1414400 3536012 (Verify.Gas.Loop.iters1 call) < 2 ^ 64 :=
  BumpFinal.expected_witness

/-- **Companion of `Test.Tree.resources_tree`**. -/
theorem Verify.Gas.Loop.Test.Tree.resources_tree_nonvacuous :
    ∃ call, (Gen.Counter.Valid (Bump.iters call) call ∧
      Verify.Gas.Loop.callGas 1414400 3536012 (Bump.iters call) < 2 ^ 64) :=
  ⟨_, Bump.valid_kmax, Bump.gas_kmax⟩

namespace Verify.Gas.Loop

/-- **Companion of `fits_iff`.** -/
theorem fits_iff_nonvacuous :
    ∃ perIter exit n : Nat, 0 < perIter ∧ exit < 2 ^ 64 ∧ callGas perIter exit n < 2 ^ 64 :=
  ⟨1414400, 3536012, 13042098468400, by decide, by decide, Test.Bump.gas_kmax_lit⟩

/-- **Companion of `resources_per_call`.** -/
theorem resources_per_call_nonvacuous :
    ∃ (S : SolarTV.Sem) (ps : S.Prog) (p : SolidCore.Refinement.Solar.Assemble.Program) (code : ByteArray)
      (c : SolidCore.Refinement.Solar.Assemble.Cert) (mx : List Nat) (Valid : Call → Prop)
      (L : LoopRecord) (E B X : Nat) (iters : Call → Nat) (o : SolarTV.Machine.Oracle),
      SolidCore.Refinement.Solar.AssembleLoop.checkL p code c mx = true ∧
      (c.env = true → SolidCore.Refinement.Solar.Assemble.OracleOk o) ∧
      (c.reads = true → SolidCore.Refinement.Solar.Assemble.EnvOk o) ∧
      (∀ call, Valid call → ∃ obs, S.run ps call = some obs) ∧
      SolarTV.Stage S (SolarTV.evmirSem o) ps p Valid ∧
      (∀ call, Valid call → Loops (SolarTV.EVM.Program.block o call p)
        (0, [], SolarTV.Machine.State.initial call) L E B X (iters call)) ∧
      (∀ call, Valid call → callGas (perIterGas c B) (exitGas c E X) (iters call) < 2 ^ 64) ∧
      ∃ call, Valid call := by
  refine ⟨SolarTV.evmirSem Shapes.oracle, SolarTV.Export.Counter.evm7, SolarTV.Export.Counter.evm7,
    Gen.Counter.code, Gen.Counter.cert, Gen.Counter.maxs,
    fun call => Gen.Counter.Valid (Test.Bump.iters call) call ∧
      callGas 1414400 3536012 (Test.Bump.iters call) < 2 ^ 64,
    Gen.Counter.record, 2, 2, 3, Test.Bump.iters, Shapes.oracle, Gen.Counter.check_ok,
    fun _ => Shapes.oracle_ok.1, fun _ => Shapes.oracle_ok.2,
    total_per_call (iters := Test.Bump.iters) fun call hv => Gen.Counter.loops Shapes.oracle _ call hv.1,
    Stage.refl _ _ _, fun call hv => Gen.Counter.loops Shapes.oracle _ call hv.1,
    fun call hv => by rw [Test.Bump.per_iter, Test.Bump.exit_eq]; exact hv.2,
    _, Test.Bump.valid_kmax, Test.Bump.gas_kmax⟩

/-- **Companion of `certified_per_call`.** -/
theorem certified_per_call_nonvacuous :
    ∃ (S : SolarTV.Sem) (ps : S.Prog) (code : ByteArray) (V : Nat → Call → Prop)
      (Allowed Post : Call → Observable → Prop) (iters : Call → Nat) (perIter exit : Nat),
      (∀ K, callGas perIter exit K < 2 ^ 64 →
        Shapes.Certified S ps code (V K) Allowed Post (fun _ => callGas perIter exit K)) ∧
      (∀ K call, V K call → V (iters call) call) ∧ (∀ K call, V K call → iters call ≤ K) ∧
      exit < 2 ^ 64 ∧ ∃ call, Fits V iters perIter exit call := by
  obtain ⟨c, hc, -⟩ := Gen.CounterJoin.counter_join_generated (K := 0) (by decide)
  refine ⟨stmtSem, c, SolarTV.Milestone.X.code, BumpCallBounded, fun _ _ => True, BumpPost,
    Test.Bump.iters, 1414400, 3536012, fun K hK => ?_, fun _ _ hv => Test.Bump.own hv,
    fun _ _ hv => Test.Bump.le hv, by decide, _, Test.Bump.fits_kmax⟩
  obtain ⟨c', hc', h⟩ := Gen.CounterJoin.counter_join_generated (K := K) (Test.Bump.tier_le hK)
  rw [hc] at hc'
  cases hc'
  exact h

/-- **Companion of `equiv_past`.** -/
theorem equiv_past_nonvacuous :
    ∃ (S : SolarTV.Sem) (ps : S.Prog) (code : ByteArray) (W : Call → Prop) (V : Nat → Call → Prop)
      (iters : Call → Nat) (perIter exit : Nat),
      Shapes.Equiv S ps code W ∧ (∀ call, V (iters call) call → W call) ∧
      ∃ call, Past V iters perIter exit call := by
  obtain ⟨c, hc, -⟩ := Gen.CounterJoin.counter_join_generated (K := 0) (by decide)
  exact ⟨stmtSem, c, SolarTV.Milestone.X.code, BumpCall, BumpCallBounded, Test.Bump.iters, 1414400,
    3536012, Verify.LoopSource.Equiv.CounterClosed.counter_equiv_closed hc, fun _ hv => bounded_sub hv,
    _, Test.Bump.past_max []⟩

/-- **Companion of `exists_per_call_of_join`.** -/
theorem exists_per_call_of_join_nonvacuous :
    ∃ (S : SolarTV.Sem) (ε : Type) (X : Except ε S.Prog) (code : ByteArray) (V : Nat → Call → Prop)
      (A P : Call → Observable → Prop) (iters : Call → Nat) (pi ex Kmax : Nat),
      (∀ {K : Nat}, K ≤ Kmax → ∃ c, X = .ok c ∧
        Shapes.Certified S c code (V K) A P (fun _ => K * pi + ex)) ∧
      (∀ K call, V K call → V (iters call) call) ∧ (∀ K call, V K call → iters call ≤ K) ∧
      0 < pi ∧ ex < 2 ^ 64 ∧ (2 ^ 64 - 1 - ex) / pi ≤ Kmax ∧ ∃ call, Fits V iters pi ex call :=
  ⟨stmtSem, SolidCore.Solidity.TypeCheck.TypeError, contract?, SolarTV.Milestone.X.code, BumpCallBounded,
    fun _ _ => True, BumpPost, Test.Bump.iters, 1414400, 3536012, 13042098468400,
    fun hK => Gen.CounterJoin.counter_join_generated hK, fun _ _ hv => Test.Bump.own hv,
    fun _ _ hv => Test.Bump.le hv, by decide, by decide, by decide, _, Test.Bump.fits_kmax⟩

/-- **Companion of `nonvac_per_call_of_join`.** -/
theorem nonvac_per_call_of_join_nonvacuous :
    ∃ (V : Nat → Call → Prop) (iters : Call → Nat) (_pi ex : Nat) (Q : Call → Observable → Prop),
      (∃ (call : Call) (obs : Observable), V 0 call ∧ Q call obs) ∧
      (∀ K call, V K call → V (iters call) call) ∧ (∀ K call, V K call → iters call ≤ K) ∧
      ex < 2 ^ 64 :=
  ⟨BumpCallBounded, Test.Bump.iters, 1414400, 3536012, fun _ obs => obs.success = true,
    ⟨bumpCall [] 0, ⟨true, [], [], fun _ => 0⟩, ⟨[], 0, Nat.le_refl _, by decide, rfl⟩, rfl⟩,
    fun _ _ hv => Test.Bump.own hv, fun _ _ hv => Test.Bump.le hv, by decide⟩

/-- **Companion of `le_kmax`.** -/
theorem le_kmax_nonvacuous :
    ∃ pi ex Kmax K : Nat, 0 < pi ∧ ex < 2 ^ 64 ∧ (2 ^ 64 - 1 - ex) / pi ≤ Kmax ∧
      callGas pi ex K < 2 ^ 64 :=
  ⟨1414400, 3536012, 13042098468400, 13042098468400, by decide, by decide, by decide,
    Test.Bump.gas_kmax_lit⟩

/-- **Companion of `iters1_call`, `own1`, `le1` and `tier1_fits`**: bump's selector and word. -/
theorem tier1_fits_nonvacuous :
    ∃ sel a pi ex : Nat, sel < 2 ^ 32 ∧ a < 2 ^ 256 ∧ callGas pi ex a < 2 ^ 64 :=
  ⟨2987308228, 13042098468400, 1414400, 3536012, by decide, by decide, Test.Bump.gas_kmax_lit⟩

/-- **Companion of `fit_of_le`**: bump's trees at 0 and at the largest fitting count. -/
theorem fit_of_le_nonvacuous :
    ∃ (c : SolidCore.Refinement.Solar.Assemble.Cert) (t tmax : LTree), LTree.Le t tmax ∧
      tmax.gas (blockCost c) + EthLib.Execution.Evm.memoryGasCost c.top < 2 ^ 64 := by
  refine ⟨Gen.Counter.cert, .seq (.leaf 2) (.loop 0 (.leaf 2) 3),
    .seq (.leaf 2) (.loop 13042098468400 (.leaf 2) 3), .seq (.leaf 2) (.loop (by decide) (.leaf 2)), ?_⟩
  rw [gasBoundL_single, Test.Bump.per_iter, Test.Bump.exit_eq]
  exact Test.Bump.gas_kmax_lit

/-- **Companion of `resources_of_tree`** and of `total_of_tree`. -/
theorem resources_of_tree_nonvacuous :
    ∃ (S : SolarTV.Sem) (ps : S.Prog) (p : SolidCore.Refinement.Solar.Assemble.Program) (code : ByteArray)
      (c : SolidCore.Refinement.Solar.Assemble.Cert) (mx : List Nat) (Valid : Call → Prop)
      (t : Call → LTree) (o : SolarTV.Machine.Oracle),
      SolidCore.Refinement.Solar.AssembleLoop.checkL p code c mx = true ∧
      (c.env = true → SolidCore.Refinement.Solar.Assemble.OracleOk o) ∧
      (c.reads = true → SolidCore.Refinement.Solar.Assemble.EnvOk o) ∧
      (∀ call, Valid call → ∃ obs, S.run ps call = some obs) ∧
      SolarTV.Stage S (SolarTV.evmirSem o) ps p Valid ∧
      (∀ call, Valid call → TreeRuns (SolarTV.EVM.Program.block o call p) (t call)
        (0, [], SolarTV.Machine.State.initial call) (fun _ => False)) ∧
      (∀ call, Valid call → (t call).gas (blockCost c) + EthLib.Execution.Evm.memoryGasCost c.top < 2 ^ 64) ∧
      ∃ call, Valid call := by
  refine ⟨SolarTV.evmirSem Shapes.oracle, SolarTV.Export.Counter.evm7, SolarTV.Export.Counter.evm7,
    Gen.Counter.code, Gen.Counter.cert, Gen.Counter.maxs,
    fun call => Gen.Counter.Valid (Test.Bump.iters call) call ∧
      callGas 1414400 3536012 (Test.Bump.iters call) < 2 ^ 64,
    Test.Tree.tree, Shapes.oracle, Gen.Counter.check_ok,
    fun _ => Shapes.oracle_ok.1, fun _ => Shapes.oracle_ok.2,
    total_of_tree (t := Test.Tree.tree) fun call hv =>
      treeRuns_of_loops (Gen.Counter.loops Shapes.oracle _ call hv.1),
    Stage.refl _ _ _, fun call hv => treeRuns_of_loops (Gen.Counter.loops Shapes.oracle _ call hv.1),
    fun call hv => by rw [Test.Tree.tree_gas]; exact hv.2, _, Test.Bump.valid_kmax, Test.Bump.gas_kmax⟩

end Verify.Gas.Loop

/-! ## Companions with the exact binders and hypotheses of their theorems

Each companion below states its theorem's data binders, in order, as `∃`, and its hypotheses, in order,
as the leading conjuncts (a conclusion written as `∀ x, H x → C` contributes `x` and `H x`).
`#audit_nonvacuous` at the end of this module checks every one against its theorem. -/

namespace Verify.Gas.Loop

open Verify.Gas.FixedFuel.Counted (Cfg)

/-- The call `bump(13042098468400)`, the largest whose gas fits. -/
abbrev kcall : Call := bumpCall [] 13042098468400

/-- The final EVM IR's block step on that call. -/
abbrev kstep : Cfg → Option (Verify.Gas.FixedFuel.Res ⊕ Cfg) :=
  SolarTV.EVM.Program.block Shapes.oracle kcall SolarTV.Export.Counter.evm7

/-- Its entry configuration. -/
abbrev kinit : Cfg := (0, [], SolarTV.Machine.State.initial kcall)

theorem kloops :
    Loops kstep kinit Gen.Counter.record 2 2 3 (Test.Bump.iters kcall) :=
  Gen.Counter.loops Shapes.oracle _ _ Test.Bump.valid_kmax

theorem kwithin : Within kstep 0 kinit kinit := ⟨0, Nat.le_refl _, .refl _⟩

theorem total_per_call_nonvacuous :
    ∃ (o : SolarTV.Machine.Oracle) (p : SolarTV.EVM.Program.Program) (Valid : Call → Prop)
      (L : LoopRecord) (E B X : Nat) (iters : Call → Nat) (call : Call),
      (∀ call, Valid call → Loops (SolarTV.EVM.Program.block o call p)
        (0, [], SolarTV.Machine.State.initial call) L E B X (iters call)) ∧ Valid call :=
  ⟨Shapes.oracle, SolarTV.Export.Counter.evm7, fun call => Gen.Counter.Valid (Test.Bump.iters call) call,
    Gen.Counter.record, 2, 2, 3, Test.Bump.iters, kcall,
    fun call hv => Gen.Counter.loops Shapes.oracle _ call hv, Test.Bump.valid_kmax⟩

theorem total_of_tree_nonvacuous :
    ∃ (o : SolarTV.Machine.Oracle) (p : SolarTV.EVM.Program.Program) (Valid : Call → Prop)
      (t : Call → LTree) (call : Call),
      (∀ call, Valid call → TreeRuns (SolarTV.EVM.Program.block o call p) (t call)
        (0, [], SolarTV.Machine.State.initial call) (fun _ => False)) ∧ Valid call :=
  ⟨Shapes.oracle, SolarTV.Export.Counter.evm7, fun call => Gen.Counter.Valid (Test.Bump.iters call) call,
    Test.Tree.tree, kcall, fun call hv => treeRuns_of_loops (Gen.Counter.loops Shapes.oracle _ call hv),
    Test.Bump.valid_kmax⟩

theorem not_resources_past_nonvacuous :
    ∃ (S : SolarTV.Sem) (ps : S.Prog) (code : ByteArray) (Valid : Call → Prop) (V : Nat → Call → Prop)
      (iters : Call → Nat) (perIter exit : Nat) (call : Call),
      Valid call ∧ Past V iters perIter exit call := by
  obtain ⟨c, -, -⟩ := Gen.CounterJoin.counter_join_generated (K := 0) (by decide)
  exact ⟨stmtSem, c, SolarTV.Milestone.X.code, Past BumpCallBounded Test.Bump.iters 1414400 3536012,
    BumpCallBounded, Test.Bump.iters, 1414400, 3536012, _, Test.Bump.past_max [], Test.Bump.past_max []⟩

theorem not_certified_past_nonvacuous :
    ∃ (S : SolarTV.Sem) (ps : S.Prog) (code : ByteArray) (Valid : Call → Prop)
      (Allowed Post : Call → Observable → Prop) (V : Nat → Call → Prop) (iters : Call → Nat)
      (perIter exit : Nat) (call : Call), Valid call ∧ Past V iters perIter exit call := by
  obtain ⟨c, -, -⟩ := Gen.CounterJoin.counter_join_generated (K := 0) (by decide)
  exact ⟨stmtSem, c, SolarTV.Milestone.X.code, Past BumpCallBounded Test.Bump.iters 1414400 3536012,
    fun _ _ => True, BumpPost, BumpCallBounded, Test.Bump.iters, 1414400, 3536012, _,
    Test.Bump.past_max [], Test.Bump.past_max []⟩

theorem not_fits_of_exit_nonvacuous :
    ∃ (V : Nat → Call → Prop) (iters : Call → Nat) (pi ex : Nat) (call : Call), 2 ^ 64 ≤ ex :=
  ⟨BumpCallBounded, Test.Bump.iters, 1414400, 2 ^ 64, kcall, Nat.le_refl _⟩

theorem callGas_mono_nonvacuous : ∃ perIter exit n m : Nat, n ≤ m :=
  ⟨1414400, 3536012, 0, 13042098468400, Nat.zero_le _⟩

theorem LTree.gas_mono_nonvacuous : ∃ (w : Nat) (t t' : LTree), LTree.Le t t' :=
  ⟨Test.Bump.perIter, .seq (.leaf 2) (.loop 0 (.leaf 2) 3),
    .seq (.leaf 2) (.loop 13042098468400 (.leaf 2) 3), .seq (.leaf 2) (.loop (Nat.zero_le _) (.leaf 2))⟩

theorem reach_trans_nonvacuous :
    ∃ (ς : Type) (step : ς → Option (Verify.Gas.FixedFuel.Res ⊕ ς)) (j k : Nat) (x y z : ς),
      Reach step j x y ∧ Reach step k y z :=
  ⟨Cfg, kstep, 0, 0, kinit, kinit, kinit, .refl _, .refl _⟩

theorem within_trans_nonvacuous :
    ∃ (ς : Type) (step : ς → Option (Verify.Gas.FixedFuel.Res ⊕ ς)) (j k : Nat) (x y z : ς),
      Within step j x y ∧ Within step k y z :=
  ⟨Cfg, kstep, 0, 0, kinit, kinit, kinit, kwithin, kwithin⟩

theorem Leads.mono_nonvacuous :
    ∃ (ς : Type) (step : ς → Option (Verify.Gas.FixedFuel.Res ⊕ ς)) (k k' : Nat) (x : ς) (Q : ς → Prop),
      Leads step k x Q ∧ k ≤ k' :=
  ⟨Cfg, kstep, 0, 0, kinit, (· = kinit), .inl ⟨kinit, kwithin, rfl⟩, Nat.le_refl _⟩

theorem Leads.seq_nonvacuous :
    ∃ (ς : Type) (step : ς → Option (Verify.Gas.FixedFuel.Res ⊕ ς)) (k1 k2 : Nat) (x : ς) (Q1 Q2 : ς → Prop),
      Leads step k1 x Q1 ∧ ∀ y, Q1 y → Leads step k2 y Q2 :=
  ⟨Cfg, kstep, 0, 0, kinit, (· = kinit), (· = kinit), .inl ⟨kinit, kwithin, rfl⟩,
    fun y hy => .inl ⟨y, ⟨0, Nat.le_refl _, .refl _⟩, hy⟩⟩

theorem TreeRuns.leads_nonvacuous :
    ∃ (ς : Type) (step : ς → Option (Verify.Gas.FixedFuel.Res ⊕ ς)) (t : LTree) (x : ς) (Q : ς → Prop),
      TreeRuns step t x Q :=
  ⟨Cfg, kstep, _, kinit, fun _ => False, treeRuns_of_loops kloops⟩

theorem TreeRuns.ends_nonvacuous :
    ∃ (ς : Type) (step : ς → Option (Verify.Gas.FixedFuel.Res ⊕ ς)) (t : LTree) (x : ς),
      TreeRuns step t x (fun _ => False) :=
  ⟨Cfg, kstep, _, kinit, treeRuns_of_loops kloops⟩

theorem treeRuns_of_loops_nonvacuous :
    ∃ (ς : Type) (step : ς → Option (Verify.Gas.FixedFuel.Res ⊕ ς)) (init : ς) (R : LoopRecord) (E B X K : Nat),
      Loops step init R E B X K :=
  ⟨Cfg, kstep, kinit, Gen.Counter.record, 2, 2, 3, _, kloops⟩

theorem iters1_call_nonvacuous :
    ∃ (sel a : Nat) (σ : List (Nat × Nat)), sel < 2 ^ 32 ∧ a < 2 ^ 256 :=
  ⟨2987308228, 13042098468400, [], by decide, by decide⟩

theorem own1_nonvacuous : ∃ (sel K : Nat) (call : Call), sel < 2 ^ 32 ∧ Tier1 sel K call :=
  ⟨2987308228, 13042098468400, _, by decide, [], _, by decide, Nat.le_refl _, rfl⟩

theorem le1_nonvacuous : ∃ (sel K : Nat) (call : Call), sel < 2 ^ 32 ∧ Tier1 sel K call :=
  own1_nonvacuous

end Verify.Gas.Loop

namespace Verify.Gas.Loop.Test.Bump

/-- **Companion of `bump_not_certified_past`**: the checked contract and, as its valid calls, the calls
past the fit, of which `bump(2 ^ 256 - 1)` is one. -/
theorem bump_not_certified_past_nonvacuous :
    ∃ (c : SolidCore.Solidity.TypeCheck.CheckedContract) (Valid : Call → Prop),
      Valid (bumpCall [] (2 ^ 256 - 1)) := by
  obtain ⟨c, -, -⟩ := Gen.CounterJoin.counter_join_generated (K := 0) (by decide)
  exact ⟨c, Loop.Past BumpCallBounded iters perIter exit, past_max []⟩

theorem fits_call_nonvacuous : ∃ a : Nat, a < 2 ^ 256 ∧ Loop.callGas perIter exit a < 2 ^ 64 :=
  ⟨13042098468400, by decide, gas_kmax_lit⟩

theorem iters_bumpCall_nonvacuous : ∃ (σ : List (Nat × Nat)) (a : Nat), a < 2 ^ 256 :=
  ⟨[], 13042098468400, by decide⟩

theorem own_nonvacuous : ∃ (K : Nat) (call : Call), BumpCallBounded K call :=
  ⟨13042098468400, _, [], _, Nat.le_refl _, by decide, rfl⟩

theorem le_nonvacuous : ∃ (K : Nat) (call : Call), BumpCallBounded K call := own_nonvacuous

theorem tier_le_nonvacuous : ∃ K : Nat, Loop.callGas perIter exit K < 2 ^ 64 :=
  ⟨13042098468400, gas_kmax_lit⟩

end Verify.Gas.Loop.Test.Bump

theorem Verify.Gas.Loop.Test.BumpFinal.certified_congr_nonvacuous :
    ∃ (S : SolarTV.Sem) (p : S.Prog) (code : ByteArray) (V V' : Call → Prop)
      (A P : Call → Observable → Prop) (G : Call → Nat),
      (∀ call, V' call → V call) ∧ (∀ call, V call → V' call) ∧ Shapes.Certified S p code V A P G ∧
      ∃ call, V' call := by
  obtain ⟨c, -, h⟩ := Test.Bump.bump_per_call
  exact ⟨stmtSem, c, SolarTV.Milestone.X.code, _, _, _, _, _, fun _ h => h, fun _ h => h, h, h.inhabited⟩

theorem Verify.Gas.Loop.Test.BumpGen.covers_nonvacuous :
    ∃ (σ : List (Nat × Nat)) (a : Nat), a < 2 ^ 256 ∧ Verify.Gas.Loop.callGas 1414400 3536012 a < 2 ^ 64 :=
  ⟨[], 13042098468400, by decide, Bump.gas_kmax_lit⟩

theorem Verify.Gas.Loop.Test.BumpGen.iters_eq_nonvacuous :
    ∃ (σ : List (Nat × Nat)) (a : Nat), a < 2 ^ 256 :=
  ⟨[], 13042098468400, by decide⟩

theorem Verify.Gas.Loop.Test.Tree.fit_nested_nonvacuous :
    ∃ (c : SolidCore.Refinement.Solar.Assemble.Cert) (E K Kmax a K' Kmax' b x' X : Nat),
      K ≤ Kmax ∧ K' ≤ Kmax' ∧
      (LTree.seq (.leaf E) (.loop Kmax (.seq (.leaf a) (.loop Kmax' (.leaf b) x')) X)).gas
        (Verify.Gas.Loop.blockCost c) + EthLib.Execution.Evm.memoryGasCost c.top < 2 ^ 64 :=
  ⟨Gen.Counter.cert, 2, 0, 0, 0, 0, 0, 2, 3, 3, Nat.le_refl _, Nat.le_refl _, by decide +kernel⟩

/-! ## The checks: every companion against its theorem, and mutants the checker refuses -/

#check_nonvacuous Verify.Gas.FixedFuel.Gen.CounterJoin.counter_join_generated
  Verify.Gas.FixedFuel.Gen.CounterJoin.counter_join_generated_nonvacuous
#check_nonvacuous Verify.Gas.FixedFuel.Gen.Counter.resources_evmir
  Verify.Gas.FixedFuel.Gen.Counter.resources_evmir_nonvacuous

namespace Verify.Gas.Loop.Test.Mutant

/-- `fits_iff`'s companion with its second hypothesis (`exit < 2 ^ 64`) dropped. -/
theorem fits_iff_dropped : ∃ perIter exit n : Nat, 0 < perIter ∧ callGas perIter exit n < 2 ^ 64 :=
  ⟨1414400, 3536012, 13042098468400, by decide, Test.Bump.gas_kmax_lit⟩

/-- `fits_iff`'s companion with its two hypotheses swapped. -/
theorem fits_iff_swapped : ∃ perIter exit n : Nat, exit < 2 ^ 64 ∧ 0 < perIter :=
  ⟨1414400, 3536012, 0, by decide, by decide⟩

/-- `not_resources_past`'s companion with its first binders (`S ps code`) dropped, as it was before. -/
theorem not_resources_past_unbound :
    ∃ (Valid : Call → Prop) (V : Nat → Call → Prop) (iters : Call → Nat) (perIter exit : Nat)
      (call : Call), Valid call ∧ Past V iters perIter exit call :=
  ⟨Past BumpCallBounded Test.Bump.iters 1414400 3536012, BumpCallBounded, Test.Bump.iters, 1414400,
    3536012, _, Test.Bump.past_max [], Test.Bump.past_max []⟩

end Verify.Gas.Loop.Test.Mutant

/-- error: Verify.Gas.Loop.Test.Mutant.fits_iff_dropped does not state the hypotheses of Verify.Gas.Loop.fits_iff: hypothesis 2 (exit < 2 ^ 64) is not the companion's next conjunct -/
#guard_msgs in
#check_nonvacuous Verify.Gas.Loop.fits_iff Verify.Gas.Loop.Test.Mutant.fits_iff_dropped

/-- error: Verify.Gas.Loop.Test.Mutant.fits_iff_swapped does not state the hypotheses of Verify.Gas.Loop.fits_iff: hypothesis 1 (0 < perIter) is not the companion's next conjunct -/
#guard_msgs in
#check_nonvacuous Verify.Gas.Loop.fits_iff Verify.Gas.Loop.Test.Mutant.fits_iff_swapped

/-- error: Verify.Gas.Loop.Test.Mutant.not_resources_past_unbound does not state the hypotheses of Verify.Gas.Loop.not_resources_past: binder S: the companion binds Call → Prop, not Sem -/
#guard_msgs in
#check_nonvacuous Verify.Gas.Loop.not_resources_past Verify.Gas.Loop.Test.Mutant.not_resources_past_unbound

/-! The axioms of every theorem of this module. -/

/-- info: 'Verify.Gas.Loop.not_fits_of_exit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.not_fits_of_exit

/-- info: 'Verify.Gas.Loop.tier1_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.tier1_fits

/-- info: 'Verify.Gas.Loop.Test.Bump.gas_kmax_lit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.gas_kmax_lit

/-- info: 'Verify.Gas.Loop.Test.Bump.gas_zero_lit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.gas_zero_lit

/-- info: 'Verify.Gas.Loop.Test.Bump.fits_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.fits_call

/-- info: 'Verify.Gas.Loop.Test.Bump.fits_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.fits_zero

/-- info: 'Verify.Gas.Loop.Test.Bump.fits_kmax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.fits_kmax

/-- info: 'Verify.Gas.Loop.Test.Bump.gas_kmax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.gas_kmax

/-- info: 'Verify.Gas.Loop.Test.Bump.valid_kmax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.valid_kmax

/-- info: 'Verify.Gas.Loop.Test.Bump.bump_per_call_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.bump_per_call_nonvacuous

/-- info: 'Verify.Gas.Loop.Test.Bump.resources_evmir_per_call_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.resources_evmir_per_call_nonvacuous

/-- info: 'Verify.Gas.Loop.Test.Bump.bump_past_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.bump_past_nonvacuous

/-- info: 'Verify.Gas.Loop.Test.Bump.bump_per_call_exit_unsat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.bump_per_call_exit_unsat

/-- info: 'Verify.Gas.FixedFuel.Gen.CounterJoin.counter_join_generated_nonvacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.FixedFuel.Gen.CounterJoin.counter_join_generated_nonvacuous

/-- info: 'Verify.Gas.FixedFuel.Gen.Counter.resources_evmir_nonvacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.FixedFuel.Gen.Counter.resources_evmir_nonvacuous

/-- info: 'Verify.Gas.Loop.Test.BumpGen.resources_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.BumpGen.resources_nonvacuous

/-- info: 'Verify.Gas.Loop.Test.BumpFinal.single_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.BumpFinal.single_nonvacuous

/-- info: 'Verify.Gas.Loop.Test.BumpFinal.expected_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.BumpFinal.expected_witness

/-- info: 'Verify.Gas.Loop.Test.BumpFinal.expected_certified_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.BumpFinal.expected_certified_nonvacuous

/-- info: 'Verify.Gas.Loop.Test.BumpFinal.expected_part_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.BumpFinal.expected_part_nonvacuous

/-- info: 'Verify.Gas.Loop.Test.Tree.resources_tree_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Tree.resources_tree_nonvacuous

/-- info: 'Verify.Gas.Loop.fits_iff_nonvacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.fits_iff_nonvacuous

/-- info: 'Verify.Gas.Loop.resources_per_call_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.resources_per_call_nonvacuous

/-- info: 'Verify.Gas.Loop.certified_per_call_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.certified_per_call_nonvacuous

/-- info: 'Verify.Gas.Loop.equiv_past_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.equiv_past_nonvacuous

/-- info: 'Verify.Gas.Loop.exists_per_call_of_join_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.exists_per_call_of_join_nonvacuous

/-- info: 'Verify.Gas.Loop.nonvac_per_call_of_join_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.nonvac_per_call_of_join_nonvacuous

/-- info: 'Verify.Gas.Loop.le_kmax_nonvacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.le_kmax_nonvacuous

/-- info: 'Verify.Gas.Loop.tier1_fits_nonvacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.tier1_fits_nonvacuous

/-- info: 'Verify.Gas.Loop.fit_of_le_nonvacuous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.fit_of_le_nonvacuous

/-- info: 'Verify.Gas.Loop.resources_of_tree_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.resources_of_tree_nonvacuous

/-- info: 'Verify.Gas.Loop.kloops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.kloops

/-- info: 'Verify.Gas.Loop.kwithin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.kwithin

/-- info: 'Verify.Gas.Loop.total_per_call_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.total_per_call_nonvacuous

/-- info: 'Verify.Gas.Loop.total_of_tree_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.total_of_tree_nonvacuous

/-- info: 'Verify.Gas.Loop.not_resources_past_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.not_resources_past_nonvacuous

/-- info: 'Verify.Gas.Loop.not_certified_past_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.not_certified_past_nonvacuous

/-- info: 'Verify.Gas.Loop.not_fits_of_exit_nonvacuous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.not_fits_of_exit_nonvacuous

/-- info: 'Verify.Gas.Loop.callGas_mono_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.callGas_mono_nonvacuous

/-- info: 'Verify.Gas.Loop.LTree.gas_mono_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.LTree.gas_mono_nonvacuous

/-- info: 'Verify.Gas.Loop.reach_trans_nonvacuous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.reach_trans_nonvacuous

/-- info: 'Verify.Gas.Loop.within_trans_nonvacuous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.within_trans_nonvacuous

/-- info: 'Verify.Gas.Loop.Leads.mono_nonvacuous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Leads.mono_nonvacuous

/-- info: 'Verify.Gas.Loop.Leads.seq_nonvacuous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Leads.seq_nonvacuous

/-- info: 'Verify.Gas.Loop.TreeRuns.leads_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.TreeRuns.leads_nonvacuous

/-- info: 'Verify.Gas.Loop.TreeRuns.ends_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.TreeRuns.ends_nonvacuous

/-- info: 'Verify.Gas.Loop.treeRuns_of_loops_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.treeRuns_of_loops_nonvacuous

/-- info: 'Verify.Gas.Loop.iters1_call_nonvacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.iters1_call_nonvacuous

/-- info: 'Verify.Gas.Loop.own1_nonvacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.own1_nonvacuous

/-- info: 'Verify.Gas.Loop.le1_nonvacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.le1_nonvacuous

/-- info: 'Verify.Gas.Loop.Test.Bump.bump_not_certified_past_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.bump_not_certified_past_nonvacuous

/-- info: 'Verify.Gas.Loop.Test.Bump.fits_call_nonvacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.fits_call_nonvacuous

/-- info: 'Verify.Gas.Loop.Test.Bump.iters_bumpCall_nonvacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.iters_bumpCall_nonvacuous

/-- info: 'Verify.Gas.Loop.Test.Bump.own_nonvacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.own_nonvacuous

/-- info: 'Verify.Gas.Loop.Test.Bump.le_nonvacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.le_nonvacuous

/-- info: 'Verify.Gas.Loop.Test.Bump.tier_le_nonvacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Bump.tier_le_nonvacuous

/-- info: 'Verify.Gas.Loop.Test.BumpFinal.certified_congr_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.BumpFinal.certified_congr_nonvacuous

/-- info: 'Verify.Gas.Loop.Test.BumpGen.covers_nonvacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.BumpGen.covers_nonvacuous

/-- info: 'Verify.Gas.Loop.Test.BumpGen.iters_eq_nonvacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.BumpGen.iters_eq_nonvacuous

/-- info: 'Verify.Gas.Loop.Test.Tree.fit_nested_nonvacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Tree.fit_nested_nonvacuous

/-- info: 'Verify.Gas.Loop.Test.Mutant.fits_iff_dropped' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Mutant.fits_iff_dropped

/-- info: 'Verify.Gas.Loop.Test.Mutant.fits_iff_swapped' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Mutant.fits_iff_swapped

/-- info: 'Verify.Gas.Loop.Test.Mutant.not_resources_past_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.Test.Mutant.not_resources_past_unbound

/-- info: Verify.Gas.Loop.LTree.gas_eq | no hypotheses | -
Verify.Gas.Loop.LTree.gas_mono | 1 explicit, 0 hidden | Verify.Gas.Loop.LTree.gas_mono_nonvacuous: matched
Verify.Gas.Loop.Leads.mono | 2 explicit, 0 hidden | Verify.Gas.Loop.Leads.mono_nonvacuous: matched
Verify.Gas.Loop.Leads.seq | 2 explicit, 0 hidden | Verify.Gas.Loop.Leads.seq_nonvacuous: matched
Verify.Gas.Loop.Test.Bump.bump_not_certified_past | 1 explicit, 0 hidden | Verify.Gas.Loop.Test.Bump.bump_not_certified_past_nonvacuous: matched
Verify.Gas.Loop.Test.Bump.bump_past | 1 explicit, 1 hidden | Verify.Gas.Loop.Test.Bump.bump_past_nonvacuous: matched
Verify.Gas.Loop.Test.Bump.bump_per_call | 0 explicit, 1 hidden | Verify.Gas.Loop.Test.Bump.bump_per_call_nonvacuous: matched
Verify.Gas.Loop.Test.Bump.bump_per_call_exit_unsat | no hypotheses (a refutation) | -
Verify.Gas.Loop.Test.Bump.exit_eq | no hypotheses | -
Verify.Gas.Loop.Test.Bump.fits_call | 2 explicit, 0 hidden | Verify.Gas.Loop.Test.Bump.fits_call_nonvacuous: matched
Verify.Gas.Loop.Test.Bump.fits_kmax | no hypotheses | -
Verify.Gas.Loop.Test.Bump.fits_max | no hypotheses | -
Verify.Gas.Loop.Test.Bump.fits_zero | no hypotheses | -
Verify.Gas.Loop.Test.Bump.gas_kmax | no hypotheses | -
Verify.Gas.Loop.Test.Bump.gas_kmax_lit | no hypotheses | -
Verify.Gas.Loop.Test.Bump.gas_zero_lit | no hypotheses | -
Verify.Gas.Loop.Test.Bump.iters_bumpCall | 1 explicit, 0 hidden | Verify.Gas.Loop.Test.Bump.iters_bumpCall_nonvacuous: matched
Verify.Gas.Loop.Test.Bump.le | 1 explicit, 0 hidden | Verify.Gas.Loop.Test.Bump.le_nonvacuous: matched
Verify.Gas.Loop.Test.Bump.not_fits_succ | no hypotheses (a refutation) | -
Verify.Gas.Loop.Test.Bump.own | 1 explicit, 0 hidden | Verify.Gas.Loop.Test.Bump.own_nonvacuous: matched
Verify.Gas.Loop.Test.Bump.past_max | no hypotheses | -
Verify.Gas.Loop.Test.Bump.per_iter | no hypotheses | -
Verify.Gas.Loop.Test.Bump.resources_evmir_per_call | 0 explicit, 1 hidden | Verify.Gas.Loop.Test.Bump.resources_evmir_per_call_nonvacuous: matched
Verify.Gas.Loop.Test.Bump.tier_le | 1 explicit, 0 hidden | Verify.Gas.Loop.Test.Bump.tier_le_nonvacuous: matched
Verify.Gas.Loop.Test.Bump.valid_kmax | no hypotheses | -
Verify.Gas.Loop.Test.BumpFinal.certified_congr | 3 explicit, 1 hidden | Verify.Gas.Loop.Test.BumpFinal.certified_congr_nonvacuous: matched
Verify.Gas.Loop.Test.BumpFinal.expected_certified | 0 explicit, 1 hidden | Verify.Gas.Loop.Test.BumpFinal.expected_certified_nonvacuous: matched
Verify.Gas.Loop.Test.BumpFinal.expected_part | 0 explicit, 1 hidden | Verify.Gas.Loop.Test.BumpFinal.expected_part_nonvacuous: matched
Verify.Gas.Loop.Test.BumpFinal.expected_witness | no hypotheses | -
Verify.Gas.Loop.Test.BumpFinal.single | 0 explicit, 1 hidden | Verify.Gas.Loop.Test.BumpFinal.single_nonvacuous: matched
Verify.Gas.Loop.Test.BumpGen.covers | 2 explicit, 0 hidden | Verify.Gas.Loop.Test.BumpGen.covers_nonvacuous: matched
Verify.Gas.Loop.Test.BumpGen.exit_eq | no hypotheses | -
Verify.Gas.Loop.Test.BumpGen.iters_eq | 1 explicit, 0 hidden | Verify.Gas.Loop.Test.BumpGen.iters_eq_nonvacuous: matched
Verify.Gas.Loop.Test.BumpGen.per_iter | no hypotheses | -
Verify.Gas.Loop.Test.BumpGen.resources | 0 explicit, 1 hidden | Verify.Gas.Loop.Test.BumpGen.resources_nonvacuous: matched
Verify.Gas.Loop.Test.Mutant.fits_iff_dropped | no hypotheses | -
Verify.Gas.Loop.Test.Mutant.fits_iff_swapped | no hypotheses | -
Verify.Gas.Loop.Test.Mutant.not_resources_past_unbound | no hypotheses | -
Verify.Gas.Loop.Test.Tree.fit_nested | 3 explicit, 0 hidden | Verify.Gas.Loop.Test.Tree.fit_nested_nonvacuous: matched
Verify.Gas.Loop.Test.Tree.gas_nested | no hypotheses | -
Verify.Gas.Loop.Test.Tree.gas_seq | no hypotheses | -
Verify.Gas.Loop.Test.Tree.resources_tree | 0 explicit, 1 hidden | Verify.Gas.Loop.Test.Tree.resources_tree_nonvacuous: matched
Verify.Gas.Loop.Test.Tree.tree_gas | no hypotheses | -
Verify.Gas.Loop.TreeRuns.ends | 1 explicit, 0 hidden | Verify.Gas.Loop.TreeRuns.ends_nonvacuous: matched
Verify.Gas.Loop.TreeRuns.leads | 1 explicit, 0 hidden | Verify.Gas.Loop.TreeRuns.leads_nonvacuous: matched
Verify.Gas.Loop.callGas_mono | 1 explicit, 0 hidden | Verify.Gas.Loop.callGas_mono_nonvacuous: matched
Verify.Gas.Loop.callGas_succ | no hypotheses | -
Verify.Gas.Loop.certified_per_call | 4 explicit, 1 hidden | Verify.Gas.Loop.certified_per_call_nonvacuous: matched
Verify.Gas.Loop.equiv_past | 2 explicit, 1 hidden | Verify.Gas.Loop.equiv_past_nonvacuous: matched
Verify.Gas.Loop.exists_per_call_of_join | 6 explicit, 1 hidden | Verify.Gas.Loop.exists_per_call_of_join_nonvacuous: matched
Verify.Gas.Loop.fit_of_le | 2 explicit, 0 hidden | Verify.Gas.Loop.fit_of_le_nonvacuous: matched
Verify.Gas.Loop.fits_iff | 2 explicit, 0 hidden | Verify.Gas.Loop.fits_iff_nonvacuous: matched
Verify.Gas.Loop.fuel_single | no hypotheses | -
Verify.Gas.Loop.gasBoundL_iters | no hypotheses | -
Verify.Gas.Loop.gasBoundL_single | no hypotheses | -
Verify.Gas.Loop.gasBoundL_tree | no hypotheses | -
Verify.Gas.Loop.iters1_call | 2 explicit, 0 hidden | Verify.Gas.Loop.iters1_call_nonvacuous: matched
Verify.Gas.Loop.kloops | no hypotheses | -
Verify.Gas.Loop.kwithin | no hypotheses | -
Verify.Gas.Loop.le1 | 2 explicit, 0 hidden | Verify.Gas.Loop.le1_nonvacuous: matched
Verify.Gas.Loop.le_kmax | 4 explicit, 0 hidden | Verify.Gas.Loop.le_kmax_nonvacuous: matched
Verify.Gas.Loop.nonvac_per_call_of_join | 4 explicit, 0 hidden | Verify.Gas.Loop.nonvac_per_call_of_join_nonvacuous: matched
Verify.Gas.Loop.not_certified_past | 2 explicit, 0 hidden | Verify.Gas.Loop.not_certified_past_nonvacuous: matched
Verify.Gas.Loop.not_fits_of_exit | 1 explicit, 0 hidden | Verify.Gas.Loop.not_fits_of_exit_nonvacuous: matched
Verify.Gas.Loop.not_resources_past | 2 explicit, 0 hidden | Verify.Gas.Loop.not_resources_past_nonvacuous: matched
Verify.Gas.Loop.own1 | 2 explicit, 0 hidden | Verify.Gas.Loop.own1_nonvacuous: matched
Verify.Gas.Loop.reach_trans | 2 explicit, 0 hidden | Verify.Gas.Loop.reach_trans_nonvacuous: matched
Verify.Gas.Loop.resources_of_tree | 7 explicit, 1 hidden | Verify.Gas.Loop.resources_of_tree_nonvacuous: matched
Verify.Gas.Loop.resources_per_call | 7 explicit, 1 hidden | Verify.Gas.Loop.resources_per_call_nonvacuous: matched
Verify.Gas.Loop.tier1_fits | 3 explicit, 0 hidden | Verify.Gas.Loop.tier1_fits_nonvacuous: matched
Verify.Gas.Loop.total_of_tree | 2 explicit, 0 hidden | Verify.Gas.Loop.total_of_tree_nonvacuous: matched
Verify.Gas.Loop.total_per_call | 2 explicit, 0 hidden | Verify.Gas.Loop.total_per_call_nonvacuous: matched
Verify.Gas.Loop.treeRuns_of_loops | 1 explicit, 0 hidden | Verify.Gas.Loop.treeRuns_of_loops_nonvacuous: matched
Verify.Gas.Loop.within_trans | 2 explicit, 0 hidden | Verify.Gas.Loop.within_trans_nonvacuous: matched -/
#guard_msgs (whitespace := lax) in
#audit_nonvacuous
