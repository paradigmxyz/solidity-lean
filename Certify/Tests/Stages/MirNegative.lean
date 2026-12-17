import Certify.Tests.Stages.Support
import counter.gen.Counter.Manifest
import counter.gen.Counter.Stage0
import counter.gen.Counter.Sched

/-! # MIR-stage mutations, on Counter's committed export

The first lowered MIR changed (solar's stage_neg.sh made these to the exported text; here to the
exported data, restated as a literal): the run proof against the scheduled EVM IR fails on the path
where the results differ, by the symbolic execution's own mismatch, never a timeout. The unchanged
module restated the same way proves the run: the restatement is the export's. -/

namespace Certify.Tests.Stages.CounterMir

open SolarTV SolarTV.Machine SolarTV.Export.Counter SolarTV.Milestone.W1

-- Unchanged (instruction 2 of `inc`'s block 4 restated as itself).
certify_mir_mutant SolarTV.Export.Counter.stage0 as stage0Same at 0 4 2 :=
  SolarTV.MIR.Lowered.Inst.pure 4 SolarTV.EVM.Op.add [.value 2, .value 17]

-- `inc` subtracting where it adds.
certify_mir_mutant SolarTV.Export.Counter.stage0 as stage0Sub at 0 4 2 :=
  SolarTV.MIR.Lowered.Inst.pure 4 SolarTV.EVM.Op.sub [.value 2, .value 17]

-- The dispatcher sending `get()`'s selector to the revert.
certify_mir_mutant SolarTV.Export.Counter.stage0 as stage0Sel at 2 1 term :=
  SolarTV.MIR.Lowered.Terminator.switch (.value 6) 4 [(.const 0x6d4ce63d, 2), (.const 0x812600df, 3)]

-- `inc` storing at slot 1.
certify_mir_mutant SolarTV.Export.Counter.stage0 as stage0Slot at 0 2 0 :=
  SolarTV.MIR.Lowered.Inst.effect none .sstore [.const 1, .value 4]

set_option maxHeartbeats 2000000 in
theorem same_run (o : Oracle) (call : Call) :
    MIR.Lowered.Module.run o stage0Same call 11 = EVM.Program.run o sched call 11 := by
  certify_stage

certify_expect_failure "sym_exec: the runs end in different results" in
set_option maxHeartbeats 2000000 in
theorem sub_run (o : Oracle) (call : Call) :
    MIR.Lowered.Module.run o stage0Sub call 11 = EVM.Program.run o sched call 11 := by
  certify_stage

certify_expect_failure "sym_exec: the runs end in different results" in
set_option maxHeartbeats 2000000 in
theorem sel_run (o : Oracle) (call : Call) :
    MIR.Lowered.Module.run o stage0Sel call 11 = EVM.Program.run o sched call 11 := by
  certify_stage

certify_expect_failure "sym_exec: the runs end in different results" in
set_option maxHeartbeats 2000000 in
theorem slot_run (o : Oracle) (call : Call) :
    MIR.Lowered.Module.run o stage0Slot call 11 = EVM.Program.run o sched call 11 := by
  certify_stage

end Certify.Tests.Stages.CounterMir
