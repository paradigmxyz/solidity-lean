import Certify.Stages.Run
import counter.gen.Counter.Manifest
import counter.gen.Counter.Stage0
import counter.gen.Counter.Sched
import counter.gen.Counter.Evm1
import counter.gen.Counter.Evm2
import counter.gen.Counter.Evm3
import counter.gen.Counter.Evm4
import counter.gen.Counter.Evm5

/-! # Stages with an excluded function, on Counter's committed export

certify.py's `--exclude 812600df=inc(uint256)`: every run proof assumes the call's selector word is
not `inc`'s, and the stages are about `scope`, every other call. -/

certify_stage_run SolarTV.Export.Counter stage0 in Excl.Counter (exclude := [0x812600df])
certify_stage_run SolarTV.Export.Counter sched in Excl.Counter (exclude := [0x812600df])
certify_stage_run SolarTV.Export.Counter evm1 in Excl.Counter (exclude := [0x812600df])
certify_stage_run SolarTV.Export.Counter evm2 in Excl.Counter (exclude := [0x812600df])
certify_stage_run SolarTV.Export.Counter evm3 in Excl.Counter (exclude := [0x812600df])
certify_stage_run SolarTV.Export.Counter evm4 in Excl.Counter (exclude := [0x812600df])
certify_stage_run SolarTV.Export.Counter evm5 in Excl.Counter (exclude := [0x812600df])
certify_stages SolarTV.Export.Counter as counter in Excl.Counter (exclude := [0x812600df])

open SolarTV in
/-- The scope is the excluded selector's test, and the composition is about it. -/
example : Excl.Counter.scope = fun call =>
    EvmRules.Evm.shr 224 (Machine.calldataWord call 0) ≠ 0x812600df := rfl

open SolarTV in
example (o : Machine.Oracle) : Stage (mirSem o) (evmirSem o) SolarTV.Export.Counter.stage0
    SolarTV.Export.Counter.evm5 Excl.Counter.scope := Excl.Counter.counter_mir_to_evmir o
