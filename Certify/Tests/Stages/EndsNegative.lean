import Certify.Tests.Stages.Support
import Certify.Stages.Ends
import verify_counter.gen.Counter.Manifest
import verify_counter.gen.Counter.Stage0
import verify_counter.gen.Counter.Mir1
import verify_counter.gen.Counter.Sched
import verify_counter.gen.Counter.Evm1
import verify_counter.gen.Counter.Evm2
import verify_counter.gen.Counter.Evm3
import verify_counter.gen.Counter.Evm4
import verify_counter.gen.Counter.Evm5
import verify_counter.gen.Counter.Evm6
import verify_counter.gen.Counter.Evm7
import verify_counter.gen.Counter.Evm8
import verify_counter.gen.Counter.Evm9
import verify_counter.gen.Counter.Evm10
import verify_counter.gen.Counter.Evm11

/-! # The fixed fuel's refusal, on verify_counter's committed export

`bump`'s loop runs as many iterations as its argument says: the loop bound refuses it, with the
reason certify.py's `loop_bound` gave (`@bump: bb1 branches on a word the code does not fix, inside
a loop`; the Lean data has no function names, so the function is named by its number). -/

certify_expect_failure "bb1 branches on a word the code does not fix, inside a loop" in
certify_stage_ends SolarTV.Export.Counter in EndsNeg.VerifyCounter
