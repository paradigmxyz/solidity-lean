import Certify.Rec.Cuts.Emit
import Verify.Phase3.RecSum.gen.RecSum.Stage0
import Verify.Phase3.RecSum.gen.RecSum.Mir1
import Verify.Phase3.RecSum.gen.RecSum.Sched
import Verify.Phase3.RecSum.gen.RecSum.Evm1
import Verify.Phase3.RecSum.gen.RecSum.Evm5
import Verify.Phase3.RecSum.gen.RecSum.Evm6
import Certify.Tests.Rec.Cuts.Refuse.Mutual
import Certify.Tests.Rec.Cuts.Refuse.Loop

/-! Refusals of `certify_rec_cuts` on tools/certify/test_rec_cuts.py's edits of the RecSum stages: each
error is the JSON record with the reason the Python writer gives for the same stage pair. -/

namespace Certify.Tests.Rec.Cuts.Refusals

open SolarTV.Export.RecSum

/-- error: {"ok":false,"reason":"cfg-simplify-early: mutual recursion (@sum, @total)","step":"rec_cuts"} -/
#guard_msgs in
certify_rec_cuts sched evm1 SolarTV.Export.RecSumMutual.stage0 "Certify/Tests/Rec/Cuts/RecSum/input.json"

/-- error: {"ok":false,"reason":"stack-schedule: mutual recursion (@sum, @total)","step":"rec_cuts"} -/
#guard_msgs in
certify_rec_cuts mir1 sched SolarTV.Export.RecSumMutual.stage0 "Certify/Tests/Rec/Cuts/RecSum/input.json"

/-- error: {"ok":false,"reason":"block-layout: mutual recursion (@sum, @total)","step":"rec_cuts"} -/
#guard_msgs in
certify_rec_cuts evm5 evm6 SolarTV.Export.RecSumMutual.stage0 "Certify/Tests/Rec/Cuts/RecSum/input.json"

/-- error: {"ok":false,"reason":"cfg-simplify-early: a loop in @sum beside recursion","step":"rec_cuts"} -/
#guard_msgs in
certify_rec_cuts sched evm1 SolarTV.Export.RecSumLoop.stage0 "Certify/Tests/Rec/Cuts/RecSum/input.json"

/-- error: {"ok":false,"reason":"stack-schedule: a loop in @sum beside recursion","step":"rec_cuts"} -/
#guard_msgs in
certify_rec_cuts mir1 sched SolarTV.Export.RecSumLoop.stage0 "Certify/Tests/Rec/Cuts/RecSum/input.json"

/-- error: {"ok":false,"reason":"block-layout: a loop in @sum beside recursion","step":"rec_cuts"} -/
#guard_msgs in
certify_rec_cuts evm5 evm6 SolarTV.Export.RecSumLoop.stage0 "Certify/Tests/Rec/Cuts/RecSum/input.json"

/-- error: {"ok":false,"reason":"cfg-simplify-early: no parameter of the recursive function is kept below every recursive call (no measure)","step":"rec_cuts"} -/
#guard_msgs in
certify_rec_cuts sched evm1 stage0 "Certify/Tests/Rec/Cuts/Refuse/input_nomeasure.json"

/-- error: {"ok":false,"reason":"stack-schedule: no parameter of the recursive function is kept below every recursive call (no measure)","step":"rec_cuts"} -/
#guard_msgs in
certify_rec_cuts mir1 sched stage0 "Certify/Tests/Rec/Cuts/Refuse/input_nomeasure.json"

/-- error: {"ok":false,"reason":"block-layout: no parameter of the recursive function is kept below every recursive call (no measure)","step":"rec_cuts"} -/
#guard_msgs in
certify_rec_cuts evm5 evm6 stage0 "Certify/Tests/Rec/Cuts/Refuse/input_nomeasure.json"

end Certify.Tests.Rec.Cuts.Refusals
