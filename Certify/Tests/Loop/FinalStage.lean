import Certify.Loop.Part.Resources

-- The part's report goes under the build directory, not beside the request in the source tree.
set_option certify.reportDir ".lake/build/certify-tests/reports"

/-! The final EVM IR stage a `loop_fuel` document names is the `stage_manifest`'s stage of exactly
that file, and an EVM IR stage. The manifest (RecSum's) lists `Evm3.json` as `evm3`: a document
naming `Evm3.json` resolves to it; one naming `EVM3.json`, which the manifest does not list, is
refused rather than read as `evm3`; one naming `Sched.json` is refused as no EVM IR stage. -/

namespace Certify.Tests.Loop.FinalStage

open Lean Elab Command Certify.Loop.Part

/-- Logs the final EVM IR stage of the function's `loop_fuel` document, in a loop part. -/
elab "final_stage_of " r:str fn:str : command =>
  loopPart "loop_resources" r.getString do
    logInfo (← finalEvmStage (← fuelFor fn.getString))

/-- info: evm3 -/
#guard_msgs in
final_stage_of "Certify/Tests/Loop/FinalStage/request.json" "RecSum.exact"

/-- error: {"ok":false,"reason":"loop_fuel.final_evm_ir: the stage_manifest lists no stage EVM3.json","step":"input"} -/
#guard_msgs in
final_stage_of "Certify/Tests/Loop/FinalStage/request.json" "RecSum.upper"

/-- error: {"ok":false,"reason":"loop_fuel.final_evm_ir: Sched.json is a sched stage of the stage_manifest, not an EVM IR stage","step":"input"} -/
#guard_msgs in
final_stage_of "Certify/Tests/Loop/FinalStage/request.json" "RecSum.sched"

end Certify.Tests.Loop.FinalStage
