import Certify.Stages.Command
import Certify.Stages.Compare
import Verify.Phase3.RecSum.gen.RecSum.Manifest
import Verify.Phase3.RecSum.Proofs.Execution

/-! # The recursive route's Execution, on RecSum's committed proofs

`certify_execution` on the driver's `asm_cert` document of the route `recursive` (the certificate and
frames of the committed Execution.lean, solar's asm_cert.py `infer_frames`) restates the committed
module: the same declarations, type `Expr`s and definition values (`certify_compare` fails on any
difference). A document whose frames lose a call site is refuted by the kernel's evaluation of
`checkF`, and a route the execution does not take is refused before any declaration. -/

certify_execution SolarTV.Export.RecSum as recsum in Cmd.SolarTV.Milestone.RecSum
  stages SolarTV.Milestone.RecSum from "Certify/Tests/Stages/fixtures/recsum_asm_cert.json"

certify_compare SolarTV.Milestone.RecSum Cmd.SolarTV.Milestone.RecSum ".lake/recsum.execution.json"
  only [code, cert, maxs, heads, frames, check_ok, heads_ok, recsum_bytecode, recsum_bytecode_of_mir]
