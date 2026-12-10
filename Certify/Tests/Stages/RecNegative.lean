import Certify.Tests.Stages.Support
import Verify.Phase3.RecSum.gen.RecSum.Manifest
import Verify.Phase3.RecSum.Proofs.Stages
import Verify.Phase3.RecSum.gen.RecSum.Bytecode

/-! # Refusals of the recursive route's Execution

* frames without the recursive call site: the kernel's evaluation of `checkF` is `false`;
* an `asm_cert` document of the route `contexts`: refused before any declaration (the route is read,
  never inferred);
* an unknown route: refused by the reader (the document's form). -/

certify_expect_failure "decide" in
certify_execution SolarTV.Export.RecSum as recsum in Neg1.SolarTV.Milestone.RecSum
  stages SolarTV.Milestone.RecSum from "Certify/Tests/Stages/fixtures/recsum_asm_cert_noframe.json"

certify_expect_failure "the execution takes the route loop, recursive, runContexts, knownContexts or boundedMemory" in
certify_execution SolarTV.Export.RecSum as recsum in Neg2.SolarTV.Milestone.RecSum
  stages SolarTV.Milestone.RecSum from "Certify/Tests/Stages/fixtures/recsum_asm_cert_contexts.json"

certify_expect_failure "asm_cert.route: unknown" in
certify_execution SolarTV.Export.RecSum as recsum in Neg3.SolarTV.Milestone.RecSum
  stages SolarTV.Milestone.RecSum from "Certify/Tests/Stages/fixtures/recsum_asm_cert_cut.json"
