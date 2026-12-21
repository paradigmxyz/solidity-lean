import Certify.Shape
import Certify.Statement.Command
import Verify.Generic.Expected
import Verify.ShapeBundle
import Verify.ShapeSpecExport
import Verify.ShapeGeneric
import Verify.Spec.TreeMap
import Verify.Spec.GhostStep
import Certify.Tests.Stages.Support
import Certify.Tests.Footprint.Run.Xk.Lowering
import Certify.Tests.Footprint.Run.Xk.Stages
import Certify.Tests.Footprint.Run.Xk.Gen
import Certify.Tests.Footprint.Run.Xk.SpecConnect

/-! # The context routes' refusal controls

The run with known contexts' modules (Certify/Tests/Footprint/Run/Xk) with the requests
`writeControls` wrote (Certify/Tests/Footprint/Run/Docs.lean), each naming another `asm_cert`:

* a `knownContexts` certificate whose check fails (its memory bound 0, below the 64 bytes the program
  hashes): the Shape part is refused at `check_ok`, the kernel's evaluation of `checkXK` being false;
* a `knownContexts` certificate whose gas bound is one below the checker's gas at the final EVM IR's
  fuel: refused (`gas`) before anything is declared;
* the route `runContexts`: its checker proves no gas bound, so the Shape part refuses it with the
  hypothesis it cannot discharge (the statement's resources), and the Statement part refuses it as
  giving no gas bound;
* the route `boundedMemory`: its forward theorem runs each call from that call's own gas under a
  per-call premise, and it has no theorem below that gas, so both parts refuse it the same way.

Each control is refuted by the part's own reason (`certify_expect_failure`), never by a resource
limit, and leaves no declaration behind. -/

-- A knownContexts certificate whose check fails: refused by the kernel's evaluation of checkXK.
certify_expect_failure "checkXK" in
#certify shape ".lake/build/certify-tests/footprint_run/xk/request_low.json"

-- A knownContexts certificate whose gas bound is below the checker's.
certify_expect_failure "is below the checker's" in
#certify shape ".lake/build/certify-tests/footprint_run/xk/request_gas_low.json"

-- The route runContexts: no gas bound to discharge the statement's resources.
certify_expect_failure "the route runContexts (AssembleCtx.checkX) is not composed with the shape" in
#certify shape ".lake/build/certify-tests/footprint_run/xk/request_run.json"

certify_expect_failure "the route runContexts states no gas bound" in
#certify statement ".lake/build/certify-tests/footprint_run/xk/request_run.json"

-- The route boundedMemory: each call's own gas, under a per-call premise.
certify_expect_failure "the route boundedMemory (AssembleCtxMem.checkXM) is not composed with the shape" in
#certify shape ".lake/build/certify-tests/footprint_run/xk/request_mem.json"

certify_expect_failure "the route boundedMemory states no gas bound" in
#certify statement ".lake/build/certify-tests/footprint_run/xk/request_mem.json"
