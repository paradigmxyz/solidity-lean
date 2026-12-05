import Certify.Shape
import Certify.Tests.Footprint.Run.Xk.Lowering
import Certify.Tests.Footprint.Run.Xk.Stages
import Certify.Tests.Footprint.Run.Xk.Gen
import Certify.Tests.Footprint.Run.Xk.SpecConnect

/-! # The Shape part on an `asm_cert` of the route `knownContexts`

The flat run's program, spec and witness, whose `asm_cert` is the checker with known contexts'
(Certify/Tests/Footprint/Run/Docs.lean, `xk`): the part declares `cx` and `kn`, `check_ok` by the kernel's
evaluation of `AssembleCtxKnown.checkXK`, `rejects` with `checkXK`, `gas_le` on `gasBoundL cx.base N`, and
`published` by `certifiedUnderXK_of_refines`; Certify/Tests/Footprint/Run/Xk/Check.lean checks its
statement is the flat run's. Before this route was composed the part refused the run: "the request
names no asm_cert of the loop checker (route loop or known)". -/

#certify shape ".lake/build/certify-tests/footprint_run/xk/request.json"
