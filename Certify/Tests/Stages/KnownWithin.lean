import SolidCore.Refinement.Solar.AssembleCtxKnownExample
import SolidCore.Refinement.Solar.AssembleCtxKnownWithin

/-! # Non-vacuity of the checker with known contexts at every gas

`AssembleCtxKnown.within_of_checkXK` (the equivalence direction the Shape part's route `knownContexts`
rests on) with every hypothesis instantiated with concrete values: the accepted twin of
`AssembleCtxKnownExample` (its program, exact bytecode and certificate, `check_ok` by the kernel's
evaluation of `checkXK`), an oracle with EthLib's caller and hash, a call whose run ends within two
blocks (`hit`), and EthLib's run of the exact bytecode at the gas bound (`forward_of_checkXK`'s
instance). The conclusion is then its left disjunct: that run's result is SolarTV's. -/

namespace Certify.Tests.Stages.KnownWithin

open SolidCore.Refinement.Solar SolidCore.Refinement.Solar.AssembleLoop
open SolidCore.Refinement.Solar.AssembleCtxKnown SolidCore.Refinement.Solar.AssembleCtxKnownExample

/-- `within_of_checkXK` with every hypothesis instantiated. -/
theorem within_of_checkXK_nonvacuous :
    SolarTV.Machine.observe call result.2 result.1 = SolarTV.Machine.observe call result.2 result.1 ∨
      ((SolarTV.Machine.observe call result.2 result.1).success = false ∧
        (SolarTV.Machine.observe call result.2 result.1).storage =
          SolarTV.slotValue call.storage ∧
        (SolarTV.Machine.observe call result.2 result.1).logs = []) :=
  within_of_checkXK check_ok oracle (fun _ => Assemble.ethOracle_ok _) (fun h => absurd h reads_off)
    call 2 result hit (gasBoundL cx.base 2) _ forward_of_checkXK_nonvacuous

/-- info: 'Certify.Tests.Stages.KnownWithin.within_of_checkXK_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms within_of_checkXK_nonvacuous

end Certify.Tests.Stages.KnownWithin
