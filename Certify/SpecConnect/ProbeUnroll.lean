import Certify.SpecConnect.Probe
import Verify.Generic.UnrollSpec

/-!
# The unrolled-loop stage's probe

With runtime loops of a closed trip count (a module that imports `Verify.Generic.UnrollSpec`), the
generic stage erases every function with its loops unrolled (`Generic.eraseFnL`).
-/

namespace Certify.SpecConnect

open SolidCore.Refinement.Generic

/-- The probe with the unrolled-loop erasure. -/
def probeUnroll (contract? : Except SolidCore.Solidity.TypeCheck.TypeError SolidCore.Solidity.TypeCheck.CheckedContract)
    (fuel : Nat) (b : SolidCore.Spec.Bundle) : Except String Probe :=
  probeWith eraseFnL contract? fuel b

end Certify.SpecConnect
