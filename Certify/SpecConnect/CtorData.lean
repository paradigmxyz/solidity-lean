import Certify.SpecConnect.Probe

/-!
# The constructor's erasure, as data

What the constructor's probe (`Certify.SpecConnect.ctorProbe`, Certify/SpecConnect/ProbeCtor.lean)
gives, and the `ToExpr` instances `certify_spec` states it with. Separate from the probe: the probe
reads `Verify.Generic.CtorWords`, which cannot share an environment with the shape's call route
(both declare `SolidCore.Refinement.Generic.widthsOf_length.match_1_1`), so `certify_spec`
(Certify/SpecConnect/Command.lean) knows this type and finds the probe by name, in the modules that
import `Certify.SpecConnect.Ctor`.
-/

namespace Certify.SpecConnect

open SolidCore.Refinement.Generic

deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.Tag
deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.Fail
deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.SymState
deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.Leaf
deriving instance Lean.ToExpr for SolidCore.Refinement.Generic.Br

/-- The constructor's erasure: its parameters' bounds, the tree and its normal leaf's writes. -/
structure CtorProbe where
  widths : List Nat
  tree : Br
  writes : Writes

end Certify.SpecConnect
