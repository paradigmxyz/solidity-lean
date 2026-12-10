import Certify.SpecConnect.Part
import Certify.SpecConnect.ProbeCtor

/-!
# `#certify spec_connect` for a constructor with arguments

The spec connection's part (Certify/SpecConnect/Part.lean) with the constructor's probe
(`Certify.SpecConnect.ctorProbe`, Certify/SpecConnect/ProbeCtor.lean) and the modules its
declarations name (`Verify.Generic.CtorWords`, `Verify.Spec.TreeArgs`, `Verify.Spec.TreeLoopArgs`).
Separate from `Certify.SpecConnect.Part`: `Verify.Generic.CtorWords` and the shape's call route
(`Verify.ShapeCall`, through `SolidCore.Refinement.Generic.CallSourceRun`) declare the same auxiliary
constant, `SolidCore.Refinement.Generic.widthsOf_length.match_1_1`, so no module imports both, and the
run's Shape imports its SpecConnect. Module plan (`lake exe certify modules`): a run with constructor
widths imports this module in its `NAME.SpecConnect` (or `NAME.LoopSpec`) and `Certify.Shape.Ctor` in
its `NAME.Shape`; every other run imports `Certify.SpecConnect.Part` and `Certify.Shape`.
-/
