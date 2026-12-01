/-! # Every premise the audit registers names a real constant

`lake env lean tests/certify/PremiseRegistry.lean` after building the modules it imports: it fails
when a name in `Certify.Audit.Premises.registry` is not a constant of the modules that define the
premises, which would leave the premise recognised only by a name pattern or not at all. -/
import Certify.Audit.Premises
import Verify.Spec.TrustedBase.Hypotheses
import Verify.Spec.Hash
import Verify.Spec.TreeMap
import Verify.Spec.TreeMapNested
import Verify.Spec.HashScope
import Verify.Spec.HashScopeFinite
import Verify.Spec.HashScopeCheck
import Verify.Spec.TreeFrom
import Verify.ShapeCall
import SolidCore.Refinement.Solar.AssembleCallSeg
import SolidCore.Refinement.Solar.AssembleCallIn
import SolidCore.Refinement.Solar.AssembleCallOpen
import SolidCore.Refinement.Solar.AssembleRevertCall
import SolidCore.Refinement.Solar.AssembleCallPre
import SolidCore.Refinement.Solar.AssembleCallStaticRunner
import SolidCore.Refinement.Solar.AssembleCallCut
import SolidCore.Refinement.Solar.AssembleCreateRunF
import SolidCore.Refinement.Solar.AssembleCallValueSeg
import SolidCore.Refinement.Solar.AssembleCreateSeg
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let missing := Certify.Audit.Premises.registry.filter fun (n, _) => !env.contains n
  IO.println s!"REGISTRY: {Certify.Audit.Premises.registry.length} entries, missing {missing.length}: {missing.map (·.1)}"
  unless missing.isEmpty do throwError "premise registry names constants that do not exist: {missing.map (·.1)}"

