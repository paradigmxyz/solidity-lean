import SolidCore.Refinement.Generic.LoopRun

/-!
# A name for the loop route's runtime semantics, for a single-mode statement

solar's tools/certify/final.py takes its single mode's source semantics as a name applied to the
fuel (`source_sem`), and keeps `solidCoreRuntime` itself for the runtime-only tier of kind
compiled. `runtime` is that semantics, unchanged, under another name, so the per-call statement of
`bump` (a test fixture) is stated over the same source semantics as the loop route's.
-/

namespace Verify.Gas.Loop.Test.BumpInputs

/-- The loop route's runtime semantics, `solidCoreRuntime fuel`. -/
abbrev runtime (fuel : Nat) : SolarTV.Sem := SolidCore.Refinement.Generic.Loop.solidCoreRuntime fuel

end Verify.Gas.Loop.Test.BumpInputs
