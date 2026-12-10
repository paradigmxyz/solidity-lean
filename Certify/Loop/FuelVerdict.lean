import Certify.Loop.ResourcesCore
import Certify.Loop.LoopFuel

/-!
# The fixed-fuel verdict's evaluated entry point

`lake exe certify fixed-fuel-verdict` (`Certify/Loop/ResourcesCli.lean`) imports this module at run time
and evaluates `verdictLine` in the interpreter, so the executable links no proof library. The
input is a `loop_fuel` document (its keys checked for duplicates, its envelope checked; `Certify.Loop.LoopFuel`)
or fixed_fuel's legacy obligation record (`Certify.Loop.Obligation`), which only an input of the
legacy record's form is read as (`isLegacyForm`). Both verdicts are
`Verify.Gas.FixedFuel.verdictOf`'s: `{"ok":true,"verdict":"bounded","G":G}`, or the refusal
`{"ok":false,"step":"resource","reason":…}` with fixed_fuel.py's reason.
-/

namespace Certify.Loop.Resources

open Lean Certify.Loop

/-- The refusal record at step `resource`. -/
def resourceRefusal (reason : String) : Json := StepRefusal.json "resource" reason

/-- The verdict of fixed_fuel's legacy obligation record, as the CLI prints it, and the exit code. -/
def verdictReport (j : Json) : Json × UInt32 :=
  match Obligation.ofLegacy j with
  | .error e => (resourceRefusal s!"input: {e}", 2)
  | .ok ob =>
    match ob.check with
    | .ok G => (Json.mkObj [("ok", true), ("verdict", "bounded"), ("G", toJson G)], 0)
    | .error r => (resourceRefusal r, 2)

/-- The verdict of a `loop_fuel` document (`LoopFuel.verdict`), and the exit code. -/
def documentReport (j : Json) : Json × UInt32 :=
  match LoopFuel.ofDocument j with
  | .error e => (resourceRefusal s!"input: {e}", 2)
  | .ok f =>
    match f.verdict with
    | .ok G => (Json.mkObj [("ok", true), ("verdict", "bounded"), ("G", toJson G)], 0)
    | .error r => (resourceRefusal r, 2)

/-- The line `fixed-fuel-verdict` prints for an input's JSON text: a legacy obligation when the
input has the legacy record's form (`isLegacyForm`), else a document. -/
def verdictLine (text : String) : String :=
  match Certify.Schema.parseDocument text with
  | .error e => (resourceRefusal s!"input: {e}").compress
  | .ok j => (if isLegacyForm j then verdictReport j else documentReport j).1.compress

end Certify.Loop.Resources
