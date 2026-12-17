import Lean.Data.Json

/-!
# The records the loop and recursion commands print

Every loop and recursion command (`lake exe certify loop-cut`, `loop-obligations`,
`fixed-fuel-verdict`, `any-caller-plan`, `unroll`, `rec-cuts`, ...) prints one JSON record: `{"ok":
true, ..}` with its result, or a refusal `{"ok": false, "step": S, "reason": R}`; the `#certify` loop
parts throw the refusal's text as their error. The records are written and read through these
structures, decoded once. This module imports only Lean's JSON, so the command-line entry points
that import nothing else can read them.
-/

namespace Certify.Loop

open Lean

/-- The field every command record has: whether the command succeeded. -/
structure OkRecord where
  ok : Bool
  deriving FromJson

/-- Whether a command's record says it succeeded (`{"ok": true, ..}`). -/
def recordOk (j : Json) : Bool :=
  match (fromJson? j : Except String OkRecord) with
  | .ok r => r.ok
  | .error _ => false

/-- A command's refusal: the step that refused and why. -/
structure StepRefusal where
  ok : Bool := false
  step : String
  reason : String
  deriving FromJson, ToJson

/-- The refusal's record. -/
def StepRefusal.json (step reason : String) : Json := toJson ({ step, reason } : StepRefusal)

/-- The refusal a text is the record of, if it is one (`ok` false). -/
def StepRefusal.parse? (text : String) : Option StepRefusal :=
  match (Json.parse text >>= fromJson? : Except String StepRefusal) with
  | .ok r => if r.ok then none else some r
  | .error _ => none

end Certify.Loop
