import Certify.Loop.Part.Resources

-- The part's report goes under the build directory, not beside the request in the source tree.
set_option certify.reportDir ".lake/build/certify-tests/reports"

/-! The several-function join and the request-native loop gates check work, not its absence:
`certify_loop_parts` refuses no joins, a constant that is no theorem and a theorem that does not
state a join of the run's contract; `#certify loop_parts` and `#certify loop_fuel` refuse a request
that routes no loop function. `isJoinStatement` accepts exactly the statement `certify_loop_join`
gives (`joinType`), without and with a spec bundle, and refuses it with any one part changed: the
contract, the bytecode, the valid calls, the premise (`False`, a strict or a larger bound, a
third binder), the binder's type, the semantics, the allowed statuses, the specification, either
gas number, and the bundle (none for a bundle's statement, a bundle for a plain one, another
bundle). -/

namespace Certify.Tests.Loop.Parts

open Lean Elab Command Meta SolarTV

def src : SolidCore.Solidity.SourceUnit := ⟨[]⟩
def code : ByteArray := .empty
def code' : ByteArray := .empty
def valid (_ : Nat) (_ : Call) : Prop := False
def valid' (_ : Nat) (_ : Call) : Prop := False
def bd : SolidCore.Spec.Bundle := ⟨default, 0⟩
def bd' : SolidCore.Spec.Bundle := ⟨default, 1⟩

/-- `join`'s statement about `C` of `src`, on `code` and `valid`, with Kmax 3 and gas `K * 5 + 7`. -/
def joinTy : Prop := ∀ {K : Nat}, K ≤ 3 → ∃ c, SolidCore.Solidity.TypeCheck.CheckedInput.contract src "C" = .ok c ∧
  SolidCore.Refinement.Shapes.Certified (SolidCore.Refinement.Generic.Loop.solidCoreRuntime (2 ^ 256 + 8)) c code (valid K)
    (fun _ _ => True) (fun _ _ => True) (fun _ => K * 5 + 7)

/-- The same with the bundle `bd`'s allowed statuses and specification in the fixed frame. -/
def joinSpecTy : Prop := ∀ {K : Nat}, K ≤ 3 → ∃ c, SolidCore.Solidity.TypeCheck.CheckedInput.contract src "C" = .ok c ∧
  SolidCore.Refinement.Shapes.Certified (SolidCore.Refinement.Generic.Loop.solidCoreRuntime (2 ^ 256 + 8)) c code (valid K)
    (SolidCore.Refinement.Shapes.bundleAllowed bd (fun _ => SolidCore.Spec.TreeLoop.ctx0))
    (SolidCore.Refinement.Shapes.bundlePost bd (fun _ => SolidCore.Spec.TreeLoop.ctx0) SolidCore.Refinement.Shapes.idStep)
    (fun _ => K * 5 + 7)

/-- The reviewer's `fake`: the conclusion under `False`, without the bound. -/
def fakeTy : Prop := ∀ {K : Nat}, False → ∃ c, SolidCore.Solidity.TypeCheck.CheckedInput.contract src "C" = .ok c ∧
  SolidCore.Refinement.Shapes.Certified (SolidCore.Refinement.Generic.Loop.solidCoreRuntime (2 ^ 256 + 8)) c code (valid K) (fun _ _ => True) (fun _ _ => True) (fun _ => K * 5 + 7)
def strictTy : Prop := ∀ {K : Nat}, K < 3 → ∃ c, SolidCore.Solidity.TypeCheck.CheckedInput.contract src "C" = .ok c ∧
  SolidCore.Refinement.Shapes.Certified (SolidCore.Refinement.Generic.Loop.solidCoreRuntime (2 ^ 256 + 8)) c code (valid K) (fun _ _ => True) (fun _ _ => True) (fun _ => K * 5 + 7)
def largerTy : Prop := ∀ {K : Nat}, K ≤ 4 → ∃ c, SolidCore.Solidity.TypeCheck.CheckedInput.contract src "C" = .ok c ∧
  SolidCore.Refinement.Shapes.Certified (SolidCore.Refinement.Generic.Loop.solidCoreRuntime (2 ^ 256 + 8)) c code (valid K) (fun _ _ => True) (fun _ _ => True) (fun _ => K * 5 + 7)
def thirdTy : Prop := ∀ {K : Nat}, K ≤ 3 → K ≤ 3 → ∃ c, SolidCore.Solidity.TypeCheck.CheckedInput.contract src "C" = .ok c ∧
  SolidCore.Refinement.Shapes.Certified (SolidCore.Refinement.Generic.Loop.solidCoreRuntime (2 ^ 256 + 8)) c code (valid K) (fun _ _ => True) (fun _ _ => True) (fun _ => K * 5 + 7)
def binderTy : Prop := ∀ {K : Fin 4}, K.val ≤ 3 → ∃ c, SolidCore.Solidity.TypeCheck.CheckedInput.contract src "C" = .ok c ∧
  SolidCore.Refinement.Shapes.Certified (SolidCore.Refinement.Generic.Loop.solidCoreRuntime (2 ^ 256 + 8)) c code (valid K.val) (fun _ _ => True) (fun _ _ => True) (fun _ => K.val * 5 + 7)
def semTy : Prop := ∀ {K : Nat}, K ≤ 3 → ∃ c, SolidCore.Solidity.TypeCheck.CheckedInput.contract src "C" = .ok c ∧
  SolidCore.Refinement.Shapes.Certified (SolidCore.Refinement.Generic.Loop.solidCoreRuntime 8) c code (valid K)
    (fun _ _ => True) (fun _ _ => True) (fun _ => K * 5 + 7)
def allowedTy : Prop := ∀ {K : Nat}, K ≤ 3 → ∃ c, SolidCore.Solidity.TypeCheck.CheckedInput.contract src "C" = .ok c ∧
  SolidCore.Refinement.Shapes.Certified (SolidCore.Refinement.Generic.Loop.solidCoreRuntime (2 ^ 256 + 8)) c code (valid K) (fun _ o => o.success = true) (fun _ _ => True) (fun _ => K * 5 + 7)
def postTy : Prop := ∀ {K : Nat}, K ≤ 3 → ∃ c, SolidCore.Solidity.TypeCheck.CheckedInput.contract src "C" = .ok c ∧
  SolidCore.Refinement.Shapes.Certified (SolidCore.Refinement.Generic.Loop.solidCoreRuntime (2 ^ 256 + 8)) c code (valid K) (fun _ _ => True) (fun _ _ => False) (fun _ => K * 5 + 7)
def perIterTy : Prop := ∀ {K : Nat}, K ≤ 3 → ∃ c, SolidCore.Solidity.TypeCheck.CheckedInput.contract src "C" = .ok c ∧
  SolidCore.Refinement.Shapes.Certified (SolidCore.Refinement.Generic.Loop.solidCoreRuntime (2 ^ 256 + 8)) c code (valid K) (fun _ _ => True) (fun _ _ => True) (fun _ => K * 6 + 7)
def exitTy : Prop := ∀ {K : Nat}, K ≤ 3 → ∃ c, SolidCore.Solidity.TypeCheck.CheckedInput.contract src "C" = .ok c ∧
  SolidCore.Refinement.Shapes.Certified (SolidCore.Refinement.Generic.Loop.solidCoreRuntime (2 ^ 256 + 8)) c code (valid K) (fun _ _ => True) (fun _ _ => True) (fun _ => K * 5 + 8)

theorem notAJoin : True := trivial

/-- The parts check's verdict on the type of `n` for the join `jn` of `C` in `src`. -/
def verdict (jn : Certify.Loop.Final.PartJoin) (n : Name) : TermElabM Bool := do
  let ci ← getConstInfo n
  let ty := if ci.isThm then ci.type else ci.value!
  match ← Certify.Loop.Final.isJoinStatement ``src "C" jn ty with
  | .ok b => return b
  | .error e => throwError "the expected join does not elaborate: {e}"

def jn : Certify.Loop.Final.PartJoin :=
  { join := "", code := "Certify.Tests.Loop.Parts.code", valid := "Certify.Tests.Loop.Parts.valid",
    Kmax := 3, per_iteration_gas := 5, exit_gas := 7 }

run_cmd liftTermElabM do
  let spec := { jn with bundle := some "Certify.Tests.Loop.Parts.bd" }
  unless ← verdict jn ``joinTy do throwError "join's statement refused"
  unless ← verdict spec ``joinSpecTy do throwError "the bundle's join statement refused"
  -- The run's contract, bytecode and valid calls.
  if (← Certify.Loop.Final.isJoinStatement ``src "D" jn (← getConstInfo ``joinTy).value!) matches .ok true then
    throwError "another contract accepted"
  if ← verdict { jn with code := "Certify.Tests.Loop.Parts.code'" } ``joinTy then throwError "another bytecode accepted"
  if ← verdict { jn with valid := "Certify.Tests.Loop.Parts.valid'" } ``joinTy then throwError "other valid calls accepted"
  -- The premise and binders.
  for (n, what) in [(``fakeTy, "a False premise (fake)"), (``strictTy, "a strict bound"),
      (``largerTy, "a larger bound"), (``thirdTy, "a third binder"), (``binderTy, "a Fin binder"),
      (``semTy, "another semantics"), (``allowedTy, "other allowed statuses"),
      (``postTy, "another specification"), (``perIterTy, "another per-iteration gas"),
      (``exitTy, "another exit gas"), (``notAJoin, "True")] do
    if ← verdict jn n then throwError "{what} accepted"
  -- The numbers the statement is checked against.
  if ← verdict { jn with Kmax := 4 } ``joinTy then throwError "the join accepted for Kmax 4"
  if ← verdict { jn with per_iteration_gas := 6 } ``joinTy then throwError "the join accepted for per-iteration gas 6"
  if ← verdict { jn with exit_gas := 8 } ``joinTy then throwError "the join accepted for exit gas 8"
  -- The bundle.
  if ← verdict jn ``joinSpecTy then throwError "the bundle's statement accepted without a bundle"
  if ← verdict spec ``joinTy then throwError "the plain statement accepted for a bundle"
  if ← verdict { jn with bundle := some "Certify.Tests.Loop.Parts.bd'" } ``joinSpecTy then
    throwError "another bundle accepted"

/-- error: {"ok":false,"reason":"no loop function's join: the run has no loop route","step":"parts"} -/
#guard_msgs in
certify_loop_parts "{\"contract\":\"C\",\"source\":\"Certify.Tests.Loop.Parts.src\",\"joins\":[]}"

/-- error: {"ok":false,"reason":"Nat: not a theorem","step":"parts"} -/
#guard_msgs in
certify_loop_parts "{\"contract\":\"C\",\"source\":\"Certify.Tests.Loop.Parts.src\",\"joins\":[{\"join\":\"Nat\",\"code\":\"Certify.Tests.Loop.Parts.code\",\"valid\":\"Certify.Tests.Loop.Parts.valid\",\"Kmax\":3,\"per_iteration_gas\":5,\"exit_gas\":7}]}"

/-- error: {"ok":false,"reason":"Certify.Tests.Loop.Parts.notAJoin: not the join of C on Certify.Tests.Loop.Parts.code and Certify.Tests.Loop.Parts.valid with Kmax 3, gas K * 5 + 7","step":"parts"} -/
#guard_msgs in
certify_loop_parts "{\"contract\":\"C\",\"source\":\"Certify.Tests.Loop.Parts.src\",\"joins\":[{\"join\":\"Certify.Tests.Loop.Parts.notAJoin\",\"code\":\"Certify.Tests.Loop.Parts.code\",\"valid\":\"Certify.Tests.Loop.Parts.valid\",\"Kmax\":3,\"per_iteration_gas\":5,\"exit_gas\":7}]}"

/-- error: {"ok":false,"reason":"the request routes no loop function","step":"input"} -/
#guard_msgs in
#certify loop_parts "Certify/Tests/Loop/NoRoutes/request.json"

/-- error: {"ok":false,"reason":"the request routes no loop function","step":"input"} -/
#guard_msgs in
#certify loop_fuel "Certify/Tests/Loop/NoRoutes/request.json"

end Certify.Tests.Loop.Parts
