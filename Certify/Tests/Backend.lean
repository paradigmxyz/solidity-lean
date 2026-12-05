import Certify.Backend

/-! Tests of `Certify.Backend` that need no backend build: the `backend_output` reader checks every
module's digest; `backend_match` refuses a request without a backend or with a module that is not
imported; retargeting is checked by the kernel, so a proof that relied on what the replaced
constant unfolds to is refused. The composition itself is exercised by the joint check of a run
(the backend's modules and the driver's in one environment). -/

open Certify Certify.Schema Certify.Backend Lean Elab Command Meta

-- The parts' reports go under the build directory, not beside the fixture requests.
set_option certify.reportDir ".lake/build/certify-tests/reports"

/-- info: (fusaka, 1, Backend.Mod) -/
#guard_msgs in #eval show IO Unit from do
  let (r, dir) ← readRequest "Certify/Tests/fixtures/backend/certify_request.json"
  let some (out, _) ← readBackendOutput r dir | throw <| IO.userError "no backend_output"
  IO.println s!"({out.fork}, {out.modules.size}, {out.modules[0]!.name})"

/-- info: backend module Backend.Mod (Certify/Tests/fixtures/backend/Mod.txt): SHA-256 8c4bf44590c452bd90b2c46481f5ebdcebcb67b814d1a6b5b6e620e2d9d99142, the backend_output names 0000000000000000000000000000000000000000000000000000000000000000 -/
#guard_msgs in #eval show IO Unit from do
  let (r, dir) ← readRequest "Certify/Tests/fixtures/backend/certify_request_stale.json"
  try let _ ← readBackendOutput r dir catch e => IO.println e

/-- error: backend_match: the request names no backend_output document -/
#guard_msgs in #certify backend_match "Certify/Tests/fixtures/backend/certify_request_none.json"

/-- error: backend_match: the backend module Backend.Mod is not imported -/
#guard_msgs in #certify backend_match "Certify/Tests/fixtures/backend/certify_request.json"

namespace RetargetTest
def stage : Nat := 3
def stage0 : Nat := 3
def stage1 : Nat := 4
def f (n : Nat) : Nat := n + 1
theorem opaqueUse : f stage = stage + 1 := rfl
theorem valueUse : stage = 3 := rfl
theorem viaValue : f stage = 4 := by rw [valueUse]; rfl
end RetargetTest

/-- Retargets `c` at `target` in place of `RetargetTest.stage`, as `<c>.<suffix>`; the result or the
kernel's refusal. -/
def retargetTest (c target : Name) (suffix : String) : CommandElabM Unit := do
  let isLocal : Name → CoreM Bool := fun n => return (← getEnv).getModuleIdxFor? n |>.isNone
  let st : RetargetState := { subst := ({} : NameMap Name).insert `RetargetTest.stage target }
  try
    let (n, s) ← liftCoreM <| (retargetConst isLocal suffix c none).run st
    logInfo m!"{n}, copies {s.copies.toList}"
  catch _ => logInfo m!"{c} at {target}: refused by the kernel"

/-- info: RetargetTest.opaqueUse.s1, copies [RetargetTest.opaqueUse.s1] -/
#guard_msgs in set_option Elab.async false in #eval retargetTest `RetargetTest.opaqueUse `RetargetTest.stage1 "s1"

/-- info: RetargetTest.valueUse at RetargetTest.stage1: refused by the kernel -/
#guard_msgs in set_option Elab.async false in #eval retargetTest `RetargetTest.valueUse `RetargetTest.stage1 "s1"

/-- info: RetargetTest.valueUse.s0, copies [RetargetTest.valueUse.s0] -/
#guard_msgs in set_option Elab.async false in #eval retargetTest `RetargetTest.valueUse `RetargetTest.stage0 "s0"

-- A proof through a lemma that depends on the replaced constant retargets the lemma first.
/-- info: RetargetTest.viaValue.t0, copies [RetargetTest.valueUse.t0, RetargetTest.viaValue.t0] -/
#guard_msgs in set_option Elab.async false in #eval retargetTest `RetargetTest.viaValue `RetargetTest.stage0 "t0"
