import Certify.Audit.Replay

/-! A joint replay must accept exactly the original proofs. These are
small, complete closures, including the same names in two submissions. -/

namespace Certify.Tests.ReplayGroup

open Lean Certify.Audit.Replay

def Fact : Prop := Nat.succ 9 ≠ 0
theorem common : Fact := Nat.succ_ne_zero _

namespace Left
def Statement : Prop := Fact
theorem final : Statement := common
def Satisfiable : Prop := True
theorem satisfiable : Satisfiable := True.intro
end Left

namespace Right
def Statement : Prop := Fact ∧ Fact
theorem final : Statement := ⟨common, common⟩
def Satisfiable : Prop := True
theorem satisfiable : Satisfiable := True.intro
end Right

private def job (p : Plan) (other : Name) : ReplayJob :=
  ⟨p, fun lookup => do
    if (lookup other).isSome then throw "proof from another store"
    unless (lookup ``common).isSome do throw "missing common proof"⟩

run_cmd do
  let env ← getEnv
  let left ← IO.ofExcept <| plan env ``Left.final ``Left.Statement none none
  let right ← IO.ofExcept <| plan env ``Right.final ``Right.Statement none none
  let a := job left ``Right.final
  let b := job right ``Left.final
  let joint ← runTogether env #[a, b]
  unless joint.sharedProofs > 0 && joint.results.size == 2 do
    throwError "did not replay common proofs"
  for j in #[a, b], r in joint.results do
    let (exit, log, proofs) ← runShardChecking j.plan 0 1 j.inspect
    unless exit == 0 && log == r.log && proofs == r.proofs do
      throwError "joint replay changed the receipt"
  let corrupted ← IO.ofExcept <| plan env ``Left.final ``Left.Statement
    (some (``Left.final, ``Left.satisfiable)) none
  -- Same path and theorem name, different bodies. The good submission
  -- must not discharge the malformed theorem of the other submission.
  let bad := job corrupted ``Right.final
  let deny := { b with inspect := fun _ => .error "rejected by consumer" }
  for jobs in [#[a, bad], #[bad, a], #[a, deny], #[]] do
    let accepted ← try
      discard (runTogether env jobs)
      pure true
    catch _ => pure false
    if accepted then throwError "accepted a malformed group"

-- A nested inductive creates an auxiliary recursor in the kernel even
-- when only the second closure mentions it by name.
inductive Rose where
  | node : List Rose → Rose

namespace Bare
def Statement : Prop := Rose.node [] = Rose.node []
theorem final : Statement := rfl
def Satisfiable : Prop := True
theorem satisfiable : Satisfiable := True.intro
end Bare

namespace Recursive
noncomputable def count : List Rose → Nat :=
  @Rose.rec_1 (fun _ => Nat) (fun _ => Nat) (fun _ n => n + 1) 0 (fun _ _ x y => x + y)
def Statement : Prop := count [] = 0
theorem final : Statement := rfl
def Satisfiable : Prop := True
theorem satisfiable : Satisfiable := True.intro
end Recursive

run_cmd do
  let env ← getEnv
  let first ← IO.ofExcept <| plan env ``Bare.final ``Bare.Statement none none
  let second ← IO.ofExcept <| plan env ``Recursive.final ``Recursive.Statement none none
  let aux := ``Rose.rec_1
  if first.closure.contains aux || !(first.closure.contains ``Rose) then
    throwError "expected only the type in the first closure"
  let some (.recInfo r) := second.closure[aux]? | throwError "missing nested recursor"
  let a : ReplayJob := ⟨first, fun _ => .ok ()⟩
  let b : ReplayJob := ⟨second, fun _ => .ok ()⟩
  for pair in [#[a, b], #[b, a]] do
    let both ← runTogether env pair
    for j in pair, result in both.results do
      let (status, log, proofs) ← runShardChecking j.plan 0 1 j.inspect
      unless status == 0 && log == result.log && proofs == result.proofs do
        throwError "joint nested replay changed the receipt"
  let malformed := second.closure.insert aux (.recInfo { r with type := .sort .zero })
  let bad := { b with plan := { second with closure := malformed } }
  let accepted ← try
    discard (runTogether env #[a, bad])
    pure true
  catch _ => pure false
  if accepted then throwError "accepted a replaced nested recursor"

end Certify.Tests.ReplayGroup
