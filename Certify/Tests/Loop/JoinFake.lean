import Certify.Loop.Final

/-! The several-function join refuses a theorem that only looks like a join: the reviewer's `fake`,
whose premise is `False` instead of the bound `K ≤ Kmax`, states the join's conclusion about the
run's contract, bytecode and valid calls and is closed under Lean's three axioms, and
`certify_loop_parts` refuses it, because it compares the whole bounded statement
(`Certify.Loop.Final.joinType`). A bundle the environment does not declare is refused too. -/

namespace Certify.Tests.Loop.JoinFake

open SolarTV

def src : SolidCore.Solidity.SourceUnit := ⟨[]⟩
def code : ByteArray := .empty
def valid (_ : Nat) (_ : Call) : Prop := False

/-- The join's conclusion under a false premise (Kmax 3, gas `K * 5 + 7`). -/
theorem fake {K : Nat} (h : False) :
    ∃ c, SolidCore.Solidity.TypeCheck.CheckedInput.contract src "C" = .ok c ∧
      SolidCore.Refinement.Shapes.Certified (SolidCore.Refinement.Generic.Loop.solidCoreRuntime (2 ^ 256 + 8)) c
        code (valid K) (fun _ _ => True) (fun _ _ => True) (fun _ => K * 5 + 7) :=
  False.elim h

/-- error: {"ok":false,"reason":"Certify.Tests.Loop.JoinFake.fake: not the join of C on Certify.Tests.Loop.JoinFake.code and Certify.Tests.Loop.JoinFake.valid with Kmax 3, gas K * 5 + 7","step":"parts"} -/
#guard_msgs in
certify_loop_parts "{\"contract\":\"C\",\"source\":\"Certify.Tests.Loop.JoinFake.src\",\"joins\":[{\"join\":\"Certify.Tests.Loop.JoinFake.fake\",\"code\":\"Certify.Tests.Loop.JoinFake.code\",\"valid\":\"Certify.Tests.Loop.JoinFake.valid\",\"Kmax\":3,\"per_iteration_gas\":5,\"exit_gas\":7}]}"

/-- error: {"ok":false,"reason":"Certify.Tests.Loop.JoinFake.fake: the expected join does not elaborate: Unknown identifier `Certify.Tests.Loop.JoinFake.noBundle`","step":"parts"} -/
#guard_msgs in
certify_loop_parts "{\"contract\":\"C\",\"source\":\"Certify.Tests.Loop.JoinFake.src\",\"joins\":[{\"join\":\"Certify.Tests.Loop.JoinFake.fake\",\"code\":\"Certify.Tests.Loop.JoinFake.code\",\"valid\":\"Certify.Tests.Loop.JoinFake.valid\",\"Kmax\":3,\"per_iteration_gas\":5,\"exit_gas\":7,\"bundle\":\"Certify.Tests.Loop.JoinFake.noBundle\"}]}"

end Certify.Tests.Loop.JoinFake
