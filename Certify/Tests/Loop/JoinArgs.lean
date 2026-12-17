import Certify.Loop.Final

/-!
# The join's call premises for several ABI arguments

`certify_loop_join`'s `hsub` and `value` proofs (loop_final.py's `hsub_proof` and `value_proof`) for
one to four uint256 arguments and each limit argument: each must prove its premise of
`Verify.Phase3.Route.final_of_obl_spec` (and the other joins: the same premise) and
`SolidCore.Spec.TreeLoop.certified_ctx0` over the valid calls `validBody` states (the body of the
`Valid` the resource and valid modules state). No recorded run has a loop function with more than one
argument, so this module is the check that the text builds; it builds only if every case checks.
-/

namespace Certify.Tests.Loop.JoinArgs

open Lean Elab Command
open Certify.Loop Certify.Loop.Final

set_option hygiene false

elab "#certify_test_join_args " n:num idx:num : command => do
  let c : CallShape := { sel := 0xb20eb4c4, nargs := n.getNat, limit := { index := idx.getNat } }
  let body ← liftMacroM (validBody c)
  let hsub ← parseTerm "join" (hsubText c.nargs)
  let value ← parseTerm "join" (valueText c.nargs)
  let ws : Array Term := (List.replicate c.nargs (2 ^ 256 - 1)).toArray.map Certify.Loop.Final.num
  let sel := Certify.Loop.Final.num c.sel
  let nn := Certify.Loop.Final.num c.nargs
  let v := mkIdent (Name.mkSimple s!"valid_{c.nargs}_{c.limit.index}")
  let n0 := (← get).messages.toList.length
  elabCommand (← `(command| section))
  elabCommand (← `(command| open SolarTV SolarTV.Machine SolidCore.Refinement))
  elabCommand (← `(command| def $v (K : Nat) (call : Call) : Prop := $body))
  elabCommand (← `(command| set_option Elab.async false in
    example (K : Nat) : ∀ call : Call, $v K call → ∃ σ args, args.length = $nn ∧
        (∀ a ∈ args, a < 2 ^ 256) ∧ SolidCore.Refinement.Generic.argsClean [$ws,*] args = true ∧
        call = Verify.LoopSource.Generic.selCall $sel σ args :=
      $hsub))
  elabCommand (← `(command| set_option Elab.async false in
    example (K : Nat) : ∀ call : Call, $v K call → call.callvalue = 0 :=
      $value))
  elabCommand (← `(command| end))
  match ← errorsSince n0 with
  | [] => logInfo s!"ok: {c.nargs} arguments, limit a{c.limit.index}"
  | e :: _ => throwError s!"{c.nargs} arguments, limit a{c.limit.index}: {e}"

#certify_test_join_args 1 0
#certify_test_join_args 2 0
#certify_test_join_args 2 1
#certify_test_join_args 3 1
#certify_test_join_args 4 3

end Certify.Tests.Loop.JoinArgs
