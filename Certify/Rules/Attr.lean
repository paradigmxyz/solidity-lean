import Lean
import Aesop

/-!
# Certify's rule sets: declarations

The simp sets and the Aesop rule set that `certify_vc` (`Certify/Rules.lean`) proves verification
conditions with. They are declared here and filled in `Certify/Rules.lean`: a simp attribute or an
Aesop rule set can only be used in a module that imports its declaration.

* `certify_unfold`: the library's wrappers around a function's spec that a VC unfolds before it
  evaluates anything (`FnSpec.noSucc`, `ctxAt`, the value guard of a nonpayable function).
* `certify_tree`: the evaluation equations of the erased tree and its observable.
* `certify_spec`: the evaluation equations of the spec language (`Bundle.sat`, `eval`, `mkEnv`, …).
* `certify_arith`: word arithmetic below `2 ^ 256` (packed fields, masks, powers).
* Aesop rule set `certify`: the finishing rules of the leaf goals a tree VC splits into, with their
  priorities; `certify_leaf`: the extra rules of a goal no tree VC covers (`rfl`, `decide`, the
  disjuncts of an `Or`).
-/

register_simp_attr certify_unfold
register_simp_attr certify_tree
register_simp_attr certify_spec
register_simp_attr certify_arith

declare_aesop_rule_sets [certify, certify_leaf]

/-- The heartbeat budget (in thousands, as `maxHeartbeats`) of one `certify_vc` call, never above what is
left of the enclosing `maxHeartbeats`: it only lowers the limit; `0` keeps the enclosing limit. -/
register_option certify.maxHeartbeats : Nat := {
  defValue := 0
  descr := "(certify) heartbeats, in thousands, one certify_vc call may use; only lowers maxHeartbeats"
}

initialize Lean.registerTraceClass `certify
