import Certify.Rules

/-!
# `certify_meets`: the one tactic the spec connection proves its tree obligations with

`certify_meets [ds] h?` closes the spec connection's obligations on an erased tree: `TreeMeets`,
`TreeMeetsFixed` (with or without `FnSpec.noSucc`) and `TreeSucceeds`, unfolding `ds`. It is the
connection's single hook for them, and expands to the rule-set tactic `certify_vc [ds]`
(Certify/Rules.lean), which picks the tree generator by the goal and reads a separation hypothesis
(`MapSlotsSeparated`, `NestedSlotsSeparated`) from the context; `h`, when given, must be one in the
context. There is no fallback: a goal `certify_vc` leaves fails with its unsolved leaf.
-/

namespace Certify.SpecConnect

/-- `certify_meets [ds] h?`: prove a spec obligation on an erased tree (see the module doc). -/
syntax (name := certifyMeets) "certify_meets" " [" Lean.Parser.Tactic.simpLemma,* "]" (ppSpace colGt term:max)? : tactic

macro_rules
  | `(tactic| certify_meets [$ds,*] $[$_h]?) => `(tactic| certify_vc [$ds,*])

end Certify.SpecConnect
