import Certify.Rules

/-!
# `certify_meets`: the one tactic the spec connection proves its tree obligations with

`certify_meets [ds] h?` closes the spec connection's obligations on an erased tree: `TreeMeets`,
`TreeMeetsFixed` (with or without `FnSpec.noSucc`) and `TreeSucceeds`, unfolding `ds`. It is the
connection's single hook for them, and expands to the rule-set tactic `certify_vc [ds]`
(Certify/Rules.lean), which picks the tree generator by the goal and reads a separation hypothesis
(`MapSlotsSeparated`, `NestedSlotsSeparated`) from the context; `h`, when given, must be one in the
context. There is no fallback: a goal `certify_vc` leaves fails with its unsolved leaf.

This module also registers guarded terminal Aesop rules in the `certify` rule set (below
`closeOmega`, `closePacked`, and `closeMul`, and above `closeSimpAll`) to close leaves involving:
* variable divisors (`a / b`, `a % b`) and narrow-width masks (`x &&& (2^k - 1)`, `uint8`..`uint128`)
  via `div_bounds` + `omega`;
* logical implications (`==>`, i.e. `P → Q`) in goals and hypotheses via bounded case-splitting
  followed by `omega` / `simp_all`.
-/

namespace Certify.SpecConnect

open Lean Meta Elab Tactic SolidCore.Spec

/-- Close variable-divisor (`a / b`, `a % b`) and narrow-width masked-word leaves using
`div_bounds` and `omega`. Runs only when a division or remainder pair appears in the goal
or local context, and refuses any proof containing `sorry`. -/
@[aesop unsafe 75% tactic (rule_sets := [certify])]
def closeDivBounds : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let mut pairs := SolidCore.Spec.divModPairs (← instantiateMVars (← getMainTarget)) #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      pairs := SolidCore.Spec.divModPairs (← instantiateMVars d.type) pairs
  if pairs.isEmpty then
    throwError "closeDivBounds: no div/mod terms"
  evalTactic (← `(tactic| (
    (try simp only [SolidCore.Spec.reduceLandLowMask, SolidCore.Spec.toNat_natCast_emod_lit] at *)
    (try simp (disch := omega) only [Nat.mod_eq_of_lt] at *)
    div_bounds
    first | omega | (simp_all; omega))))
  unless (← getUnsolvedGoals).isEmpty do
    throwError "closeDivBounds: unsolved goals remain"
  if (← instantiateMVars (mkMVar g)).hasSorry then
    throwError "closeDivBounds: proof contains sorry"

/-- Close implication (`==>`) leaves: introduces non-dependent `Prop → Prop` goals and splits at
most 4 non-dependent `Prop → Prop` hypotheses (`imp_iff_not_or`), then finishes with `omega` /
`simp_all`. Fails immediately if no implication is present, and refuses any proof with `sorry`. -/
@[aesop unsafe 72% tactic (rule_sets := [certify])]
def closeImplies : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let mut progress := false
  let tgt ← instantiateMVars (← getMainTarget)
  if let .forallE _ dom body _ := tgt then
    if !body.hasLooseBVars && (← isProp dom) then
      evalTactic (← `(tactic| intro))
      progress := true
  let mut splitCount := 0
  for d in ← getLCtx do
    if d.isImplementationDetail || splitCount ≥ 4 then continue
    let ty ← instantiateMVars d.type
    if let .forallE _ dom body _ := ty then
      if !body.hasLooseBVars && (← isProp dom) && (← isProp body) then
        let h := mkIdent d.userName
        evalTactic (← `(tactic| rw [imp_iff_not_or] at $h:ident))
        splitCount := splitCount + 1
        progress := true
  unless progress do
    throwError "closeImplies: no implication found"
  evalTactic (← `(tactic| (
    (try simp only [SolidCore.Spec.reduceLandLowMask, SolidCore.Spec.toNat_natCast_emod_lit] at *)
    (try simp (disch := omega) only [Nat.mod_eq_of_lt] at *)
    casesm* _ ∨ _, _ ∧ _ <;>
      first | omega | (simp_all; done) | (simp_all; omega) | (div_bounds; omega))))
  unless (← getUnsolvedGoals).isEmpty do
    throwError "closeImplies: unsolved goals remain"
  if (← instantiateMVars (mkMVar g)).hasSorry then
    throwError "closeImplies: proof contains sorry"

/-- `certify_meets [ds] h?`: prove a spec obligation on an erased tree (see the module doc). -/
syntax (name := certifyMeets) "certify_meets" " [" Lean.Parser.Tactic.simpLemma,* "]" (ppSpace colGt term:max)? : tactic

macro_rules
  | `(tactic| certify_meets [$ds,*] $[$_h]?) => `(tactic| certify_vc [$ds,*])

end Certify.SpecConnect
