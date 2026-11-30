import Certify.Rules.Attr
import Verify.Spec.Tree
import Verify.Spec.TreeFrom
import Verify.Spec.TreeMap
import Verify.Spec.TreeMapNested
import Verify.Spec.TreeSucceeds
import Verify.Spec.TreeSucceedsTry
import Verify.Spec.PackedFacts
import Verify.Spec.MulFacts
import Verify.ShapeSpecExport
import Verify.ShapeSpecExportTac

/-!
# Certify's rule sets and `certify_vc`

One entry tactic, `certify_vc`, for every verification condition the certify driver states about a
function's spec, in place of the tactic cascades it used to print (`first | tree_meets_fixed [..] |
tree_meets_fixed_packed [..]`, `first | rfl | decide | omega`, `first | exact Or.inl rfl | exact
Or.inr (by simp ..)`, `simp [..] at hi <;> omega`). It works as Veil's VC tactics do:

1. **What to unfold comes from the goal, not from the caller.** The definitions to unfold are the
   entry's spec data the goal reaches: every constant of type `Bundle`, `FnSpec`, `Tree` or `Ctx`
   defined by the entry (in this module or a module of the same root, as the driver lays out
   `Certified/<name>/`), closed under their values, plus the simp set `certify_unfold` of the
   library's wrappers (`FnSpec.noSucc`, `ctxAt`, the value guard). `certify_vc [h, ..]` adds lemmas.
2. **The VC generator is chosen by the goal's head**, with the separation hypothesis of the
   mappings it reads taken from the context:
   * `TreeMeetsFixed` / `TreeMeets`: the steps of `tree_meets_fixed` (Verify/Spec/Tree.lean,
     `treeMeetsStepsWith`), with the large simplification budget of `tree_meets_fixed_packed` and
     each leaf closed by `certify_close`. This one run proves what the cascade `first |
     tree_meets_fixed | tree_meets_fixed_packed` proved: the second alternative runs the same steps
     with a larger step budget and a closer that tries `omega` first, so it proves every goal the
     first does; `certify_close` tries every closer the second did, in the same order first.
     With `MapSlotsSeparated` / `NestedSlotsSeparated` in the context: `tree_meets_map`
     (`tree_meets_map'` for a spec without its succeeds-if conditions) / `tree_meets_map2`.
   * `TreeSucceeds`: `tree_succeeds_try` (`tree_succeeds_map` with a separation hypothesis).
   * `TreeMeetsFrom` and `∀ a, a < 2 ^ 160 → a ≠ selfAddress → TreeSucceedsAt ..`: the caller
     `a` introduced with `a % 2 ^ 256 = a`, then the steps above.
   * `SolidCore.Spec.Pre` (the non-vacuity witness): `spec_pre_zero`.
   * `Bundle.satAll` (the witness's succeeds-if conditions, or a precondition's requires and
     invariants on a given call): `spec_sat`, the bundle and its spec data unfolded and the
     conditions evaluated; a condition that does not evaluate to true is the error.
   * Anything else (`certify_leaf`): each hypothesis that mentions the entry's spec data simplified
     with it (`simp [..] at h`), then the goal (`simp [..]`), then Aesop over the rule sets
     `certify` and `certify_leaf` (Aesop's own simp and unfolding off).
3. **Leaves are closed by one Aesop rule set** (`certify`), whose priorities replace the order of
   the old `first | ..` alternatives: `omega` is safe and runs first; the closers of packed fields,
   products and words follow as unsafe rules, most likely first.
4. **It fails loudly.** A leaf no rule closes is an error that prints the leaf; a run out of
   heartbeats is an error naming the generator and the budget (`set_option certify.maxHeartbeats N`,
   in thousands as `maxHeartbeats`; `0` keeps the enclosing `maxHeartbeats`), never a silent
   timeout. `set_option trace.certify true` reports the generator chosen and the definitions unfolded.
-/

namespace SolidCore.Spec

open SolarTV SolidCore.Refinement SolidCore.Refinement.Abi SolidCore.Refinement.Generic
open SolidCore.Solidity

/-! ## The simp sets -/

attribute [certify_unfold] FnSpec.noSucc
attribute [certify_unfold] ctxAt
attribute [certify_unfold] SolidCore.Refinement.Shapes.valueGuarded
attribute [certify_unfold] SolidCore.Refinement.Shapes.valueZero

attribute [certify_tree] Tree.eval WExpr.eval Generic.BinOp.eval UnOp.eval Generic.wordSize Res.obs
  Writes.store words_byteOf List.getD_cons_zero List.getD_cons_succ

attribute [certify_spec] Bundle.satAll Bundle.sat eval evalList Env.bind slotOf mkEnv Env.cur
  SolidCore.Spec.BinOp.apply Ty.ofBits Ty.ofWord toWord decodeWords words wordMod ofProp_ne_zero

attribute [certify_arith] toNat_natCast_emod_lit toNat_natCast_emod toNat_ofNat_emod toNat_zero_emod
  toNat_one_emod ite_mod_nat ite10_eq_zero_iff
attribute [certify_arith] reduceLandLowMask reduceLorHighMask

end SolidCore.Spec

namespace Certify.Rules

open Lean Meta Elab Tactic

/-! ## The finishing rules (Aesop rule set `certify`) -/

/-- Linear arithmetic over `Nat` and `Int`: closes most leaves, so it runs first. -/
@[aesop safe 0 tactic (rule_sets := [certify])]
def closeOmega : TacticM Unit := do evalTactic (← `(tactic| omega))

/-- Packed fields read back, then products (`packed_close`, Verify/Spec/PackedFacts.lean). -/
@[aesop unsafe 90% tactic (rule_sets := [certify])]
def closePacked : TacticM Unit := do evalTactic (← `(tactic| packed_close))

/-- Products of words and solc's checked multiplication (`mul_close`, Verify/Spec/MulFacts.lean). -/
@[aesop unsafe 80% tactic (rule_sets := [certify])]
def closeMul : TacticM Unit := do evalTactic (← `(tactic| mul_close))

/-- The hypotheses contradict each other or decide the goal by simplification. -/
@[aesop unsafe 70% tactic (rule_sets := [certify])]
def closeSimpAll : TacticM Unit := do evalTactic (← `(tactic| (simp_all; done)))

/-- Simplification, then linear arithmetic. -/
@[aesop unsafe 60% tactic (rule_sets := [certify])]
def closeSimpAllOmega : TacticM Unit := do evalTactic (← `(tactic| (simp_all; omega)))

/-- Words below `2 ^ 256` and the case split of the hypotheses (`spec_word_close`,
Verify/Spec/TreeSucceeds.lean). -/
@[aesop unsafe 50% tactic (rule_sets := [certify])]
def closeWord : TacticM Unit := do evalTactic (← `(tactic| spec_word_close))

/-- Simplification, then `spec_word_close`. -/
@[aesop unsafe 40% tactic (rule_sets := [certify])]
def closeSimpAllWord : TacticM Unit := do evalTactic (← `(tactic| (simp_all; spec_word_close)))

/-! ## The rules of other goals (Aesop rule set `certify_leaf`) -/

/-- An equation of closed terms, by definitional unfolding. -/
@[aesop safe 1 tactic (rule_sets := [certify_leaf])]
def closeRfl : TacticM Unit := do evalTactic (← `(tactic| rfl))

/-- A decidable closed proposition, by its `Decidable` instance. -/
@[aesop safe 2 tactic (rule_sets := [certify_leaf])]
def closeDecide : TacticM Unit := do evalTactic (← `(tactic| decide))

/-- The left disjunct first (`fs.succeedsIf = []` of a function without succeeds-if conditions). -/
@[aesop unsafe 60% tactic (rule_sets := [certify_leaf])]
def splitOrLeft : TacticM Unit := do evalTactic (← `(tactic| apply Or.inl))

/-- Then the right disjunct. -/
@[aesop unsafe 50% tactic (rule_sets := [certify_leaf])]
def splitOrRight : TacticM Unit := do evalTactic (← `(tactic| apply Or.inr))

/-- Close a leaf of a tree VC by the rule set `certify`, or fail with the leaf. -/
elab "certify_close" : tactic => do
  let g ← getMainGoal
  try
    evalTactic (← `(tactic| aesop (rule_sets := [-default, -builtin, certify])
      (config := { terminal := true, warnOnNonterminal := false, enableSimp := false, enableUnfold := false, maxRuleApplications := 64 })))
  catch _ =>
    throwError "certify_vc: no rule of the set `certify` closes the leaf{indentD (MessageData.ofGoal g)}"

/-! ## What `certify_vc` unfolds -/

/-- The types of the spec data `certify_vc` unfolds. -/
def specDataTypes : Array Name :=
  #[``SolidCore.Spec.Bundle, ``SolidCore.Spec.FnSpec, ``SolidCore.Refinement.Generic.Tree,
    ``SolidCore.Spec.Ctx]

/-- The roots of the libraries the checks are built on: their spec data (such as the loop route's
`TreeLoop.ctx0`) is never an entry's. -/
def libraryRoots : List Name :=
  [`Init, `Lean, `Std, `Mathlib, `Batteries, `Aesop, `Qq, `Plausible, `SolidCore, `Verify, `Certify,
   `SolarTV, `EvmYul, `EvmRules, `Loom]

/-- Whether `c` is defined by the entry being checked: in this module, in a module of the same
root (the driver writes an entry's modules under one root, `Certified/<name>/`), or in a module
outside the libraries' roots. The last case covers a module whose root differs from the entry's
(a check in `Certify.Tests`, a file elaborated outside a library, or a core module in one root and
its exported spec in another, as the committed `events` contract has). -/
def isEntryConst (env : Environment) (root : Name) (c : Name) : Bool :=
  if c.isInternal then false else
  match env.getModuleIdxFor? c with
  | none => true
  | some idx => match env.header.moduleNames[idx.toNat]? with
    | some m => m.getRoot == root || !libraryRoots.contains m.getRoot
    | none => false

/-- The entry's spec data that `es` reach: constants of a type in `specDataTypes` defined by the
entry, closed under their definitions' values, in the order found. -/
def specData (es : Array Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let root := (← getMainModule).getRoot
  let mut out : Array Name := #[]
  let mut seen : NameSet := {}
  let mut todo : List Name := es.toList.flatMap fun e => e.getUsedConstants.toList
  repeat
    match todo with
    | [] => break
    | c :: rest =>
      todo := rest
      if seen.contains c then continue
      seen := seen.insert c
      unless isEntryConst env root c do continue
      let some (.defnInfo info) := env.find? c | continue
      let some k := info.type.getAppFn.constName? | continue
      unless specDataTypes.contains k do continue
      out := out.push c
      todo := info.value.getUsedConstants.toList ++ todo
  return out

/-- The simp lemmas of a VC: the set `certify_unfold`, the entry's spec data and `extra`. -/
def vcLemmas (names : Array Name) (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) :
    MetaM (Syntax.TSepArray `Lean.Parser.Tactic.simpLemma ",") := do
  let mut xs : Array (TSyntax `Lean.Parser.Tactic.simpLemma) :=
    #[← `(Lean.Parser.Tactic.simpLemma| certify_unfold)]
  for n in names do
    xs := xs.push (← `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):ident))
  return Syntax.TSepArray.ofElems (xs ++ extra)

/-- The first local hypothesis whose type's head is `k`. -/
def findHyp (k : Name) : MetaM (Option Ident) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).getAppFn.isConstOf k then
      return some (mkIdent d.userName)
  return none

/-! ## The generators -/

/-- The steps of a `TreeMeetsFixed` (`fixed`) or `TreeMeets` goal: its intros, then those of
`tree_meets_fixed` with `tree_meets_fixed_packed`'s budget, each leaf closed by `certify_close`. -/
def meetsTactic (ds : Syntax.TSepArray `Lean.Parser.Tactic.simpLemma ",") (fixed : Bool)
    (pre : Array (TSyntax `tactic) := #[]) : MacroM (TSyntax `tactic) := do
  let intro ← if fixed then `(tactic| intro args s iargs pre hl hargs hs hdec hst ht hreq hinv)
    else `(tactic| intro args s iargs pre g hl hargs hs hdec hst ht hreq hinv)
  SolidCore.Spec.seqTactics (pre ++ #[intro] ++
    (← SolidCore.Spec.treeMeetsStepsWith ds (← `(tactic| certify_close)) true))

/-- The caller's intros of a goal from every caller (`TreeMeetsFrom`, `TreeSucceedsAt`). -/
def callerIntro : MacroM (Array (TSyntax `tactic)) := return #[
  ← `(tactic| intro a ha hne),
  ← `(tactic| have hca : a % 2 ^ 256 = a := Nat.mod_eq_of_lt (by omega))]

/-- Run `k` (the generator `what`) within `certify.maxHeartbeats`; running out of heartbeats or
recursion depth is an error naming the generator, the budget and the goal. -/
def withBudget (what : String) (k : TacticM Unit) : TacticM Unit := do
  let b := certify.maxHeartbeats.get (← getOptions)
  let g ← getMainGoal
  let mh ← getMaxHeartbeats
  let budget := if b == 0 then s!"maxHeartbeats {mh / 1000}"
    else s!"certify.maxHeartbeats {b}"
  let run : TacticM Unit := if b == 0 then k else
    withTheReader Core.Context (fun c => { c with maxHeartbeats := b * 1000 }) (withCurrHeartbeats k)
  let run : TacticM Unit := do
    run
    -- A nested `by` that fails elaborates to `sorry` with its error; Aesop can drop that error
    -- with the rule's state. Refuse any proof that holds a `sorry`.
    if (← instantiateMVars (mkMVar g)).hasSorry then
      throwError "certify_vc: {what} left a `sorry` in the proof of{indentD (MessageData.ofGoal g)}"
  tryCatchRuntimeEx run fun e => do
    if e.isRuntime then
      throwError "certify_vc: {what} ran out of its budget ({budget}) on{indentD (MessageData.ofGoal g)}\n{e.toMessageData}"
    else
      throwError "certify_vc: {what} does not prove the goal{indentD (MessageData.ofGoal g)}\n{e.toMessageData}"

/-- The head constant of the goal's conclusion under its binders. -/
def conclusionHead (t : Expr) : MetaM (Option Name) :=
  forallTelescope t fun _ b => return b.getAppFn.constName?

/-- `certify_vc` (`certify_vc [h, ..]` with extra simp lemmas): prove the goal by the generator its
head selects, or fail with the unsolved goal. See the module's documentation. -/
syntax (name := certifyVc) "certify_vc" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

@[tactic certifyVc] def evalCertifyVc : Tactic := fun stx => withMainContext do
  -- The optional group ` [ lemmas ]` is a node of three (bracket, lemmas, bracket), or empty.
  let extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma) :=
    if stx[1].getNumArgs == 3 then stx[1][1].getSepArgs.map (⟨·⟩) else #[]
  -- The target without the annotations `intro` and `have` may leave on it.
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData.cleanupAnnotations
  let head := tgt.getAppFn.constName?
  let concl ← conclusionHead tgt
  let isTree := head == some ``SolidCore.Spec.TreeMeetsFixed || head == some ``SolidCore.Spec.TreeMeets ||
    head == some ``SolidCore.Spec.TreeSucceeds || head == some ``SolidCore.Spec.TreeMeetsFrom ||
    head == some ``SolidCore.Spec.Pre || head == some ``SolidCore.Spec.Bundle.satAll ||
    concl == some ``SolidCore.Spec.TreeSucceedsAt
  -- A tree VC unfolds what its goal reaches; any other goal also what its hypotheses reach.
  let mut es := #[tgt]
  unless isTree do
    for d in ← getLCtx do
      unless d.isImplementationDetail do es := es.push (← instantiateMVars d.type)
  let names ← specData es
  trace[certify] "goal head {head}; unfolding {names}"
  let ds ← vcLemmas names extra
  let nested ← findHyp ``SolidCore.Spec.NestedSlotsSeparated
  let flat ← findHyp ``SolidCore.Spec.MapSlotsSeparated
  let (what, tac) ← match head with
  | some ``SolidCore.Spec.TreeMeetsFixed =>
    match nested, flat with
    | some h, _ => pure ("tree_meets_map2", ← `(tactic| tree_meets_map2 [$ds,*] $h))
    | none, some h =>
      if (tgt.getArg! 1).getAppFn.isConstOf ``SolidCore.Spec.FnSpec.noSucc then
        pure ("tree_meets_map'", ← `(tactic| tree_meets_map' [$ds,*] $h))
      else pure ("tree_meets_map", ← `(tactic| tree_meets_map [$ds,*] $h))
    | none, none => pure ("tree_meets_fixed", ← liftMacroM (meetsTactic ds true))
  | some ``SolidCore.Spec.TreeMeets => pure ("tree_meets", ← liftMacroM (meetsTactic ds false))
  | some ``SolidCore.Spec.TreeSucceeds =>
    match nested, flat with
    | some h, _ => pure ("tree_succeeds_map", ← `(tactic| (have hsep' := SolidCore.Spec.NestedSlotsSeparated.map $h; tree_succeeds_map [$ds,*] hsep')))
    | none, some h => pure ("tree_succeeds_map", ← `(tactic| tree_succeeds_map [$ds,*] $h))
    | none, none => pure ("tree_succeeds_try", ← `(tactic| tree_succeeds_try [$ds,*]))
  | some ``SolidCore.Spec.TreeMeetsFrom =>
    let ds' := Syntax.TSepArray.ofElems (ds.getElems.push (← `(Lean.Parser.Tactic.simpLemma| hca)))
    pure ("tree_meets_fixed from every caller", ← liftMacroM (do meetsTactic ds' true (← callerIntro)))
  | some ``SolidCore.Spec.Pre => pure ("spec_pre_zero", ← `(tactic| spec_pre_zero [$ds,*]))
  | some ``SolidCore.Spec.Bundle.satAll => pure ("spec_sat", ← `(tactic| (spec_sat [$ds,*]; done)))
  | _ =>
    if concl == some ``SolidCore.Spec.TreeSucceedsAt then
      pure ("tree_succeeds_try from every caller", ← liftMacroM (do
        SolidCore.Spec.seqTactics ((← callerIntro) ++ #[← `(tactic| tree_succeeds_try [$ds,*])])))
    else
      pure ("certify_leaf", ← `(tactic| aesop
        (rule_sets := [-default, certify, certify_leaf])
        (config := { terminal := true, warnOnNonterminal := false, enableSimp := false, enableUnfold := false, maxRuleApplications := 200 })))
  trace[certify] "generator {what}"
  withBudget what do
    -- A leaf first simplifies, with the default simp set and the entry's spec data, each hypothesis
    -- that mentions that data (such as an index bound past the spec list, which it refutes), as
    -- `simp [..] at h` does even when the goal depends on `h`; Aesop's own simp is off.
    if what == "certify_leaf" then
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        unless ← isProp d.type do continue
        unless (← instantiateMVars d.type).getUsedConstants.any names.contains do continue
        let h := mkIdent d.userName
        try evalTactic (← `(tactic| simp [$ds,*] at $h:ident)) catch _ => pure ()
        if (← getUnsolvedGoals).isEmpty then return
      -- Then the goal, with the same lemmas; what is left goes to Aesop.
      try evalTactic (← `(tactic| simp [$ds,*])) catch _ => pure ()
      if (← getUnsolvedGoals).isEmpty then return
    evalTactic tac

end Certify.Rules
