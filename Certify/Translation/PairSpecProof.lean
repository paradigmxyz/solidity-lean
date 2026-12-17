import Certify.Translation.PairAssertions
import Certify.Translation.CutProof
import Certify.SpecConnect.Command

/-!
# Closing a property with a relational exit

The exit assertion is proved for arbitrary additional local words,
under facts that the invariant sequents must establish. The original
call variables retain the same arity, ABI types, bounds and meaning as
in an ordinary tree proof. The second check uses a concrete call only
for the separately required proof of a feasible success.
-/

namespace Certify.Translation.Policy
open Lean Meta Elab Command
open SolidCore.Spec SolidCore.Refinement.Generic Verify.LoopSource.Equiv

/-- Expose each conjunct before simplifying the branches. Otherwise the
simplifier may use one equality to rewrite the rest of a conjunction and
lose the separate bounds the arithmetic proof needs. -/
private def separateFacts (ds : Syntax.TSepArray `Lean.Parser.Tactic.simpLemma ",") :
    MacroM (Array (TSyntax `tactic)) := return #[
  ← `(tactic| simp only [$ds,*, Paired.All, Inv.F.Holds, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx),
  ← `(tactic| repeat obtain ⟨step, hx⟩ := hx)]

private def extraDefs (ds : Syntax.TSepArray `Lean.Parser.Tactic.simpLemma ",") :
    MacroM (Syntax.TSepArray `Lean.Parser.Tactic.simpLemma ",") := do
  let extra := #[← `(Lean.Parser.Tactic.simpLemma| hca),
    ← `(Lean.Parser.Tactic.simpLemma| List.cons_append),
    ← `(Lean.Parser.Tactic.simpLemma| List.nil_append)]
  return Syntax.TSepArray.ofElems (ds.getElems ++ extra)

private def exitSteps (ds : Syntax.TSepArray `Lean.Parser.Tactic.simpLemma ",") :
    MacroM (TSyntax `tactic) := do
  seqTactics (#[← `(tactic| intro a ha hne suffix args s iargs pre hl hargs hs hdec hst ht hreq hinv hx),
    ← `(tactic| have hca : a % 2 ^ 256 = a := Nat.mod_eq_of_lt (by omega))] ++
    -- On a nonterminal branch, the stopping fact can still contain
    -- overflow tests wrapped as word-valued conditionals. Split those
    -- hypotheses too, not just the exit tree and the success predicate.
    (← separateFacts ds) ++ (← treeMeetsStepsWith (← extraDefs ds)
      (← `(tactic| first | omega | (split_ifs at * <;> omega) | certify_close)) true))

private def successSteps (ds : Syntax.TSepArray `Lean.Parser.Tactic.simpLemma ",") :
    MacroM (TSyntax `tactic) := do
  let defs ← extraDefs ds
  seqTactics (#[← `(tactic| intro a ha hne suffix args s iargs pre hl hargs hs hdec hst ht hreq hinv hx hsi),
    ← `(tactic| have hca : a % 2 ^ 256 = a := Nat.mod_eq_of_lt (by omega))] ++
    (← separateFacts ds) ++ #[← `(tactic| simp only [Nat.reducePow] at hs),
    ← chainTactics (← decodeArgs defs)] ++
    (← succeedsSteps defs false true) ++
    #[← `(tactic| all_goals ((try split_ifs) <;> (try rfl) <;>
      simp_all [$ds,*, WExpr.eval, SolidCore.Refinement.Generic.BinOp.eval,
        SolidCore.Refinement.Generic.UnOp.eval, SolidCore.Refinement.Generic.wordSize,
        Bundle.satAll, Bundle.sat, SolidCore.Spec.eval, mkEnv, Env.cur,
        SolidCore.Spec.BinOp.apply, ofProp_ne_zero] <;> omega))])

elab "certify_exit" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  let t ← liftMacroM (exitSteps ds)
  Certify.Rules.withBudget "loop postcondition" (Tactic.evalTactic t)

elab "certify_exit_success" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  let t ← liftMacroM (successSteps ds)
  Certify.Rules.withBudget "loop success" (Tactic.evalTactic t)

set_option hygiene false in
def exitCmds (mod bundleRef : Name) (job : SpecConnect.Fn) :
    CommandElabM (Array (String × Syntax)) := do
  let id := fun (tag : String) => SpecConnect.loc s!"{job.fid}_{tag}"
  let t := id "tree_from"
  let facts := id "exit_facts"
  let f := id "spec"
  let n := SpecConnect.num job.arity
  let modSpec := mkIdent (mod ++ `spec)
  let b := mkIdent bundleRef
  let ds ← SpecConnect.lemmas #[t, facts, f, modSpec, b, ← `(SolidCore.Spec.ctxAt)]
  let mut out : Array (String × Syntax) := #[]
  if job.nsi > 0 then
    out := out.push ("exit_post", ← `(theorem $(id "exit_post") :
        Certify.Translation.Policy.MeetsExit spec ($f).noSucc $n $facts $t := by
        certify_exit [SolidCore.Spec.FnSpec.noSucc, $ds,*]))
    out := out.push ("exit_success", ← `(theorem $(id "exit_success") :
        Certify.Translation.Policy.SucceedsExit spec $f $n $facts $t := by
        certify_exit_success [$ds,*]))
    out := out.push ("meets_exit", ← `(theorem $(id "meets_from") :
        Certify.Translation.Policy.MeetsExit spec $f $n $facts $t :=
        Certify.Translation.Policy.meetsOf $(id "exit_post") $(id "exit_success")))
  else
    out := out.push ("meets_exit", ← `(theorem $(id "meets_from") :
        Certify.Translation.Policy.MeetsExit spec $f $n $facts $t := by
        certify_exit [$ds,*]))
  return out.push ("value_refuses", ← SpecConnect.refusalCmd mod bundleRef job)

theorem validEmpty : Paired.Valid [] := by simp [Paired.Valid]

def checkPaired (root ns : Name) (s b f t w key live meets paid : Expr) (spec : FnSpec)
    (j : Nat) (data : Assertions) : MetaM Expr := do
  let p := data.pair
  let entry := Cyclic.entryName (root ++ `runtime) j
  let k := toExpr (spec.selector, spec.params.length)
  let wd := toExpr p.loop
  let path := toExpr p.path
  let tree := mkConst ``SolidCore.Refinement.Generic.Tree
  let checked ← byConversion root (ns ++ `tree) (mkApp (mkConst ``Option [0]) tree)
    (mkApp4 (mkConst ``exitTree) s k path wd) (mkApp2 (mkConst ``Option.some [0]) tree t)
  let runs := mkAppN (mkConst ``realizesExit) #[s, k, Certify.Loop.cutExpr data.cut, path, wd,
    toExpr p.hint, mkConst (entry ++ `inferred.ss), t, mkConst (entry ++ `source.checked),
    mkConst (entry ++ `inferred.valid), checked]
  let goals := Paired.invariantGoals spec.params.length p.loop data.facts
  let inv ← if goals.isEmpty then pure (mkConst ``validEmpty) else do
    liftM <| liftCommandElabM (Cyclic.declareSeqs (ns ++ `induction) goals)
    pure (mkConst (ns ++ `induction.valid))
  let yes := fun (id : Name) (test : Expr) =>
    byConversion root (ns ++ id) (mkConst ``Bool) test (mkConst ``Bool.true)
  let reached ← yes `success (mkApp5 (mkConst ``Witness.reaches) w f wd t (toExpr data.limit))
  let refuses ← yes `paid (mkApp2 (mkConst ``rejectsValue) s f)
  return mkAppN (mkConst ``pairedPolicy) #[s, b, f, w, wd, t, toExpr data.facts,
    toExpr data.limit, key, live, runs, inv, reached, refuses, meets, paid]

end Certify.Translation.Policy
