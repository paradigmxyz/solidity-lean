import Lean
import Certify.Statement.Companion
import Certify.Audit.NonVacuity
import Certify.Backend.Inhabit

/-!
# The backend's non-vacuity companions

Each proposition the backend parts publish (`Certify.Backend.Statement`: the composition
`<main>.Statement` and the receipt's `Statement`) has its companion: `<ns>.Satisfiable`, the
instance of the statement's own hypotheses (`certify_sat%`, in the run's module
`Backend.<Contract>Satisfiable`, which does not see the proofs), and the theorem
`<ns>.satisfiable`. `proveCompanion` declares the theorem and refuses, with the class
`nonvacuity_missing` or `nonvacuity_failed`, unless the companion holds:

1. `<ns>.Satisfiable` is in the environment and linked to `<ns>.Statement`
   (`Certify.Audit.NonVacuity.linked`: a definition of an imported module whose value is the
   instance of the statement's value, recomputed here), before any proof is tried: a namesake
   proposition (`True`, another statement's instance) is refused;
2. the proof the part gives (a message whose code is the exact runtime bytes and whose call is one
   the driver's statement covers, a gas within the limit, and the headline at that point) is
   elaborated against the constant `<ns>.Satisfiable` and checked by the kernel;
3. `Certify.Audit.NonVacuity.holds`: `<ns>.satisfiable` proves exactly `<ns>.Satisfiable`, with
   the three axioms.

`certify_backend_sat [p₁, …] with [w₁, …]` proves an instance: a goal that is the type of a whole
proof `pᵢ` (another companion's instance, such as the driver's `Final.satisfiable` for the published
statement's conjunct of a receipt) is closed by it, else its conjunction is split and each side
treated the same; every conjunct left is closed by `certify_sat` (`Certify.Statement.Companion`) with the proofs as facts, the
data witnesses `wᵢ`, and `genericValid_inst` for a valid call's parts.
-/

namespace Certify.Backend

open Lean Meta Elab Tactic

/-- Closes `g` by a whole proof among `ps` whose type is its goal (up to unfolding), else splits its
`∧` (as `whnfR` reads it) and does the same for each side: the goals left, in order. -/
partial def closeOrSplit (ps : Array Expr) (g : MVarId) : MetaM (List MVarId) := do
  for p in ps do
    let s ← saveState
    if ← g.withContext (do isDefEq (← inferType p) (← g.getType)) then
      g.assign p
      return []
    s.restore
  let ty ← whnfR (← instantiateMVars (← g.getType))
  if ty.isAppOfArity ``And 2 then
    let a := ty.getArg! 0
    let b := ty.getArg! 1
    let ga ← g.withContext (mkFreshExprMVar a)
    let gb ← g.withContext (mkFreshExprMVar b)
    g.assign (mkApp4 (mkConst ``And.intro) a b ga gb)
    return (← closeOrSplit ps ga.mvarId!) ++ (← closeOrSplit ps gb.mvarId!)
  return [g]

/-- `certify_backend_sat [p₁, …] with [w₁, …]`: the instance in the goal (the module docs). -/
syntax (name := backendSat) "certify_backend_sat" " [" term,* "]" " with " "[" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| certify_backend_sat [$ps,*] with [$ws,*]) => do
    let g ← getMainGoal
    let wholes ← g.withContext do
      ps.getElems.filterMapM fun p => do
        try
          let e ← instantiateMVars (← Term.withoutErrToSorry <| elabTerm p none)
          pure (if e.hasExprMVar || e.hasSyntheticSorry then none else some e)
        catch _ => pure none
    let rest ← closeOrSplit wholes g
    for l in rest do
      setGoals [l]
      evalTactic (← `(tactic| certify_sat [$ps,*] with [$ws,*] from [Certify.Statement.Companion.genericValid_inst]))
    setGoals []

/-- The class of a companion that is not there or not proved. -/
def missingClass : String := "nonvacuity_missing"

/-- `ns.satisfiable : ns.Satisfiable`, proved by `proof` (a term elaborated against the constant
`ns.Satisfiable`, in the command's scope), once `ns.Satisfiable` is linked to `ns.Statement`; then
`holds`. Its axioms, or the class and why not (the module docs). Nothing is declared unless the
proof checks. -/
def proveCompanion (ns : Name) (proof : Term) : Command.CommandElabM (Except (String × String) (Array Name)) := do
  let satC := ns ++ `Satisfiable
  let satT := ns ++ `satisfiable
  unless (← getEnv).contains satC do
    return .error (missingClass, s!"{satC} is not in the environment: the instance of {ns ++ `Statement}'s hypotheses is not defined (import the run's Satisfiable module)")
  if let .error e ← Command.liftTermElabM (Certify.Audit.NonVacuity.linked ns) then
    return .error e
  try
    Command.liftTermElabM do
      Term.withDeclName satT do
        Term.withoutErrToSorry do
          let ty := mkConst satC
          let v ← Term.elabTermEnsuringType proof ty
          Term.synthesizeSyntheticMVarsNoPostponing
          let v ← instantiateMVars v
          if v.hasMVar || v.hasSorry then
            throwError "the proof of {satC} has holes or a sorry"
          addDecl (.thmDecl { name := satT, levelParams := [], type := ty, value := v })
  catch e =>
    return .error (missingClass, s!"the witnesses do not close {satC}: {← e.toMessageData.toString}")
  Command.liftTermElabM (Certify.Audit.NonVacuity.holds ns)

end Certify.Backend
