import Certify.Statement.Command
import Certify.Audit.NonVacuity
import Certify.Rules

/-!
# The non-vacuity companion's proof: `certify_sat` and `#certify companion`

Every published statement has a companion (docs/CERTIFICATION_TARGET.md, "Non-vacuity";
`Certify.Audit.NonVacuity`): `Certified.NAME.Final.Satisfiable`, the instance of the statement's
hypotheses, written `certify_sat% Certified.NAME.Final.Statement` in the run's module
`NAME.Satisfiable` (which imports only `NAME.Statement` and `Certify.Audit.NonVacuity`), and the
theorem `Certified.NAME.Final.satisfiable` that proves it, in the run's module `NAME.Companion`,
which `NAME.Final` imports:

    #certify companion "<request>"

elaborates, against the constant `Satisfiable` itself (as `certify_final` elaborates against
`Statement`), the proof the statement's mode gives (`Plan.sat`): the witnesses the run already
has, closed by `certify_sat`. A mode with no witnesses for its shape yet, or witnesses that do not
close the instance, is refused with the class `nonvacuity_missing` and why, and nothing is
declared: no unchecked proof stands in for the companion.

`certify_sat` proves whatever instance the goal holds, so the part first requires `Satisfiable` to
be linked to the headline (`Certify.Audit.NonVacuity.linked`): a definition of an imported module
whose value is the instance of `Statement`'s value, recomputed here. A namesake `Satisfiable`
(`True`, or another statement's instance) is refused with the class `nonvacuity_failed`, before any
proof is tried. A run's `NAME.Companion` imports this module (`Certify.Modules` plans
`NAME.Satisfiable` and `NAME.Companion` before `NAME.Final`).

`certify_sat [f₁, …] using [c₁, …] with [w₁, …] from [d₁, …]` proves an instance, a tree of `∃`, `∧`
and `True` over leaves:

1. each fact `fᵢ` (a proof the run has: a valid call, the succeeds witness, the spec's coverage,
   the claim at the default context) becomes a hypothesis, and every hypothesis that is a
   conjunction or an existential is split, as `obtain` would;
2. each lemma `dᵢ` derives a fact from every hypothesis its first explicit argument takes (the
   same predicate), its other explicit arguments closed by `decide`: `genericValid_inst` gives a
   valid call's instance from the valid call, its bound on the argument words kept whole (an empty
   list for a function with no parameters). A derived fact is kept whole;
3. the goal is searched depth first, with backtracking: `True` closes; `A ∧ B` is `A`, then `B`;
   `∃ x : α, P x` is first closed by a whole hypothesis of its type (a derived fact: its call
   and its parts stay together), else it is `P ?x` for a metavariable the leaves below assign (the
   call a valid-call fact is about, the contract the source's check gives), else `P wᵢ` for each
   data witness `wᵢ` of type `α` (`Context.default`, an argument word); a leaf is closed by each
   hypothesis of its type in turn; one that no hypothesis closes while it still has a witness
   metavariable is closed by `rfl` (the one value it names, such as the covered context) or else
   waits until the others are closed (an argument word is pinned by the constructor's run before its
   bound is checked); then by each closer `cᵢ` the mode gives (a term elaborated against the leaf:
   the valid call of an entry, `valid_of_find`), then by `rfl`, `Nat.le_refl` (a gas bound),
   `Nat.zero_le`, `Nat.two_pow_pos` (a word below its width), `List.Mem.head` (the first entry), the
   empty list's membership (`Spec.Assumed` of no assumptions) and, on a leaf with no metavariable
   and no local, `decide` and `certify_vc`, each within a bounded number of heartbeats;
4. it succeeds only when every leaf is closed and every witness is assigned.

Nothing here is trusted: the theorem is checked by the kernel against `Satisfiable`, whose value
`check-final` recomputes from the statement (`NonVacuity.check`).
-/

set_option hygiene false

namespace Certify.Statement.Companion

open Lean Meta Elab Tactic

/-- The heartbeats (in thousands) one closer may take on a leaf, so that a leaf no witness closes
fails fast instead of evaluating the source's checker. -/
def leafBudget : Nat := 2000

/-- The heartbeats (in thousands) the whole search may take: an instance the witnesses do not
close is refused in bounded time, as `nonvacuity_missing`, not as a timeout. -/
def searchBudget : Nat := 200000

/-- `k` within `budget` heartbeats (in thousands), and never past what is left of the enclosing
limit (the request's `maxHeartbeats`, which a part sets): a budget only lowers the limit. -/
def capped {α} (budget : Nat) (k : TacticM α) : TacticM α := do
  let c ← readThe Core.Context
  let used := (← IO.getNumHeartbeats) - c.initHeartbeats
  let own := budget * 1000
  -- `maxHeartbeats` 0 is no limit; what is left of a limit is at least one heartbeat, never 0.
  let lim := if c.maxHeartbeats == 0 then own else max 1 (min own (c.maxHeartbeats - used))
  withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := lim }) k

/-- `k` within `budget` heartbeats (in thousands, `capped`); false when it throws or runs out. -/
def bounded (k : TacticM Bool) (budget : Nat := leafBudget) : TacticM Bool :=
  tryCatchRuntimeEx (capped budget k) (fun _ => pure false)

/-- Closes `g` by the term `t`, elaborated against `g`'s type (its holes unify with the goal's
witness metavariables); false when it does not elaborate or leaves a hole. -/
def closeBy (g : MVarId) (t : Term) : TacticM Bool := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  try
    let e ← Term.withoutErrToSorry <| Tactic.elabTermEnsuringType t ty
    let e ← instantiateMVars e
    if e.hasSyntheticSorry then return false
    unless (← getMVars e).isEmpty do return false
    g.assign e
    return true
  catch _ => return false

/-- Closes `g` by a hypothesis of its context whose type is the goal's (up to unfolding). -/
def closeByHyp (g : MVarId) : TacticM Bool := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← isProp d.type do continue
    let s ← saveState
    if ← isDefEq d.type ty then
      g.assign d.toExpr
      return true
    s.restore
  return false

/-- The closers after the hypotheses, in order (the module docs); `ground` when the leaf has no
witness metavariable left. -/
def closers (ground : Bool) : TacticM (Array Term) := do
  let always : Array Term := #[← `(rfl), ← `(Nat.le_refl _), ← `(Nat.zero_le _),
    ← `(Nat.two_pow_pos _), ← `(List.Mem.head _), ← `(fun _ h => nomatch h), ← `(fun _ h => by cases h)]
  if ground then return always ++ #[← `(by decide), ← `(by certify_vc)] else return always

/-- Splits every hypothesis of `g` that is a conjunction or an existential. -/
partial def splitHyps (g : MVarId) : MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← whnfR (← instantiateMVars d.type)
    if t.isAppOfArity ``And 2 || t.isAppOfArity ``Exists 2 then
      let gs ← g.cases d.fvarId
      if h : gs.size = 1 then return ← splitHyps gs[0].mvarId
  return g

/-- A valid call's instance, from the valid call: `certify_sat%` keeps `genericValid`'s bound on the
argument words, `∀ a ∈ args, a < 2 ^ 256`, whole (a constraint over a list the instance fixes), so it
holds for a function with no parameters too, whose argument list is empty. The derived fact states
the parts as an existential, which the search closes whole. -/
theorem genericValid_inst {fns : List SolidCore.Refinement.Abi.Fn} {s : List (Nat × Nat)}
    {call : SolarTV.Call} (h : SolidCore.Refinement.Shapes.genericValid fns s call) :
    ∃ σ v, SolidCore.Refinement.Generic.Covers s σ ∧ v < 2 ^ 256 ∧ ∃ fn ∈ fns, ∃ args : List Nat,
      args.length = fn.params.length ∧ (∀ a ∈ args, a < 2 ^ 256) ∧
      call = { calldata := SolidCore.Refinement.Abi.calldata fn.sel args, callvalue := v, storage := σ } := by
  obtain ⟨σ, v, hc, hv, fn, hfn, args, hl, ha, hcall⟩ := h
  exact ⟨σ, v, hc, hv, fn, hfn, args, hl, ha, hcall⟩

/-- The hypotheses of `g`'s context, in order. -/
def hypsOf (g : MVarId) : MetaM (Array LocalDecl) := g.withContext do
  return (← getLCtx).foldl (init := #[]) fun acc d => if d.isImplementationDetail then acc else acc.push d

/-- The facts each lemma of `ds` derives (the module docs, step 2): from every hypothesis whose
type has the head of the lemma's first explicit argument and unifies with it, the lemma's other
explicit arguments closed by `decide`, each attempt within a bounded number of heartbeats. -/
def deriveFrom (g : MVarId) (ds : Array Term) : TacticM MVarId := do
  let mut g := g
  for f in ds do
    for d in ← hypsOf g do
      let s ← saveState
      let r? ← g.withContext <| tryCatchRuntimeEx (capped (leafBudget * 25) do
        try
          let fe ← instantiateMVars (← Term.withoutErrToSorry <| Tactic.elabTerm f none)
          let (xs, bis, concl) ← forallMetaTelescopeReducing (← inferType fe)
          let some k := (List.range bis.size).find? (bis[·]! == .default) | return none
          let want ← instantiateMVars (← inferType xs[k]!)
          let have_ ← instantiateMVars d.type
          unless want.getAppFn.isConst && want.getAppFn.constName? == have_.getAppFn.constName? do
            return none
          unless ← isDefEq want have_ do return none
          xs[k]!.mvarId!.assign d.toExpr
          for j in [0:xs.size] do
            if j == k || bis[j]! != .default then continue
            let p ← instantiateMVars (← inferType xs[j]!)
            if p.hasExprMVar then return none
            let m ← mkFreshExprMVar p
            unless (← Tactic.run m.mvarId! (Tactic.evalTactic (← `(tactic| decide +kernel)))).isEmpty do
              return none
            xs[j]!.mvarId!.assign m
          let v ← instantiateMVars (mkAppN fe xs)
          let ty ← instantiateMVars concl
          if v.hasExprMVar || ty.hasExprMVar then return none
          return some (v, ty)
        catch _ => return none) (fun _ => pure none)
      match r? with
      | some (v, ty) => let (_, g') ← g.note `derived v (some ty); g := g'
      | none => s.restore
  return g

/-- The depth-first search of `certify_sat` over the open goals (each with whether it already
waited once): `data` the data witnesses, `root` the instance's proof, `fuel` the steps left. -/
partial def search (mine data : Array Term) (root : Expr) (goals : List (MVarId × Bool)) (fuel : Nat) :
    TacticM Bool := do
  if fuel == 0 then return false
  match goals with
  | [] => return !(← instantiateMVars root).hasExprMVar
  | (g, waited) :: rest =>
    if ← g.isAssigned then return ← search mine data root rest (fuel - 1)
    let ty ← g.withContext do whnfR (← instantiateMVars (← g.getType))
    if ty.isConstOf ``True then
      g.assign (mkConst ``True.intro)
      return ← search mine data root rest (fuel - 1)
    if ty.isAppOfArity ``And 2 then
      let a := ty.getArg! 0
      let b := ty.getArg! 1
      let ga ← g.withContext (mkFreshExprMVar a)
      let gb ← g.withContext (mkFreshExprMVar b)
      g.assign (mkApp4 (mkConst ``And.intro) a b ga gb)
      return ← search mine data root ((ga.mvarId!, false) :: (gb.mvarId!, false) :: rest) (fuel - 1)
    let s ← saveState
    let goalTy ← instantiateMVars (← g.getType)
    if ty.isAppOfArity ``Exists 2 then
      let α := ty.getArg! 0
      let p := ty.getArg! 1
      let lvls := ty.getAppFn.constLevels!
      -- A whole hypothesis of the existential's type (a derived fact), each in turn.
      for d in ← hypsOf g do
        s.restore
        unless (← instantiateMVars d.type).isAppOfArity ``Exists 2 do continue
        if ← g.withContext (isDefEq d.type goalTy) then
          g.assign d.toExpr
          if ← search mine data root rest (fuel - 1) then return true
      -- A witness metavariable the leaves below assign, then each data witness of type `α`.
      for alt in (#[none] ++ data.map some : Array (Option Term)) do
        s.restore
        let x? ← g.withContext do
          match alt with
          | none => some <$> mkFreshExprMVar α
          | some w =>
            try
              let x ← instantiateMVars (← Term.withoutErrToSorry <| Tactic.elabTermEnsuringType w α)
              pure (if x.hasExprMVar || x.hasSyntheticSorry then none else some x)
            catch _ => pure none
        let some x := x? | continue
        let h ← g.withContext (mkFreshExprMVar (p.beta #[x]))
        g.assign (mkApp4 (mkConst ``Exists.intro lvls) α p x h)
        if ← search mine data root ((h.mvarId!, false) :: rest) (fuel - 1) then return true
      s.restore
      return false
    -- A leaf: each hypothesis of its type in turn.
    for d in ← hypsOf g do
      s.restore
      if ← g.withContext do pure (← isProp d.type) <&&> isDefEq d.type goalTy then
        g.assign d.toExpr
        if ← search mine data root rest (fuel - 1) then return true
    s.restore
    let unassigned := goalTy.hasExprMVar
    if unassigned && !waited && !rest.isEmpty then
      -- `rfl` pins a witness to the one value the leaf names (the covered context), else the leaf
      -- waits for the others.
      if ← bounded (closeBy g (← `(rfl))) then
        if ← search mine data root rest (fuel - 1) then return true
      s.restore
      return ← search mine data root (rest ++ [(g, true)]) (fuel - 1)
    for t in mine ++ (← closers (!unassigned && !goalTy.hasFVar)) do
      s.restore
      if ← bounded (closeBy g t) then
        if ← search mine data root rest (fuel - 1) then return true
    s.restore
    return false

/-- `certify_sat [f₁, …] using [c₁, …] with [w₁, …] from [d₁, …]`: the instance in the goal, from the
facts `fᵢ`, the closers `cᵢ`, the data witnesses `wᵢ` and the derivations `dᵢ` (the module docs). -/
syntax (name := certifySat) "certify_sat" (" [" term,* "]")? (" using " "[" term,* "]")?
  (" with " "[" term,* "]")? (" from " "[" term,* "]")? : tactic

@[tactic certifySat] def evalCertifySat : Tactic := fun stx => do
  let facts : Array Term := if stx[1].isNone then #[] else stx[1][1].getSepArgs.map (⟨·⟩)
  let mine : Array Term := if stx[2].isNone then #[] else stx[2][2].getSepArgs.map (⟨·⟩)
  let data : Array Term := if stx[3].isNone then #[] else stx[3][2].getSepArgs.map (⟨·⟩)
  let derive : Array Term := if stx[4].isNone then #[] else stx[4][2].getSepArgs.map (⟨·⟩)
  let mut g ← getMainGoal
  for f in facts do
    let (e, ty) ← g.withContext do
      let e ← Term.withoutErrToSorry <| Tactic.elabTerm f none
      let e ← instantiateMVars e
      if e.hasExprMVar || e.hasSyntheticSorry then
        throwErrorAt f "certify_sat: the fact {f} has holes"
      pure (e, ← instantiateMVars (← inferType e))
    let (_, g') ← g.note `fact e (some ty)
    g := g'
  g ← splitHyps g
  g ← deriveFrom g derive
  let root := mkMVar g
  unless ← bounded (search mine data root [(g, false)] 20000) searchBudget do
    throwError "certify_sat: the witnesses do not close the instance{indentExpr (← instantiateMVars (← g.getType))}"
  replaceMainGoal []

/-! ## The part -/

open Command

/-- The run's companion theorem, elaborated against the constant `Satisfiable`: its name and
axioms, or the class and why not: `nonvacuity_failed` when `Satisfiable` is not linked to the
headline, `nonvacuity_missing` when it is absent or the shape's witnesses do not close it. -/
def companionOf (cfg : Config) : CommandElabM (Except (String × String) (Name × Array Name)) := do
  let missing := Certify.Class.nonvacuityMissing.name
  let (r, p) ← plan cfg
  let ns := nameOf r.ns
  let satC := ns ++ `Satisfiable
  let satT := ns ++ `satisfiable
  unless (← getEnv).contains satC do
    return .error (missing, s!"{satC} is not in the environment (import {r.modRoot}.Satisfiable)")
  -- The companion proves the headline's own instance, not a namesake proposition.
  if let .error e ← liftTermElabM (Certify.Audit.NonVacuity.linked ns) then
    return .error e
  let w ← match p.sat with
    | .ok w => pure w
    | .error why => return .error (missing, s!"no witnesses for {satC}: {why}")
  let satI := mkIdent (`_root_ ++ satC)
  let proof ← `(by
    delta $satI:ident
    certify_sat [$w.facts,*] using [$w.closers,*] with [$w.data,*] from [$w.derive,*])
  try
    liftTermElabM do
        Term.withDeclName satT do
      Term.withoutErrToSorry do
        let ty := mkConst satC
        let v ← Term.elabTermEnsuringType proof ty
        Term.synthesizeSyntheticMVarsNoPostponing
        let v ← instantiateMVars v
        if v.hasMVar || v.hasSyntheticSorry then
          throwError "the proof of {satC} has holes"
        addDecl (.thmDecl { name := satT, levelParams := [], type := ty, value := v })
    return .ok (satT, ← liftCoreM (collectAxioms satT))
  catch e =>
    return .error (missing, s!"the witnesses do not close {satC}: {← e.toMessageData.toString}")

open Certify.Statement.FinalNeg in
/-- `certify_companion` on an inline config: `companionOf`, then its refusal record
(`Certify.Statement.Refusal`: every error it logged, and its refusal, the companion's class on
`satisfiable`, or the exception it threw, an error of `Statement`), then that refusal again. -/
def companionRun (cfg : Config) : CommandElabM Unit := synchronously do
  let ns := finalNs cfg.name
  let n0 ← messageCount
  let r ← try pure (Except.ok (← companionOf cfg)) catch e => pure (.error e)
  let logged ← loggedErrors n0
  match r with
  | .ok (.ok _) => logRefusal .companion logged
  | .ok (.error (cls, why)) =>
    logRefusal .companion (logged.push (.of (ns ++ `satisfiable) (nonvacCheck cls)))
    throwError why
  | .error e =>
    logRefusal .companion (logged.push (.of (ns ++ `Statement) (← thrownCheck e) (← excPos e)))
    throw e

syntax (name := certifyCompanion) "certify_companion " str : command
macro_rules | `(#certify companion $r) => `(certify_companion $r)

@[command_elab certifyCompanion] def elabCertifyCompanion : CommandElab := fun stx => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  if isInline s then
    companionRun (← readConfig s)
  else
    runPart "companion" s do
      let cfg ← configOfRequest
      match ← companionOf cfg with
      | .ok (fin, axs) =>
        PartM.record { name := toString fin, status := .checked, axioms := axs.map toString,
                       statement := some s!"{fin.getPrefix}.Satisfiable" }
      | .error (cls, why) =>
        PartM.record { name := s!"Certified.{cfg.name}.Final.satisfiable", status := .refused,
                       why := some why, failureClass := some cls }
        throwError why

end Certify.Statement.Companion
