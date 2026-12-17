import Lean

/-!
# A checker for non-vacuity companions

Every theorem of the `Verify.Gas.Loop` modules whose statement carries a hypothesis has a companion,
`<theorem>_nonvacuous`, that exhibits one concrete instance of all of them. `#check_nonvacuous thm comp`
checks one pair; `#audit_nonvacuous` checks every theorem and fails the build when one with hypotheses
has no matching companion. It prints one line per theorem, so a theorem without hypotheses is listed as
such, never skipped.

**The hypotheses of a theorem.**
* *Explicit*: its `∀` binders, including those of a conclusion written as `∀ x, H x → C`; the binders whose
  type is a proposition are its hypotheses.
* *Hidden* in what remains of the conclusion, walked through `∃` (its variable opened), `∧` (both sides),
  and `∀`/`→` (a propositional binder is a hidden hypothesis):
  - a predicate of `SolidCore.Refinement.Shapes` (such as `Certified`, `Resources`, `Equiv`) is stated on a
    valid-call predicate, its first argument of type `Call → Prop`: its hypothesis is that predicate of a
    call (`Valid call`);
  - any other application of a definition is unfolded one step (as `Fits`, `Valid`, `Loops` or `Leads`) and
    walked again, without unfolding further;
  - a negation (`¬ P`) is a refutation: nothing in it can be witnessed, and nothing is collected.

**The theorem.** Its own axioms must be within `propext`, `Classical.choice` and `Quot.sound`: the audit
checks every audited theorem's axiom set, with or without hypotheses, before its companion.

**The companion.** It must be a theorem (not a definition, an axiom or an opaque constant) whose axioms
are within `propext`, `Classical.choice` and `Quot.sound`. Its type must start with the theorem's data
binders, in order, as `∃` binders of the same types; then the explicit hypotheses, in order, as its
leading conjuncts; and every hidden hypothesis must be, up to definitional equality and for some values
of the conclusion's variables it mentions, one of the conjuncts that follow (any node of their `∧` tree,
under their `∃` binders). A dropped, weakened or reordered hypothesis, a companion that is not a
theorem and one resting on another axiom all fail, each with its reason.
-/

namespace Verify.Gas.Loop.Audit

open Lean Meta Elab Command

/-- The axioms a companion may rest on. -/
def allowedAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- The hidden hypotheses of a conclusion, each closed over the conclusion's own variables it may
mention (`∀ xs, H`), which a companion instantiates freely. UNFOLD: whether a definition at the head may
still be unfolded (once on every path). -/
partial def hidden (e : Expr) (unfold : Bool) (xs : Array Expr) : MetaM (Array Expr) := do
  let e := e.consumeMData
  if e.isAppOfArity ``Exists 2 then
    withLocalDeclD `x e.appFn!.appArg! fun x => hidden (mkApp e.appArg! x).headBeta unfold (xs.push x)
  else if e.isAppOfArity ``And 2 then
    return (← hidden e.appFn!.appArg! unfold xs) ++ (← hidden e.appArg! unfold xs)
  else if e.isAppOfArity ``Not 1 then
    return #[]
  else if let .forallE n t b bi := e then
    withLocalDecl n bi t fun x => do
      let rest ← hidden (b.instantiate1 x) unfold (xs.push x)
      if ← isProp t then return #[← mkForallFVars xs t] ++ rest else return rest
  else
    let .const c _ := e.getAppFn | return #[]
    if (`SolidCore.Refinement.Shapes).isPrefixOf c then
      let call := mkConst `SolarTV.Call
      let pred := mkForall `call .default call (mkSort Level.zero)
      let some v ← e.getAppArgs.findM? (fun a => do isDefEq (← inferType a) pred) | return #[]
      withLocalDeclD `call call fun x => return #[← mkForallFVars (xs.push x) (mkApp v x).headBeta]
    else if unfold then
      let some e' ← unfoldDefinition? e | return #[]
      hidden e' false xs
    else
      return #[]

/-- Runs K on the conjuncts of E: every node of its `∧` tree, with its `∃` binders opened. -/
partial def withAtoms {α : Type} (e : Expr) (acc : Array Expr) (k : Array Expr → MetaM α) : MetaM α := do
  let e := e.consumeMData
  if e.isAppOfArity ``Exists 2 then
    withLocalDeclD `y e.appFn!.appArg! fun y => withAtoms (mkApp e.appArg! y).headBeta (acc.push e) k
  else if e.isAppOfArity ``And 2 then
    withAtoms e.appFn!.appArg! (acc.push e) fun acc => withAtoms e.appArg! acc k
  else
    k (acc.push e)

/-- Whether the hidden hypothesis H (closed over its variables) is one of ATOMS, for some values of them. -/
def found (atoms : Array Expr) (h : Expr) : MetaM Bool := do
  for a in atoms do
    if ← withoutModifyingState do
        let (_, _, p) ← forallMetaTelescope h
        isDefEq a p then
      return true
  return false

/-- The theorem's explicit and hidden hypotheses. -/
def hypotheses (thm : Name) : MetaM (Nat × Array Expr) := do
  forallTelescope (← getConstInfo thm).type fun xs concl => do
    let k ← xs.foldlM (fun n x => do return if ← isProp (← inferType x) then n + 1 else n) 0
    return (k, ← hidden concl true #[])

/-- Whether the theorem's conclusion is a negation. -/
def refutation (thm : Name) : MetaM Bool := do
  forallTelescope (← getConstInfo thm).type fun _ concl => return concl.consumeMData.isAppOfArity ``Not 1

/-- Why COMP is not a companion of THM, or none. -/
def mismatch (thm comp : Name) : MetaM (Option String) := do
  let some ci := (← getEnv).find? comp | return some s!"there is no constant {comp}"
  unless ci matches .thmInfo _ do
    return some s!"{comp} is not a theorem"
  for a in ← collectAxioms comp do
    unless allowedAxioms.contains a do
      return some s!"{comp} uses the axiom {a}"
  forallTelescope (← getConstInfo thm).type fun xs concl => do
    let mut data := #[]
    let mut props := #[]
    for x in xs do
      if ← isProp (← inferType x) then props := props.push x else data := data.push x
    let mut body := ci.type
    for x in data do
      let xT ← inferType x
      unless body.isAppOfArity ``Exists 2 do
        return some s!"binder {← ppExpr x} : {← ppExpr xT} is not the companion's next ∃"
      unless ← isDefEq body.appFn!.appArg! xT do
        return some s!"binder {← ppExpr x}: the companion binds {← ppExpr body.appFn!.appArg!}, not {← ppExpr xT}"
      body := (mkApp body.appArg! x).headBeta
    for i in [:props.size] do
      let hT ← inferType props[i]!
      -- No (← …) under &&: it would be run before the guard.
      if body.isAppOfArity ``And 2 then
        if ← isDefEq body.appFn!.appArg! hT then
          body := body.appArg!
          continue
      if i + 1 == props.size then
        if ← isDefEq body hT then
          body := mkConst ``True
          continue
      return some s!"hypothesis {i + 1} ({← ppExpr hT}) is not the companion's next conjunct"
    let hs ← hidden concl true #[]
    if hs.isEmpty then
      return none
    withAtoms body #[] fun atoms => do
      for h in hs do
        unless ← found atoms h do
          return some s!"the hidden hypothesis {← ppExpr h} is not one of the companion's conjuncts"
      return none

elab "#check_nonvacuous " thm:ident comp:ident : command => do
  let thm ← liftCoreM <| realizeGlobalConstNoOverload thm
  let comp ← liftCoreM <| realizeGlobalConstNoOverload comp
  match ← liftTermElabM (mismatch thm comp) with
  | none => logInfo m!"{comp} states the hypotheses of {thm}"
  | some why => logError m!"{comp} does not state the hypotheses of {thm}: {why}"

/-- The namespace of the audit's own refusal controls (Test/Refusals.lean): mutants that must be refused,
one of them resting on a declared axiom. `#audit_nonvacuous` skips it; each is audited alone, by
`#audit_one`, against its pinned diagnostic. -/
def refusedNs : Name := `Verify.Gas.Loop.Test.Refused

/-- Whether a theorem of the environment is one the audit covers: a user-written theorem (not a
companion, an auxiliary, an equation lemma or a lemma the compiler generates for an inductive type: its
`brecOn`, `inj`, `injEq` and `sizeOf_spec`) of a module under `Verify.Gas.Loop` or of this module,
outside the refusal controls' namespace. -/
def covered (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  ci.isTheorem && !n.isInternalDetail && !n.isInternal && !refusedNs.isPrefixOf n &&
    !(n.toString.endsWith "_nonvacuous") &&
    (n.toString.splitOn ".eq_").length == 1 && (n.toString.splitOn "match_").length == 1 &&
    !(n.components.any fun c => c matches .str _ "brecOn" | .str _ "binductionOn" | .str _ "inj"
      | .str _ "injEq" | .str _ "sizeOf_spec" | .str _ "eq_def" | .str _ "eq") &&
    (match env.getModuleIdxFor? n with
      | some i => (`Verify.Gas.Loop).isPrefixOf env.header.moduleNames[i.toNat]!
      | none => true)

/-- The audit of one theorem: whether it passes, and its line of the table. The theorem's own axioms
come first: any axiom beyond `propext`, `Classical.choice` and `Quot.sound` fails it, whatever its
hypotheses. -/
def auditLine (n : Name) : CommandElabM (Bool × String) := do
  for a in ← collectAxioms n do
    unless allowedAxioms.contains a do
      return (false, s!"{n} | uses the axiom {a}")
  let (k, hs) ← liftTermElabM (hypotheses n)
  if k == 0 && hs.isEmpty then
    let neg ← liftTermElabM (refutation n)
    return (true, s!"{n} | no hypotheses{if neg then " (a refutation)" else ""} | -")
  let c := n.appendAfter "_nonvacuous"
  let what := s!"{k} explicit, {hs.size} hidden"
  if !(← getEnv).contains c then
    return (false, s!"{n} | {what} | MISSING {c}")
  match ← liftTermElabM (mismatch n c) with
  | none => return (true, s!"{n} | {what} | {c}: matched")
  | some why => return (false, s!"{n} | {what} | {c}: MISMATCH {why}")

/-- `#audit_one thm`: the audit of one theorem, an error when it fails. -/
elab "#audit_one " thm:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverload thm
  let (ok, line) ← auditLine n
  if ok then logInfo line else logError line

elab "#audit_nonvacuous" : command => do
  let env ← getEnv
  let mut names := #[]
  for (n, ci) in env.constants.toList do
    if covered env n ci then names := names.push n
  names := names.qsort (fun a b => a.toString < b.toString)
  let mut bad := 0
  let mut lines := #[]
  for n in names do
    let (ok, line) ← auditLine n
    unless ok do bad := bad + 1
    lines := lines.push line
  logInfo (String.intercalate "\n" lines.toList)
  if bad > 0 then
    logError m!"{bad} theorem(s) without a matching companion"

end Verify.Gas.Loop.Audit
