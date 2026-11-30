import Lean

/-!
# A checker for non-vacuity companions

`#check_nonvacuous thm comp` checks, by the kernel's definitional equality, that the companion `comp`
states its theorem's hypotheses exactly: walking `thm`'s type through its `∀` binders (including those
of a conclusion written as `∀ x, H x → C`, whose premises a non-vacuity witness must satisfy too), the
data binders, in order, must be `comp`'s leading `∃` binders, of the same types, and the hypotheses
(binders whose type is a proposition), in order, its leading conjuncts. A companion may state more after
them (such as a valid call of a conclusion's predicate), never less: a dropped, weakened or reordered
hypothesis fails.

`#audit_nonvacuous` applies it to every theorem of the modules under `Verify.Gas.Loop` (and of the
current module) that has a hypothesis: each needs a companion named `<theorem>_nonvacuous` that the
check accepts, or the command fails. It prints one line per theorem.
-/

namespace Verify.Gas.Loop.Audit

open Lean Meta Elab Command

/-- Why COMP does not state THM's binders and hypotheses exactly, or none. -/
def mismatch (thm comp : Name) : MetaM (Option String) := do
  let tT := (← getConstInfo thm).type
  let cT := (← getConstInfo comp).type
  forallTelescope tT fun xs _ => do
    let mut data := #[]
    let mut props := #[]
    for x in xs do
      if ← isProp (← inferType x) then props := props.push x else data := data.push x
    let mut body := cT
    for x in data do
      let xT ← inferType x
      unless body.isAppOfArity ``Exists 2 do
        return some s!"binder {← ppExpr x} : {← ppExpr xT} is not the companion's next ∃"
      unless ← isDefEq body.appFn!.appArg! xT do
        return some s!"binder {← ppExpr x}: the companion binds {← ppExpr body.appFn!.appArg!}, not {← ppExpr xT}"
      body := (mkApp body.appArg! x).headBeta
    for i in [:props.size] do
      let hT ← inferType props[i]!
      if i + 1 == props.size && (← isDefEq body hT) then
        return none
      if body.isAppOfArity ``And 2 && (← isDefEq body.appFn!.appArg! hT) then
        body := body.appArg!
        continue
      return some s!"hypothesis {i + 1} ({← ppExpr hT}) is not the companion's next conjunct"
    return none

/-- The number of hypotheses of a theorem's type (binders whose type is a proposition). -/
def hypotheses (thm : Name) : MetaM Nat := do
  forallTelescope (← getConstInfo thm).type fun xs _ =>
    xs.foldlM (fun n x => do return if ← isProp (← inferType x) then n + 1 else n) 0

elab "#check_nonvacuous " thm:ident comp:ident : command => do
  let thm ← liftCoreM <| realizeGlobalConstNoOverload thm
  let comp ← liftCoreM <| realizeGlobalConstNoOverload comp
  match ← liftTermElabM (mismatch thm comp) with
  | none => logInfo m!"{comp} states the hypotheses of {thm}"
  | some why => logError m!"{comp} does not state the hypotheses of {thm}: {why}"

/-- Whether a theorem of the environment is one the audit covers: a user-written theorem (not a
companion, an auxiliary, an equation lemma or a lemma the compiler generates for an inductive type: its
`brecOn`, `inj`, `injEq` and `sizeOf_spec`) of a module under `Verify.Gas.Loop` or of this module. -/
def covered (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  ci.isTheorem && !n.isInternalDetail && !n.isInternal &&
    !(n.toString.endsWith "_nonvacuous") &&
    (n.toString.splitOn ".eq_").length == 1 && (n.toString.splitOn "match_").length == 1 &&
    !(n.components.any fun c => c matches .str _ "brecOn" | .str _ "binductionOn" | .str _ "inj"
      | .str _ "injEq" | .str _ "sizeOf_spec" | .str _ "eq_def" | .str _ "eq") &&
    (match env.getModuleIdxFor? n with
      | some i => (`Verify.Gas.Loop).isPrefixOf env.header.moduleNames[i.toNat]!
      | none => true)

elab "#audit_nonvacuous" : command => do
  let env ← getEnv
  let mut names := #[]
  for (n, ci) in env.constants.toList do
    if covered env n ci then names := names.push n
  names := names.qsort (fun a b => a.toString < b.toString)
  let mut bad := 0
  let mut lines := #[]
  for n in names do
    let k ← liftTermElabM (hypotheses n)
    if k == 0 then
      lines := lines.push s!"{n} | no hypotheses | -"
      continue
    let c := n.appendAfter "_nonvacuous"
    if !env.contains c then
      bad := bad + 1
      lines := lines.push s!"{n} | {k} hypotheses | MISSING {c}"
      continue
    match ← liftTermElabM (mismatch n c) with
    | none => lines := lines.push s!"{n} | {k} hypotheses | {c}: matched"
    | some why =>
      bad := bad + 1
      lines := lines.push s!"{n} | {k} hypotheses | {c}: MISMATCH {why}"
  logInfo (String.intercalate "\n" lines.toList)
  if bad > 0 then
    logError m!"{bad} theorem(s) without a matching companion"

end Verify.Gas.Loop.Audit
