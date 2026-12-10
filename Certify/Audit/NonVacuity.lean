import Lean
import Certify.Audit.Premises

/-! # Non-vacuity of a published statement

Every published statement comes with a companion lemma showing that its hypotheses can all hold at
once (docs/CERTIFICATION_TARGET.md, "Non-vacuity"):

* `Certified.NAME.Final.Satisfiable : Prop`, written `certify_sat% Certified.NAME.Final.Statement`
  in a module apart from the proof (NAME.Satisfiable, or NAME.Statement), is the instance `sat`
  builds from the statement's value;
* `theorem Certified.NAME.Final.satisfiable : Certified.NAME.Final.Satisfiable` proves it.

`Premises.sat e` walks the positive positions of `e` and asks for one assignment satisfying every
hypothesis it meets, together:

* `A ∧ B`: the instances of both, over the same outer variables;
* `∀ x : T, B`: `∃ x : T, …`, even with no hypothesis below (the type must be inhabited);
* `H → B` (`H` a proposition): `H ∧ …`, or `∃ (h : H), …` when `B` uses the proof;
* `∃ x, B`: `∃ x, pins ∧ …`, where the pins are `B`'s conjuncts that carry no hypothesis and name
  `x`, so that `x` is the statement's witness and not an arbitrary one;
* a single-constructor Prop structure: the `∃ fields, Prop fields ∧ …` it stands for;
* a definition: unfolded one step at a time.

Atoms (no hypothesis below them): `Not`, `Iff`, `Ne`, equalities and other indexed or recursive
inductives, a premise of Certify/Audit/Premises.lean, and the certified shapes that carry their own
non-vacuity (`inhabited`) and resources or termination fields: `Shapes.Certified`, `Compiled`,
`Generic.CertifiedAt`, `TranslationAt`. An atom whose arguments reach a premise is refused, and so
is a hypothesis the walk cannot open that reaches one; each is read with its projections reduced
to the fields they read (`spec.entries` of a spec whose `Post` carries a premise is its entries'
list, which carries none), the structure put in weak head normal form and the field never unfolded.
A disjunction with a hypothesis inside is refused: which branch must be satisfiable is unknown. A
statement with no hypothesis has the instance `True`. -/

namespace Certify.Audit.NonVacuity

open Lean Meta Elab Term

/-- The instance of a statement's value: `True` when it has no hypothesis (`Premises.sat`, the
walk the premise audit uses for a witness premise's obligation). -/
def instanceOf (stmt : Expr) : MetaM Expr := Premises.instanceOfStatement stmt

/-- `certify_sat% S`: the instance of `S`'s hypotheses, `S` a constant whose value is a
proposition (the published Statement) or a proposition. -/
elab "certify_sat% " t:term : term => do
  let e ← elabTerm t (some (mkSort .zero))
  let e ← instantiateMVars e
  let v ← match e.consumeMData with
    | .const c _ =>
      match (← getEnv).find? c with
      | some (.defnInfo d) => pure d.value
      | _ => pure e
    | _ => pure e
  try instanceOf v catch ex => throwError "certify_sat%: {ex.toMessageData}"

/-- Whether module `a`'s imports reach module `b`, read from `env`'s module headers. -/
partial def reaches (env : Environment) (a b : Name) : Bool := Id.run do
  let mut idx : Std.HashMap Name Nat := {}
  for n in env.header.moduleNames, i in [0:env.header.moduleNames.size] do
    idx := idx.insert n i
  let mut seen : Std.HashSet Name := {}
  let mut todo := [a]
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail!
    if m == b then return true
    if seen.contains m then continue
    seen := seen.insert m
    if let some i := idx[m]? then
      if let some d := env.header.moduleData[i]? then
        todo := d.imports.toList.map (·.module) ++ todo
  return false

/-- What check-final found of the companion. -/
structure Verdict where
  /-- None when the companion holds; else its class and why. -/
  failure : Option (String × String) := none
  /-- The instance, printed. -/
  «instance» : Option String := none
  /-- The axioms the companion's proof depends on, once it is found. -/
  axioms : Array String := #[]
  deriving Inhabited

/-- The companion check, in final's environment `env`: `ns.Satisfiable` is a definition of a module
under `root` that reaches neither `proofMod` nor `finalMod`, its value is the instance of the
statement's value `sval`, and `ns.satisfiable` is a theorem of exactly that type, of a module under
`root`, whose axioms are among the three. -/
def check (env : Environment) (ns root proofMod finalMod : Name) (sval : Expr)
    (allowed : List Name) : IO Verdict := do
  let satC := ns ++ `Satisfiable
  let satT := ns ++ `satisfiable
  let missing (why : String) : IO Verdict := pure { failure := some ("nonvacuity_missing", why) }
  let failed (why : String) (inst? : Option String := none) : IO Verdict :=
    pure { failure := some ("nonvacuity_failed", why), «instance» := inst? }
  let some (.defnInfo sd) := env.find? satC
    | missing s!"{satC} is not defined: the statement's hypotheses have no satisfiable instance (certify_sat%)"
  let some sm := env.getModuleIdxFor? satC | failed s!"{satC} has no module"
  let some smName := env.header.moduleNames[sm.toNat]? | failed s!"{satC} has no module"
  unless smName.getRoot == root do return ← failed s!"{satC} is declared by {smName}, outside {root}"
  for bad in [proofMod, finalMod] do
    if reaches env smName bad then
      return ← failed s!"{smName}, which declares {satC}, imports {bad}"
  let act : MetaM (Expr × String × Bool) := do
    let want ← instanceOf sval
    let txt := toString (← ppExpr want)
    let same ← if sd.value == want then pure true else
      try withTransparency .default (isDefEq sd.value want) catch _ => pure false
    return (want, txt, same)
  let r ← (act.run' {} {}).toIO (← Premises.walkContext) { env } |>.toBaseIO
  let (_, txt, same) ← match r with
    | .ok ((x, _)) => pure x
    | .error e => return ← failed s!"the walk cannot build the instance: {e}"
  unless same do
    return ← failed s!"{satC} is not the instance of the statement's hypotheses, which is {txt}" (some txt)
  let some (.thmInfo t) := env.find? satT
    | missing s!"no theorem {satT} proves {satC}, which is {txt}"
  unless t.type == .const satC [] do
    return ← failed s!"the type of {satT} is not exactly {satC}" (some txt)
  let some tm := env.getModuleIdxFor? satT | failed s!"{satT} has no module" (some txt)
  let some tmName := env.header.moduleNames[tm.toNat]? | failed s!"{satT} has no module" (some txt)
  unless tmName.getRoot == root do
    return ← failed s!"{satT} is declared by {tmName}, outside {root}" (some txt)
  let (axs, _) ← (Lean.collectAxioms satT : CoreM (Array Name)).toIO
    { fileName := "check-final", fileMap := default } { env }
  let bad := axs.toList.filter (fun a => !allowed.contains a)
  let axNames := (axs.map toString).qsort (· < ·)
  unless bad.isEmpty do
    let why := s!"{satT} depends on axioms beyond propext, Classical.choice and Quot.sound: {bad}"
    return { failure := some ("nonvacuity_failed", why), «instance» := some txt, axioms := axNames }
  return { «instance» := some txt, axioms := axNames }

/-! ## The companion as the generating commands require it

`certify_final`, `#certify companion` and the backend's parts run in the environment of the module
they elaborate, with what it imports. They refuse a headline whose companion is not linked to it:
a namesake `Satisfiable` proves nothing about the headline. -/

/-- The headline `ns.Statement`'s instance, linked: `ns.Satisfiable` is a definition of an imported
module (the run's `NAME.Satisfiable`, never the elaborating module itself) whose value is the
instance of the statement's value, recomputed here. The instance, or the class and why not. -/
def linked (ns : Name) : MetaM (Except (String × String) Expr) := do
  let env ← getEnv
  let stmt := ns ++ `Statement
  let satC := ns ++ `Satisfiable
  let some (.defnInfo st) := env.find? stmt
    | return .error ("nonvacuity_failed", s!"{stmt} is not a definition of the environment")
  let some (.defnInfo sd) := env.find? satC
    | return .error ("nonvacuity_missing", s!"{satC} is not defined: the headline's hypotheses have no satisfiable instance (certify_sat% {stmt})")
  let want ← try instanceOf st.value catch e =>
    return .error ("nonvacuity_failed", s!"the walk cannot build the instance of {stmt}: {← e.toMessageData.toString}")
  let same ← if sd.value == want then pure true else
    try withTransparency .default (isDefEq sd.value want) catch _ => pure false
  unless same do
    return .error ("nonvacuity_failed",
      s!"{satC} is not the instance of the hypotheses of {stmt}, which is {← ppExpr want}")
  if (env.getModuleIdxFor? satC).isNone then
    return .error ("nonvacuity_failed", s!"{satC} is declared by this module, not by a module apart from the proof")
  return .ok want

/-- The axioms a companion's proof may use. -/
def threeAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `linked`, and `ns.satisfiable` a theorem of exactly `ns.Satisfiable` whose axioms are among
`allowed`: the headline's companion holds. Its axioms, or the class and why not. -/
def holds (ns : Name) (allowed : List Name := threeAxioms) : MetaM (Except (String × String) (Array Name)) := do
  if let .error e ← linked ns then return .error e
  let satC := ns ++ `Satisfiable
  let satT := ns ++ `satisfiable
  let some (.thmInfo t) := (← getEnv).find? satT
    | return .error ("nonvacuity_missing", s!"no theorem {satT} proves {satC}: the headline is refused without its companion")
  unless t.type == .const satC [] do
    return .error ("nonvacuity_failed", s!"the type of {satT} is not exactly {satC}")
  let axs ← collectAxioms satT
  let bad := axs.toList.filter (!allowed.contains ·)
  unless bad.isEmpty do
    return .error ("nonvacuity_failed", s!"{satT} depends on axioms beyond propext, Classical.choice and Quot.sound: {bad}")
  return .ok axs

/-- The companion as check-final reports it (its `nonvacuity` probe and its theorem row), encoded
and decoded by the derived instances only. -/
structure Row where
  «theorem» : String
  statement : String
  status : String
  «class» : Option String := none
  why : Option String := none
  «instance» : Option String := none
  axioms : Array String := #[]
  deriving ToJson, FromJson, Inhabited

end Certify.Audit.NonVacuity
