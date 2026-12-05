import Lean

/-!
# `certify_inhabitant% T`: a value of a type, built from its constructors

The backend's companions need data witnesses of the frame's types (a message, a transaction's
state) for which the libraries declare no `Inhabited` instance. `certify_inhabitant% T` elaborates
to a closed term of type `T`:

* `default`, when an `Inhabited` instance is found;
* for a function type, the constant function to a value of its result, under its binders;
* for an inductive type with no index, its first constructor whose fields it can all build, in
  order (a field whose type depends on an earlier one gets that field's value): a structure field
  with a default value gets it (`S.f._default`), a proposition is proved by `decide` when it is
  decidable and true of the values before it, and any other field gets a value of its type;
* `Classical.ofNonempty`, when only a `Nonempty` instance is found.

A proposition `decide` does not prove, a recursive field, or a type past the depth budget is not
built: that constructor is skipped, and when none is left the elaboration fails. Nothing is assumed: the term is checked
against `T` like any other.
-/

namespace Certify.Backend

open Lean Meta Elab Term

/-- A closed value of `ty`, built as the module docs say, within `fuel` nested types. -/
partial def inhabitant (ty : Expr) (fuel : Nat := 64) : MetaM Expr := do
  if fuel == 0 then throwError "certify_inhabitant%: the depth budget ran out at {ty}"
  let ty ← instantiateMVars ty
  if ← isProp ty then throwError "certify_inhabitant%: {ty} is a proposition"
  let tryInst (cls : Name) : MetaM (Option Expr) := do
    try
      let c ← mkAppM cls #[ty]
      return ← synthInstance? c
    catch _ => return none
  if let some inst ← tryInst ``Inhabited then
    return ← mkAppOptM ``Inhabited.default #[ty, inst]
  let ty' ← whnf ty
  match ty' with
  | .forallE .. =>
    forallTelescope ty' fun xs body => do
      mkLambdaFVars xs (← inhabitant body (fuel - 1))
  | _ =>
    let fn := ty'.getAppFn
    let args := ty'.getAppArgs
    if let .const c us := fn then
      if let some (.inductInfo iv) := (← getEnv).find? c then
        if iv.numIndices == 0 && args.size == iv.numParams then
          let params := args
          for k in iv.ctors do
            let some (.ctorInfo cv) := (← getEnv).find? k | continue
            let cty ← instantiateForall (cv.type.instantiateLevelParams cv.levelParams us) params
            let built? ← try some <$> ctorFields cty c us params (fuel - 1) catch _ => pure none
            if let some fields := built? then
              return mkAppN (mkAppN (mkConst k us) params) fields
    if let some inst ← tryInst ``Nonempty then
      return ← mkAppOptM ``Classical.ofNonempty #[ty, inst]
    throwError "certify_inhabitant%: no value of {ty} is built from an instance or a constructor"
where
  /-- The values of a constructor's fields, from the type of its fields `cty`: a structure field's
  default value, a proposition's proof by `decide`, or a value of the field's type. -/
  ctorFields (cty : Expr) (ind : Name) (us : List Level) (params : Array Expr) (fuel : Nat) :
      MetaM (Array Expr) := do
    let env ← getEnv
    let fields := (getStructureInfo? env ind).map (·.fieldNames) |>.getD #[]
    let mut cur := cty
    let mut out : Array Expr := #[]
    repeat
      let cur' ← whnf cur
      let .forallE _ t0 b _ := cur' | break
      let t := t0.consumeTypeAnnotations
      let t := if t.isAppOfArity ``autoParam 2 then t.getArg! 0 else t
      if t.getUsedConstants.contains ind then
        throwError "certify_inhabitant%: a recursive field"
      let dflt? : Option Expr := (fields[out.size]?).bind fun f =>
        match env.find? (ind ++ f ++ `_default) with
        | some (.defnInfo d) => if d.levelParams.length == us.length then
            some (mkAppN (mkConst (ind ++ f ++ `_default) us) params) else none
        | _ => none
      let fromDefault ← match dflt? with
        | some d => do
          try
            if ← isDefEq (← inferType d) t then pure (some d) else pure none
          catch _ => pure none
        | none => pure none
      let v ← match fromDefault with
        | some d => pure d
        | none =>
          if ← isProp t then
            let p ← mkDecideProof t
            -- `decide` evaluates to `true` only when the proposition holds of the values before it.
            unless ← isDefEq (← inferType p) t do throwError "certify_inhabitant%: {t} is not decided"
            let d ← mkDecide t
            unless (← withAtLeastTransparency .default (whnf d)).isConstOf ``true do
              throwError "certify_inhabitant%: {t} does not hold"
            pure p
          else inhabitant t fuel
      out := out.push v
      cur := b.instantiate1 v
    return out

/-- `certify_inhabitant% T`: a value of `T` (the module docs). -/
elab "certify_inhabitant% " t:term : term => do
  let ty ← elabType t
  let ty ← instantiateMVars ty
  let v ← inhabitant ty
  let vt ← inferType v
  unless ← isDefEq vt ty do
    throwError "certify_inhabitant%: the value built has type {vt}, not {ty}"
  return v

end Certify.Backend
