import Lean

/-!
# Retargeting declarations at another constant, as terms

`retargetConst` copies a declaration with some constants replaced by others (the backend's MIR
module `stage` by the driver's `stage0`, and every declaration already retargeted by its copy). The
copy's type and value are the original's with the constants substituted; the kernel checks the copy
like any other declaration, so a proof that relied on what a replaced constant unfolds to is
refused rather than trusted. A constant the original uses that itself depends on a replaced one
(an equation lemma, an auxiliary proof) is copied first, under the name `<constant>.<suffix>`.

Only constants that `isLocal` accepts are followed: a constant of a module that does not import
the backend's cannot mention its declarations.
-/

namespace Certify.Backend

open Lean Meta

/-- What retargeting carries: the substitution so far, which local constants depend on its keys,
and the auxiliary copies it made. -/
structure RetargetState where
  subst : NameMap Name
  depends : NameMap Bool := {}
  copies : Array Name := #[]

abbrev RetargetM := StateRefT RetargetState CoreM

/-- `e` with every constant the substitution names replaced. -/
def substConsts (s : NameMap Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => (s.find? n).map (mkConst · us)
    | _ => none

/-- The constants a declaration's type and value use. -/
def usedConstants (info : ConstantInfo) : Array Name :=
  let v := match info.value? (allowOpaque := true) with
    | some v => v.getUsedConstants
    | none => #[]
  info.type.getUsedConstants ++ v

/-- Whether the constant `c` depends on a key of the substitution, through constants `isLocal`
accepts. -/
partial def dependsOnKeys (isLocal : Name → CoreM Bool) (c : Name) : RetargetM Bool := do
  let st ← get
  if st.subst.contains c then return true
  if let some b := st.depends.find? c then return b
  -- Assume no dependency while visiting, so a cycle through recursive constants terminates.
  modify fun s => { s with depends := s.depends.insert c false }
  let mut b := false
  if ← isLocal c then
    let info ← getConstInfo c
    for d in usedConstants info do
      if ← dependsOnKeys isLocal d then
        b := true
        break
  modify fun s => { s with depends := s.depends.insert c b }
  return b

mutual

/-- `e` with every constant that depends on a key replaced by its retargeted copy. -/
partial def retargetExpr (isLocal : Name → CoreM Bool) (suffix : String) (e : Expr) :
    RetargetM Expr := do
  for c in e.getUsedConstants do
    unless (← get).subst.contains c do
      if ← dependsOnKeys isLocal c then
        let _ ← retargetConst isLocal suffix c none
  return substConsts (← get).subst e

/-- Copies the constant `c` retargeted, under `name?` or `<c>.<suffix>`, kernel-checked, adds it to
the substitution and returns the copy's name. A constant already in the substitution is not copied
again. -/
partial def retargetConst (isLocal : Name → CoreM Bool) (suffix : String) (c : Name)
    (name? : Option Name) : RetargetM Name := do
  if let some n := (← get).subst.find? c then return n
  let info ← getConstInfo c
  let name := name?.getD (c.str suffix)
  let type ← retargetExpr isLocal suffix info.type
  let decl ← match info with
    | .thmInfo v => do
      let value ← retargetExpr isLocal suffix v.value
      pure (Declaration.thmDecl
        { name := name, levelParams := v.levelParams, type := type, value := value })
    | .defnInfo v => do
      let value ← retargetExpr isLocal suffix v.value
      pure (Declaration.defnDecl
        { name := name, levelParams := v.levelParams, type := type, value := value,
          hints := v.hints, safety := v.safety })
    | _ => throwError "retarget: {c} is not a definition or theorem; it cannot be retargeted"
  addDecl decl
  if info matches .defnInfo _ then
    modifyEnv (addNoncomputable · name)
  let s ← get
  let copies := if name?.isSome then s.copies else s.copies.push name
  modify fun s => { s with subst := s.subst.insert c name, copies := copies }
  return name

end

/-- Adds `c ↦ n` to the substitution: `n` is `c`'s counterpart, proved some other way. -/
def bindConst (c n : Name) : RetargetM Unit :=
  modify fun s => { s with subst := s.subst.insert c n }

end Certify.Backend
