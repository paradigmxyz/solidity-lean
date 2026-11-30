import Lean
import Verify.Spec.Contract
import Certify.Schema.Document

/-!
# The exported spec bundle as data

solar's driver hands the exported spec bundle as a `spec_export` document (solar-verify's
`--emit-spec-json`), whose contracts hold the `SolidCore.Spec.Bundle` in Lean's derived JSON
encoding (`FromJson`/`ToJson` below) and, beside it, what the Lean module states in its own
constants. `certify_spec_bundle B from "spec_export.json"` reads it and defines `B : Bundle` as the
term `toExpr` builds of it, and the constants beside it (`B_ghostSets`, `B_ghostRefused`, `B_ctor`,
`B_ctorRefused`, `B_ctorGhostSets`) from the document's other fields, in place of the Lean module
solar-verify's `--emit-lean-spec` printed; a module that imports that one as well can check the two
agree by `rfl`. `B_ghostSets` comes from the contract's `ghost_sets` (schema 2.1), never from the
bundle's `FnSpec.ghostSets`.
-/

namespace Certify.SpecConnect

open Lean Elab Command

namespace SpecJson

/-- A `u8`, `u16` or `u32` of the spec language (a width, an index, a size, a shift, a selector, the
fuel): a JSON number, never a string, that fits in a `u32`. The decoders below share this reader, so
each field's own width is its form's (`Schema.Form.specDefs`, after `spec.rs`), which a document is
checked against before it is decoded; this bound keeps a value no field allows out of every term. -/
def natOfJson? (j : Json) : Except String Nat :=
  match j with
  | .num _ => do
    let n ← j.getNat?
    if n < 2 ^ 32 then pure n else .error s!"{n} does not fit in u32"
  | j => .error s!"expected a natural number, got {(j.compress.take 80).toString}"

/-- An `Int` of the schema (a literal's `v`): a canonical decimal string, never a JSON number (it can
pass 2^53). -/
def intOfJson? (j : Json) : Except String Int :=
  match j with
  | .str s => match s.toInt? with
    | some n => if toString n == s then .ok n else .error s!"integer {s.quote} is not canonical"
    | none => .error s!"{s.quote} is not a decimal integer"
  | j => .error s!"expected a decimal string, got {(j.compress.take 80).toString}"

/-- An `Int` of the schema that is never negative (a slot's `n`): a canonical decimal string. -/
def natOfDecimal? (j : Json) : Except String Nat := do
  let n ← intOfJson? j
  if n < 0 then .error s!"expected a natural number, got {n}" else .ok n.toNat

local instance (priority := high) : FromJson Nat := ⟨natOfJson?⟩
local instance (priority := high) : FromJson Int := ⟨intOfJson?⟩

deriving instance FromJson for SolidCore.Spec.Ty
deriving instance ToJson for SolidCore.Spec.Ty
deriving instance ToExpr for SolidCore.Spec.Ty
deriving instance FromJson for SolidCore.Spec.EnvVar
deriving instance ToJson for SolidCore.Spec.EnvVar
deriving instance ToExpr for SolidCore.Spec.EnvVar
deriving instance FromJson for SolidCore.Spec.UnOp
deriving instance ToJson for SolidCore.Spec.UnOp
deriving instance ToExpr for SolidCore.Spec.UnOp
deriving instance FromJson for SolidCore.Spec.BinOp
deriving instance ToJson for SolidCore.Spec.BinOp
deriving instance ToExpr for SolidCore.Spec.BinOp

section
open SolidCore.Spec

/-- One constructor in the derived encoding: `{"ctor": {"field": value, ..}}`. -/
def ctorJson (c : String) (fs : List (String × Json)) : Json := Json.mkObj [(c, Json.mkObj fs)]

mutual
/-- A spec term in Lean's derived JSON encoding (not derived for the mutual `Term` and `Place`), with
the schema's integers that can exceed 2^53 (a literal's `v`, a slot's `n`) as decimal strings. -/
partial def termJson : SolidCore.Spec.Term → Json
  | .lit v => ctorJson "lit" [("v", .str (toString v))]
  | .arg i => ctorJson "arg" [("i", toJson i)]
  | .ret i => ctorJson "ret" [("i", toJson i)]
  | .var x => ctorJson "var" [("name", toJson x)]
  | .env v => ctorJson "env" [("v", toJson v)]
  | .load p o s t => ctorJson "load" [("place", placeJson p), ("offset", termJson o), ("size", toJson s), ("ty", toJson t)]
  | .len p => ctorJson "len" [("place", placeJson p)]
  | .ghost x ks => ctorJson "ghost" [("name", toJson x), ("keys", Json.arr (ks.map termJson).toArray)]
  | .old e => ctorJson "old" [("e", termJson e)]
  | .un op e => ctorJson "un" [("op", toJson op), ("e", termJson e)]
  | .bin op a b => ctorJson "bin" [("op", toJson op), ("a", termJson a), ("b", termJson b)]
  | .shl e k => ctorJson "shl" [("e", termJson e), ("k", toJson k)]
  | .shr e k => ctorJson "shr" [("e", termJson e), ("k", toJson k)]
  | .ite c a b => ctorJson "ite" [("c", termJson c), ("a", termJson a), ("b", termJson b)]
  | .all x ty b => ctorJson "all" [("x", toJson x), ("ty", toJson ty), ("body", termJson b)]
  | .ex x ty b => ctorJson "ex" [("x", toJson x), ("ty", toJson ty), ("body", termJson b)]
  | .call f as => ctorJson "call" [("fn", toJson f), ("args", Json.arr (as.map termJson).toArray)]

/-- A spec place in Lean's derived JSON encoding. -/
partial def placeJson : Place → Json
  | .slot n => ctorJson "slot" [("n", .str (toString n))]
  | .offset b k => ctorJson "offset" [("base", placeJson b), ("k", termJson k)]
  | .entry b k => ctorJson "entry" [("base", placeJson b), ("key", termJson k)]
  | .elem b i s => ctorJson "elem" [("base", placeJson b), ("index", termJson i), ("slots", toJson s)]
  | .packedElem b i s => ctorJson "packedElem" [("base", placeJson b), ("index", termJson i), ("perSlot", toJson s)]
end

/-- The one constructor of a derived-encoding object, and its fields. -/
def ctorOf (j : Json) : Except String (String × Json) := do
  let .obj kvs := j | throw s!"expected a constructor object, got {j.compress}"
  match kvs.toList with
  | [(c, v)] => pure (c, v)
  | _ => throw s!"expected one constructor, got {j.compress}"

mutual
partial def termOfJson (j : Json) : Except String SolidCore.Spec.Term := do
  let (c, v) ← ctorOf j
  let f {α} [FromJson α] (k : String) : Except String α := v.getObjValAs? α k
  let t (k : String) : Except String SolidCore.Spec.Term := do termOfJson (← v.getObjVal? k)
  let ts (k : String) : Except String (List SolidCore.Spec.Term) := do
    let a ← (← v.getObjVal? k).getArr?
    a.toList.mapM termOfJson
  match c with
  | "lit" => return .lit (← f "v")
  | "arg" => return .arg (← f "i")
  | "ret" => return .ret (← f "i")
  | "var" => return .var (← f "name")
  | "env" => return .env (← f "v")
  | "load" => return .load (← placeOfJson (← v.getObjVal? "place")) (← t "offset") (← f "size") (← f "ty")
  | "len" => return .len (← placeOfJson (← v.getObjVal? "place"))
  | "ghost" => return .ghost (← f "name") (← ts "keys")
  | "old" => return .old (← t "e")
  | "un" => return .un (← f "op") (← t "e")
  | "bin" => return .bin (← f "op") (← t "a") (← t "b")
  | "shl" => return .shl (← t "e") (← f "k")
  | "shr" => return .shr (← t "e") (← f "k")
  | "ite" => return .ite (← t "c") (← t "a") (← t "b")
  | "all" => return .all (← f "x") (← f "ty") (← t "body")
  | "ex" => return .ex (← f "x") (← f "ty") (← t "body")
  | "call" => return .call (← f "fn") (← ts "args")
  | _ => throw s!"unknown SolidCore.Spec.Term constructor {c}"

partial def placeOfJson (j : Json) : Except String Place := do
  let (c, v) ← ctorOf j
  let t (k : String) : Except String SolidCore.Spec.Term := do termOfJson (← v.getObjVal? k)
  let p (k : String) : Except String Place := do placeOfJson (← v.getObjVal? k)
  match c with
  | "slot" => return .slot (← natOfDecimal? (← v.getObjVal? "n"))
  | "offset" => return .offset (← p "base") (← t "k")
  | "entry" => return .entry (← p "base") (← t "key")
  | "elem" => return .elem (← p "base") (← t "index") (← v.getObjValAs? Nat "slots")
  | "packedElem" => return .packedElem (← p "base") (← t "index") (← v.getObjValAs? Nat "perSlot")
  | _ => throw s!"unknown Place constructor {c}"
end

instance : ToJson SolidCore.Spec.Term := ⟨termJson⟩
instance : ToJson Place := ⟨placeJson⟩
instance : FromJson SolidCore.Spec.Term := ⟨termOfJson⟩
instance : FromJson Place := ⟨placeOfJson⟩

end

section
open SolidCore.Spec

/-- A list term of the type `ty`. -/
def listExpr (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) ty x acc) (mkApp (mkConst ``List.nil [Level.zero]) ty)

mutual
/-- The term of a spec term (`ToExpr` is not derived for the mutual `Term` and `Place`). -/
partial def termExpr : SolidCore.Spec.Term → Expr
  | .lit v => mkApp (mkConst ``SolidCore.Spec.Term.lit) (toExpr v)
  | .arg i => mkApp (mkConst ``SolidCore.Spec.Term.arg) (toExpr i)
  | .ret i => mkApp (mkConst ``SolidCore.Spec.Term.ret) (toExpr i)
  | .var x => mkApp (mkConst ``SolidCore.Spec.Term.var) (toExpr x)
  | .env v => mkApp (mkConst ``SolidCore.Spec.Term.env) (toExpr v)
  | .load p o s t => mkApp4 (mkConst ``SolidCore.Spec.Term.load) (placeExpr p) (termExpr o) (toExpr s) (toExpr t)
  | .len p => mkApp (mkConst ``SolidCore.Spec.Term.len) (placeExpr p)
  | .ghost x ks => mkApp2 (mkConst ``SolidCore.Spec.Term.ghost) (toExpr x) (listExpr (mkConst ``SolidCore.Spec.Term) (ks.map termExpr))
  | .old e => mkApp (mkConst ``SolidCore.Spec.Term.old) (termExpr e)
  | .un op e => mkApp2 (mkConst ``SolidCore.Spec.Term.un) (toExpr op) (termExpr e)
  | .bin op a b => mkApp3 (mkConst ``SolidCore.Spec.Term.bin) (toExpr op) (termExpr a) (termExpr b)
  | .shl e k => mkApp2 (mkConst ``SolidCore.Spec.Term.shl) (termExpr e) (toExpr k)
  | .shr e k => mkApp2 (mkConst ``SolidCore.Spec.Term.shr) (termExpr e) (toExpr k)
  | .ite c a b => mkApp3 (mkConst ``SolidCore.Spec.Term.ite) (termExpr c) (termExpr a) (termExpr b)
  | .all x ty b => mkApp3 (mkConst ``SolidCore.Spec.Term.all) (toExpr x) (toExpr ty) (termExpr b)
  | .ex x ty b => mkApp3 (mkConst ``SolidCore.Spec.Term.ex) (toExpr x) (toExpr ty) (termExpr b)
  | .call f as => mkApp2 (mkConst ``SolidCore.Spec.Term.call) (toExpr f) (listExpr (mkConst ``SolidCore.Spec.Term) (as.map termExpr))

/-- The term of a spec place. -/
partial def placeExpr : Place → Expr
  | .slot n => mkApp (mkConst ``Place.slot) (toExpr n)
  | .offset b k => mkApp2 (mkConst ``Place.offset) (placeExpr b) (termExpr k)
  | .entry b k => mkApp2 (mkConst ``Place.entry) (placeExpr b) (termExpr k)
  | .elem b i s => mkApp3 (mkConst ``Place.elem) (placeExpr b) (termExpr i) (toExpr s)
  | .packedElem b i s => mkApp3 (mkConst ``Place.packedElem) (placeExpr b) (termExpr i) (toExpr s)
end

instance : ToExpr SolidCore.Spec.Term := ⟨termExpr, mkConst ``SolidCore.Spec.Term⟩
instance : ToExpr Place := ⟨placeExpr, mkConst ``Place⟩

end
deriving instance FromJson for SolidCore.Spec.SpecFn
deriving instance ToJson for SolidCore.Spec.SpecFn
deriving instance ToExpr for SolidCore.Spec.SpecFn
deriving instance FromJson for SolidCore.Spec.FnSpec
deriving instance ToJson for SolidCore.Spec.FnSpec
deriving instance ToExpr for SolidCore.Spec.FnSpec
deriving instance FromJson for SolidCore.Spec.CtorSpec
deriving instance ToJson for SolidCore.Spec.CtorSpec
deriving instance ToExpr for SolidCore.Spec.CtorSpec
deriving instance FromJson for SolidCore.Spec.ContractSpec
deriving instance ToJson for SolidCore.Spec.ContractSpec
deriving instance ToExpr for SolidCore.Spec.ContractSpec
deriving instance FromJson for SolidCore.Spec.Bundle
deriving instance ToJson for SolidCore.Spec.Bundle
deriving instance ToExpr for SolidCore.Spec.Bundle

end SpecJson

open SpecJson

example : FromJson SolidCore.Spec.Bundle := inferInstance
example : ToExpr SolidCore.Spec.Place := inferInstance
example : ToExpr SolidCore.Spec.Bundle := inferInstance

/-- Reads a value with the decoders above, refusing JSON it does not re-encode to exactly (an
unknown or missing field, a structure written as an array, a product not nested as Lean's, an
integer not written as the schema writes it: an `Int` as a decimal string, a `u32` as a number). -/
def strictSpec {α} [FromJson α] [ToJson α] (what : String) (j : Json) : Except String α := do
  let v : α ← (fromJson? j).mapError (s!"{what}: " ++ ·)
  unless toJson v == j do
    throw s!"{what}: not in the schema's encoding: {(j.compress.take 200).toString}"
  return v

/-- A ghost assignment: Lean's `String × List Term × Term`, which is `String × (List Term × Term)`:
the schema writes it `[ghost, [keys, value]]`. -/
abbrev GhostSet := String × List SolidCore.Spec.Term × SolidCore.Spec.Term

/-- One contract of a `spec_export` body: its bundle; each function's ghost transition (its name,
selector and ghost assignments, written `[name, [selector, sets]]`) and the functions whose
transition is not stated, when the contract has ghosts; the constructor spec
`(fns, fuel, params, requires, ensures, succeeds_if)` when exported, else why not when the export
says; and the constructor's ghost assignments when declared. -/
structure ContractExport where
  name : String
  bundle : SolidCore.Spec.Bundle
  ghostSets : Option (List (String × Nat × List GhostSet))
  ghostRefused : List (String × String)
  ctor : Option (List SolidCore.Spec.SpecFn × Nat × List SolidCore.Spec.Ty × List SolidCore.Spec.Term ×
    List SolidCore.Spec.Term × List SolidCore.Spec.Term)
  ctorRefused : Option String
  ctorGhostSets : Option (List GhostSet)

/-- One contract of a `spec_export` body (the schema's `ContractExport`), read strictly: every
field, and no other; the bundle, ghost transitions, constructor spec and ghost assignments with the
derived decoders, re-encoding to exactly what was read; the facts, refusals and flags checked against
their forms. The ghost transitions are the Lean module's `C_ghostSets`: stated only when the contract
has ghosts, each of a function the bundle specifies. -/
def readContractExport (j : Json) : Except String ContractExport := do
  let w := "spec_export.contracts"
  Schema.onlyFields w j ["name", "bundle", "facts", "ctor_refused", "ghost_refused", "ghost_sets", "ctor_ghost_sets",
    "ctor_ghost_sets_declared", "ctor_export"]
  let name : String ← Schema.field w j "name"
  let bundle : SolidCore.Spec.Bundle ← strictSpec s!"{w}[{name}].bundle" (j.getObjValD "bundle")
  let facts ← (j.getObjValD "facts").getArr?.mapError (s!"{w}[{name}].facts: " ++ ·)
  for f in facts do
    Schema.checkForm s!"{w}[{name}].facts" Schema.Form.fnFacts f
    let _ : List SolidCore.Spec.EnvVar ← strictSpec s!"{w}[{name}].facts.env" (f.getObjValD "env")
  Schema.checkForm s!"{w}[{name}]" (.obj [("ctor_refused", .opt .str), ("ghost_refused", .arr (.pair .str .str)),
    ("ctor_ghost_sets_declared", .bool)])
    (Json.mkObj [("ctor_refused", j.getObjValD "ctor_refused"), ("ghost_refused", j.getObjValD "ghost_refused"),
      ("ctor_ghost_sets_declared", j.getObjValD "ctor_ghost_sets_declared")])
  let ghostRefused : List (String × String) ← strictSpec s!"{w}[{name}].ghost_refused" (j.getObjValD "ghost_refused")
  let ctorRefused : Option String ← strictSpec s!"{w}[{name}].ctor_refused" (j.getObjValD "ctor_refused")
  let ghostSets : List (String × Nat × List GhostSet) ←
    strictSpec s!"{w}[{name}].ghost_sets" (j.getObjValD "ghost_sets")
  let hasGhosts := !bundle.spec.ghosts.isEmpty
  unless hasGhosts || ghostSets.isEmpty do
    throw s!"{w}[{name}].ghost_sets: the contract has no ghosts, so it states no ghost transition"
  for (f, sel, _) in ghostSets do
    unless bundle.spec.specs.any (fun s => s.name == f && s.selector == sel) do
      throw s!"{w}[{name}].ghost_sets: {f.quote} (selector {sel}) is not a function the bundle specifies"
  let ctor ← match j.getObjValD "ctor_export" with
    | .null => pure none
    | e => do
      Schema.onlyFields s!"{w}[{name}].ctor_export" e ["fns", "fuel", "params", "requires", "ensures", "succeeds_if"]
      pure (some (← strictSpec "ctor_export.fns" (e.getObjValD "fns"), ← natOfJson? (e.getObjValD "fuel"),
        ← strictSpec "ctor_export.params" (e.getObjValD "params"),
        ← strictSpec "ctor_export.requires" (e.getObjValD "requires"),
        ← strictSpec "ctor_export.ensures" (e.getObjValD "ensures"),
        ← strictSpec "ctor_export.succeeds_if" (e.getObjValD "succeeds_if")))
  let gsets : List GhostSet ← strictSpec s!"{w}[{name}].ctor_ghost_sets" (j.getObjValD "ctor_ghost_sets")
  let declared := j.getObjValD "ctor_ghost_sets_declared" == Json.bool true
  return { name, bundle, ghostSets := if hasGhosts then some ghostSets else none, ghostRefused, ctor,
           ctorRefused := if ctor.isNone then ctorRefused else none,
           ctorGhostSets := if declared then some gsets else none }

/-- The contracts of a `spec_export` body, read strictly: the whole body checked against its form
(`Schema.Form.specExport`: every field and no other, each `Int` a decimal string and each `u32` a
number) before any of it is decoded, then each contract (`readContractExport`). -/
def readContractExports (body : Json) : Except String (List ContractExport) := do
  Schema.checkForm "spec_export" Schema.Form.specExport body
  let cs ← (body.getObjValD "contracts").getArr?.mapError ("spec_export.contracts: " ++ ·)
  cs.toList.mapM readContractExport

/-- The contract `name` of a `spec_export` document's body (by its name or its bundle's), or the
only one when `name` is empty; refused when that is not exactly one contract, so a body with several
contracts never yields its first by default (every contract of the body is read strictly first). -/
def contractOfJson (body : Json) (name : String) : Except String ContractExport := do
  let cs ← readContractExports body
  let picks := cs.filter fun c => name.isEmpty || c.name == name || c.bundle.spec.name == name
  match picks, name.isEmpty with
  | [c], _ => return c
  | [], false => throw s!"spec_export: no contract {name}"
  | [], true => throw "spec_export: the document has no contract"
  | _, false => throw s!"spec_export: {picks.length} contracts are named {name}"
  | _, true => throw s!"spec_export: the document has {picks.length} contracts ({", ".intercalate (picks.map (·.name))}), so a contract must be named"

/-- Add `name : type := value` as a definition. -/
def addDef (name : Name) (type value : Expr) : CoreM Unit := do
  let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) value + 1)
  let decl := Declaration.defnDecl ⟨⟨name, [], type⟩, value, hints, .safe, []⟩
  addDecl decl
  enableRealizationsForConst name
  try compileDecl decl catch _ => pure ()

/-- The constants a contract's export states beside its bundle `B`, as solar-verify's Lean module
states them, each with its type and value, or `none` where the export states it is absent:
`B_ghostSets` (from the document's `ghost_sets`) and `B_ghostRefused` when the contract has ghosts;
`B_ctor` when its constructor spec is exported, else `B_ctorRefused` when the export says why not; and
`B_ctorGhostSets` when its constructor's ghost assignments are declared. -/
def companionsOf (B : Name) (c : ContractExport) : List (Name × Option (Expr × Expr)) :=
  [(B.appendAfter "_ghostSets", c.ghostSets.map fun sets =>
      (toTypeExpr (α := List (String × Nat × List GhostSet)), toExpr sets)),
    (B.appendAfter "_ghostRefused", c.ghostSets.map fun _ =>
      (toTypeExpr (α := List (String × String)), toExpr c.ghostRefused)),
    (B.appendAfter "_ctor", c.ctor.map fun t =>
      (toTypeExpr (α := List SolidCore.Spec.SpecFn × Nat × List SolidCore.Spec.Ty ×
        List SolidCore.Spec.Term × List SolidCore.Spec.Term × List SolidCore.Spec.Term), toExpr t)),
    (B.appendAfter "_ctorRefused", if c.ctor.isSome then none else c.ctorRefused.map fun why =>
      (mkConst ``String, toExpr why)),
    (B.appendAfter "_ctorGhostSets", c.ctorGhostSets.map fun g => (toTypeExpr (α := List GhostSet), toExpr g))]

/-- Define the exported constants of a contract, as solar-verify's Lean module states them: `B` (the
bundle) and the constants beside it (`companionsOf`). -/
def addContractExport (B : Name) (c : ContractExport) : CoreM Unit := do
  addDef B (mkConst ``SolidCore.Spec.Bundle) (toExpr c.bundle)
  for (n, v) in companionsOf B c do
    if let some (ty, val) := v then addDef n ty val

/-- Why an imported spec module does not state the export `c` of the bundle `B`, if it does not: its
`B` must be the document's bundle, and beside it, it must define exactly the constants the export
states (`companionsOf`), each of the document's type and value, by definitional equality, and none
the export says is absent. -/
def importedMismatch? (B : Name) (c : ContractExport) : MetaM (Option String) := do
  unless ← Meta.isDefEq (mkConst B) (toExpr c.bundle) do
    return some s!"the spec_export document's bundle is not {B}"
  for (n, v) in companionsOf B c do
    match v, (← getEnv).find? n with
    | none, none => pure ()
    | none, some _ => return some s!"the imported module defines {n}, which the spec_export document does not state"
    | some _, none => return some s!"the spec_export document states {n}, which the imported module does not define"
    | some (ty, val), some ci =>
      unless ci.levelParams.isEmpty && (← Meta.isDefEq ci.type ty) do
        return some s!"the imported {n} is not of the spec_export document's type"
      unless ← Meta.isDefEq (mkConst n) val do
        return some s!"the imported {n} is not the spec_export document's"
  return none

/-- `certify_spec_bundle B from "path"`: define `B : Bundle` from the `spec_export` document at `path`
(its keys checked for duplicates, its envelope opened, its body read strictly). -/
syntax (name := certifySpecBundle) "certify_spec_bundle " ident " from " str : command

@[command_elab certifySpecBundle, inherit_doc certifySpecBundle]
def elabCertifySpecBundle : CommandElab := fun stx => do
  let name := (← getCurrNamespace) ++ stx[1].getId
  let some path := stx[3].isStrLit? | throwError "certify_spec_bundle: expected a path"
  let text ← IO.FS.readFile path
  let ce ← match Schema.parseDocument text >>= Schema.openEnvelope "spec_export" >>= (contractOfJson · "") with
    | .ok b => pure b
    | .error e => throwError "certify_spec_bundle: {path}: {e}"
  liftCoreM <| addContractExport name ce

end Certify.SpecConnect
