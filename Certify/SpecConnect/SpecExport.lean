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

local instance (priority := high) : FromJson Nat := ⟨natOfJson?⟩
local instance (priority := high) : FromJson Int := ⟨intOfJson?⟩
/-- An `Int` of the schema is written as a decimal string. -/
local instance (priority := high) : ToJson Int := ⟨fun i => .str (toString i)⟩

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

/-! Spec terms and places are read and written through `SpecJ`: their constructors (whose names are
distinct) in one inductive type, with the schema's field names and a slot's `n` as an `Int` (a
decimal string, like a literal's `v`), whose `FromJson` and `ToJson` are derived. A term or place is
decoded once into it, then converted: a place where a term belongs (or the reverse) and a negative
slot are refused (`Schema.Form.specDefs` refuses them first). -/

/-- A spec term or place as the schema writes it (`spec.rs`'s `Term` and `Place`). -/
inductive SpecJ where
  | lit (v : Int)
  | arg (i : Nat)
  | ret (i : Nat)
  | var (name : String)
  | env (v : SolidCore.Spec.EnvVar)
  | load (place : SpecJ) (offset : SpecJ) (size : Nat) (ty : SolidCore.Spec.Ty)
  | len (place : SpecJ)
  | ghost (name : String) (keys : List SpecJ)
  | old (e : SpecJ)
  | un (op : SolidCore.Spec.UnOp) (e : SpecJ)
  | bin (op : SolidCore.Spec.BinOp) (a b : SpecJ)
  | shl (e : SpecJ) (k : Nat)
  | shr (e : SpecJ) (k : Nat)
  | ite (c a b : SpecJ)
  | all (x : String) (ty : SolidCore.Spec.Ty) (body : SpecJ)
  | ex (x : String) (ty : SolidCore.Spec.Ty) (body : SpecJ)
  | call (fn : String) (args : List SpecJ)
  | slot (n : Int)
  | offset (base : SpecJ) (k : SpecJ)
  | entry (base : SpecJ) (key : SpecJ)
  | elem (base : SpecJ) (index : SpecJ) (slots : Nat)
  | packedElem (base : SpecJ) (index : SpecJ) (perSlot : Nat)
  deriving Inhabited, FromJson, ToJson

mutual
/-- The schema's form of a spec term. -/
partial def termJ : SolidCore.Spec.Term → SpecJ
  | .lit v => .lit v
  | .arg i => .arg i
  | .ret i => .ret i
  | .var x => .var x
  | .env v => .env v
  | .load p o sz t => .load (placeJ p) (termJ o) sz t
  | .len p => .len (placeJ p)
  | .ghost x ks => .ghost x (ks.map termJ)
  | .old e => .old (termJ e)
  | .un op e => .un op (termJ e)
  | .bin op a b => .bin op (termJ a) (termJ b)
  | .shl e k => .shl (termJ e) k
  | .shr e k => .shr (termJ e) k
  | .ite c a b => .ite (termJ c) (termJ a) (termJ b)
  | .all x ty b => .all x ty (termJ b)
  | .ex x ty b => .ex x ty (termJ b)
  | .call f as => .call f (as.map termJ)

/-- The schema's form of a spec place. -/
partial def placeJ : Place → SpecJ
  | .slot n => .slot (Int.ofNat n)
  | .offset b k => .offset (placeJ b) (termJ k)
  | .entry b k => .entry (placeJ b) (termJ k)
  | .elem b i sl => .elem (placeJ b) (termJ i) sl
  | .packedElem b i ps => .packedElem (placeJ b) (termJ i) ps
end

mutual
/-- The spec term of its schema form, refusing a place. -/
partial def SpecJ.toTerm : SpecJ → Except String SolidCore.Spec.Term
  | .lit v => pure (.lit v)
  | .arg i => pure (.arg i)
  | .ret i => pure (.ret i)
  | .var x => pure (.var x)
  | .env v => pure (.env v)
  | .load p o sz t => return .load (← p.toPlace) (← o.toTerm) sz t
  | .len p => return .len (← p.toPlace)
  | .ghost x ks => return .ghost x (← ks.mapM SpecJ.toTerm)
  | .old e => return .old (← e.toTerm)
  | .un op e => return .un op (← e.toTerm)
  | .bin op a b => return .bin op (← a.toTerm) (← b.toTerm)
  | .shl e k => return .shl (← e.toTerm) k
  | .shr e k => return .shr (← e.toTerm) k
  | .ite c a b => return .ite (← c.toTerm) (← a.toTerm) (← b.toTerm)
  | .all x ty b => return .all x ty (← b.toTerm)
  | .ex x ty b => return .ex x ty (← b.toTerm)
  | .call f as => return .call f (← as.mapM SpecJ.toTerm)
  | p => throw s!"expected a term, got the place {(toJson p).compress.take 80}"

/-- The spec place of its schema form, refusing a term and a negative slot. -/
partial def SpecJ.toPlace : SpecJ → Except String Place
  | .slot n => if n < 0 then throw s!"expected a natural number, got {n}" else pure (.slot n.toNat)
  | .offset b k => return .offset (← b.toPlace) (← k.toTerm)
  | .entry b k => return .entry (← b.toPlace) (← k.toTerm)
  | .elem b i sl => return .elem (← b.toPlace) (← i.toTerm) sl
  | .packedElem b i ps => return .packedElem (← b.toPlace) (← i.toTerm) ps
  | t => throw s!"expected a place, got the term {(toJson t).compress.take 80}"
end

instance : ToJson SolidCore.Spec.Term := ⟨fun t => toJson (termJ t)⟩
instance : ToJson Place := ⟨fun p => toJson (placeJ p)⟩
instance : FromJson SolidCore.Spec.Term := ⟨fun j => do (← fromJson? (α := SpecJ) j).toTerm⟩
instance : FromJson Place := ⟨fun j => do (← fromJson? (α := SpecJ) j).toPlace⟩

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

/-! The `spec_export` document's body as structures with derived decoders, field for field as
`spec.rs` names them (`Schema.Form.specExport` checks its whole shape first). -/

/-- `spec::MappingSlots`. -/
structure MappingSlotsJ where
  flat : List Int
  nested : List Int
  deriving FromJson, ToJson

/-- `spec::FnFacts`. -/
structure FnFactsJ where
  name : String
  selector : Nat
  slots : MappingSlotsJ
  succeeds_if_nonpayable : Bool
  env : List SolidCore.Spec.EnvVar
  unclassified : List String
  deriving FromJson, ToJson

/-- `spec::CtorExport`. -/
structure CtorExportJ where
  fns : List SolidCore.Spec.SpecFn
  fuel : Nat
  params : List SolidCore.Spec.Ty
  requires : List SolidCore.Spec.Term
  ensures : List SolidCore.Spec.Term
  succeeds_if : List SolidCore.Spec.Term
  deriving FromJson, ToJson

/-- `spec::ContractExport`: a ghost assignment is `[ghost, [keys, value]]` (Lean's
`String × List Term × Term`), a function's ghost transition `[name, [selector, sets]]`. -/
structure ContractExportJ where
  name : String
  bundle : SolidCore.Spec.Bundle
  facts : List FnFactsJ
  ctor_refused : Option String
  ghost_refused : List (String × String)
  ghost_sets : List (String × Nat × List (String × List SolidCore.Spec.Term × SolidCore.Spec.Term))
  ctor_ghost_sets : List (String × List SolidCore.Spec.Term × SolidCore.Spec.Term)
  ctor_ghost_sets_declared : Bool
  ctor_export : Option CtorExportJ
  deriving FromJson, ToJson

/-- `spec::SpecManifest`. -/
structure SpecManifestJ where
  source : String
  sourceSha256 : String
  compiler : String
  options : List String
  bytecodeSha256 : String
  deriving FromJson, ToJson

/-- `manifest::Remapping`. -/
structure RemappingJ where
  context : String
  «prefix» : String
  path : String
  deriving FromJson, ToJson

/-- `manifest::SourceFile`. -/
structure SourceFileJ where
  path : String
  sha256 : String
  deriving FromJson, ToJson

/-- `spec::SpecClosure` as the document writes it, before it is checked: what `SpecClosureJ`'s
decoder reads first. -/
structure SpecClosureWire where
  remappings : List RemappingJ
  source_closure_sha256 : String
  sources : List SourceFileJ
  deriving FromJson

/-- `spec::SpecClosure`: the files an export read and the remappings it resolved imports with
(schema 2.4). It is decoded only checked (its `FromJson`, after `SpecClosureJ.problems`). -/
structure SpecClosureJ where
  remappings : List RemappingJ
  source_closure_sha256 : String
  sources : List SourceFileJ
  deriving ToJson

/-- `n` as 8 big-endian bytes. -/
private def be64 (n : Nat) : ByteArray :=
  [56, 48, 40, 32, 24, 16, 8, 0].foldl (fun b s => b.push (n >>> s).toUInt8) .empty

/-- A length-prefixed field: its UTF-8 byte length (`be64`) and its bytes. -/
private def lenField (s : String) : ByteArray := be64 s.utf8ByteSize ++ s.toUTF8

/-- The 32 bytes of a SHA-256 written as 64 lowercase hex digits (the form checks each is). -/
private def shaBytes (s : String) : ByteArray :=
  let v (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  let cs := s.toList.toArray
  (List.range (cs.size / 2)).foldl (fun b i => b.push (v cs[2 * i]! * 16 + v cs[2 * i + 1]!).toUInt8) .empty

/-- The closure's digest, `manifest::closure_sha256` in solar's schema: the bytes
`solar-certify closure 2` and a zero byte; the number of sources (`be64`); each source, sorted by
path (code points, which is UTF-8 byte order), as its path (`lenField`) and the 32 bytes of its
digest; the number of remappings; each remapping, in order, as its context, prefix and path
(`lenField` each). A closure that names one path twice has none. -/
def SpecClosureJ.digest (c : SpecClosureJ) : String :=
  let sorted := c.sources.toArray.qsort (·.path < ·.path)
  let srcs := sorted.foldl (fun b s => b ++ lenField s.path ++ shaBytes s.sha256) (be64 sorted.size)
  let rems := c.remappings.foldl (fun b r => b ++ lenField r.context ++ lenField r.prefix ++ lenField r.path)
    (be64 c.remappings.length)
  Certify.Sha256.hexDigest ("solar-certify closure 2".toUTF8.push 0 ++ srcs ++ rems)

/-- What a closure states that does not hold, as `spec::SpecClosure::validate` in solar's schema
finds it, in its order and words: each path listed again after its first listing, then (only when
no path is listed twice, since such a closure has no digest) a `source_closure_sha256` other than
`SpecClosureJ.digest`. -/
def SpecClosureJ.problems (c : SpecClosureJ) : List String :=
  let (_, twice) := c.sources.foldl (init := (([] : List String), ([] : List String)))
    fun (seen, why) s =>
      if seen.contains s.path then (seen, why ++ [s!"source {s.path} is listed twice"]) else (s.path :: seen, why)
  if !twice.isEmpty then twice
  else
    let d := c.digest
    if d == c.source_closure_sha256 then []
    else [s!"source_closure_sha256 {c.source_closure_sha256} is not {d}, the digest of its sources and remappings"]

/-- The closure `w` states, refused with what it states that does not hold
(`SpecClosureJ.problems`): a source listed twice, or a `source_closure_sha256` that is not its
digest. -/
def SpecClosureJ.ofWire (w : SpecClosureWire) : Except String SpecClosureJ :=
  let c : SpecClosureJ :=
    { remappings := w.remappings, source_closure_sha256 := w.source_closure_sha256, sources := w.sources }
  match c.problems with
  | [] => .ok c
  | why => .error ("; ".intercalate why)

/-- A closure is decoded checked (`SpecClosureJ.ofWire`), so every decoded `SpecExportJ` carries a
closure solar's reader accepts, whichever path decodes it: `decodeSpecExport`, or a part's
`PartM.document?` (the `spec` and `spec_connect` parts), before any bundle is defined. -/
instance : FromJson SpecClosureJ := ⟨fun j => do SpecClosureJ.ofWire (← fromJson? j)⟩

/-- `spec::SpecExport`, the `spec_export` document's body. Its closure is checked as it is decoded
(`FromJson SpecClosureJ`). -/
structure SpecExportJ where
  manifest : SpecManifestJ
  contracts : List ContractExportJ
  trusted : List String
  /-- The import closure the export read, or `none` until solar-verify writes it. -/
  closure : Option SpecClosureJ
  deriving FromJson, ToJson

instance : Certify.Schema.AboutContract SpecExportJ := ⟨fun e => .exports (e.contracts.map (·.name)).toArray⟩

end SpecJson

open SpecJson

example : FromJson SolidCore.Spec.Bundle := inferInstance
example : ToExpr SolidCore.Spec.Place := inferInstance
example : ToExpr SolidCore.Spec.Bundle := inferInstance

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

/-- One contract of a `spec_export` body, from its decoded form: the ghost transitions are the Lean
module's `C_ghostSets`, stated only when the contract has ghosts, each of a function the bundle
specifies; the constructor's refusal counts only without its export, and its ghost assignments only
when declared. -/
def ContractExport.ofWire (c : ContractExportJ) : Except String ContractExport := do
  let w := s!"spec_export.contracts[{c.name}]"
  let hasGhosts := !c.bundle.spec.ghosts.isEmpty
  unless hasGhosts || c.ghost_sets.isEmpty do
    throw s!"{w}.ghost_sets: the contract has no ghosts, so it states no ghost transition"
  for (f, sel, _) in c.ghost_sets do
    unless c.bundle.spec.specs.any (fun s => s.name == f && s.selector == sel) do
      throw s!"{w}.ghost_sets: {f.quote} (selector {sel}) is not a function the bundle specifies"
  return { name := c.name, bundle := c.bundle, ghostSets := if hasGhosts then some c.ghost_sets else none,
           ghostRefused := c.ghost_refused,
           ctor := c.ctor_export.map fun e => (e.fns, e.fuel, e.params, e.requires, e.ensures, e.succeeds_if),
           ctorRefused := if c.ctor_export.isNone then c.ctor_refused else none,
           ctorGhostSets := if c.ctor_ghost_sets_declared then some c.ctor_ghost_sets else none }

/-- A `spec_export` body decoded once: its whole shape checked against its form
(`Schema.Form.specExport`: every field and no other, each `Int` a decimal string and each `u32` a
number of its width), then read into `SpecExportJ` by the derived decoders, whose closure decoder
refuses a closure that lists a source twice or whose `source_closure_sha256` is not its digest
(`SpecClosureJ.ofWire`), as solar's reader refuses it. A part reads the document the same way
(`PartM.document?`: the form when the document is read, then the same decoders). -/
def decodeSpecExport (body : Json) : Except String SpecExportJ := do
  Schema.checkForm "spec_export" Schema.Form.specExport body
  (fromJson? body).mapError ("spec_export: " ++ ·)

/-- The contracts of a decoded `spec_export` body (`ContractExport.ofWire`). -/
def SpecJson.SpecExportJ.contractExports (e : SpecExportJ) : Except String (List ContractExport) :=
  e.contracts.mapM ContractExport.ofWire

/-- The contracts of a `spec_export` body (`decodeSpecExport`, then `SpecExportJ.contractExports`). -/
def readContractExports (body : Json) : Except String (List ContractExport) := do
  (← decodeSpecExport body).contractExports

/-- The contract `name` of a decoded `spec_export` body (by its name or its bundle's), or the
only one when `name` is empty; refused when that is not exactly one contract, so a body with several
contracts never yields its first by default (every contract of the body is read strictly first). -/
def SpecJson.SpecExportJ.contract (e : SpecExportJ) (name : String) : Except String ContractExport := do
  let cs ← e.contractExports
  let picks := cs.filter fun c => name.isEmpty || c.name == name || c.bundle.spec.name == name
  match picks, name.isEmpty with
  | [c], _ => return c
  | [], false => throw s!"spec_export: no contract {name}"
  | [], true => throw "spec_export: the document has no contract"
  | _, false => throw s!"spec_export: {picks.length} contracts are named {name}"
  | _, true => throw s!"spec_export: the document has {picks.length} contracts ({", ".intercalate (picks.map (·.name))}), so a contract must be named"

/-- `SpecExportJ.contract` of a `spec_export` body (`decodeSpecExport`). -/
def contractOfJson (body : Json) (name : String) : Except String ContractExport := do
  (← decodeSpecExport body).contract name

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

/-- Bind the export `c` of the bundle `B`, by one rule whether `B` is imported or defined here,
before anything is proved of it. When `B` is not defined, none of the constants beside it
(`companionsOf`: those the export states and those it says are absent) may be defined either, and
they are all defined from the document (`addContractExport`). Then, either way, the environment
must state exactly the export (`importedMismatch?`): `B` the document's bundle, and beside it
exactly the constants the document states, each with its type and value, and none it says is absent.
`true` when `B` was imported, or why the environment and the document disagree. -/
def bindContractExport (B : Name) (c : ContractExport) : MetaM (Except String Bool) := do
  let imported := (← getEnv).contains B
  unless imported do
    for (n, _) in companionsOf B c do
      if (← getEnv).contains n then
        return .error s!"{n} is already defined, but the bundle {B} is not, so the spec_export document cannot define them"
    addContractExport B c
  match ← importedMismatch? B c with
  | some why => return .error why
  | none => return .ok imported

/-- `certify_spec_bundle B from "path"`: define `B : Bundle` and the constants beside it from the
`spec_export` document at `path` (its keys checked for duplicates, its envelope opened, its body
read strictly), by the rule the spec connection binds a bundle with (`bindContractExport`): `B` and
every one of those constants, stated or absent, must not be defined yet. -/
syntax (name := certifySpecBundle) "certify_spec_bundle " ident " from " str : command

@[command_elab certifySpecBundle, inherit_doc certifySpecBundle]
def elabCertifySpecBundle : CommandElab := fun stx => do
  let name := (← getCurrNamespace) ++ stx[1].getId
  let some path := stx[3].isStrLit? | throwError "certify_spec_bundle: expected a path"
  let text ← IO.FS.readFile path
  let ce ← match Schema.parseDocument text >>= Schema.openEnvelope "spec_export" >>= (contractOfJson · "") with
    | .ok b => pure b
    | .error e => throwError "certify_spec_bundle: {path}: {e}"
  if (← getEnv).contains name then throwError "certify_spec_bundle: {name} is already defined"
  match ← liftTermElabM (bindContractExport name ce) with
  | .ok _ => pure ()
  | .error why => throwError "certify_spec_bundle: {path}: {why}"

end Certify.SpecConnect
