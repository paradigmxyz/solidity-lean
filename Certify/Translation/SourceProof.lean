import Certify.Translation.Literal
import Certify.Translation.Proof

/-!
# Discharge the literal-file obligation

The ordinary importer and any external policy still have to agree
with the literal source. In this mode the final declaration additionally refers to the
literal bytes. Construct the equality by kernel conversion, independently
of the following diagnostic check.
-/

namespace Certify.Translation.SourceFile

open Lean Meta

/-- The syntax reader returns a term, not a license to use its total
evaluation in an invalid scope. In particular, a constructor has no old
state. Check G0 and the word language alike, before selecting either a
positive proof or a refutation, and again when reading a submitted tape. -/
def checkedContents (bytes : List Nat) : Except String Contents := do
  let some d := resolve bytes | throw "source text: unsupported file or annotation"
  unless Policy.scopeOK d.policy do throw "source text: invalid argument, return, old or variable scope"
  return d

/-- Recompute the selection from the caller's file, including during
verification. When there is an independently supplied policy it must
match. Without one, do not erase annotations or invent a policy. -/
def select (i : Input) (wanted : Bool) :
    Except String (Input × Option (List Nat × SolidCore.Spec.Bundle)) := do
  unless wanted do return (i, none)
  unless i.origin matches .single _ do throw "source text: expected a single source file"
  let bytes := i.fileBytes.data.toList.map UInt8.toNat
  let d ← checkedContents bytes
  unless d.contract == i.contract do throw "source text: different contract"
  unless d.interface == order i.interface do throw "source text: different selector or arity"
  let xs := d.unit.items.map Frontend.Reflect.itemExpr
  let ys := i.unit.items.map Frontend.Reflect.itemExpr
  unless xs.length == ys.length && (xs.zip ys).all (fun (x, y) => x.equal y) do
    throw "source text: different AST"
  let selected := some (bytes, d.policy)
  if let some b := i.policy then
    unless (toExpr d.policy).equal (toExpr b.bundle) do throw "source text: different policy"
    return (i, selected)
  if unannotated d.policy then return (i, selected)
  if i.linking.isSome then throw "source text: linked policies are unsupported"
  unless !d.policy.spec.specs.isEmpty && Policy.supported d.policy do
    throw "source text: expected a supported policy with runtime clauses"
  if d.policy.spec.ctor.isSome && i.creation.isNone then
    throw "source text: constructor clauses require the creation code and arguments"
  let property : Policy.Selection := { digest := i.source, bundle := d.policy, inlineSource := true }
  return ({i with policy := some property}, selected)

def publish (root stmt proof : Name) (expected term : Expr) : MetaM Unit := do
  addDecl (.defnDecl
    { name := root ++ stmt, levelParams := [], type := mkSort .zero, value := expected,
      hints := .regular (getMaxHeight (← getEnv) expected + 1), safety := .safe })
  addDecl (.thmDecl
    { name := root ++ proof, levelParams := [], type := mkConst (root ++ stmt), value := term })

def link (root : Name) (hashes bytes lit spec : Expr) : MetaM Expr := do
  let ty := mkConst ``Contents
  let data := mkApp2 (mkConst ``expected) lit spec
  viaTables (root ++ `reader) hashes (mkApp (mkConst ``Option [0]) ty)
    (mkApp (mkConst ``resolve) bytes) (mkApp2 (mkConst ``Option.some [0]) ty data)

def emit (root : Name) (hashes : Expr) (file : List Nat) (s : Subject) (x : Option CreationInput)
    (b : SolidCore.Spec.Bundle) : MetaM Unit := withOptions
    (fun opts => (Elab.async.set opts false).set `maxHeartbeats (2500000 : Nat)) do
  let bytes := toExpr file
  let lit := subjectExpr s
  let creation := creationOptionExpr x
  let spec := toExpr b
  let link ← link root hashes bytes lit spec
  publish root `Statement `final (mkApp4 (mkConst ``Statement) bytes lit creation spec)
    (mkApp6 (mkConst ``compose) bytes lit creation spec link (mkConst (root ++ `annotated.final)))
  publish root `Satisfiable `satisfiable (mkApp4 (mkConst ``Scope) bytes lit creation spec)
    (mkApp5 (mkConst ``covered) bytes lit creation spec (mkConst (root ++ `final)))

/-- An unannotated file must actually have no policy obligations. Rely
neither on the absence of an external document nor on the probe. -/
def Plain.emit (root : Name) (hashes : Expr) (file : List Nat) (s : Subject)
    (x : Option CreationInput) (b : SolidCore.Spec.Bundle) (plan : Option Link.Plan := none) : MetaM Unit := do
  let bytes := toExpr file
  let lit := subjectExpr s
  let creation := creationOptionExpr x
  let spec := toExpr b
  let same ← link root hashes bytes lit spec
  let no ← byConversion root (root ++ `empty) (mkConst ``Bool)
    (mkApp (mkConst ``unannotated) spec) (mkConst ``Bool.true)
  let scope := mkApp3 (mkConst ``Plain.Scope) bytes lit creation
  let checked := mkConst (root ++ `runtime.final)
  match plan with
  | some l =>
    let p := toExpr l
    publish root `Statement `final (mkApp4 (mkConst ``Plain.Deployment) bytes lit creation p)
      (mkApp8 (mkConst ``Plain.deployment) bytes lit creation p spec same no checked)
    publish root `Satisfiable `satisfiable scope
      (mkApp5 (mkConst ``Plain.active) bytes lit creation p (mkConst (root ++ `final)))
  | none =>
    publish root `Statement `final (mkApp3 (mkConst ``Plain.Statement) bytes lit creation)
      (mkApp7 (mkConst ``Plain.compose) bytes lit creation spec same no checked)
    publish root `Satisfiable `satisfiable scope
      (mkApp4 (mkConst ``Plain.covered) bytes lit creation (mkConst (root ++ `final)))

end Certify.Translation.SourceFile
