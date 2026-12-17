import Certify.Data.Documents
import Verify.Spec.Contract

/-!
# External policy validation

The mathematical evaluator is total: an out-of-range lookup returns zero.
That convention cannot be used to interpret an ill-scoped user policy.
Check this *before* deciding whether to prove or refute it. The interface
cross-check rejects inconsistent wire metadata; the kernel theorem still
uses the literal policy selected by the caller, not the interface as an
oracle for semantics.
-/

namespace Certify.Translation.Policy
open SolidCore.Spec

structure Context where
  args : Nat
  returns : Nat := 0
  allowOld : Bool := false
  vars : List String := []

/-- A well-formed scalar occupies its real number of bytes inside a slot.
A dynamic packed offset must use the exporter's bounded word layout. -/
private def fits (ty : Ty) (size : Nat) : Bool :=
  0 < size && size ≤ 32 && match ty with
  | .uint n | .int n => n == 8 * size
  | .address => size == 20
  | .bool => size == 1
  | .fixedBytes n => size == n
  | .enum count => size == 1 && 0 < count && count ≤ 256
  | .math => false

private def offsetFits (size : Nat) : Term → Bool
  | .lit k => 0 ≤ k && k.toNat + size ≤ 32
  | .bin .mul (.bin .mod _ (.lit count)) (.lit width) =>
    0 < count && width == (size : Int) && count.toNat * size ≤ 32
  | _ => false

mutual
/-- Check both sides of every branch, not just a witness's execution. -/
def termScoped (c : Context) : Term → Bool
  | .arg i => i < c.args
  | .ret i => i < c.returns
  | .var n => c.vars.contains n
  | .ghost .. => false
  | .old t => c.allowOld && termScoped { c with returns := 0, allowOld := false } t
  | .load p off size ty => fits ty size && offsetFits size off &&
    placeScoped c p && termScoped c off
  | .len p => placeScoped c p
  | .un _ t | .shl t _ | .shr t _ => termScoped c t
  | .all v _ t | .ex v _ t => termScoped { c with vars := v :: c.vars } t
  | .bin _ a b => termScoped c a && termScoped c b
  | .ite cond a b => termScoped c cond && termScoped c a && termScoped c b
  | .call _ xs => termsScoped c xs
  | .lit _ | .env _ => true

def termsScoped (c : Context) : List Term → Bool
  | [] => true
  | t :: ts => termScoped c t && termsScoped c ts

def placeScoped (c : Context) : Place → Bool
  | .slot k => k < 2^256
  | .offset p i | .entry p i => placeScoped c p && termScoped c i
  | .elem p i stride => 0 < stride && stride < 2^256 && placeScoped c p && termScoped c i
  | .packedElem p i count => 0 < count && count ≤ 32 && placeScoped c p && termScoped c i
end

private def checkFnScope (f : FnSpec) : Bool :=
  let pre : Context := { args := f.params.length }
  let post := { pre with returns := f.rets.length, allowOld := true }
  termsScoped pre f.requires && termsScoped pre f.succeedsIf && termsScoped post f.ensures

/-- Calls themselves are resolved by Bundle.WF. A spec function does not
capture ABI arguments, results or free variables from a caller. -/
def scopeOK (b : Bundle) : Bool :=
  let spec := b.spec
  let unique := fun (ns : List String) => ns.eraseDups.length == ns.length
  unique (spec.fns.map (·.name)) &&
    spec.fns.all (fun f =>
      let names := f.params.map Prod.fst
      unique names && termScoped { args := 0, vars := names } f.body) &&
    termsScoped { args := 0 } spec.invariants &&
    spec.specs.all checkFnScope &&
    spec.ctor.all (fun f =>
      let c : Context := { args := f.params.length }
      termsScoped c f.requires && termsScoped c f.ensures)

namespace Wire
open Certify.Data.Doc

structure Method where
  name : String
  signature : String
  selector : Nat
  inputs : Array Param
  outputs : Array Param
  mutability : String
  kind : String := "function"
  deriving Lean.FromJson

structure Interface where
  contract : String
  functions : Array Method
  «constructor» : Option Constructor := none
  deriving Lean.FromJson

instance : Certify.Schema.AboutContract Interface := ⟨(.contract ·.contract)⟩

private def width (n : Nat) : Bool := 0 < n && n ≤ 256 && n % 8 == 0

/-- Check the spelling as well as the word decoder: address ≠ uint160. -/
def compatible (ty : Ty) (p : Param) : Bool := Id.run do
  let some #[w] := p.words | return false
  let abi := p.abi_type
  return match ty, w with
  | .uint n, .uint k => width n && n == k && abi == s!"uint{n}"
  | .int n, .int k => width n && n == k && abi == s!"int{n}"
  | .bool, .bool => abi == "bool"
  | .address, .uint 160 => abi == "address"
  | .fixedBytes n, .fixedBytes k => 0 < n && n ≤ 32 && n == k && abi == s!"bytes{n}"
  | .fixedBytes 32, .uint 256 => abi == "bytes32"
  | .enum n, .enum k => 0 < n && n ≤ 256 && n == k && abi == "uint8"
  | _, _ => false

private def same (tys : List Ty) (ps : Array Param) : Bool :=
  tys.length == ps.size && (tys.zip ps.toList).all fun (t,p) => compatible t p

def agrees (d : Interface) (f : FnSpec) : Bool := Id.run do
  let [m] := d.functions.toList.filter (·.selector == f.selector) | return false
  let sig := m.name ++ "(" ++ String.intercalate "," (m.inputs.toList.map (·.abi_type)) ++ ")"
  return m.signature == sig && f.name == d.contract ++ "." ++ m.name &&
    f.payable == (m.mutability == "payable") &&
    same f.params m.inputs && same f.rets m.outputs

def validate (d : Interface) (b : Bundle) : Except String Unit := do
  unless b.spec.name == d.contract do throw "policy: wrong ABI contract"
  -- Public getter clauses are optional. An invariant, however, cannot
  -- silently omit a procedure that might change storage.
  unless b.spec.invariants.isEmpty || d.functions.all (fun m =>
      m.kind == "getter" || b.spec.specs.any (·.selector == m.selector)) do
    throw "policy: invariant does not cover every external procedure"
  for f in b.spec.specs do
    unless agrees d f do throw s!"policy: signature, selector or ABI mismatch for {f.name}"
  if let some ctor := b.spec.ctor then
    let some k := d.constructor | throw "policy: missing ABI constructor"
    unless same ctor.params k.inputs do throw "policy: constructor ABI mismatch"

end Wire
end Certify.Translation.Policy
