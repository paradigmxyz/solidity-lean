import Verify.SourceText.WordsBody

/-!
# One contract with word-valued storage and procedures

Read the entire member list before resolving names in the annotations.
A private field still consumes a slot. A private helper contributes no ABI
entry. A constructor has no selector and no presumed final storage: its
execution is a separate obligation for the selected arguments.
-/

namespace SolidCore.Verify.SourceText.Words
open SolidCore.Solidity

structure Output where
  name : Option (List Nat)
  ty : Scalar

def Output.source (r : Output) : Parameter :=
  { name := r.name.map str, ty := r.ty.source }

def Output.spec (r : Output) : Spec.Ty :=
  r.ty.policy

structure Method where
  name : List Nat
  params : List Argument
  output : Option Output
  payable : Bool
  docs : List (List Nat)

structure Item where
  ast : ContractItem
  field : Option (List Nat) := none
  abi : Option (List Nat × List Refinement.Abi.Param) := none
  method : Option Method := none
  constructorSpec : Option (List Argument × List (List Nat)) := none

private def tagged (lines : List (List Nat)) : Bool :=
  lines.any fun line => line.contains 64

private def returns : List Tok → Option (Option Output × List Tok)
  | .ident k :: .sym [40] :: .ident t :: ts => do
    guard (str k == "returns")
    let ty ← scalar t
    match ts with
    | .sym [41] :: rest => some (some ⟨none, ty⟩, rest)
    | .ident name :: .sym [41] :: rest => some (some ⟨some name, ty⟩, rest)
    | _ => none
  | ts => some (none, ts)

private def mutability (ts : List Tok) : StateMutability × List Tok :=
  match ts with
  | .ident w :: rest =>
    if str w == "pure" then (.pure, rest)
    else if str w == "view" then (.view, rest)
    else if str w == "payable" then (.payable, rest)
    else (.nonpayable, ts)
  | _ => (.nonpayable, ts)

private def visibility (w : List Nat) : Option Visibility :=
  if w == kwExternal then some .external_
  else if w == kwPublic then some .public_
  else if str w == "private" then some .private_
  else if str w == "internal" then some .internal_
  else none

private def item (fuel : Nat) (fields docs : List (List Nat)) : List Tok → Option (Item × List Tok)
  | .ident t :: .ident a :: .ident b :: .ident x :: .sym [59] :: ts => do
    -- Immutable words have ABI getters but occupy no persistent slot.
    -- In particular a later storage variable must retain its actual index.
    guard ((t == kwUint256 || str t == "uint") && !tagged docs)
    let vis ← if str a == "immutable" then visibility b
      else if str b == "immutable" then visibility a else none
    guard (vis != .external_)
    let decl : StateVarDecl :=
      { name := str x, ty := uintTy, visibility := some vis, mutability := .immutable }
    let abi := if vis == .public_ then some (externEntry x []) else none
    return ({ast := .stateVar decl, abi}, ts)
  | .ident t :: .ident v :: .ident x :: .sym [59] :: ts => do
    -- The specification's field lookup assumes one word per slot.
    guard ((t == kwUint256 || str t == "uint") && !tagged docs)
    let vis ← visibility v
    guard (vis != .external_)
    let decl : StateVarDecl := { name := str x, ty := uintTy, visibility := some vis }
    let abi := if vis == .public_ then some (externEntry x []) else none
    return ({ast := .stateVar decl, field := some x, abi}, ts)
  | .ident k :: .sym [40] :: ts => do
    guard (str k == "constructor")
    let (ps, ts) ← inputs fuel ts
    let (body, rest) ← functionBody {} ts
    let decl : FunctionDecl :=
      { kind := .constructor, visibility := some .public_, params := ps.map Argument.source, body := some body }
    let constructorSpec := if tagged docs then some (ps, docs) else none
    return ({ast := .function decl, constructorSpec}, rest)
  | .ident k :: .ident name :: .sym [40] :: ts => do
    guard (k == kwFunction)
    let (ps, .ident v :: ts) ← inputs fuel ts | none
    let vis ← visibility v
    let (sm, ts) := mutability ts
    let (out, ts) ← returns ts
    let exposed := vis == .public_ || vis == .external_
    guard (exposed || !tagged docs)
    -- Loop hints may reference earlier fields only. External clauses are
    -- resolved later against all fields, in storage layout order.
    let entry := if tagged docs then some (Scope.mk (ps.map (·.name)) fields.reverse) else none
    let locals := (out.bind (·.name)).toList.map str
    let (body, rest) ← functionBody {entry, locals} ts
    let decl : FunctionDecl :=
      { name := some (str name), visibility := some vis, mutability := sm,
        params := ps.map Argument.source, returns := out.toList.map Output.source, body := some body }
    let abi := if exposed then some (externEntry name ps) else none
    let method := if exposed then some (Method.mk name ps out (sm == .payable) docs) else none
    return ({ast := .function decl, abi, method}, rest)
  | _ => none

private def members (fields : List (List Nat)) : Nat → List Tok → Option (List Item)
  | 0, _ => none
  | _ + 1, [.sym [125]] => some []
  | n + 1, ts => do
    let (docs, ts) := takeDocs ts
    let (m, rest) ← item n fields docs ts
    return m :: (← members (m.field.toList ++ fields) n rest)

structure Clauses where
  requires : List Spec.Term := []
  success : List Spec.Term := []
  ensures : List Spec.Term := []

/-- Annotations must occupy a complete documentation line. A malformed
or unknown tag is not free text. In particular, don't skip a failing clause. -/
private def clauses (sc : Scope) (out : Option (List Nat)) :
    List (List Nat) → Option Clauses
  | [] => some {}
  | line :: tail => do
    let acc ← clauses sc out tail
    if !line.contains 64 then return acc
    let (tag, rest) := (dropSpaces line).span (fun n => !isSpace n)
    if str tag == "@custom:requires" then
      return {acc with requires := (← condition sc out rest false) :: acc.requires}
    if tag == tagSucceedsIf then
      return {acc with success := (← condition sc out rest false) :: acc.success}
    guard (tag == tagEnsures)
    return {acc with ensures := (← condition sc out rest) :: acc.ensures}

def Method.spec (contract : List Nat) (fields : List (List Nat)) (m : Method)
    (hasInvariant : Bool := false) :
    Option Spec.FnSpec := do
  let sc : Scope := ⟨m.params.map (·.name), fields⟩
  let c ← clauses sc (m.output.map fun r => r.name.getD kwResult) m.docs
  guard (!c.ensures.isEmpty || !c.success.isEmpty || (hasInvariant && !tagged m.docs))
  return {
    name := str (contract ++ [46] ++ m.name)
    selector := selector (abiName m.name m.params)
    params := m.params.map (·.ty.policy)
    rets := m.output.toList.map Output.spec
    payable := m.payable
    requires := c.requires
    ensures := c.ensures
    succeedsIf := c.success
  }

private def requirements (fields : List (List Nat)) (items : List Item) :
    Option (Option Spec.CtorSpec) := do
  match items.filterMap Item.constructorSpec with
  | [] => return none
  | [(ps, docs)] =>
    let c ← clauses ⟨ps.map (·.name), fields⟩ none docs
    guard (c.success.isEmpty && !c.ensures.isEmpty)
    return some {
      params := ps.map (·.ty.policy)
      requires := c.requires
      ensures := c.ensures
    }
  | _ => none

private def invariants (fields : List (List Nat)) : List (List Nat) → Option (List Spec.Term)
  | [] => some []
  | line :: tail => do
    let rest ← invariants fields tail
    if !line.contains 64 then return rest
    let (tag, text) := (dropSpaces line).span fun n => !isSpace n
    guard (str tag == "@custom:invariant")
    return (← condition ⟨[], fields⟩ none text false) :: rest

structure Program where
  unit : SourceUnit
  contract : String
  abi : List (String × SolidCore.Refinement.Abi.Fn)
  bundle : Spec.Bundle

/-- Consume the entire source file. Equality of the complete result with
the independently staged AST, interface and policy is checked separately. -/
def read (bytes : List Nat) : Option Program := do
  let ts ← tokens bytes
  let (pragmas, ts) := ts.span fun | .pragma .. => true | _ => false
  let (docs, .ident k :: .ident name :: .sym [123] :: ts) := takeDocs ts | none
  guard (k == kwContract)
  let items ← members [] (ts.length + 1) ts
  let vars := items.filterMap Item.field
  let inv ← invariants vars docs
  -- Like spec_lean.rs, cover every exposed procedure when there is a
  -- contract invariant, not just the procedures with explicit clauses.
  let methods := (items.filterMap Item.method).filter fun m => !inv.isEmpty || tagged m.docs
  let specs ← methods.mapM fun m => m.spec name vars (!inv.isEmpty)
  let ctor ← requirements vars items
  let decl : ContractDecl :=
    { kind := .contract, name := str name, abstract := false, bases := [],
      items := items.map Item.ast }
  let header := pragmas.filterMap fun
    | .pragma n v => some (SourceItem.pragma (str n) (str v))
    | _ => none
  return {
    unit := { items := header ++ [.contract decl] }
    contract := str name
    abi := ((items.filterMap Item.abi).insertionSort (fun a b => ltBytes a.1 b.1)).map externalFunction
    bundle := { fuel := 0, spec := {
      name := str name, fns := [], invariants := inv, ghosts := [], specs, ctor } }
  }

end SolidCore.Verify.SourceText.Words
