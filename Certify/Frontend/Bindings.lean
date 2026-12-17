import Certify.Frontend.Ast

/-!
# Preserve internal overload identity across erasure

The analyzed solc AST binds an identifier to a declaration, not to a
signature in the external ABI. Two *internal* overloads can become the
same function after the source interpreter lowers a user-defined value
type to its underlying type. For example, the inherited overloads taking
`T` and `uint256` cease to be distinguishable when `T` is a word.

Give the declarations in a static overload family distinct internal names
before erasure. This is part of the solc-to-source trust boundary. It does
not inspect any program, selector or call target from the backend.
-/

namespace Certify.Frontend.Bindings

/-- Declaration IDs and direct bases as issued by solc. Interfaces and
libraries are not candidates. -/
private structure Scope where
  id : Int
  bases : List Int
  functions : List Node

-- JSON booleans compare as integers in parts of the reference interpreter,
-- but can never be solc declaration IDs.
private def declId? : Scalar → Option Int
  | .num n => if n.exponent == 0 && n.mantissa > 0 then some n.mantissa else none
  | _ => none

private def scope? : Node → Option Scope
  | .obj h (.contractDefinition (.list members) (.list bases) (.str "contract") _) => do
    let id ← declId? h.id
    let parents := bases.toList.filterMap fun node =>
      match node with
      | .obj _ (.inheritanceSpecifier base _) => declId? base.referencedDeclaration
      | _ => none
    return ⟨id, parents, members.toList.filter (·.isNode "FunctionDefinition")⟩
  | _ => none

/-- Visit each base once, even in a diamond. The bound is the number of
distinct scopes, not a limit on the inheritance depth. -/
private def reachable (scopes : Std.HashMap Int Scope) (root : Int) : List Node := Id.run do
  let mut visited : Std.HashSet Int := {}
  let mut frontier := [root]
  let mut functions := []
  for _ in [0:scopes.size] do
    if frontier.isEmpty then break
    let mut next := []
    for i in frontier do
      if visited.contains i then continue
      visited := visited.insert i
      let some c := scopes[i]? | continue
      functions := c.functions ++ functions
      next := c.bases ++ next
    frontier := next
  return functions

/-- Do not rename virtual slots, overrides, constructors, declarations
without bodies or anything with an external signature. -/
private def candidate : Node → Bool
  | .obj _ (.functionDefinition (.str "function") vis _ (.bool false) _ _ _ body overrides) =>
    (vis == .str "internal" || vis == .str "private") && body.isObj && overrides.isNull
  | _ => false

abbrev Keys := Std.HashMap Int String

/-- '#' is not a character of a Solidity identifier. A renamed declaration
cannot capture a source variable. Refuse malformed references to affected
declarations rather than guessing the intended overload by position. -/
def resolve (keys : Keys) (id : Scalar) (name : String) : M String := do
  let some i := declId? id | return name
  let some original := keys[i]? | return name
  unless original == name do fail s!"internal reference {name} does not name declaration {i}"
  return s!"{original}#{i}"

private def checkUses (keys : Keys) (changed : Std.HashSet String) :
    Nat → Std.HashSet Int → Node → M (Std.HashSet Int)
  | 0, _, _ => outOfFuel
  | fuel + 1, seen, .list xs => xs.foldlM (checkUses keys changed fuel) seen
  | fuel + 1, seen, n@(.obj h fs) => do
    let mut seen := seen
    if let some id := declId? h.id then
      if let some original := keys[id]? then
        unless !seen.contains id && candidate n && h.name == .str original do
          fail s!"duplicate solc id for internal overload {id}"
        seen := seen.insert id
    let name := match fs with
      | .memberAccess _ m => m.str?
      | _ => h.name.str?
    if let some name := name then
      if name.contains '#' then fail s!"invalid identifier {name}"
      if (n.isNode "Identifier" || n.isNode "MemberAccess") && changed.contains name &&
          (declId? h.referencedDeclaration).isNone then
        fail s!"unresolved internal overload {name}"
    if let some i := declId? h.referencedDeclaration then
      if let some original := keys[i]? then
        unless (n.isNode "Identifier" || n.isNode "MemberAccess") && name == some original do
          fail s!"unsupported reference to internal overload {i}"
    fs.children.foldlM (checkUses keys changed fuel) seen
  | _, seen, _ => pure seen

/-- Tag only overloads that can meet in some contract. The same spelling
in two unrelated contracts is not a collision. -/
def index (fuel : Nat) (nodes : Node) : M Keys := do
  let scopes := (nodes.list?.getD []).filterMap scope?
  let mut keys : Keys := {}
  let mut changed : Std.HashSet String := {}
  let mut byId : Std.HashMap Int Scope := {}
  for c in scopes do
    if byId.contains c.id then fail s!"duplicate solc contract id {c.id}"
    byId := byId.insert c.id c
  for c in scopes do
    let mut groups : Std.HashMap String (List Node) := {}
    for f in reachable byId c.id do
      let some name := f.name.str? | continue
      unless name.isEmpty do groups := groups.insert name (f :: groups.getD name [])
    for (name, group) in groups do
      if group.length > 1 && group.all candidate then
        changed := changed.insert name
        for member in group do
          let .obj h _ := member | fail "expected a function node"
          let some id := declId? h.id | fail s!"missing declaration id for overload {name}"
          keys := keys.insert id name
  unless keys.isEmpty do
    let _ ← checkUses keys changed fuel {} nodes
  return keys

end Certify.Frontend.Bindings
