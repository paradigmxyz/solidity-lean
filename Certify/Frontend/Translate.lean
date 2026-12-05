import Certify.Frontend.Guard
import Certify.Frontend.Ast
import SolidCore.Solidity.Ast
import Std.Data.HashMap

/-!
# solc AST → SolidCore source unit

The source trust boundary. `translate` reads solc's analyzed AST of one source unit and gives
SolidCore's syntax of it (`SolidCore.Solidity.SourceUnit` and the contract declarations it holds),
or a `Refusal`. It is the port of solidity-lean's `scripts/solc_ast_to_lean_source.py`, function
for function: the same supported nodes, the same mapping of each node to SolidCore syntax, the same
checks in the same order and the same refusal messages, but for the inputs the reference reads
wrongly, which it refuses (`README.md`): a builtin's name bound to a declaration of the source,
and a malformed semantic field. It is a plain total function: no
elaboration, no tactics, no text. The AST is decoded once into typed nodes (`Ast.lean`); the
coverage guard (`Guard.lean`) classifies every field of the JSON before the translation reads
those nodes, and a refusal of the decoding comes after the guard's. Each function is structurally
recursive on the fuel (`Json.lean`), and the children it recurses into are fields of the node at
hand.

Its output means nothing until SolidCore's type checker accepts it (`importedContractAccepted`),
and the source model is that checker's contract of it: this file decides only which SolidCore
syntax a solc AST denotes.
-/

namespace Certify.Frontend

open SolidCore.Solidity
open Lean (Json)

/-- One source item, the contracts by their index among the source unit's contracts. -/
inductive Item where
  | contract (index : Nat)
  | item (s : SourceItem)

/-- The translation of a source unit: what the reference translator's module defines. -/
structure Translation where
  /-- `importedSourceName`: the source's path in solc's input. -/
  sourceName : String
  /-- `importedContractDecl<i>`: the source unit's contracts, in order. -/
  contracts : Array ContractDecl
  /-- `importedContract` is `importedContractDecl<selected>`. -/
  selected : Nat
  /-- `importedSourceUnit`'s items. -/
  items : List Item
  /-- A frozen import closure's identity (`importedClosureSha256`, `importedClosureSources`): its
  digest and each source with its SHA-256, sorted by path; `none` for a single source. -/
  closure : Option (String × List (String × String)) := none

namespace Translate

/-! ## Names, paths and the small enumerations -/

def namespaceSegments (ns : String) : M (List String) := do
  let segs := ns.splitOn "."
  let ok (s : String) : Bool :=
    match s.toList with
    | c :: cs => (c.isAlpha || c == '_') && cs.all (fun c => c.isAlphanum || c == '_' || c == '\'')
    | [] => false
  if segs.isEmpty || segs.any (fun s => !ok s) then
    refuse "namespace" s!"invalid Lean namespace {J.pyReprStr ns}"
  return segs

def pathFromSegments (segs : List String) : M Path :=
  if segs.isEmpty || segs.any (·.isEmpty) then fail "empty path segment" else pure { segments := segs }

/-- A user-defined type name's `pathNode`'s name (`null` without one). -/
private def pathNodeName (node : Node) : M Scalar :=
  match node with
  | .obj _ (.userDefinedTypeName pn) =>
    match pn with
    | .null => pure .null
    | .obj h _ => pure h.name
    | _ => fail "malformed AST: pathNode is not an object"
  | _ => pure .null

/-- `node.get("name") or node.get("pathNode", {}).get("name")` -/
private def nameOrPathNode (node : Node) : M Scalar :=
  let n := node.name
  if n.truthy then pure n else pathNodeName node

def nodePathSegments : Nat → Node → M (List String)
  | 0, _ => outOfFuel
  | fuel + 1, node => do
    match node.kind?, node with
    | some "Identifier", _ =>
      match node.name with
      | .str n => pure [n]
      | _ => fail "Identifier path missing name"
    | some t@"IdentifierPath", _ | some t@"UserDefinedTypeName", _ =>
      match ← nameOrPathNode node with
      | .str n => pure (n.splitOn ".")
      | _ => fail s!"{t} missing name"
    | some "MemberAccess", .obj _ (.memberAccess e m) =>
      match e, m with
      | .obj _ _, .str m => return (← nodePathSegments fuel e) ++ [m]
      | _, _ => fail "MemberAccess path missing expression or memberName"
    | _, _ => fail s!"unsupported path node {node.typeRepr}"

def pathFromNode (fuel : Nat) (node : Node) : M Path := do
  pathFromSegments (← nodePathSegments fuel node)

def typeFromName (name : String) : M Ty := do
  let digitsOrEmpty (s : String) : Bool := s.all (fun c => '0' ≤ c && c ≤ '9')
  let digits (s : String) : Bool := !s.isEmpty && digitsOrEmpty s
  let fixedShape (rest : String) : Option (Nat × Nat) :=
    match rest.splitOn "x" with
    | [m, n] => if digits m && digits n then some (m.toNat!, n.toNat!) else none
    | _ => none
  if name == "bool" then return .bool
  if name == "address" then return .address false
  if name == "address payable" then return .address true
  if name == "string" then return .string
  if name == "bytes" then return .bytes
  if name.startsWith "uint" && digitsOrEmpty (name.drop 4).toString then
    let r := (name.drop 4).toString
    return .uint (if r.isEmpty then 256 else r.toNat!)
  if name.startsWith "int" && digitsOrEmpty (name.drop 3).toString then
    let r := (name.drop 3).toString
    return .int (if r.isEmpty then 256 else r.toNat!)
  if name.startsWith "bytes" && digits (name.drop 5).toString then
    return .bytesN (name.drop 5).toString.toNat!
  if name == "fixed" then return .fixed 128 18
  if name == "ufixed" then return .ufixed 128 18
  if name.startsWith "fixed" then
    if let some (m, n) := fixedShape (name.drop 5).toString then return .fixed m n
  if name.startsWith "ufixed" then
    if let some (m, n) := fixedShape (name.drop 6).toString then return .ufixed m n
  fail s!"unsupported Solidity elementary type {J.pyReprStr name}"

def unitDenomination (v : String) : M UnitDenomination :=
  match v with
  | "wei" => pure .wei | "gwei" => pure .gwei | "ether" => pure .ether
  | "seconds" => pure .seconds | "minutes" => pure .minutes | "hours" => pure .hours
  | "days" => pure .days | "weeks" => pure .weeks
  | _ => fail s!"unsupported unit denomination {J.pyReprStr v}"

def visibility (v : String) : M (Option Visibility) :=
  match v with
  | "public" => pure (some .public_) | "private" => pure (some .private_)
  | "internal" => pure (some .internal_) | "external" => pure (some .external_)
  | "default" => pure none
  | _ => fail s!"unsupported visibility {J.pyReprStr v}"

def visibilityValue (v : String) : M Visibility :=
  match v with
  | "public" => pure .public_ | "private" => pure .private_
  | "internal" => pure .internal_ | "external" => pure .external_
  | _ => fail s!"unsupported visibility {J.pyReprStr v}"

def stateMutability (v : String) : M StateMutability :=
  match v with
  | "pure" => pure .pure | "view" => pure .view
  | "nonpayable" => pure .nonpayable | "payable" => pure .payable
  | _ => fail s!"unsupported state mutability {J.pyReprStr v}"

def functionKind (v : String) : M FunctionKind :=
  match v with
  | "function" | "freeFunction" => pure .function
  | "constructor" => pure .constructor | "receive" => pure .receive | "fallback" => pure .fallback
  | _ => fail s!"unsupported function kind {J.pyReprStr v}"

def varMutability (v : String) : M VarMutability :=
  match v with
  | "mutable" => pure .mutable | "constant" => pure .constant
  | "immutable" => pure .immutable | "transient" => pure .transient
  | _ => fail s!"unsupported variable mutability {J.pyReprStr v}"

def binaryOp (op : String) : M BinaryOp :=
  match op with
  | "+" => pure .add | "-" => pure .sub | "*" => pure .mul | "/" => pure .div | "%" => pure .mod
  | "**" => pure .exp | "==" => pure .eq | "!=" => pure .ne | "<" => pure .lt | ">" => pure .gt
  | "<=" => pure .le | ">=" => pure .ge | "&&" => pure .boolAnd | "||" => pure .boolOr
  | "&" => pure .bitAnd | "|" => pure .bitOr | "^" => pure .bitXor | "<<" => pure .shl
  | ">>" => pure .shr
  | _ => fail s!"unsupported binary operator {J.pyReprStr op}"

def usingOperator (op : String) (paramCount : Option Nat) : M (Option UsingOperator) := do
  let binary : Option BinaryOp := match op with
    | "+" => some .add | "-" => some .sub | "*" => some .mul | "/" => some .div | "%" => some .mod
    | "**" => some .exp | "==" => some .eq | "!=" => some .ne | "<" => some .lt | ">" => some .gt
    | "<=" => some .le | ">=" => some .ge | "&" => some .bitAnd | "|" => some .bitOr
    | "^" => some .bitXor | _ => none
  if op == "~" then return some (.unary .bitNot)
  if op == "-" && paramCount == some 1 then return some (.unary .neg)
  match binary with
  | some b => return some (.binary b)
  | none => fail s!"unsupported using operator {J.pyReprStr op}"

def assignOp (op : String) : M AssignOp :=
  match op with
  | "=" => pure .assign | "+=" => pure .addAssign | "-=" => pure .subAssign
  | "*=" => pure .mulAssign | "/=" => pure .divAssign | "%=" => pure .modAssign
  | "&=" => pure .bitAndAssign | "|=" => pure .bitOrAssign | "^=" => pure .bitXorAssign
  | "<<=" => pure .shlAssign | ">>=" => pure .shrAssign
  | _ => fail s!"unsupported assignment operator {J.pyReprStr op}"

def unaryOp (op : String) (pre : Scalar) : M UnaryOp :=
  match op with
  | "++" => pure (if pre.isTrue then .preIncrement else .postIncrement)
  | "--" => pure (if pre.isTrue then .preDecrement else .postDecrement)
  | "!" => pure .logicalNot | "~" => pure .bitNot | "-" => pure .neg | "delete" => pure .delete
  | _ => fail s!"unsupported unary operator {J.pyReprStr op}"

def contractKind (v : String) : M ContractKind :=
  match v with
  | "contract" => pure .contract | "interface" => pure .interface | "library" => pure .library
  | _ => fail s!"unsupported contract kind {J.pyReprStr v}"


/-! ## Static lengths read off solc's folded types -/

/-- The string without its maximal run of trailing ASCII digits, and that run. -/
def splitTrailingDigits (s : String) : String × String :=
  let cs := s.toList.reverse
  let ds := cs.takeWhile (fun c => '0' ≤ c && c ≤ '9')
  (String.ofList (cs.drop ds.length).reverse, String.ofList ds.reverse)

/-- `literal_number_nat`, its refusal as `none` (both its callers catch it). -/
def literalNumberNat? (node : Node) : Option Nat :=
  match node with
  | .obj _ (.literal (.str "number") value _ _) =>
    match value with
    | .str v => digits? v
    | _ => none
  | _ => none

/-- An array type name's length: the trailing `[N]` of its folded type string, else a decimal
literal. -/
def arrayLengthNat (node : Node) (length : Node) : M Nat := do
  if let some ts := node.types.typeString then
    if ts.endsWith "]" then
      let (pre, ds) := splitTrailingDigits (ts.dropEnd 1).toString
      if !ds.isEmpty && pre.endsWith "[" then return ds.toNat!
  if let some n := literalNumberNat? length then return n
  fail "ArrayTypeName length must resolve to a concrete static length"

/-- An array type expression's length: a decimal literal, else solc's folded `int_const N` or
`t_rational_N_by_1`. -/
def typeExpressionLengthNat (index : Node) : M Nat := do
  if let some n := literalNumberNat? index then return n
  if let some ts := index.types.typeString then
    let (pre, ds) := splitTrailingDigits ts
    if !ds.isEmpty && pre.endsWith "int_const " then return ds.toNat!
  if let some ti := index.types.typeIdentifier then
    if ti.startsWith "t_rational_" && ti.endsWith "_by_1" then
      let mid := ((ti.drop 11).dropEnd 5).toString
      if let some n := digits? mid then return n
  fail "array type expression length must resolve to a concrete static length"

def isTypeExpressionNode (node : Node) : Bool :=
  match node.types.typeIdentifier with
  | some ti => ti.startsWith "t_type$"
  | none => false

/-- Where a type name sits in the AST. It decides whether solc writes an `address` type name's
`stateMutability`, as solc 0.8.35's output shows (`Tests/Frontend/Context.lean`, its fixture
`fixtures/sol/address_sites.sol`). The caller names the site; nothing is inferred. -/
inductive TypeSite where
  /-- A declared type: a `VariableDeclaration`'s `typeName` outside a statement (state
  variables, function, modifier, event, error and try-clause parameters, returns, struct members,
  a function type's parameters), a `new` expression's type, a user value type's underlying type,
  a `using` target, and the types inside them but a mapping's key. solc writes `stateMutability`
  on every `address` there. -/
  | declared
  /-- The `typeName` of a local `VariableDeclarationStatement`'s declaration: solc writes it on
  the type itself, as for `declared`, but not on an array type's element there. -/
  | localDeclaration
  /-- The element type, at any depth, of an array type a local declaration names
  (`address[] memory xs`): solc parses it as an index expression and writes `stateMutability`
  only for `address payable`. -/
  | localArrayElement
  /-- A mapping's key type: solc never writes it (a key is never payable). -/
  | mappingKey
  /-- The type name of an `ElementaryTypeNameExpression` (`address(x)`, `abi.decode`'s types):
  solc writes it only for `payable(x)`. -/
  | typeExpression
  deriving DecidableEq, Repr

/-- solc may leave an `address` type name's `stateMutability` out here: absent reads as
non-payable. Everywhere else an address type name without one refuses. -/
def TypeSite.mutabilityMayBeAbsent : TypeSite → Bool
  | .declared | .localDeclaration => false
  | .localArrayElement | .mappingKey | .typeExpression => true

/-- The site of an array type's element type. -/
def TypeSite.arrayElement : TypeSite → TypeSite
  | .localDeclaration | .localArrayElement => .localArrayElement
  | s => s

/-- Is the type name `address payable`? `stateMutability` decides it: `"payable"` or
`"nonpayable"`, any other value refuses. Where solc writes it on every `address` type name
(`TypeSite.mutabilityMayBeAbsent` false) an address type name without one refuses rather than
reading as a plain address; where solc leaves it out, absent is non-payable. -/
def isPayableAddressTypeNode (site : TypeSite) (node : Node) : M Bool :=
  match node with
  | .obj h (.elementaryTypeName sm) =>
    if h.name != .str "address" then pure false
    else match sm with
      | .str "payable" => pure true
      | .str "nonpayable" => pure false
      | .null =>
        if site.mutabilityMayBeAbsent then pure false
        else fail "malformed AST: ElementaryTypeName: an address type has no stateMutability"
      | v => fail s!"malformed AST: ElementaryTypeName: address stateMutability {v.pyRepr}"
  | _ => pure false

/-- A list field as a list, or the refusal. -/
private def listField (v : Node) (msg : String) : M (List Node) :=
  match v.list? with
  | some xs => pure xs
  | none => fail msg

/-! ## Types -/

def locationOf (v : Scalar) : Option DataLocation :=
  match v with
  | .str "memory" => some .memory
  | .str "calldata" => some .calldata
  | .str "storage" => some .storage
  | _ => none

/-- A parameter list's parameters, after checking it is one. -/
private def parametersOf (node : Node) : M (List Node) :=
  match node with
  | .obj _ (.parameterList ps) => listField ps "ParameterList.parameters must be a list"
  | _ => fail "expected ParameterList"

def parameterLocationList (node : Node) : M (List (Option DataLocation)) := do
  let ps ← parametersOf node
  ps.mapM fun p => do
    let .obj _ (.variableDeclaration (storageLocation := l) ..) := p
      | fail "function type parameter must be a VariableDeclaration"
    match l with
    | .null | .str "default" => pure none
    | .str "memory" => pure (some .memory)
    | .str "calldata" => pure (some .calldata)
    | .str "storage" => pure (some .storage)
    | l => fail s!"unsupported function type data location {l.pyRepr}"

mutual

/-- The type a type name denotes, at the site `site` (`TypeSite`). -/
def typeFromNode : TypeSite → Nat → Node → M Ty
  | _, 0, _ => outOfFuel
  | site, fuel + 1, node => do
    match node with
    | .obj h (.elementaryTypeName _) =>
      match h.name with
      | .str n =>
        let n := if (← isPayableAddressTypeNode site node) then "address payable" else n
        typeFromName n
      | _ => fail "ElementaryTypeName missing name"
    | .obj h (.userDefinedTypeName _) =>
      let p ← pathNodeName node
      let p := if p.truthy then p else h.name
      match p with
      | .str s => return .user (← pathFromSegments (s.splitOn "."))
      | _ => fail "UserDefinedTypeName missing name"
    | .obj _ (.mapping k v) =>
      match k, v with
      | .obj _ _, .obj _ _ =>
        return .mapping (← typeFromNode .mappingKey fuel k) (← typeFromNode .declared fuel v)
      | _, _ => fail "Mapping missing keyType or valueType"
    | .obj _ (.arrayTypeName b l) =>
      match b with
      | .obj _ _ =>
        let len ← match l with
          | .null => pure none
          | .obj _ _ => some <$> arrayLengthNat node l
          | _ => fail "ArrayTypeName.length must be an object"
        return .array (← typeFromNode site.arrayElement fuel b) len
      | _ => fail "ArrayTypeName missing baseType"
    | .obj _ (.functionTypeName ps rs vis sm) =>
      match ps, rs with
      | .obj _ _, .obj _ _ =>
        let vis := vis.pyStr
        let pt ← parameterTypeList fuel ps
        let pl ← parameterLocationList ps
        let rt ← parameterTypeList fuel rs
        let rl ← parameterLocationList rs
        let m ← stateMutability sm.pyStr
        let v ← visibilityValue vis
        return .functionWithLocations pt pl rt rl m v
      | _, _ => fail "FunctionTypeName missing parameter or return type list"
    | _ => fail s!"unsupported type node {node.typeRepr}"

def parameterTypeList : Nat → Node → M (List Ty)
  | 0, _ => outOfFuel
  | fuel + 1, node => do
    let ps ← parametersOf node
    ps.mapM fun p => do
      let .obj _ (.variableDeclaration (typeName := t) ..) := p
        | fail "function type parameter must be a VariableDeclaration"
      match t with
      | .obj _ _ => typeFromNode .declared fuel t
      | _ => fail "function type parameter missing typeName"

end

def typeFromExpressionNode : Nat → Node → M Ty
  | 0, _ => outOfFuel
  | fuel + 1, node => do
    match node.kind?, node with
    | some "ElementaryTypeNameExpression", .obj _ (.elementaryTypeNameExpression t) =>
      match t with
      | .obj _ _ => typeFromNode .typeExpression fuel t
      | _ => fail "ElementaryTypeNameExpression missing typeName"
    | some "Identifier", _ =>
      match node.name with
      | .str n => return .user (← pathFromSegments [n])
      | _ => fail "type Identifier missing name"
    | some "MemberAccess", _ => return .user (← pathFromSegments (← nodePathSegments fuel node))
    | some "IndexAccess", .obj _ (.indexAccess b i) =>
      if isTypeExpressionNode node then
        match b with
        | .obj _ _ =>
          let len ← match i with
            | .null => pure none
            | .obj _ _ => some <$> typeExpressionLengthNat i
            | _ => fail "array type expression index must be an object"
          return .array (← typeFromExpressionNode fuel b) len
        | _ => fail "array type expression missing baseExpression"
      else fail s!"unsupported type expression node 'IndexAccess'"
    | _, _ => fail s!"unsupported type expression node {node.typeRepr}"

/-- A variable declaration as a parameter; its type name is at `site` (`.declared`, or
`.localDeclaration` for a local's). -/
def parameterFromNode (site : TypeSite) (fuel : Nat) (node : Node) : M Parameter := do
  let .obj h (.variableDeclaration (typeName := t) (storageLocation := l) ..) := node
    | fail "expected VariableDeclaration parameter"
  match t with
  | .obj _ _ =>
    let name := match h.name with
      | .str n => if n.isEmpty then none else some n
      | _ => none
    return { name, ty := ← typeFromNode site fuel t, location := locationOf l }
  | _ => fail "parameter missing typeName"

def parameterList (fuel : Nat) (node : Node) : M (List Parameter) := do
  let ps ← parametersOf node
  ps.mapM (parameterFromNode .declared fuel)

def overrideSpecifier (fuel : Nat) (node : Node) : M (Option OverrideSpecifier) := do
  match node with
  | .null => return none
  | _ =>
    let .obj _ (.overrideSpecifier os) := node | fail "override specifier must be an OverrideSpecifier"
    let os ← listField os "OverrideSpecifier.overrides must be a list"
    unless os.all (·.isObj) do fail "OverrideSpecifier.overrides entries must be nodes"
    return some { bases := ← os.mapM (pathFromNode fuel) }

/-! ## The one inline assembly block the fragment covers

`target := create2(value, add(code, 32), mload(code), salt)` with `target` an address local,
`code` a `bytes memory` local, and `value`, `salt` each a Yul number literal or a `uint256`
(`salt` also `bytes32`) local, every external reference one of those identifiers. -/

/-- Python's `int(value, 0)` for a Yul number literal: decimal (no leading zeros) or `0x` hex. -/
def pyIntBase0? (s : String) : Option Nat :=
  if s.startsWith "0x" || s.startsWith "0X" then
    let h := (s.drop 2).toString
    if !h.isEmpty && h.all Char.isHexDigit then
      some (h.foldl (fun n c => 16 * n + (if c.isDigit then c.toNat - '0'.toNat
        else (c.toLower.toNat - 'a'.toNat + 10))) 0)
    else none
  else match digits? s with
    | some n => if s.length > 1 && s.startsWith "0" && n != 0 then none else some n
    | none => none

/-- A Yul identifier's `src` (`null` for anything else). -/
private def yulSrc : Node → Scalar
  | .obj _ (.yulIdentifier src) => src
  | _ => .null

def yulCreate2 (ctx : Ctx) (node : Node) : Option (Expr × Expr × Expr × Expr) := do
  let .obj _ (.inlineAssembly flags block refsNode) := node | none
  guard (!flags.truthy)
  let .obj _ (.yulBlock stmts) := block | none
  let [assignment] ← stmts.list? | none
  let .obj _ (.yulAssignment varNames value) := assignment | none
  let [target] ← varNames.list? | none
  let refs ← refsNode.list?
  let bySrc ← refs.foldlM (fun (acc : List (Scalar × Scalar)) r => do
    let .obj _ (.externalReference decl isOffset isSlot src valueSize suffix) := r | none
    guard (!isOffset.truthy && !isSlot.truthy && !suffix.truthy)
    guard (valueSize.int? == some 1)
    pure ((src, decl) :: acc.filter (·.1 != src))) []
  let call (item : Node) (name : String) (arity : Nat) : Option (List Node) := do
    let .obj _ (.yulFunctionCall fnName args) := item | none
    guard (fnName.isObj && fnName.name == .str name)
    let args ← args.list?
    guard (args.length == arity)
    pure args
  let localName («item» : Node) (types : List String) : Option String := do
    guard («item».isNode "YulIdentifier")
    let .str name := «item».name | none
    let (_, declId) ← bySrc.find? (·.1 == yulSrc «item»)
    let id ← declId.int?
    let decl ← ctx.decls.get? id
    guard (decl.name == .str name)
    guard (!decl.stateVariable.truthy && !decl.constant.truthy)
    let ti ← decl.typeIdentifier
    guard (types.contains ti)
    pure name
  let number («item» : Node) : Option Nat := do
    let .obj _ (.yulLiteral kind type value) := «item» | none
    guard (kind == .str "number")
    guard (type == .str "")
    let .str v := value | none
    pyIntBase0? v
  let word («item» : Node) (types : List String) : Option Expr :=
    match localName «item» types with
    | some n => some (.ident n)
    | none => (number «item»).map fun v => .literal (.number (toString v))
  let tgt ← localName target ["t_address", "t_address_payable"]
  let [a0, a1, a2, a3] ← call value "create2" 4 | none
  let value ← word a0 ["t_uint256"]
  let [s0, s1] ← call a1 "add" 2 | none
  let [l0] ← call a2 "mload" 1 | none
  let salt ← word a3 ["t_uint256", "t_bytes32"]
  let code ← localName s0 ["t_bytes_memory_ptr"]
  guard (number s1 == some 32)
  guard (localName l0 ["t_bytes_memory_ptr"] == some code)
  let used := [yulSrc target, yulSrc s0, yulSrc l0] ++
    ([a0, a3].filter (·.isNode "YulIdentifier")).map yulSrc
  guard (bySrc.all (fun (s, _) => used.contains s) && used.all (fun s => bySrc.any (·.1 == s)))
  guard (bySrc.length == refs.length)
  pure (.ident tgt, value, .ident code, salt)

/-- The ids of the inline assembly blocks of the covered shape, in the lists that hold them: the
guard leaves them to the translation and refuses every other block. -/
def create2Blocks (ctx : Ctx) : Nat → Node → List Int
  | 0, _ => []
  | fuel + 1, n =>
    match n with
    | .list xs => xs.toList.flatMap fun c =>
        let here := match c with
          | .obj h (.inlineAssembly ..) => if (yulCreate2 ctx c).isSome then h.id.int?.toList else []
          | _ => []
        here ++ create2Blocks ctx fuel c
    | .obj _ fs => fs.children.flatMap (create2Blocks ctx fuel)
    | _ => []

/-! ## Expressions -/

/-- solc's global names that SolidCore reads by spelling: a call of `assert` is its assertion,
`abi.decode` its decoder, `msg.sender` its caller, and so on. -/
def builtinNames : List String :=
  ["abi", "addmod", "assert", "blobhash", "block", "blockhash", "ecrecover", "erc7201", "gasleft",
   "keccak256", "msg", "mulmod", "require", "revert", "ripemd160", "selfdestruct", "sha256", "super",
   "this", "tx", "type"]

/-- Does the node reference one of solc's builtins? solc resolves every identifier to a
declaration (`referencedDeclaration`) and gives its builtins negative ids. -/
def refersToBuiltin (node : Node) : Bool :=
  match node.referencedDeclaration with
  | .num d => d.exponent == 0 && d.mantissa < 0
  | _ => false

/-- An identifier spelled as one of solc's builtins must reference that builtin. One bound to a
declaration of the source (a function `assert`, a parameter `abi`) is refused: SolidCore would
read it as the builtin. -/
def checkBuiltinBinding (node : Node) : M Unit := do
  let .str n := node.name | return
  unless builtinNames.contains n do return
  unless refersToBuiltin node do
    fail s!"identifier {J.pyReprStr n} references declaration {node.referencedDeclaration.pyRepr}, not solc's builtin: a declaration named like a builtin is out of scope"

def userDefinedOperatorName (ctx : Ctx) (function : Scalar) : M (Option String) := do
  match function with
  | .num _ | .bool _ =>
    match function.int? with
    | some id =>
      match ctx.fnName.get? id with
      | some n => return some n
      | none => fail s!"user-defined operator references unknown function id {function.pyRepr}"
    | none => return none
  | _ => return none

/-- Is the callee solc's `abi.decode`: member `decode` of the builtin `abi`, as solc resolved it
(a builtin's declaration id and the magic type `t_magic_abi`), not as it is spelled? -/
def isAbiDecodeCall (e : Node) : Bool :=
  match e with
  | .obj _ (.memberAccess i m) =>
    m == .str "decode" && i.isNode "Identifier" && i.name == .str "abi" && refersToBuiltin i &&
      i.types.typeIdentifier == some "t_magic_abi"
  | _ => false

/-- `names` is `None` or `[]`. -/
private def noNames (names : Node) : Bool :=
  match names with
  | .null => true
  | .list a => a.isEmpty
  | _ => false

/-- Peel solc's single-element grouping tuples off a callee. -/
def peelParens : Nat → Node → Node
  | 0, e => e
  | fuel + 1, e =>
    match e with
    | .obj _ (.tupleExpression cs inline) =>
      if !inline.isTrue then
        match cs with
        | .list #[c@(.obj _ _)] => peelParens fuel c
        | _ => e
      else e
    | _ => e

mutual

def exprOf (ctx : Ctx) : Nat → Node → M Expr
  | 0, _ => outOfFuel
  | fuel + 1, node => do
    unless node.isObj do fail "malformed AST: expected an expression node"
    match node.kind?, node with
    | some "Identifier", _ =>
      checkBuiltinBinding node
      match node.name with
      | .str "super" => return .ident "super"
      | .str n =>
        if isTypeExpressionNode node then return .typeName (.user (← pathFromSegments [n]))
        return .ident n
      | _ => fail "Identifier missing name"
    | some "Literal", .obj _ (.literal kind value hexValue subdenomination) =>
      match kind with
      | .str "number" =>
        let .str v := value | fail "number literal missing value"
        if node.types.typeIdentifier == some "t_address" then
          match pyIntBase0? (if v.startsWith "0x" || v.startsWith "0X" then v else "0x" ++ v) with
          | some a => return .literal (.address a)
          | none => fail s!"address literal has invalid value {J.pyReprStr v}"
        match subdenomination with
        | .str d =>
          if d.isEmpty then return .literal (.number v)
          return .literal (.unitNumber v (← unitDenomination d))
        | _ => return .literal (.number v)
      | .str "bool" =>
        match value with
        | .str "true" => return .literal (.bool true)
        | .str "false" => return .literal (.bool false)
        | _ => fail "bool literal has unexpected value"
      | .str "string" =>
        match value with
        | .str v => return .literal (.string v)
        | _ => match hexValue with
          | .str h => return .literal (.hexString h)
          | _ => fail "string literal missing value"
      | .str "hexString" =>
        match hexValue with
        | .str h => return .literal (.hexString h)
        | _ => fail "hex string literal missing hexValue"
      | .str "unicodeString" =>
        match value with
        | .str v => return .literal (.unicodeString v)
        | _ => fail "unicode string literal missing value"
      | k => fail s!"unsupported literal kind {k.pyRepr}"
    | some "ElementaryTypeNameExpression", .obj _ (.elementaryTypeNameExpression t) =>
      match t with
      | .obj _ _ => return .typeName (← typeFromNode .typeExpression fuel t)
      | _ => fail "ElementaryTypeNameExpression missing typeName"
    | some "TupleExpression", .obj _ (.tupleExpression components inline) =>
      let cs ← listField components "TupleExpression.components must be a list"
      if inline.isTrue then
        if cs.any (·.isNull) then fail "inline array expression cannot contain tuple holes"
        return .array (← cs.mapM (exprOf ctx fuel))
      match cs with
      | [c@(.obj _ _)] => exprOf ctx fuel c
      | _ => return .tuple (← cs.mapM (tupleItemOf ctx fuel))
    | some "UnaryOperation", .obj _ (.unaryOperation sub op pre function) =>
      match sub, op with
      | .obj _ _, .str op =>
        match ← userDefinedOperatorName ctx function with
        | some f => return .call (.ident f) [.positional (← exprOf ctx fuel sub)]
        | none =>
          let u ← unaryOp op pre
          return .unary u (← exprOf ctx fuel sub)
      | _, _ => fail "UnaryOperation missing subExpression or operator"
    | some "FunctionCall", .obj _ (.functionCall e arguments names kind) =>
      match e, arguments.list? with
      | .obj _ _, some args =>
        let e := peelParens fuel e
        let payableTarget ← match e with
          | .obj _ (.elementaryTypeNameExpression t) => isPayableAddressTypeNode .typeExpression t
          | _ => pure false
        if kind == .str "typeConversion" && e.isNode "ElementaryTypeNameExpression" && payableTarget then
          unless args.length == 1 do fail "payable(...) conversion must have one argument"
          unless noNames names do fail "payable(...) conversion cannot have named arguments"
          match args with
          | [a] => return .payableConversion (← exprOf ctx fuel a)
          | _ => fail "payable(...) conversion must have one argument"
        if let .obj _ (.functionCallOptions t options optNames) := e then
          match t, options.list? with
          | .obj _ _, some opts =>
            let target ← match t with
              | .obj _ (.newExpression tn) =>
                match tn with
                | .obj _ _ => do pure (Expr.newExpr (← typeFromNode .declared fuel tn) [])
                | _ => fail "NewExpression missing typeName"
              | _ => exprOf ctx fuel t
            let os ← callOptionsOf ctx fuel opts optNames
            return .callWithOptions target os (← argsOf ctx fuel args names)
          | _, _ => fail "FunctionCallOptions missing expression or options"
        if let .obj _ (.newExpression tn) := e then
          match tn with
          | .obj _ _ =>
            let t ← typeFromNode .declared fuel tn
            return .newExpr t (← argsOf ctx fuel args names)
          | _ => fail "NewExpression missing typeName"
        if e.isNode "Identifier" && e.name == .str "type" then
          checkBuiltinBinding e
          match args with
          | [a] => return ← exprOf ctx fuel a
          | _ => fail "type(...) call must have one argument"
        if isAbiDecodeCall e && args.length == 2 && noNames names then
          match args with
          | [a0, a1] =>
            let callee ← exprOf ctx fuel e
            let x0 ← exprOf ctx fuel a0
            return .call callee [.positional x0, .positional (← abiDecodeTypeArg ctx fuel a1)]
          | _ => fail "unreachable"
        let callee ← exprOf ctx fuel e
        return .call callee (← argsOf ctx fuel args names)
      | _, _ => fail "FunctionCall missing expression or arguments"
    | some "MemberAccess", .obj _ (.memberAccess e m) =>
      match e, m with
      | .obj _ _, .str m =>
        if isTypeExpressionNode node then return .typeName (← typeFromExpressionNode fuel node)
        return .member (← exprOf ctx fuel e) m
      | _, _ => fail "MemberAccess missing expression or memberName"
    | some "IndexAccess", .obj _ (.indexAccess b i) =>
      if isTypeExpressionNode node then return .typeName (← typeFromExpressionNode fuel node)
      match b, i with
      | .obj _ _, .obj _ _ =>
        let bx ← exprOf ctx fuel b
        return .index bx (← exprOf ctx fuel i)
      | _, _ => fail "IndexAccess missing baseExpression or indexExpression"
    | some "IndexRangeAccess", .obj _ (.indexRangeAccess b s t) =>
      match b with
      | .obj _ _ =>
        let opt (v : Node) (msg : String) : M (Option Expr) :=
          match v with
          | .null => pure none
          | .obj _ _ => some <$> exprOf ctx fuel v
          | _ => fail msg
        let s ← opt s "IndexRangeAccess.startExpression must be an object"
        let t ← opt t "IndexRangeAccess.endExpression must be an object"
        return .slice (← exprOf ctx fuel b) s t
      | _ => fail "IndexRangeAccess missing baseExpression"
    | some "BinaryOperation", .obj _ (.binaryOperation l r op function) =>
      match l, r, op with
      | .obj _ _, .obj _ _, .str op =>
        match ← userDefinedOperatorName ctx function with
        | some f =>
          let lx ← exprOf ctx fuel l
          return .call (.ident f) [.positional lx, .positional (← exprOf ctx fuel r)]
        | none =>
          let b ← binaryOp op
          let lx ← exprOf ctx fuel l
          return .binary b lx (← exprOf ctx fuel r)
      | _, _, _ => fail "BinaryOperation missing left/right/operator"
    | some "Conditional", .obj _ (.conditional c t f) =>
      match c, t, f with
      | .obj _ _, .obj _ _, .obj _ _ =>
        let cx ← exprOf ctx fuel c
        let tx ← exprOf ctx fuel t
        return .ternary cx tx (← exprOf ctx fuel f)
      | _, _, _ => fail "Conditional missing condition/trueExpression/falseExpression"
    | some "Assignment", .obj _ (.assignment l r op) =>
      match l, r, op with
      | .obj _ _, .obj _ _, .str op =>
        let lx ← exprOf ctx fuel l
        let a ← assignOp op
        return .assign lx a (← exprOf ctx fuel r)
      | _, _, _ => fail "Assignment missing left/right/operator"
    | _, _ => fail s!"unsupported expression node {node.typeRepr}"

def argsOf (ctx : Ctx) : Nat → List Node → Node → M (List Arg)
  | 0, _, _ => outOfFuel
  | fuel + 1, args, names => do
    if noNames names then return ← args.mapM fun a => do pure (Arg.positional (← exprOf ctx fuel a))
    let .list ns := names | fail "FunctionCall.names must be a list when present"
    let ns := ns.toList
    unless ns.length == args.length && ns.all (fun n => n.str?.isSome) do fail "FunctionCall.names must match arguments"
    (ns.zip args).mapM fun (n, a) => do pure (Arg.named (n.str?.getD "") (← exprOf ctx fuel a))

def callOptionsOf (ctx : Ctx) : Nat → List Node → Node → M (List CallOption)
  | 0, _, _ => outOfFuel
  | fuel + 1, opts, names => do
    let .list ns := names | fail "FunctionCallOptions.names must be a list"
    let ns := ns.toList
    unless ns.length == opts.length && ns.all (fun n => n.str?.isSome) do fail "FunctionCallOptions.names must match options"
    (ns.zip opts).mapM fun (n, o) => do pure (CallOption.named (n.str?.getD "") (← exprOf ctx fuel o))

def tupleItemOf (ctx : Ctx) : Nat → Node → M TupleItem
  | 0, _ => outOfFuel
  | fuel + 1, c =>
    match c with
    | .null => pure .hole
    | .obj _ _ => do pure (.value (← exprOf ctx fuel c))
    | _ => fail "unsupported tuple expression component"

def abiDecodeTypeArg (ctx : Ctx) : Nat → Node → M Expr
  | 0, _ => outOfFuel
  | fuel + 1, node => do
    if let .obj _ (.tupleExpression components inline) := node then
      if !inline.isTrue then
        let cs ← listField components "TupleExpression.components must be a list"
        return .tuple (← cs.mapM (tupleItemOf ctx fuel))
    exprOf ctx fuel node

end

/-! ## Statements -/

def varBindingOf (fuel : Nat) (node : Node) : M VarBinding := do
  match node with
  | .null => return { name := none, ty := none, location := none }
  | .obj _ _ =>
    let p ← parameterFromNode .localDeclaration fuel node
    return { name := p.name, ty := some p.ty, location := p.location }
  | _ => fail "unsupported tuple-style variable declaration"

/-- A try clause's error name. -/
private def errorNameOf : Node → Scalar
  | .obj _ (.tryCatchClause e _ _) => e
  | _ => .str ""

mutual

def stmtOf (ctx : Ctx) : Nat → Node → M Stmt
  | 0, _ => outOfFuel
  | fuel + 1, node => do
    unless node.isObj do fail "malformed AST: expected a statement node"
    match node.kind?, node with
    | some "Block", .obj _ (.block ss) =>
      let ss ← listField ss "Block.statements must be a list"
      return .block (← ss.mapM (stmtOf ctx fuel))
    | some "Return", .obj _ (.returnStatement e) =>
      match e with
      | .null => return .returnValues none
      | .obj _ _ => return .returnValues (some (← exprOf ctx fuel e))
      | _ => fail "Return.expression must be an object"
    | some "ExpressionStatement", .obj _ (.expressionStatement e) =>
      match e with
      | .obj _ _ => return .expr (← exprOf ctx fuel e)
      | _ => fail "ExpressionStatement missing expression"
    | some "VariableDeclarationStatement", .obj _ (.variableDeclarationStatement ds i) =>
      let ds ← listField ds "VariableDeclarationStatement.declarations must be a list"
      let bs ← ds.mapM (varBindingOf fuel)
      let init ← match i with
        | .null => pure none
        | .obj _ _ => some <$> exprOf ctx fuel i
        | _ => fail "VariableDeclarationStatement.initialValue must be an object"
      return .varDecl bs init
    | some "IfStatement", .obj _ (.ifStatement c t f) =>
      match c, t with
      | .obj _ _, .obj _ _ =>
        let f ← match f with
          | .null => pure none
          | .obj _ _ => some <$> stmtOf ctx fuel f
          | _ => fail "IfStatement.falseBody must be an object"
        let cx ← exprOf ctx fuel c
        return .ifElse cx (← stmtOf ctx fuel t) f
      | _, _ => fail "IfStatement missing condition or trueBody"
    | some "WhileStatement", .obj _ (.whileStatement c b) =>
      match c, b with
      | .obj _ _, .obj _ _ =>
        let cx ← exprOf ctx fuel c
        return .whileLoop cx (← stmtOf ctx fuel b)
      | _, _ => fail "WhileStatement missing condition or body"
    | some "DoWhileStatement", .obj _ (.doWhileStatement c b) =>
      match c, b with
      | .obj _ _, .obj _ _ =>
        let bx ← stmtOf ctx fuel b
        return .doWhile bx (← exprOf ctx fuel c)
      | _, _ => fail "DoWhileStatement missing condition or body"
    | some "ForStatement", .obj _ (.forStatement i c l b) =>
      match b with
      | .obj _ _ =>
        let init ← match i with
          | .null => pure none
          | .obj _ _ => some <$> stmtOf ctx fuel i
          | _ => fail "ForStatement.initializationExpression must be an object"
        let cond ← match c with
          | .null => pure none
          | .obj _ _ => some <$> exprOf ctx fuel c
          | _ => fail "ForStatement.condition must be an object"
        let post ← match l with
          | .null => pure none
          | .obj _ (.expressionStatement e) =>
            match e with
            | .obj _ _ => some <$> exprOf ctx fuel e
            | _ => fail "ForStatement.loopExpression missing expression"
          | .obj _ _ => some <$> exprOf ctx fuel l
          | _ => fail "ForStatement.loopExpression must be an object"
        return .forLoop init cond post (← stmtOf ctx fuel b)
      | _ => fail "ForStatement missing body"
    | some "TryStatement", .obj _ (.tryStatement ext clauses) =>
      match ext with
      | .obj _ _ =>
        let cs ← match clauses.list? with
          | some [] | none => fail "TryStatement requires a success clause"
          | some cs => pure cs
        match cs with
        | success :: catches =>
          unless success.isNode "TryCatchClause" do fail "TryStatement success clause must be a TryCatchClause"
          unless errorNameOf success == .str "" do
            fail "TryStatement success clause must not have an error name"
          unless catches.all (·.isNode "TryCatchClause") do
            fail "TryStatement catch clauses must be TryCatchClause nodes"
          let ex ← exprOf ctx fuel ext
          let ps ← tryClauseParams fuel success
          let body ← tryClauseBody ctx fuel success
          return .tryCatchReturns ex ps body (← catches.mapM (catchClauseOf ctx fuel))
        | [] => fail "TryStatement requires a success clause"
      | _ => fail "TryStatement missing externalCall"
    | some "UncheckedBlock", .obj _ (.uncheckedBlock ss) =>
      let ss ← listField ss "UncheckedBlock.statements must be a list"
      return .unchecked (.block (← ss.mapM (stmtOf ctx fuel)))
    | some "EmitStatement", .obj _ (.emitStatement e) =>
      match e with
      | .obj _ _ => return .emitEvent (← exprOf ctx fuel e)
      | _ => fail "EmitStatement missing eventCall"
    | some "RevertStatement", .obj _ (.revertStatement e) =>
      match e with
      | .obj _ _ => return .revertCall (← exprOf ctx fuel e)
      | _ => fail "RevertStatement missing errorCall"
    | some "Break", _ => return .break
    | some "Continue", _ => return .continue
    | some "PlaceholderStatement", _ => return .modifierPlaceholder
    | some "InlineAssembly", _ =>
      match yulCreate2 ctx node with
      | some (t, v, c, s) => return .assemblyCreate2 t v c s
      | none => fail "inline assembly other than one create2 assignment is out of scope"
    | _, _ => fail s!"unsupported statement node {node.typeRepr}"

def tryClauseBody (ctx : Ctx) : Nat → Node → M Stmt
  | 0, _ => outOfFuel
  | fuel + 1, node =>
    match node with
    | .obj _ (.tryCatchClause _ _ b@(.obj _ _)) => stmtOf ctx fuel b
    | _ => fail "TryCatchClause missing block"

def catchClauseOf (ctx : Ctx) : Nat → Node → M CatchClause
  | 0, _ => outOfFuel
  | fuel + 1, node => do
    unless node.isNode "TryCatchClause" do fail "expected TryCatchClause"
    let .str en := errorNameOf node | fail "TryCatchClause.errorName must be a string"
    let ps ← tryClauseParams fuel node
    return .clause (if en.isEmpty then none else some en) ps (← tryClauseBody ctx fuel node)

/-- `try_clause_params_from_node` -/
def tryClauseParams : Nat → Node → M (List Parameter)
  | 0, _ => outOfFuel
  | fuel + 1, node =>
    let p := match node with
      | .obj _ (.tryCatchClause _ p _) => p
      | _ => .null
    match p with
    | .null => pure []
    | .obj _ _ => parameterList fuel p
    | _ => fail "TryCatchClause.parameters must be a parameter list"

end

/-! ## Declarations -/

def modifierInvocation (ctx : Ctx) (fuel : Nat) (node : Node) : M ModifierInvocation := do
  let .obj _ (.modifierInvocation mn arguments names) := node | fail "expected ModifierInvocation"
  unless mn.isObj do fail "ModifierInvocation missing modifierName"
  let (args, hasArgList) ← match arguments with
    | .null => pure ([], false)
    | .list a => pure (a.toList, true)
    | _ => fail "ModifierInvocation.arguments must be a list"
  let target ← pathFromNode fuel mn
  return { target, args := ← argsOf ctx fuel args names, hasArgList }

def functionDecl (ctx : Ctx) (fuel : Nat) (node : Node) (forceVisibilityNone : Bool := false) : M FunctionDecl := do
  let .obj h (.functionDefinition kind vis sm virtual params returns mods body overrides) := node
    | fail "expected FunctionDefinition"
  let kindStr := kind.pyStr
  let kind ← functionKind kindStr
  let (name, nameForErrors) ← if ["constructor", "receive", "fallback"].contains kindStr then
      pure (none, kindStr)
    else match h.name with
      | .str n => pure (some n, n)
      | _ => fail "FunctionDefinition missing name"
  unless params.isObj && returns.isObj do fail s!"function {nameForErrors} missing parameter lists"
  let mods ← listField mods s!"function {nameForErrors} modifiers must be a list"
  let body ← match body with
    | .null => pure none
    | .obj _ _ => some <$> stmtOf ctx fuel body
    | _ => fail s!"function {nameForErrors} body must be an object"
  let vis ← if forceVisibilityNone then pure none else visibility vis.pyStr
  let mutability ← stateMutability sm.pyStr
  let ps ← parameterList fuel params
  let rs ← parameterList fuel returns
  let ov ← overrideSpecifier fuel overrides
  let ms ← mods.mapM (modifierInvocation ctx fuel)
  return { kind, name, visibility := vis, mutability, params := ps, returns := rs,
           virtual := virtual.truthy, override? := ov, modifiers := ms, body }

def modifierDecl (ctx : Ctx) (fuel : Nat) (node : Node) : M ModifierDecl := do
  match node with
  | .obj h (.modifierDefinition virtual ps body overrides) =>
    match h.name, ps with
    | .str name, .obj _ _ =>
      let body ← match body with
        | .null => pure none
        | .obj _ _ => some <$> stmtOf ctx fuel body
        | _ => fail "ModifierDefinition body must be an object"
      let params ← parameterList fuel ps
      let ov ← overrideSpecifier fuel overrides
      return { name, params, virtual := virtual.truthy, override? := ov, body }
    | _, _ => fail "ModifierDefinition missing name or parameters"
  | _ => fail "ModifierDefinition missing name or parameters"

def stateVarDecl (ctx : Ctx) (fuel : Nat) (node : Node) (initial : Node := .null)
    (forceVisibilityNone : Bool := false) : M StateVarDecl := do
  let .obj h (.variableDeclaration tn storageLocation _ _ mutability vis _ value initialValue overrides) := node
    | fail "expected VariableDeclaration"
  match h.name, tn with
  | .str name, .obj _ _ =>
    if name.isEmpty then fail "variable declaration missing name or typeName"
    let initial := if initial.isNull then (if value.truthy then value else initialValue) else initial
    let init ← match initial with
      | .null => pure none
      | .obj _ _ => some <$> exprOf ctx fuel initial
      | _ => fail "variable initializer must be an object"
    let vis ← if forceVisibilityNone then pure none else visibility vis.pyStr
    let m := mutability.pyStr
    let m := if m == "mutable" && storageLocation == .str "transient" then "transient" else m
    let ty ← typeFromNode .declared fuel tn
    let mutability ← varMutability m
    let ov ← overrideSpecifier fuel overrides
    return { name, ty, visibility := vis, mutability, override? := ov, init }
  | _, _ => fail "variable declaration missing name or typeName"

def stateVars (ctx : Ctx) (fuel : Nat) (node : Node) : M (List ContractItem) := do
  if let .obj _ (.variableDeclaration (stateVariable := sv) ..) := node then
    if sv.isTrue then return [.stateVar (← stateVarDecl ctx fuel node)]
  let .obj _ (.stateVariableDeclaration ds initial) := node | return []
  let ds ← listField ds "StateVariableDeclaration.declarations must be a list"
  match initial with
  | .null => pure ()
  | .obj _ _ => discard <| exprOf ctx fuel initial
  | _ => fail "state variable initialValue must be an object"
  ds.mapM fun d => do
    unless d.isNode "VariableDeclaration" do
      fail "state variable declaration must contain VariableDeclaration nodes"
    pure (.stateVar (← stateVarDecl ctx fuel d initial))

def eventParam (fuel : Nat) (node : Node) : M EventParam := do
  let .obj h (.variableDeclaration (typeName := t) (indexed := indexed) ..) := node
    | fail "event parameter must be a VariableDeclaration"
  match t with
  | .obj _ _ =>
    -- solc writes `""` for an unnamed parameter; `decode` refuses a name that is not a string.
    let name ← match h.name with
      | .str n => pure (if n.isEmpty then none else some n)
      | v => fail s!"malformed AST: event parameter: name {v.pyRepr} is not a string"
    -- An event's parameter is indexed or not: solc writes `indexed` on every one, so a missing
    -- one refuses rather than reading as not indexed.
    let indexed ← match indexed with
      | .bool b => pure b
      | .null => fail "malformed AST: event parameter: VariableDeclaration has no indexed"
      | v => fail s!"malformed AST: event parameter: indexed {v.pyRepr}"
    return { name, ty := ← typeFromNode .declared fuel t, indexed }
  | _ => fail "event parameter missing typeName"

def eventDecl (fuel : Nat) (node : Node) : M EventDecl := do
  let .obj h (.eventDefinition anonymous ps) := node | fail "expected EventDefinition"
  let .str name := h.name | fail "EventDefinition missing name"
  -- Its parameters are its `ParameterList` (`decode` refuses anything else), empty for none.
  let pns ← parametersOf ps
  return { name, params := ← pns.mapM (eventParam fuel), anonymous := anonymous.truthy }

def errorDecl (fuel : Nat) (node : Node) : M ErrorDecl := do
  let .obj h (.errorDefinition ps) := node | fail "expected ErrorDefinition"
  let .str name := h.name | fail "ErrorDefinition missing name"
  -- Its parameters are its `ParameterList` (`decode` refuses anything else), empty for none.
  let pns ← parametersOf ps
  return { name, params := ← pns.mapM (parameterFromNode .declared fuel) }

def baseSpecifier (ctx : Ctx) (fuel : Nat) (node : Node) : M BaseSpecifier := do
  let .obj _ (.inheritanceSpecifier bn arguments) := node
    | fail "base contract entry must be an InheritanceSpecifier"
  unless bn.isObj do fail "InheritanceSpecifier missing baseName"
  let args ← match arguments with
    | .null => pure []
    | .list a => pure a.toList
    | _ => fail "InheritanceSpecifier.arguments must be a list"
  let base ← pathFromNode fuel bn
  return { base, args := ← argsOf ctx fuel args .null }

def structField (fuel : Nat) (node : Node) : M StructField := do
  let .obj h (.variableDeclaration (typeName := t) ..) := node | fail "struct field must be a VariableDeclaration"
  match h.name, t with
  | .str name, .obj _ _ =>
    if name.isEmpty then fail "struct field missing name or typeName"
    return { name, ty := ← typeFromNode .declared fuel t }
  | _, _ => fail "struct field missing name or typeName"

def structDecl (fuel : Nat) (node : Node) : M StructDecl := do
  let .obj h (.structDefinition members) := node | fail "expected StructDefinition"
  match h.name, members.list? with
  | .str name, some ms => return { name, fields := ← ms.mapM (structField fuel) }
  | _, _ => fail "StructDefinition missing name or members"

def enumDecl (node : Node) : M EnumDecl := do
  let .obj h (.enumDefinition members) := node | fail "expected EnumDefinition"
  match h.name, members.list? with
  | .str name, some ms =>
    let cases ← ms.mapM fun m => do
      unless m.isNode "EnumValue" do fail "EnumDefinition members must be EnumValue nodes"
      match m.name with
      | .str n => pure n
      | _ => fail "EnumValue missing name"
    return { name, cases }
  | _, _ => fail "EnumDefinition missing name or members"

def userValueTypeDecl (fuel : Nat) (node : Node) : M UserValueTypeDecl := do
  let .obj h (.userDefinedValueTypeDefinition u) := node | fail "expected UserDefinedValueTypeDefinition"
  match h.name, u with
  | .str name, .obj _ _ => return { name, underlying := ← typeFromNode .declared fuel u }
  | _, _ => fail "UserDefinedValueTypeDefinition missing name or underlyingType"

def usingFunction (ctx : Ctx) (fuel : Nat) (node : Node) : M UsingFunction := do
  let (d, f, op) := match node with
    | .obj _ (.usingEntry d f op) => (d, f, op)
    | _ => (.null, .null, .null)
  let d := if d.truthy then d else f
  unless d.isObj do fail "UsingForDirective function entry missing definition/function"
  let op ← match op with
    | .str o => if o.isEmpty then pure none else
        let pc := d.referencedDeclaration.int?.bind ctx.paramCount.get?
        usingOperator o pc
    | _ => pure none
  return { function := ← pathFromNode fuel d, operator? := op }

def usingDecl (ctx : Ctx) (fuel : Nat) (node : Node) : M UsingDecl := do
  let .obj _ (.usingForDirective libraryName functionList typeName global) := node
    | fail "expected UsingForDirective"
  let (library, functions) ← match libraryName, functionList with
    | .obj _ _, _ => do pure (← pathFromNode fuel libraryName, [])
    | _, .list fs => do pure ({ segments := [] }, ← fs.toList.mapM (usingFunction ctx fuel))
    | _, _ => fail "UsingForDirective missing libraryName or functionList"
  let target ← match typeName with
    | .null => pure none
    | .obj _ _ => some <$> typeFromNode .declared fuel typeName
    | _ => fail "UsingForDirective.typeName must be an object"
  return { library, functions, target, global := global.truthy }

def pragma? (node : Node) : M (Option SourceItem) := do
  let .obj _ (.pragmaDirective literals) := node | return none
  let ls ← match literals.list? with
    | some [] | none => fail "PragmaDirective missing literals"
    | some ls => pure ls
  let some strs := ls.mapM (·.str?) | fail "PragmaDirective literals must be strings"
  match strs with
  | n :: rest => return some (.pragma n (String.join rest))
  | [] => fail "PragmaDirective missing literals"

def contractDecl (ctx : Ctx) (fuel : Nat) (c : Node) : M ContractDecl := do
  let .obj h (.contractDefinition nodes bases ck abstract) := c | fail "ContractDefinition missing name"
  let .str name := h.name | fail "ContractDefinition missing name"
  let nodes ← listField nodes "ContractDefinition.nodes must be a list"
  let bases ← listField bases "ContractDefinition.baseContracts must be a list"
  let mut items : Array ContractItem := #[]
  for n in nodes do
    unless n.isObj do continue
    let t := n.kind?
    let handled := t == some "StateVariableDeclaration" || t == some "VariableDeclaration"
    items := items ++ (← stateVars ctx fuel n)
    match t with
    | some "EventDefinition" => items := items.push (.eventDecl (← eventDecl fuel n))
    | some "ErrorDefinition" => items := items.push (.errorDecl (← errorDecl fuel n))
    | some "StructDefinition" => items := items.push (.structDecl (← structDecl fuel n))
    | some "EnumDefinition" => items := items.push (.enumDecl (← enumDecl n))
    | some "UserDefinedValueTypeDefinition" => items := items.push (.userValueTypeDecl (← userValueTypeDecl fuel n))
    | some "UsingForDirective" => items := items.push (.usingDecl (← usingDecl ctx fuel n))
    | some "ModifierDefinition" => items := items.push (.modifierDecl (← modifierDecl ctx fuel n))
    | some "FunctionDefinition" => items := items.push (.function (← functionDecl ctx fuel n))
    | _ => unless handled do fail s!"unsupported ContractDefinition child node {n.typeRepr}"
  let kind ← contractKind ck.pyStr
  let bs ← bases.mapM (baseSpecifier ctx fuel)
  return { kind, name, abstract := abstract.truthy, bases := bs, items := items.toList }

def sourceItem? (ctx : Ctx) (fuel : Nat) (contractIndex : Nat) (node : Node) : M (Option Item) := do
  if let some p ← pragma? node then return some (.item p)
  match node.kind?, node with
  | some "ContractDefinition", _ => return some (.contract contractIndex)
  | some "FunctionDefinition", _ => return some (.item (.freeFunction (← functionDecl ctx fuel node true)))
  | some "VariableDeclaration", .obj _ (.variableDeclaration (constant := k) (mutability := m) ..) =>
    if k.isTrue || m == .str "constant" then
      return some (.item (.freeConstant (← stateVarDecl ctx fuel node .null true)))
    fail "unsupported non-constant free variable declaration"
  | some "EventDefinition", _ => return some (.item (.freeEvent (← eventDecl fuel node)))
  | some "ErrorDefinition", _ => return some (.item (.freeError (← errorDecl fuel node)))
  | some "StructDefinition", _ => return some (.item (.freeStruct (← structDecl fuel node)))
  | some "EnumDefinition", _ => return some (.item (.freeEnum (← enumDecl node)))
  | some "UserDefinedValueTypeDefinition", _ => return some (.item (.freeUserValueType (← userValueTypeDecl fuel node)))
  | some "UsingForDirective", _ => return some (.item (.usingDecl (← usingDecl ctx fuel node)))
  | _, _ => return none

end Translate

open Translate in
/-- The source unit of `ast` (solc's AST of the source at `sourceName`), its contract
`contract` selected, in namespace `ns` (checked as the reference translator checks it). `fuel`
bounds the AST's nesting depth: pass the input's byte length. -/
def translate (fuel : Nat) (sourceName : String) (ast : Json) (contract ns : String)
    (omitted : List String := []) : M Translation := do
  let ast ← omitFunctions ast omitted
  -- The AST is decoded once; a refusal of the decoding waits for the guard's.
  let decoded := decodeUnit fuel ast
  let (ctx, covered) := match decoded with
    | .ok nodes => let ctx := collect fuel {} nodes; (ctx, create2Blocks ctx fuel nodes)
    | .error _ => ({}, [])
  Guard.check fuel covered ast
  let nodes ← decoded
  let contracts := (nodes.list?.getD []).filter (·.isNode "ContractDefinition")
  unless contracts.any (·.name == .str contract) do
    refuse "contract" s!"contract {J.pyReprStr contract} not found in solc AST"
  discard <| namespaceSegments ns
  let mut decls : Array ContractDecl := #[]
  let mut selected := 0
  let mut found := false
  for c in contracts do
    if !found && c.name == .str contract then
      selected := decls.size
      found := true
    decls := decls.push (← contractDecl ctx fuel c)
  let some nodes := nodes.list? | fail "SourceUnit.nodes must be a list"
  let mut items : Array Item := #[]
  let mut ci := 0
  for n in nodes do
    unless n.isObj do continue
    match ← sourceItem? ctx fuel ci n with
    | some it =>
      if n.isNode "ContractDefinition" then ci := ci + 1
      items := items.push it
    | none => fail s!"unsupported SourceUnit child node {n.typeRepr}"
  return { sourceName, contracts := decls, selected, items := items.toList }

/-- The AST and the source name in solc's output: a `SourceUnit` node (as `solc
--ast-compact-json` prints per source), or `--standard-json` output with one source. -/
def readAst (text : String) : M (String × Json) := do
  let text := if text.startsWith "{" then text else
    -- solc --ast-compact-json's text: the JSON after the first "======= <path> =======" line.
    match (text.splitOn "\n").dropWhile (fun l => !l.startsWith "=======") with
    | _ :: rest => "\n".intercalate (rest.takeWhile (fun l => !l.startsWith "======="))
    | [] => text
  let j ← match Json.parse text with
    | .ok j => pure j
    | .error e => refuse "input" s!"the AST file is not JSON: {e}"
  let some out := (Lean.fromJson? j : Except String OutputHead).toOption
    | refuse "input" "the AST file is neither a SourceUnit nor solc --standard-json output"
  if out.nodeType == .str "SourceUnit" then
    match out.absolutePath with
    | .str p => return (p, j)
    | _ => refuse "input" "SourceUnit missing absolutePath"
  match out.sources.val with
  | some srcs =>
    let errs := (out.errors.val.getD #[]).toList.filter fun e => e.isObject && e.fields.severity == .str "error"
    unless errs.isEmpty do
      refuse "solc" ("\n".intercalate (errs.map fun e =>
        match e.fields.formattedMessage, e.fields.message with
        | .str m, _ => m
        | _, .str m => m
        | _, _ => e.text))
    -- The source solc was asked for: with imports solc adds the sources they name, so it is
    -- the one source no other source imports.
    let fs := srcs.toList
    let imported := fs.flatMap fun (_, s) =>
      match (Lean.fromJson? s.ast : Except String UnitImports) with
      | .ok u => (u.nodes.val.getD #[]).toList.filterMap fun n =>
          if n.nodeType == .str "ImportDirective" then n.absolutePath.str? else none
      | .error _ => []
    match fs.filter (fun (name, _) => !imported.contains name) with
    | [(name, s)] =>
      match s.ast with
      | a@(.obj _) => return (name, a)
      | _ => refuse "input" s!"solc output for {J.pyReprStr name} did not contain an AST"
    | roots => refuse "input" s!"solc output has {roots.length} sources no other imports, not one"
  | none => refuse "input" "the AST file is neither a SourceUnit nor solc --standard-json output"

end Certify.Frontend
