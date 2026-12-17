import Certify.Frontend.Json

/-!
# solc's AST, typed

The translation (`Translate.lean`) reads solc's AST as the values of this module, never as JSON:
`decode` reads the JSON once into a `Node`, each object through the record of its node type
(`FunctionDefinitionJ`, `FunctionCallJ`, …: structures that derive `FromJson`), whose fields are the
ones the translation reads, each typed as the translation reads it. Every record extends `HeadJ`,
the fields every object has, so an object is decoded once, and its head (`Head`) is its record's;
its node type only picks the record. A record's node-valued fields
are JSON that `decode` decodes in turn under its fuel; a missing field reads as `null`, as derived
decoding reads it. A semantic scalar (a flag such as `stateVariable`, a kind, an operator, a
visibility) is a `Bool` or a `String` that must be there, so a missing or mistyped one refuses
rather than reading as some default; `Option` marks the ones solc leaves out. `Fields` holds each
node type's decoded fields.

A node type's fields are those the coverage guard (`Guard.lean`) classifies for it: the guard refuses
a node with any other field, so a field `decode` does not read is one the translation never sees.
Every walk is structurally recursive on a fuel argument that starts at the input's byte length
(`Json.lean`).

`collect` indexes the functions and variables of the decoded AST by id. `omitFunctions` edits the JSON
(the guard then classifies what is left), reading it through the record `ItemJ`.
-/

namespace Certify.Frontend

open Lean (Json JsonNumber FromJson fromJson?)

/-- A JSON object's fields. -/
abbrev Obj := Std.TreeMap.Raw String Json compare

/-- A scalar field: `null` (or missing), a boolean, a number or a string. -/
inductive Scalar where
  | null
  | bool (b : Bool)
  | num (n : JsonNumber)
  | str (s : String)
  /-- A list or an object where the translation reads a scalar: only ever compared or printed, as
  its compact text. -/
  | compound (text : String)
  deriving Inhabited, BEq

namespace Scalar

/-- The scalar of a JSON value. -/
def ofJson : Json → Scalar
  | .null => .null
  | .bool b => .bool b
  | .num n => .num n
  | .str s => .str s
  | j => .compound j.compress

def str? : Scalar → Option String
  | .str s => some s
  | _ => none

/-- A typed field as a scalar: `null` when it is absent. -/
class OfValue (α : Type) where
  scalar : α → Scalar

instance : OfValue String := ⟨.str⟩
instance : OfValue Bool := ⟨.bool⟩
instance : OfValue Int := ⟨fun i => .num (JsonNumber.fromInt i)⟩

/-- A typed field as a scalar. -/
def «of» [OfValue α] (a : α) : Scalar := OfValue.scalar a

def ofOption [OfValue α] : Option α → Scalar
  | some a => OfValue.scalar a
  | none => .null

/-- Python's `isinstance(x, int)` (a boolean is one): its integer value. -/
def int? : Scalar → Option Int
  | .num n => if n.exponent == 0 then some n.mantissa else none
  | .bool b => some (if b then 1 else 0)
  | _ => none

/-- Python truthiness. -/
def truthy : Scalar → Bool
  | .null => false
  | .bool b => b
  | .num n => n.mantissa != 0
  | .str s => !s.isEmpty
  | .compound t => t != "[]" && t != "{}"

/-- Python's `x is True`. -/
def isTrue : Scalar → Bool
  | .bool true => true
  | _ => false

/-- Python's `repr` (and a rough one of a list or an object). -/
def pyRepr : Scalar → String
  | .null => "None"
  | .bool true => "True"
  | .bool false => "False"
  | .num n => if n.exponent == 0 then toString n.mantissa else toString n
  | .str s => J.pyReprStr s
  | .compound t => t

/-- Python's `str`. -/
def pyStr : Scalar → String
  | .str s => s
  | s => s.pyRepr

end Scalar

/-- A scalar decodes from any value, so a field of type `Scalar` never refuses. -/
instance : FromJson Scalar where
  fromJson? j := .ok (Scalar.ofJson j)

/-- solc's types of an expression or a type name (`typeDescriptions`). -/
structure TypeDesc where
  typeString : Option String := none
  typeIdentifier : Option String := none
  deriving Inhabited, FromJson

/-- What every object has: its node type (`null` for an object of no node type), its name, its
id, solc's types of it, the declaration it references, and whether it has no field at all
(Python's falsy `{}`). -/
structure Head where
  nodeType : Scalar := .null
  name : Scalar := .null
  id : Scalar := .null
  types : TypeDesc := {}
  /-- The declaration a reference names. -/
  referencedDeclaration : Scalar := .null
  empty : Bool := false
  deriving Inhabited

mutual

/-- A value of solc's AST where the translation reads one. -/
inductive Node where
  /-- `null`, or a missing field. -/
  | null
  /-- A boolean, a number or a string. -/
  | scalar (s : Scalar)
  | list (xs : Array Node)
  /-- An object: its head and the fields its node type has. -/
  | obj (head : Head) (fields : Fields)

/-- The fields the translation reads of each node type; `none` for a node type whose only field
it reads is its name (`Identifier`, `IdentifierPath`, `EnumValue`, `Break`, …), for any other
node type, and for an object of no node type. -/
inductive Fields where
  | none
  | sourceUnit (nodes : Node) (absolutePath : Scalar)
  | pragmaDirective (literals : Node)
  | contractDefinition (nodes baseContracts : Node) (contractKind abstract : Scalar)
  | inheritanceSpecifier (baseName arguments : Node)
  | functionDefinition (kind visibility stateMutability virtual : Scalar)
      (parameters returnParameters modifiers body overrides : Node)
  | modifierDefinition (virtual : Scalar) (parameters body overrides : Node)
  | modifierInvocation (modifierName arguments names : Node)
  | overrideSpecifier (overrides : Node)
  | variableDeclaration (typeName : Node)
      (storageLocation stateVariable constant mutability visibility indexed : Scalar)
      (value initialValue overrides : Node)
  | stateVariableDeclaration (declarations initialValue : Node)
  | eventDefinition (anonymous : Scalar) (parameters : Node)
  | errorDefinition (parameters : Node)
  | structDefinition (members : Node)
  | enumDefinition (members : Node)
  | userDefinedValueTypeDefinition (underlyingType : Node)
  | usingForDirective (libraryName functionList typeName : Node) (global : Scalar)
  /-- An entry of a using-for's `functionList` (an object of no node type). -/
  | usingEntry (definition function : Node) (operator : Scalar)
  | parameterList (parameters : Node)
  | elementaryTypeName (stateMutability : Scalar)
  | userDefinedTypeName (pathNode : Node)
  | mapping (keyType valueType : Node)
  | arrayTypeName (baseType length : Node)
  | functionTypeName (parameterTypes returnParameterTypes : Node) (visibility stateMutability : Scalar)
  | literal (kind value hexValue subdenomination : Scalar)
  | elementaryTypeNameExpression (typeName : Node)
  | tupleExpression (components : Node) (isInlineArray : Scalar)
  | unaryOperation (subExpression : Node) (operator pre function : Scalar)
  | binaryOperation (leftExpression rightExpression : Node) (operator function : Scalar)
  | conditional (condition trueExpression falseExpression : Node)
  | assignment (leftHandSide rightHandSide : Node) (operator : Scalar)
  | functionCall (expression arguments names : Node) (kind : Scalar)
  | functionCallOptions (expression options names : Node)
  | newExpression (typeName : Node)
  | memberAccess (expression : Node) (memberName : Scalar)
  | indexAccess (baseExpression indexExpression : Node)
  | indexRangeAccess (baseExpression startExpression endExpression : Node)
  | block (statements : Node)
  | uncheckedBlock (statements : Node)
  | returnStatement (expression : Node)
  | expressionStatement (expression : Node)
  | variableDeclarationStatement (declarations initialValue : Node)
  | ifStatement (condition trueBody falseBody : Node)
  | whileStatement (condition body : Node)
  | doWhileStatement (condition body : Node)
  | forStatement (initializationExpression condition loopExpression body : Node)
  | tryStatement (externalCall clauses : Node)
  | tryCatchClause (errorName : Scalar) (parameters block : Node)
  | emitStatement (eventCall : Node)
  | revertStatement (errorCall : Node)
  /-- An inline assembly block: its flags, Yul AST and external references. -/
  | inlineAssembly (flags : Scalar) (ast externalReferences : Node)
  /-- An entry of an inline assembly block's `externalReferences` (an object of no node type). -/
  | externalReference (declaration isOffset isSlot src valueSize suffix : Scalar)
  | yulBlock (statements : Node)
  | yulLet (variables init : Node)
  | yulTypedName (ty : Scalar)
  | yulExpr (expression : Node)
  | yulIf (condition body : Node)
  | yulSwitch (expression cases : Node)
  | yulCase (value body : Node)
  | yulFor (pre condition post body : Node)
  | yulAssignment (variableNames value : Node)
  | yulFunctionCall (functionName arguments : Node)
  | yulIdentifier (src : Scalar)
  | yulLiteral (kind type value : Scalar)

end

instance : Inhabited Node := ⟨.null⟩

namespace Node

/-- The node type, when the value is an object whose `nodeType` is a string. -/
def kind? : Node → Option String
  | .obj h _ => h.nodeType.str?
  | _ => none

/-- Is the value a node of type `t`? -/
def isNode (n : Node) (t : String) : Bool := n.kind? == some t

def isObj : Node → Bool
  | .obj _ _ => true
  | _ => false

/-- Python's `x is None` of `node.get(k)`. -/
def isNull : Node → Bool
  | .null => true
  | _ => false

/-- The name of an object, `null` of anything else. -/
def name : Node → Scalar
  | .obj h _ => h.name
  | _ => .null

/-- The declaration an object references (`referencedDeclaration`). -/
def referencedDeclaration : Node → Scalar
  | .obj h _ => h.referencedDeclaration
  | _ => .null

/-- solc's types of an object. -/
def types : Node → TypeDesc
  | .obj h _ => h.types
  | _ => {}

/-- `repr(node.get("nodeType"))`. -/
def typeRepr : Node → String
  | .obj h _ => h.nodeType.pyRepr
  | _ => "None"

/-- Python truthiness. -/
def truthy : Node → Bool
  | .null => false
  | .scalar s => s.truthy
  | .list xs => !xs.isEmpty
  | .obj h _ => !h.empty

/-- Python's `x is True`. -/
def isTrue : Node → Bool
  | .scalar s => s.isTrue
  | _ => false

def str? : Node → Option String
  | .scalar (.str s) => some s
  | _ => none

/-- The value as a list. -/
def list? : Node → Option (List Node)
  | .list xs => some xs.toList
  | _ => none

end Node

/-- The nodes and lists a node's fields hold. -/
def Fields.children : Fields → List Node
  | .none => []
  | .sourceUnit n _ => [n]
  | .pragmaDirective l => [l]
  | .contractDefinition n b _ _ => [n, b]
  | .inheritanceSpecifier b a => [b, a]
  | .functionDefinition _ _ _ _ p r m b o => [p, r, m, b, o]
  | .modifierDefinition _ p b o => [p, b, o]
  | .modifierInvocation m a n => [m, a, n]
  | .overrideSpecifier o => [o]
  | .variableDeclaration t _ _ _ _ _ _ v i o => [t, v, i, o]
  | .stateVariableDeclaration d i => [d, i]
  | .eventDefinition _ p => [p]
  | .errorDefinition p => [p]
  | .structDefinition m => [m]
  | .enumDefinition m => [m]
  | .userDefinedValueTypeDefinition u => [u]
  | .usingForDirective l f t _ => [l, f, t]
  | .usingEntry d f _ => [d, f]
  | .parameterList p => [p]
  | .elementaryTypeName _ => []
  | .userDefinedTypeName p => [p]
  | .mapping k v => [k, v]
  | .arrayTypeName b l => [b, l]
  | .functionTypeName p r _ _ => [p, r]
  | .literal .. => []
  | .elementaryTypeNameExpression t => [t]
  | .tupleExpression c _ => [c]
  | .unaryOperation s _ _ _ => [s]
  | .binaryOperation l r _ _ => [l, r]
  | .conditional c t f => [c, t, f]
  | .assignment l r _ => [l, r]
  | .functionCall e a n _ => [e, a, n]
  | .functionCallOptions e o n => [e, o, n]
  | .newExpression t => [t]
  | .memberAccess e _ => [e]
  | .indexAccess b i => [b, i]
  | .indexRangeAccess b s e => [b, s, e]
  | .block s => [s]
  | .uncheckedBlock s => [s]
  | .returnStatement e => [e]
  | .expressionStatement e => [e]
  | .variableDeclarationStatement d i => [d, i]
  | .ifStatement c t f => [c, t, f]
  | .whileStatement c b => [c, b]
  | .doWhileStatement c b => [c, b]
  | .forStatement i c l b => [i, c, l, b]
  | .tryStatement e c => [e, c]
  | .tryCatchClause _ p b => [p, b]
  | .emitStatement e => [e]
  | .revertStatement e => [e]
  | .inlineAssembly _ a r => [a, r]
  | .externalReference .. => []
  | .yulBlock s => [s]
  | .yulLet v i => [v, i]
  | .yulTypedName .. => []
  | .yulExpr e => [e]
  | .yulIf c b => [c, b]
  | .yulSwitch e cs => [e, cs]
  | .yulCase v b => [v, b]
  | .yulFor p c s b => [p, c, s, b]
  | .yulAssignment v x => [v, x]
  | .yulFunctionCall f a => [f, a]
  | .yulIdentifier _ => []
  | .yulLiteral .. => []

/-! ## The records of the node types

Each node type's record: the head every object has (`HeadJ`, which it extends) and its fields the
translation reads, a node-valued one as its JSON (decoded by `decode` in turn), a scalar one as a
`Scalar`. Node types with the same fields share one. -/

/-- What every object has (`Head`). -/
structure HeadJ where
  nodeType : Scalar
  name : Scalar
  id : Scalar
  typeDescriptions : TypeDesc
  referencedDeclaration : Scalar
  deriving FromJson

def HeadJ.toHead (h : HeadJ) (empty : Bool) : Head :=
  { nodeType := h.nodeType, name := h.name, id := h.id, types := h.typeDescriptions,
    referencedDeclaration := h.referencedDeclaration, empty }

structure SourceUnitJ extends HeadJ where
  nodes : Json
  absolutePath : Scalar
  deriving FromJson

structure PragmaDirectiveJ extends HeadJ where
  literals : Json
  deriving FromJson

structure ContractDefinitionJ extends HeadJ where
  nodes : Json
  baseContracts : Json
  contractKind : String
  abstract : Bool
  deriving FromJson

structure InheritanceSpecifierJ extends HeadJ where
  baseName : Json
  arguments : Json
  deriving FromJson

structure FunctionDefinitionJ extends HeadJ where
  kind : String
  visibility : String
  stateMutability : String
  virtual : Bool
  parameters : Json
  returnParameters : Json
  modifiers : Json
  body : Json
  overrides : Json
  deriving FromJson

structure ModifierDefinitionJ extends HeadJ where
  virtual : Bool
  parameters : Json
  body : Json
  overrides : Json
  deriving FromJson

structure ModifierInvocationJ extends HeadJ where
  modifierName : Json
  arguments : Json
  names : Json
  deriving FromJson

structure OverrideSpecifierJ extends HeadJ where
  overrides : Json
  deriving FromJson

structure VariableDeclarationJ extends HeadJ where
  typeName : Json
  storageLocation : String
  stateVariable : Bool
  constant : Bool
  mutability : String
  visibility : String
  /-- Only an event's parameter has one. -/
  indexed : Option Bool
  value : Json
  initialValue : Json
  overrides : Json
  deriving FromJson

/-- `StateVariableDeclaration` and `VariableDeclarationStatement`. -/
structure DeclarationsJ extends HeadJ where
  declarations : Json
  initialValue : Json
  deriving FromJson

structure EventDefinitionJ extends HeadJ where
  anonymous : Bool
  parameters : Json
  deriving FromJson

/-- `ErrorDefinition`. -/
structure ParametersJ extends HeadJ where
  parameters : Json
  deriving FromJson

/-- `ParameterList`: its `parameters` are a list, as solc writes them, empty for none. -/
structure ParameterListJ extends HeadJ where
  parameters : Array Json
  deriving FromJson

/-- `StructDefinition` and `EnumDefinition`. -/
structure MembersJ extends HeadJ where
  members : Json
  deriving FromJson

structure UserDefinedValueTypeDefinitionJ extends HeadJ where
  underlyingType : Json
  deriving FromJson

structure UsingForDirectiveJ extends HeadJ where
  libraryName : Json
  functionList : Json
  typeName : Json
  global : Bool
  deriving FromJson

/-- An entry of a using-for's `functionList`. -/
structure UsingEntryJ extends HeadJ where
  definition : Json
  function : Json
  operator : Option String
  deriving FromJson

structure ElementaryTypeNameJ extends HeadJ where
  /-- Only `address` has one. -/
  stateMutability : Option String
  deriving FromJson

structure UserDefinedTypeNameJ extends HeadJ where
  pathNode : Json
  deriving FromJson

structure MappingJ extends HeadJ where
  keyType : Json
  valueType : Json
  deriving FromJson

structure ArrayTypeNameJ extends HeadJ where
  baseType : Json
  length : Json
  deriving FromJson

structure FunctionTypeNameJ extends HeadJ where
  parameterTypes : Json
  returnParameterTypes : Json
  visibility : String
  stateMutability : String
  deriving FromJson

structure LiteralJ extends HeadJ where
  kind : String
  /-- `null` for a string that is not UTF-8. -/
  value : Option String
  hexValue : String
  subdenomination : Option String
  deriving FromJson

/-- `ElementaryTypeNameExpression` and `NewExpression`. -/
structure TypeNameJ extends HeadJ where
  typeName : Json
  deriving FromJson

structure TupleExpressionJ extends HeadJ where
  components : Json
  isInlineArray : Bool
  deriving FromJson

structure UnaryOperationJ extends HeadJ where
  subExpression : Json
  operator : String
  «prefix» : Bool
  /-- A user-defined operator's function. -/
  function : Option Int
  deriving FromJson

structure BinaryOperationJ extends HeadJ where
  leftExpression : Json
  rightExpression : Json
  operator : String
  /-- A user-defined operator's function. -/
  function : Option Int
  deriving FromJson

structure ConditionalJ extends HeadJ where
  condition : Json
  trueExpression : Json
  falseExpression : Json
  deriving FromJson

structure AssignmentJ extends HeadJ where
  leftHandSide : Json
  rightHandSide : Json
  operator : String
  deriving FromJson

structure FunctionCallJ extends HeadJ where
  expression : Json
  arguments : Json
  names : Json
  kind : String
  deriving FromJson

structure FunctionCallOptionsJ extends HeadJ where
  expression : Json
  options : Json
  names : Json
  deriving FromJson

structure MemberAccessJ extends HeadJ where
  expression : Json
  memberName : String
  deriving FromJson

structure IndexAccessJ extends HeadJ where
  baseExpression : Json
  indexExpression : Json
  deriving FromJson

structure IndexRangeAccessJ extends HeadJ where
  baseExpression : Json
  startExpression : Json
  endExpression : Json
  deriving FromJson

/-- `Block`, `UncheckedBlock` and `YulBlock`. -/
structure StatementsJ extends HeadJ where
  statements : Json
  deriving FromJson

/-- `Return` and `ExpressionStatement`. -/
structure ExpressionJ extends HeadJ where
  expression : Json
  deriving FromJson

structure IfStatementJ extends HeadJ where
  condition : Json
  trueBody : Json
  falseBody : Json
  deriving FromJson

/-- `WhileStatement` and `DoWhileStatement`. -/
structure LoopJ extends HeadJ where
  condition : Json
  body : Json
  deriving FromJson

structure ForStatementJ extends HeadJ where
  initializationExpression : Json
  condition : Json
  loopExpression : Json
  body : Json
  deriving FromJson

structure TryStatementJ extends HeadJ where
  externalCall : Json
  clauses : Json
  deriving FromJson

structure TryCatchClauseJ extends HeadJ where
  errorName : String
  parameters : Json
  block : Json
  deriving FromJson

structure EmitStatementJ extends HeadJ where
  eventCall : Json
  deriving FromJson

structure RevertStatementJ extends HeadJ where
  errorCall : Json
  deriving FromJson

structure InlineAssemblyJ extends HeadJ where
  «AST» : Json
  flags : Option (Array String)
  externalReferences : Json
  deriving FromJson

/-- An entry of an inline assembly block's `externalReferences`. -/
structure ExternalReferenceJ extends HeadJ where
  declaration : Int
  isOffset : Bool
  isSlot : Bool
  src : String
  valueSize : Nat
  suffix : Option String
  deriving FromJson

structure YulVariableDeclarationJ extends HeadJ where
  variables : Json
  value : Option Json
  deriving FromJson

structure YulTypedNameJ extends HeadJ where
  type : String
  deriving FromJson

structure YulSwitchJ extends HeadJ where
  expression : Json
  cases : Json
  deriving FromJson

structure YulCaseJ extends HeadJ where
  value : Json
  body : Json
  deriving FromJson

structure YulForLoopJ extends LoopJ where
  pre : Json
  post : Json
  deriving FromJson

structure YulAssignmentJ extends HeadJ where
  variableNames : Json
  value : Json
  deriving FromJson

structure YulFunctionCallJ extends HeadJ where
  functionName : Json
  arguments : Json
  deriving FromJson

structure YulIdentifierJ extends HeadJ where
  src : String
  deriving FromJson

structure YulLiteralJ extends HeadJ where
  kind : String
  type : String
  value : String
  deriving FromJson

/-! ## Decoding -/

/-- An object's record of type `α`; a field of the wrong type refuses (`t` names the node type). -/
def record (α : Type) [FromJson α] (t : String) (j : Json) : M α :=
  match fromJson? j with
  | .ok a => pure a
  | .error e => fail s!"malformed AST: {t}: {e}"

/-- The AST as `Node`s, each object decoded once through its node type's record. `fuel` bounds
its nesting depth: running out is a refusal. -/
def decode : Nat → Json → M Node
  | 0, _ => outOfFuel
  | fuel + 1, j =>
    match j with
    | .null => pure .null
    | .arr a => .list <$> a.mapM (decode fuel)
    | .obj kvs => do
      let sub (v : Json) : M Node := decode fuel v
      -- The entries of a list field that are objects of no node type of their own: each is decoded
      -- once, through its record, which gives its head too.
      let entries (v : Json) (entry : Json → M (HeadJ × Fields)) : M Node :=
        match v with
        | .arr a => .list <$> a.mapM fun e => match e with
          | .obj ekvs => do
            let (eh, f) ← entry e
            pure (.obj (eh.toHead ekvs.isEmpty) f)
          | e => decode fuel e
        | v => decode fuel v
      -- The node type picks the record; the record, which holds every head field, is the object's
      -- one decode, and its head is the record's.
      let tag := J.nodeType? j
      let t := tag.getD ""
      let (head, fields) : HeadJ × Fields ← match tag with
        | some "SourceUnit" => do
          let r ← record SourceUnitJ t j
          pure (r.toHeadJ, .sourceUnit (← sub r.nodes) r.absolutePath)
        | some "PragmaDirective" => do
          let r ← record PragmaDirectiveJ t j
          pure (r.toHeadJ, .pragmaDirective (← sub r.literals))
        | some "ContractDefinition" => do
          let r ← record ContractDefinitionJ t j
          pure (r.toHeadJ, .contractDefinition (← sub r.nodes) (← sub r.baseContracts) (.str r.contractKind)
            (.bool r.abstract))
        | some "InheritanceSpecifier" => do
          let r ← record InheritanceSpecifierJ t j
          pure (r.toHeadJ, .inheritanceSpecifier (← sub r.baseName) (← sub r.arguments))
        | some "FunctionDefinition" => do
          let r ← record FunctionDefinitionJ t j
          pure (r.toHeadJ, .functionDefinition (.str r.kind) (.str r.visibility) (.str r.stateMutability)
            (.bool r.virtual)
            (← sub r.parameters)
            (← sub r.returnParameters) (← sub r.modifiers) (← sub r.body) (← sub r.overrides))
        | some "ModifierDefinition" => do
          let r ← record ModifierDefinitionJ t j
          pure (r.toHeadJ, .modifierDefinition (.bool r.virtual) (← sub r.parameters) (← sub r.body)
            (← sub r.overrides))
        | some "ModifierInvocation" => do
          let r ← record ModifierInvocationJ t j
          pure (r.toHeadJ, .modifierInvocation (← sub r.modifierName) (← sub r.arguments) (← sub r.names))
        | some "OverrideSpecifier" => do
          let r ← record OverrideSpecifierJ t j
          pure (r.toHeadJ, .overrideSpecifier (← sub r.overrides))
        | some "VariableDeclaration" => do
          let r ← record VariableDeclarationJ t j
          -- solc names every declaration, an unnamed one `""`: a name of another type is malformed,
          -- never an unnamed declaration.
          unless r.name matches .str _ do
            fail s!"malformed AST: {t}: name {r.name.pyRepr} is not a string"
          pure (r.toHeadJ, .variableDeclaration (← sub r.typeName) (.str r.storageLocation) (.bool r.stateVariable)
            (.bool r.constant) (.str r.mutability) (.str r.visibility) (.ofOption r.indexed)
            (← sub r.value) (← sub r.initialValue) (← sub r.overrides))
        | some "StateVariableDeclaration" => do
          let r ← record DeclarationsJ t j
          pure (r.toHeadJ, .stateVariableDeclaration (← sub r.declarations) (← sub r.initialValue))
        | some "EventDefinition" => do
          let r ← record EventDefinitionJ t j
          -- An event's parameters are its `ParameterList` node, empty for none: anything else is
          -- malformed, never an event without parameters.
          let ps ← sub r.parameters
          unless ps matches .obj _ (.parameterList _) do
            fail s!"malformed AST: {t}: parameters is not a ParameterList"
          pure (r.toHeadJ, .eventDefinition (.bool r.anonymous) ps)
        | some "ErrorDefinition" => do
          let r ← record ParametersJ t j
          -- As an event's: its `ParameterList` node, empty for none.
          let ps ← sub r.parameters
          unless ps matches .obj _ (.parameterList _) do
            fail s!"malformed AST: {t}: parameters is not a ParameterList"
          pure (r.toHeadJ, .errorDefinition ps)
        | some "StructDefinition" => do
          let r ← record MembersJ t j
          pure (r.toHeadJ, .structDefinition (← sub r.members))
        | some "EnumDefinition" => do
          let r ← record MembersJ t j
          pure (r.toHeadJ, .enumDefinition (← sub r.members))
        | some "UserDefinedValueTypeDefinition" => do
          let r ← record UserDefinedValueTypeDefinitionJ t j
          pure (r.toHeadJ, .userDefinedValueTypeDefinition (← sub r.underlyingType))
        | some "UsingForDirective" => do
          let r ← record UsingForDirectiveJ t j
          let fl ← entries r.functionList fun e => do
            let x ← record UsingEntryJ "UsingForDirective.functionList" e
            pure (x.toHeadJ, .usingEntry (← sub x.definition) (← sub x.function) (.ofOption x.operator))
          pure (r.toHeadJ, .usingForDirective (← sub r.libraryName) fl (← sub r.typeName) (.bool r.global))
        | some "ParameterList" => do
          let r ← record ParameterListJ t j
          pure (r.toHeadJ, .parameterList (← sub (.arr r.parameters)))
        | some "ElementaryTypeName" => do
          let r ← record ElementaryTypeNameJ t j
          pure (r.toHeadJ, .elementaryTypeName (.ofOption r.stateMutability))
        | some "UserDefinedTypeName" => do
          let r ← record UserDefinedTypeNameJ t j
          pure (r.toHeadJ, .userDefinedTypeName (← sub r.pathNode))
        | some "Mapping" => do
          let r ← record MappingJ t j
          pure (r.toHeadJ, .mapping (← sub r.keyType) (← sub r.valueType))
        | some "ArrayTypeName" => do
          let r ← record ArrayTypeNameJ t j
          pure (r.toHeadJ, .arrayTypeName (← sub r.baseType) (← sub r.length))
        | some "FunctionTypeName" => do
          let r ← record FunctionTypeNameJ t j
          pure (r.toHeadJ, .functionTypeName (← sub r.parameterTypes) (← sub r.returnParameterTypes)
            (.str r.visibility) (.str r.stateMutability))
        | some "Literal" => do
          let r ← record LiteralJ t j
          pure (r.toHeadJ, .literal (.str r.kind) (.ofOption r.value) (.str r.hexValue) (.ofOption r.subdenomination))
        | some "ElementaryTypeNameExpression" => do
          let r ← record TypeNameJ t j
          pure (r.toHeadJ, .elementaryTypeNameExpression (← sub r.typeName))
        | some "TupleExpression" => do
          let r ← record TupleExpressionJ t j
          pure (r.toHeadJ, .tupleExpression (← sub r.components) (.bool r.isInlineArray))
        | some "UnaryOperation" => do
          let r ← record UnaryOperationJ t j
          pure (r.toHeadJ, .unaryOperation (← sub r.subExpression) (.str r.operator) (.bool r.«prefix»)
            (.ofOption r.function))
        | some "BinaryOperation" => do
          let r ← record BinaryOperationJ t j
          pure (r.toHeadJ, .binaryOperation (← sub r.leftExpression) (← sub r.rightExpression) (.str r.operator)
            (.ofOption r.function))
        | some "Conditional" => do
          let r ← record ConditionalJ t j
          pure (r.toHeadJ, .conditional (← sub r.condition) (← sub r.trueExpression) (← sub r.falseExpression))
        | some "Assignment" => do
          let r ← record AssignmentJ t j
          pure (r.toHeadJ, .assignment (← sub r.leftHandSide) (← sub r.rightHandSide) (.str r.operator))
        | some "FunctionCall" => do
          let r ← record FunctionCallJ t j
          pure (r.toHeadJ, .functionCall (← sub r.expression) (← sub r.arguments) (← sub r.names) (.str r.kind))
        | some "FunctionCallOptions" => do
          let r ← record FunctionCallOptionsJ t j
          pure (r.toHeadJ, .functionCallOptions (← sub r.expression) (← sub r.options) (← sub r.names))
        | some "NewExpression" => do
          let r ← record TypeNameJ t j
          pure (r.toHeadJ, .newExpression (← sub r.typeName))
        | some "MemberAccess" => do
          let r ← record MemberAccessJ t j
          pure (r.toHeadJ, .memberAccess (← sub r.expression) (.str r.memberName))
        | some "IndexAccess" => do
          let r ← record IndexAccessJ t j
          pure (r.toHeadJ, .indexAccess (← sub r.baseExpression) (← sub r.indexExpression))
        | some "IndexRangeAccess" => do
          let r ← record IndexRangeAccessJ t j
          pure (r.toHeadJ, .indexRangeAccess (← sub r.baseExpression) (← sub r.startExpression) (← sub r.endExpression))
        | some "Block" => do
          let r ← record StatementsJ t j
          pure (r.toHeadJ, .block (← sub r.statements))
        | some "UncheckedBlock" => do
          let r ← record StatementsJ t j
          pure (r.toHeadJ, .uncheckedBlock (← sub r.statements))
        | some "Return" => do
          let r ← record ExpressionJ t j
          pure (r.toHeadJ, .returnStatement (← sub r.expression))
        | some "ExpressionStatement" => do
          let r ← record ExpressionJ t j
          pure (r.toHeadJ, .expressionStatement (← sub r.expression))
        | some "VariableDeclarationStatement" => do
          let r ← record DeclarationsJ t j
          pure (r.toHeadJ, .variableDeclarationStatement (← sub r.declarations) (← sub r.initialValue))
        | some "IfStatement" => do
          let r ← record IfStatementJ t j
          pure (r.toHeadJ, .ifStatement (← sub r.condition) (← sub r.trueBody) (← sub r.falseBody))
        | some "WhileStatement" => do
          let r ← record LoopJ t j
          pure (r.toHeadJ, .whileStatement (← sub r.condition) (← sub r.body))
        | some "DoWhileStatement" => do
          let r ← record LoopJ t j
          pure (r.toHeadJ, .doWhileStatement (← sub r.condition) (← sub r.body))
        | some "ForStatement" => do
          let r ← record ForStatementJ t j
          pure (r.toHeadJ, .forStatement (← sub r.initializationExpression) (← sub r.condition) (← sub r.loopExpression)
            (← sub r.body))
        | some "TryStatement" => do
          let r ← record TryStatementJ t j
          pure (r.toHeadJ, .tryStatement (← sub r.externalCall) (← sub r.clauses))
        | some "TryCatchClause" => do
          let r ← record TryCatchClauseJ t j
          pure (r.toHeadJ, .tryCatchClause (.str r.errorName) (← sub r.parameters) (← sub r.block))
        | some "EmitStatement" => do
          let r ← record EmitStatementJ t j
          pure (r.toHeadJ, .emitStatement (← sub r.eventCall))
        | some "RevertStatement" => do
          let r ← record RevertStatementJ t j
          pure (r.toHeadJ, .revertStatement (← sub r.errorCall))
        | some "InlineAssembly" => do
          let r ← record InlineAssemblyJ t j
          let refs ← entries r.externalReferences fun e => do
            let x ← record ExternalReferenceJ "InlineAssembly.externalReferences" e
            pure (x.toHeadJ, .externalReference (.of x.declaration) (.bool x.isOffset) (.bool x.isSlot)
              (.str x.src) (.of (x.valueSize : Int)) (.ofOption x.suffix))
          let flags := (r.flags.map fun fs => Scalar.compound (Lean.toJson fs).compress).getD .null
          pure (r.toHeadJ, .inlineAssembly flags (← sub r.AST) refs)
        | some "YulBlock" => do
          let r ← record StatementsJ t j
          pure (r.toHeadJ, .yulBlock (← sub r.statements))
        | some "YulVariableDeclaration" => do
          let r ← record YulVariableDeclarationJ t j
          pure (r.toHeadJ, .yulLet (← sub r.variables) (← sub (r.value.getD .null)))
        | some "YulTypedName" => do
          let r ← record YulTypedNameJ t j
          pure (r.toHeadJ, .yulTypedName (.str r.type))
        | some "YulExpressionStatement" => do
          let r ← record ExpressionJ t j
          pure (r.toHeadJ, .yulExpr (← sub r.expression))
        | some "YulIf" => do
          let r ← record LoopJ t j
          pure (r.toHeadJ, .yulIf (← sub r.condition) (← sub r.body))
        | some "YulSwitch" => do
          let r ← record YulSwitchJ t j
          pure (r.toHeadJ, .yulSwitch (← sub r.expression) (← sub r.cases))
        | some "YulCase" => do
          let r ← record YulCaseJ t j
          pure (r.toHeadJ, .yulCase (← sub r.value) (← sub r.body))
        | some "YulForLoop" => do
          let r ← record YulForLoopJ t j
          pure (r.toHeadJ, .yulFor (← sub r.pre) (← sub r.condition) (← sub r.post) (← sub r.body))
        | some "YulAssignment" => do
          let r ← record YulAssignmentJ t j
          pure (r.toHeadJ, .yulAssignment (← sub r.variableNames) (← sub r.value))
        | some "YulFunctionCall" => do
          let r ← record YulFunctionCallJ t j
          pure (r.toHeadJ, .yulFunctionCall (← sub r.functionName) (← sub r.arguments))
        | some "YulIdentifier" => do
          let r ← record YulIdentifierJ t j
          pure (r.toHeadJ, .yulIdentifier (.str r.src))
        | some "YulLiteral" => do
          let r ← record YulLiteralJ t j
          pure (r.toHeadJ, .yulLiteral (.str r.kind) (.str r.type) (.str r.value))
        | _ => do
          let r ← record HeadJ "node" j
          pure (r, .none)
      return .obj (head.toHead kvs.isEmpty) fields
    | j => pure (.scalar (Scalar.ofJson j))

/-- What the translation reads of the AST's root: its children (a `SourceUnit`'s `nodes`, whatever
the root's node type). -/
structure RootJ where
  nodes : Json
  deriving FromJson

/-- The source unit's children, decoded once. -/
def decodeUnit (fuel : Nat) (ast : Json) : M Node := do
  let r ← record RootJ "SourceUnit" ast
  decode fuel r.nodes

/-! ## The passes over the decoded AST -/

/-- A variable as an inline assembly block references it: its name, whether it is a state
variable or a constant, and its type identifier. -/
structure VarRef where
  name : Scalar
  stateVariable : Scalar
  constant : Scalar
  typeIdentifier : Option String
  deriving Inhabited

/-- What the translation needs from the whole AST: each function's parameter count and name, and
each variable declaration, by AST id. -/
structure Ctx where
  paramCount : Std.HashMap Int Nat := {}
  fnName : Std.HashMap Int String := {}
  decls : Std.HashMap Int VarRef := {}
  /-- Static internal overloads that receive distinct keys before erasure.
  Indexed independently of the public ABI and of the compiler under test. -/
  staticOverloads : Std.HashMap Int String := {}

/-- Index every function and variable declaration of the AST (at any depth) by its id. -/
def collect : Nat → Ctx → Node → Ctx
  | 0, ctx, _ => ctx
  | fuel + 1, ctx, n =>
    match n with
    | .list xs => xs.foldl (fun ctx c => collect fuel ctx c) ctx
    | .obj h fs =>
      let ctx := match h.id.int?, fs with
        | some id, .functionDefinition (parameters := ps) .. =>
          let ctx := match ps with
            | .obj _ (.parameterList (.list a)) => { ctx with paramCount := ctx.paramCount.insert id a.size }
            | _ => ctx
          match h.name with
          | .str n => { ctx with fnName := ctx.fnName.insert id n }
          | _ => ctx
        | some id, .variableDeclaration (stateVariable := sv) (constant := k) .. =>
          let v : VarRef := { name := h.name, stateVariable := sv, constant := k,
                              typeIdentifier := h.types.typeIdentifier }
          { ctx with decls := ctx.decls.insert id v }
        | _, _ => ctx
      fs.children.foldl (fun ctx c => collect fuel ctx c) ctx
    | _ => ctx

/-! ## Omitting functions -/

/-- A value decoded when it has the form of `α`, else `none`: a decoder that never refuses. -/
structure Lenient (α : Type) where
  val : Option α

instance [FromJson α] : FromJson (Lenient α) where
  fromJson? j := .ok ⟨(fromJson? j).toOption⟩

/-- What `omitFunctions` reads of a node: its type, its name and its children. -/
structure ItemJ where
  nodeType : Scalar
  name : Scalar
  nodes : Lenient (Array Json)
  deriving FromJson

/-- A node's record that never refuses (every field of `ItemJ` decodes from any value). -/
def itemOf (j : Json) : ItemJ :=
  match fromJson? j with
  | .ok it => it
  | .error _ => { nodeType := .null, name := .null, nodes := ⟨none⟩ }

/-- `--omit-function CONTRACT.FUNCTION`: the AST without each named function (every overload). It
edits the JSON, since the guard then classifies what is left. -/
def omitFunctions (ast : Json) (names : List String) : M Json := do
  if names.isEmpty then return ast
  let mut wanted : Array (String × String) := #[]
  for n in names do
    match n.splitOn "." with
    | c :: f :: rest =>
      let f := ".".intercalate (f :: rest)
      if c.isEmpty || f.isEmpty then refuse "omit" s!"--omit-function {J.pyReprStr n} is not CONTRACT.FUNCTION"
      unless wanted.contains (c, f) do wanted := wanted.push (c, f)
    | _ => refuse "omit" s!"--omit-function {J.pyReprStr n} is not CONTRACT.FUNCTION"
  let mut hit : Array (String × String) := #[]
  let .obj kvs := ast | return ast
  let top := (itemOf ast).nodes.val.getD #[]
  let mut newTop : Array Json := #[]
  for node in top do
    match node with
    | .obj nkvs =>
      let c := itemOf node
      if c.nodeType == .str "ContractDefinition" then
        let cname := c.name.str?.getD ""
        let mut kept : Array Json := #[]
        for it in c.nodes.val.getD #[] do
          let i := itemOf it
          let key := (cname, i.name.str?.getD "\x00")
          if i.nodeType == .str "FunctionDefinition" && wanted.contains key then
            hit := hit.push key
          else kept := kept.push it
        newTop := newTop.push (.obj (nkvs.insert "nodes" (.arr kept)))
      else newTop := newTop.push node
    | _ => newTop := newTop.push node
  let missing := wanted.filter (fun w => !hit.contains w)
  unless missing.isEmpty do
    refuse "omit" ("--omit-function matched no function: " ++ ", ".intercalate (missing.toList.map fun (c, f) => c ++ "." ++ f))
  return .obj (kvs.insert "nodes" (.arr newTop))

/-! ## solc's output -/

/-- A source of `--standard-json` output: its AST, any value. -/
structure SourceOut where
  ast : Json
  deriving FromJson

/-- A child of a source unit, as far as it may be an import. -/
structure ImportOf where
  nodeType : Scalar
  absolutePath : Scalar
  deriving FromJson

/-- A source unit's children, as far as they may be imports. -/
structure UnitImports where
  nodes : Lenient (Array ImportOf)
  deriving FromJson

/-- The fields of one of solc's error records. -/
structure ErrorFields where
  severity : Scalar
  formattedMessage : Scalar
  message : Scalar
  deriving FromJson

/-- One of solc's error records: its fields, whether it is an object, and its compact text. -/
structure ErrorOut where
  fields : ErrorFields
  isObject : Bool
  text : String

instance : FromJson ErrorOut where
  fromJson? j := do
    let fields ← fromJson? j
    return { fields, isObject := (match j with | .obj _ => true | _ => false), text := j.compress }

/-- What `readAst` reads of solc's output: a `SourceUnit` node's type and path, or
`--standard-json` output's sources and errors. -/
structure OutputHead where
  nodeType : Scalar
  absolutePath : Scalar
  sources : Lenient (Std.TreeMap String SourceOut compare)
  errors : Lenient (Array ErrorOut)
  deriving FromJson

end Certify.Frontend
