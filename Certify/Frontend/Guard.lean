import Certify.Frontend.Json
import Std.Data.HashSet

/-!
# Coverage guard

Before translating, the front end classifies every node type, every node-to-node field and every
scalar field of the whole AST, and refuses any it has not classified, as the reference
translator's `guard_no_unsupported_nodes` does: a node type outside the supported and metadata
sets (an excluded one such as `ImportDirective` or a Yul function, or an unimplemented one), a child field or
scalar field nobody classified, or a source scalar value outside its known domain. The tables are
the reference translator's sets, verbatim, with two differences: a boolean domain takes only
`true` and `false`, and inline assembly is classified by its own tables
(`Tables.create2` and `Tables.inlineYul`) rather than left out.

A field is classified by its parent node type and its path through non-node objects
(`typeDescriptions.typeString`); a list keeps its field's path.

A field's presence is classified on its own, whatever it holds: every field of a node, and every
field of a non-node object it holds, must be a classified child or scalar field or the container
of one (`typeDescriptions` holds `typeDescriptions.typeString`). So a field nobody classified is
refused even when it holds no leaf at all (`[]` or `{}`), which the reference's walk over leaves
never sees.
-/

namespace Certify.Frontend.Guard

open Lean

/-- The values a source scalar field may take. -/
inductive Domain where
  | bools
  | strings (values : List String)

def supportedNodeTypes : List String :=
  ["ArrayTypeName",
  "Assignment",
  "BinaryOperation",
  "Block",
  "Break",
  "Conditional",
  "Continue",
  "ContractDefinition",
  "DoWhileStatement",
  "ElementaryTypeName",
  "ElementaryTypeNameExpression",
  "EmitStatement",
  "EnumDefinition",
  "EnumValue",
  "ErrorDefinition",
  "EventDefinition",
  "ExpressionStatement",
  "ForStatement",
  "FunctionCall",
  "FunctionCallOptions",
  "FunctionDefinition",
  "FunctionTypeName",
  "Identifier",
  "IdentifierPath",
  "IfStatement",
  "IndexAccess",
  "IndexRangeAccess",
  "InheritanceSpecifier",
  "Literal",
  "Mapping",
  "MemberAccess",
  "ModifierDefinition",
  "ModifierInvocation",
  "NewExpression",
  "OverrideSpecifier",
  "ParameterList",
  "PlaceholderStatement",
  "PragmaDirective",
  "Return",
  "RevertStatement",
  "SourceUnit",
  "StructDefinition",
  "TryCatchClause",
  "TryStatement",
  "TupleExpression",
  "UnaryOperation",
  "UncheckedBlock",
  "UserDefinedTypeName",
  "UserDefinedValueTypeDefinition",
  "UsingForDirective",
  "VariableDeclaration",
  "VariableDeclarationStatement",
  "WhileStatement"]

def metadataNodeTypes : List String :=
  ["StructuredDocumentation"]

def excludedNodeTypes : List (String × String) :=
  [("ImportDirective", "import resolution is intentionally out of scope"),
  ("InlineAssembly", "inline assembly/Yul is intentionally out of scope")]

def sourceChildFields : List (String × String) :=
  [("ArrayTypeName", "baseType"),
  ("ArrayTypeName", "length"),
  ("Assignment", "leftHandSide"),
  ("Assignment", "rightHandSide"),
  ("BinaryOperation", "leftExpression"),
  ("BinaryOperation", "rightExpression"),
  ("Block", "statements"),
  ("Conditional", "condition"),
  ("Conditional", "falseExpression"),
  ("Conditional", "trueExpression"),
  ("ContractDefinition", "baseContracts"),
  ("ContractDefinition", "nodes"),
  ("DoWhileStatement", "body"),
  ("DoWhileStatement", "condition"),
  ("ElementaryTypeNameExpression", "typeName"),
  ("EmitStatement", "eventCall"),
  ("EnumDefinition", "members"),
  ("ErrorDefinition", "parameters"),
  ("EventDefinition", "parameters"),
  ("ExpressionStatement", "expression"),
  ("ForStatement", "body"),
  ("ForStatement", "condition"),
  ("ForStatement", "initializationExpression"),
  ("ForStatement", "loopExpression"),
  ("FunctionCall", "arguments"),
  ("FunctionCall", "expression"),
  ("FunctionCallOptions", "expression"),
  ("FunctionCallOptions", "options"),
  ("FunctionDefinition", "body"),
  ("FunctionDefinition", "modifiers"),
  ("FunctionDefinition", "overrides"),
  ("FunctionDefinition", "parameters"),
  ("FunctionDefinition", "returnParameters"),
  ("FunctionTypeName", "parameterTypes"),
  ("FunctionTypeName", "returnParameterTypes"),
  ("IfStatement", "condition"),
  ("IfStatement", "falseBody"),
  ("IfStatement", "trueBody"),
  ("IndexAccess", "baseExpression"),
  ("IndexAccess", "indexExpression"),
  ("IndexRangeAccess", "baseExpression"),
  ("IndexRangeAccess", "endExpression"),
  ("IndexRangeAccess", "startExpression"),
  ("InheritanceSpecifier", "arguments"),
  ("InheritanceSpecifier", "baseName"),
  ("Mapping", "keyType"),
  ("Mapping", "valueType"),
  ("MemberAccess", "expression"),
  ("ModifierDefinition", "body"),
  ("ModifierDefinition", "overrides"),
  ("ModifierDefinition", "parameters"),
  ("ModifierInvocation", "arguments"),
  ("ModifierInvocation", "modifierName"),
  ("NewExpression", "typeName"),
  ("OverrideSpecifier", "overrides"),
  ("ParameterList", "parameters"),
  ("Return", "expression"),
  ("RevertStatement", "errorCall"),
  ("SourceUnit", "nodes"),
  ("StructDefinition", "members"),
  ("TryCatchClause", "block"),
  ("TryCatchClause", "parameters"),
  ("TryStatement", "clauses"),
  ("TryStatement", "externalCall"),
  ("TupleExpression", "components"),
  ("UnaryOperation", "subExpression"),
  ("UncheckedBlock", "statements"),
  ("UserDefinedTypeName", "pathNode"),
  ("UserDefinedValueTypeDefinition", "underlyingType"),
  ("UsingForDirective", "functionList.definition"),
  ("UsingForDirective", "functionList.function"),
  ("UsingForDirective", "libraryName"),
  ("UsingForDirective", "typeName"),
  ("VariableDeclaration", "overrides"),
  ("VariableDeclaration", "typeName"),
  ("VariableDeclaration", "value"),
  ("VariableDeclarationStatement", "declarations"),
  ("VariableDeclarationStatement", "initialValue"),
  ("WhileStatement", "body"),
  ("WhileStatement", "condition")]

def metadataChildFields : List (String × String) :=
  [("ContractDefinition", "documentation"),
  ("EnumDefinition", "documentation"),
  ("ErrorDefinition", "documentation"),
  ("EventDefinition", "documentation"),
  ("FunctionDefinition", "documentation"),
  ("ModifierDefinition", "documentation"),
  ("StructDefinition", "documentation"),
  ("VariableDeclaration", "documentation")]

def sourceScalarFields : List (String × String) :=
  [("Assignment", "operator"),
  ("BinaryOperation", "operator"),
  ("ContractDefinition", "abstract"),
  ("ContractDefinition", "contractKind"),
  ("ContractDefinition", "name"),
  ("ElementaryTypeName", "name"),
  ("ElementaryTypeName", "stateMutability"),
  ("EnumDefinition", "name"),
  ("EnumValue", "name"),
  ("ErrorDefinition", "name"),
  ("EventDefinition", "anonymous"),
  ("EventDefinition", "name"),
  ("FunctionCall", "names"),
  ("FunctionCallOptions", "names"),
  ("FunctionDefinition", "kind"),
  ("FunctionDefinition", "name"),
  ("FunctionDefinition", "stateMutability"),
  ("FunctionDefinition", "virtual"),
  ("FunctionDefinition", "visibility"),
  ("FunctionTypeName", "stateMutability"),
  ("FunctionTypeName", "visibility"),
  ("Identifier", "name"),
  ("IdentifierPath", "name"),
  ("Literal", "hexValue"),
  ("Literal", "kind"),
  ("Literal", "subdenomination"),
  ("Literal", "value"),
  ("MemberAccess", "memberName"),
  ("ModifierDefinition", "name"),
  ("ModifierDefinition", "virtual"),
  ("PragmaDirective", "literals"),
  ("StructDefinition", "name"),
  ("TryCatchClause", "errorName"),
  ("TupleExpression", "components"),
  ("TupleExpression", "isInlineArray"),
  ("UnaryOperation", "operator"),
  ("UnaryOperation", "prefix"),
  ("UserDefinedValueTypeDefinition", "name"),
  ("UsingForDirective", "functionList.operator"),
  ("UsingForDirective", "global"),
  ("VariableDeclaration", "constant"),
  ("VariableDeclaration", "indexed"),
  ("VariableDeclaration", "mutability"),
  ("VariableDeclaration", "name"),
  ("VariableDeclaration", "stateVariable"),
  ("VariableDeclaration", "storageLocation"),
  ("VariableDeclaration", "visibility"),
  ("VariableDeclarationStatement", "declarations")]

def analysisScalarFields : List (String × String) :=
  [("ArrayTypeName", "typeDescriptions.typeIdentifier"),
  ("ArrayTypeName", "typeDescriptions.typeString"),
  ("Assignment", "isConstant"),
  ("Assignment", "isLValue"),
  ("Assignment", "isPure"),
  ("Assignment", "lValueRequested"),
  ("Assignment", "typeDescriptions.typeIdentifier"),
  ("Assignment", "typeDescriptions.typeString"),
  ("BinaryOperation", "commonType.typeIdentifier"),
  ("BinaryOperation", "commonType.typeString"),
  ("BinaryOperation", "function"),
  ("BinaryOperation", "isConstant"),
  ("BinaryOperation", "isLValue"),
  ("BinaryOperation", "isPure"),
  ("BinaryOperation", "lValueRequested"),
  ("BinaryOperation", "typeDescriptions.typeIdentifier"),
  ("BinaryOperation", "typeDescriptions.typeString"),
  ("Conditional", "isConstant"),
  ("Conditional", "isLValue"),
  ("Conditional", "isPure"),
  ("Conditional", "lValueRequested"),
  ("Conditional", "typeDescriptions.typeIdentifier"),
  ("Conditional", "typeDescriptions.typeString"),
  ("ContractDefinition", "fullyImplemented"),
  ("ElementaryTypeName", "typeDescriptions.typeIdentifier"),
  ("ElementaryTypeName", "typeDescriptions.typeString"),
  ("ElementaryTypeNameExpression", "argumentTypes.typeIdentifier"),
  ("ElementaryTypeNameExpression", "argumentTypes.typeString"),
  ("ElementaryTypeNameExpression", "isConstant"),
  ("ElementaryTypeNameExpression", "isLValue"),
  ("ElementaryTypeNameExpression", "isPure"),
  ("ElementaryTypeNameExpression", "lValueRequested"),
  ("ElementaryTypeNameExpression", "typeDescriptions.typeIdentifier"),
  ("ElementaryTypeNameExpression", "typeDescriptions.typeString"),
  ("ForStatement", "isSimpleCounterLoop"),
  ("FunctionCall", "argumentTypes.typeIdentifier"),
  ("FunctionCall", "argumentTypes.typeString"),
  ("FunctionCall", "isConstant"),
  ("FunctionCall", "isLValue"),
  ("FunctionCall", "isPure"),
  ("FunctionCall", "kind"),
  ("FunctionCall", "lValueRequested"),
  ("FunctionCall", "tryCall"),
  ("FunctionCall", "typeDescriptions.typeIdentifier"),
  ("FunctionCall", "typeDescriptions.typeString"),
  ("FunctionCallOptions", "argumentTypes.typeIdentifier"),
  ("FunctionCallOptions", "argumentTypes.typeString"),
  ("FunctionCallOptions", "isConstant"),
  ("FunctionCallOptions", "isLValue"),
  ("FunctionCallOptions", "isPure"),
  ("FunctionCallOptions", "lValueRequested"),
  ("FunctionCallOptions", "typeDescriptions.typeIdentifier"),
  ("FunctionCallOptions", "typeDescriptions.typeString"),
  ("FunctionDefinition", "implemented"),
  ("FunctionTypeName", "typeDescriptions.typeIdentifier"),
  ("FunctionTypeName", "typeDescriptions.typeString"),
  ("Identifier", "argumentTypes.typeIdentifier"),
  ("Identifier", "argumentTypes.typeString"),
  ("Identifier", "typeDescriptions.typeIdentifier"),
  ("Identifier", "typeDescriptions.typeString"),
  ("IndexAccess", "argumentTypes.typeIdentifier"),
  ("IndexAccess", "argumentTypes.typeString"),
  ("IndexAccess", "isConstant"),
  ("IndexAccess", "isLValue"),
  ("IndexAccess", "isPure"),
  ("IndexAccess", "lValueRequested"),
  ("IndexAccess", "typeDescriptions.typeIdentifier"),
  ("IndexAccess", "typeDescriptions.typeString"),
  ("IndexRangeAccess", "isConstant"),
  ("IndexRangeAccess", "isLValue"),
  ("IndexRangeAccess", "isPure"),
  ("IndexRangeAccess", "lValueRequested"),
  ("IndexRangeAccess", "typeDescriptions.typeIdentifier"),
  ("IndexRangeAccess", "typeDescriptions.typeString"),
  ("Literal", "isConstant"),
  ("Literal", "isLValue"),
  ("Literal", "isPure"),
  ("Literal", "lValueRequested"),
  ("Literal", "typeDescriptions.typeIdentifier"),
  ("Literal", "typeDescriptions.typeString"),
  ("Mapping", "typeDescriptions.typeIdentifier"),
  ("Mapping", "typeDescriptions.typeString"),
  ("MemberAccess", "argumentTypes.typeIdentifier"),
  ("MemberAccess", "argumentTypes.typeString"),
  ("MemberAccess", "isConstant"),
  ("MemberAccess", "isLValue"),
  ("MemberAccess", "isPure"),
  ("MemberAccess", "lValueRequested"),
  ("MemberAccess", "typeDescriptions.typeIdentifier"),
  ("MemberAccess", "typeDescriptions.typeString"),
  ("ModifierInvocation", "kind"),
  ("NewExpression", "argumentTypes.typeIdentifier"),
  ("NewExpression", "argumentTypes.typeString"),
  ("NewExpression", "isConstant"),
  ("NewExpression", "isLValue"),
  ("NewExpression", "isPure"),
  ("NewExpression", "lValueRequested"),
  ("NewExpression", "typeDescriptions.typeIdentifier"),
  ("NewExpression", "typeDescriptions.typeString"),
  ("TupleExpression", "argumentTypes.typeIdentifier"),
  ("TupleExpression", "argumentTypes.typeString"),
  ("TupleExpression", "isConstant"),
  ("TupleExpression", "isLValue"),
  ("TupleExpression", "isPure"),
  ("TupleExpression", "lValueRequested"),
  ("TupleExpression", "typeDescriptions.typeIdentifier"),
  ("TupleExpression", "typeDescriptions.typeString"),
  ("UnaryOperation", "function"),
  ("UnaryOperation", "isConstant"),
  ("UnaryOperation", "isLValue"),
  ("UnaryOperation", "isPure"),
  ("UnaryOperation", "lValueRequested"),
  ("UnaryOperation", "typeDescriptions.typeIdentifier"),
  ("UnaryOperation", "typeDescriptions.typeString"),
  ("UserDefinedTypeName", "typeDescriptions.typeIdentifier"),
  ("UserDefinedTypeName", "typeDescriptions.typeString"),
  ("VariableDeclaration", "typeDescriptions.typeIdentifier"),
  ("VariableDeclaration", "typeDescriptions.typeString")]

def metadataScalarFields : List (String × String) :=
  [("Block", "documentation"),
  ("Break", "documentation"),
  ("Continue", "documentation"),
  ("DoWhileStatement", "documentation"),
  ("EmitStatement", "documentation"),
  ("ExpressionStatement", "documentation"),
  ("ForStatement", "documentation"),
  ("IfStatement", "documentation"),
  ("Mapping", "keyName"),
  ("Mapping", "keyNameLocation"),
  ("Mapping", "valueName"),
  ("Mapping", "valueNameLocation"),
  ("ModifierDefinition", "baseModifiers"),
  ("ModifierDefinition", "visibility"),
  ("PlaceholderStatement", "documentation"),
  ("Return", "documentation"),
  ("RevertStatement", "documentation"),
  ("SourceUnit", "absolutePath"),
  ("SourceUnit", "license"),
  ("StructDefinition", "visibility"),
  ("StructuredDocumentation", "text"),
  ("TryStatement", "documentation"),
  ("UncheckedBlock", "documentation"),
  ("VariableDeclarationStatement", "assignments"),
  ("VariableDeclarationStatement", "documentation"),
  ("WhileStatement", "documentation")]

def metadataScalarFieldNames : List String :=
  ["baseFunctions",
  "canonicalName",
  "contractDependencies",
  "errorSelector",
  "eventSelector",
  "functionReturnParameters",
  "functionSelector",
  "id",
  "linearizedBaseContracts",
  "memberLocation",
  "nameLocation",
  "nameLocations",
  "overloadedDeclarations",
  "referencedDeclaration",
  "scope",
  "src",
  "usedErrors",
  "usedEvents"]

def sourceScalarValueDomains : List ((String × String) × Domain) :=
  [(("Assignment", "operator"), .strings ["%=", "&=", "*=", "+=", "-=", "/=", "<<=", "=", ">>=", "^=", "|="]),
   (("BinaryOperation", "operator"), .strings ["!=", "%", "&", "&&", "*", "**", "+", "-", "/", "<", "<<", "<=", "==", ">", ">=", ">>", "^", "|", "||"]),
   (("ContractDefinition", "abstract"), .bools),
   (("ContractDefinition", "contractKind"), .strings ["contract", "interface", "library"]),
   (("ElementaryTypeName", "stateMutability"), .strings ["nonpayable", "payable"]),
   (("EventDefinition", "anonymous"), .bools),
   (("FunctionDefinition", "kind"), .strings ["constructor", "fallback", "freeFunction", "function", "receive"]),
   (("FunctionDefinition", "stateMutability"), .strings ["nonpayable", "payable", "pure", "view"]),
   (("FunctionDefinition", "virtual"), .bools),
   (("FunctionDefinition", "visibility"), .strings ["external", "internal", "private", "public"]),
   (("FunctionTypeName", "stateMutability"), .strings ["nonpayable", "payable", "pure", "view"]),
   (("FunctionTypeName", "visibility"), .strings ["external", "internal"]),
   (("Literal", "kind"), .strings ["bool", "hexString", "number", "string", "unicodeString"]),
   (("Literal", "subdenomination"), .strings ["days", "ether", "gwei", "hours", "minutes", "seconds", "weeks", "wei"]),
   (("TryCatchClause", "errorName"), .strings ["", "Error", "Panic"]),
   (("TupleExpression", "isInlineArray"), .bools),
   (("UnaryOperation", "operator"), .strings ["!", "++", "-", "--", "delete", "~"]),
   (("UnaryOperation", "prefix"), .bools),
   (("UsingForDirective", "global"), .bools),
   (("VariableDeclaration", "constant"), .bools),
   (("VariableDeclaration", "indexed"), .bools),
   (("VariableDeclaration", "mutability"), .strings ["constant", "immutable", "mutable"]),
   (("VariableDeclaration", "stateVariable"), .bools),
   (("VariableDeclaration", "storageLocation"), .strings ["calldata", "default", "memory", "storage", "transient"]),
   (("VariableDeclaration", "visibility"), .strings ["internal", "private", "public"])]


/-- The containers of fields: each proper prefix `Parent.a` of a field `Parent.a.b`, the non-node
object (or list of them) that holds it. -/
def containersOf (xs : List (String × String)) : Std.HashSet String :=
  xs.foldl (fun s (parent, path) =>
    let segs := path.splitOn "."
    (List.range (segs.length - 1)).foldl
      (fun s i => s.insert (parent ++ "." ++ ".".intercalate (segs.take (i + 1)))) s) {}

def excludedReason (t : String) : String :=
  ((excludedNodeTypes.find? (·.1 == t)).map (·.2)).getD "Yul AST nodes are intentionally out of scope"

private def setOf (xs : List String) : Std.HashSet String := Std.HashSet.ofList xs
private def pairSet (xs : List (String × String)) : Std.HashSet String :=
  Std.HashSet.ofList (xs.map fun (a, b) => a ++ "." ++ b)

/-- How a node type is classified: supported, metadata, excluded or unimplemented. -/
def nodeTypeStatus (t : String) : String :=
  if supportedNodeTypes.contains t then "supported"
  else if metadataNodeTypes.contains t then "metadata"
  else if (excludedNodeTypes.any (·.1 == t)) || t.startsWith "Yul" then "excluded"
  else "unimplemented"

/-- The classification tables, as hash sets of `Parent.path` keys. -/
structure Tables where
  sourceChild : Std.HashSet String := pairSet sourceChildFields
  metadataChild : Std.HashSet String := pairSet metadataChildFields
  sourceScalar : Std.HashSet String := pairSet sourceScalarFields
  analysisScalar : Std.HashSet String := pairSet analysisScalarFields
  metadataScalar : Std.HashSet String := pairSet metadataScalarFields
  metadataNames : Std.HashSet String := setOf metadataScalarFieldNames
  /-- The containers of the fields above (`containersOf`). -/
  containers : Std.HashSet String :=
    containersOf (sourceChildFields ++ metadataChildFields ++ sourceScalarFields ++
      analysisScalarFields ++ metadataScalarFields)
  /-- Whether `exportedSymbols.*` and `internalFunctionIDs.*` are metadata. -/
  metadataPrefixes : Bool := true
  /-- Node types these tables classify themselves, so the node-type check does not see them. -/
  ownNodeTypes : Std.HashSet String := {}

/-- The node types of the one inline assembly shape the translation covers (`Translate.yulCreate2`). -/
def create2NodeTypes : List String :=
  ["InlineAssembly", "YulAssignment", "YulBlock", "YulFunctionCall", "YulIdentifier", "YulLiteral"]

/-- Its child fields. -/
def create2ChildFields : List (String × String) :=
  [("InlineAssembly", "AST"),
  ("YulAssignment", "value"),
  ("YulAssignment", "variableNames"),
  ("YulBlock", "statements"),
  ("YulFunctionCall", "arguments"),
  ("YulFunctionCall", "functionName")]

/-- Its scalar fields: solc's, and no others. -/
def create2ScalarFields : List (String × String) :=
  [("InlineAssembly", "documentation"),
  ("InlineAssembly", "evmVersion"),
  ("InlineAssembly", "externalReferences.declaration"),
  ("InlineAssembly", "externalReferences.isOffset"),
  ("InlineAssembly", "externalReferences.isSlot"),
  ("InlineAssembly", "externalReferences.src"),
  ("InlineAssembly", "externalReferences.suffix"),
  ("InlineAssembly", "externalReferences.valueSize"),
  ("InlineAssembly", "flags"),
  ("InlineAssembly", "id"),
  ("InlineAssembly", "src"),
  ("YulAssignment", "nativeSrc"),
  ("YulAssignment", "src"),
  ("YulBlock", "nativeSrc"),
  ("YulBlock", "src"),
  ("YulFunctionCall", "nativeSrc"),
  ("YulFunctionCall", "src"),
  ("YulIdentifier", "name"),
  ("YulIdentifier", "nativeSrc"),
  ("YulIdentifier", "src"),
  ("YulLiteral", "hexValue"),
  ("YulLiteral", "kind"),
  ("YulLiteral", "nativeSrc"),
  ("YulLiteral", "src"),
  ("YulLiteral", "type"),
  ("YulLiteral", "value")]

/-- The tables of a covered inline assembly block: its node types and fields, every one. -/
def Tables.create2 : Tables :=
  { sourceChild := pairSet create2ChildFields, metadataChild := {},
    sourceScalar := pairSet create2ScalarFields, analysisScalar := {}, metadataScalar := {},
    metadataNames := {}, metadataPrefixes := false,
    containers := containersOf (create2ChildFields ++ create2ScalarFields),
    ownNodeTypes := setOf create2NodeTypes }

/-- The rest of the typed Yul fragment. Keep the closed create2 vocabulary
separate. A switch case value is either a literal node or the string "default".
No Solidity metadata wildcard or general Solidity node is valid inside Yul. -/
def Tables.inlineYul : Tables :=
  let kinds := ["YulVariableDeclaration", "YulTypedName", "YulExpressionStatement",
    "YulIf", "YulSwitch", "YulCase", "YulForLoop", "YulBreak", "YulContinue"]
  let children := create2ChildFields ++ [
    ("YulVariableDeclaration", "variables"), ("YulVariableDeclaration", "value"),
    ("YulExpressionStatement", "expression"), ("YulIf", "condition"), ("YulIf", "body"),
    ("YulSwitch", "expression"), ("YulSwitch", "cases"),
    ("YulCase", "value"), ("YulCase", "body"),
    ("YulForLoop", "pre"), ("YulForLoop", "condition"),
    ("YulForLoop", "post"), ("YulForLoop", "body")]
  let scalars := create2ScalarFields ++ [("YulTypedName", "name"), ("YulTypedName", "type"),
    ("YulCase", "value")] ++ kinds.flatMap fun k => [(k, "src"), (k, "nativeSrc")]
  { Tables.create2 with
    sourceChild := pairSet children
    sourceScalar := pairSet scalars
    containers := containersOf (children ++ scalars)
    ownNodeTypes := setOf (create2NodeTypes ++ kinds) }

def scalarClassified (tb : Tables) (parent path : String) : Bool :=
  let key := parent ++ "." ++ path
  tb.sourceScalar.contains key || tb.analysisScalar.contains key || tb.metadataScalar.contains key ||
    tb.metadataNames.contains path ||
    (tb.metadataPrefixes && (path.startsWith "exportedSymbols." || path.startsWith "internalFunctionIDs."))

/-- Is the field's presence classified: a classified child or scalar field, or the container of one
(`exportedSymbols` and `internalFunctionIDs` too, when their entries are metadata)? -/
def fieldClassified (tb : Tables) (parent path : String) : Bool :=
  let key := parent ++ "." ++ path
  tb.sourceChild.contains key || tb.metadataChild.contains key || scalarClassified tb parent path ||
    tb.containers.contains key ||
    (tb.metadataPrefixes && (path == "exportedSymbols" || path == "internalFunctionIDs"))

/-- Is the value in the field's domain? A boolean field takes only `true` and `false`: the
reference's `value in domain` also takes `1` and `0`, which the translation would then read as
false. -/
def inDomain : Domain → Json → Bool
  | .bools, .bool _ => true
  | .strings vs, .str s => vs.contains s
  | _, _ => false

/-- What the walk found: the node types, and the unclassified or out-of-domain field keys. -/
structure Coverage where
  nodeTypes : Std.HashSet String := {}
  unclassifiedChild : Std.HashSet String := {}
  unclassifiedScalar : Std.HashSet String := {}
  unknownValue : Std.HashSet String := {}
  /-- Fields whose presence nobody classified, whatever they hold. -/
  unclassifiedField : Std.HashSet String := {}
  exhausted : Bool := false

private def join (path k : String) : String := if path.isEmpty then k else path ++ "." ++ k

private def recordScalar (tb : Tables) (cov : Coverage) (parent path : String) (v : Json) : Coverage :=
  let key := parent ++ "." ++ path
  let cov := if scalarClassified tb parent path then cov
    else { cov with unclassifiedScalar := cov.unclassifiedScalar.insert key }
  match sourceScalarValueDomains.find? (·.1 == (parent, path)) with
  | some (_, d) => if inDomain d v then cov else { cov with unknownValue := cov.unknownValue.insert key }
  | none => cov

/-- The child edges of one field of a node of type `parent`: descend non-node objects (extending
the path) and lists (keeping it) to the nodes they hold. -/
def edges (tb : Tables) : Nat → Coverage → String → String → Json → Coverage
  | 0, cov, _, _, _ => { cov with exhausted := true }
  | fuel + 1, cov, parent, path, v =>
    match v with
    | .obj _ =>
      match J.nodeType? v with
      | some _ =>
        let key := parent ++ "." ++ path
        if tb.sourceChild.contains key || tb.metadataChild.contains key then cov
        else { cov with unclassifiedChild := cov.unclassifiedChild.insert key }
      | none => (J.fields v).foldl (fun cov (k, c) => edges tb fuel cov parent (join path k) c) cov
    | .arr a => a.toList.foldl (fun cov c => edges tb fuel cov parent path c) cov
    | _ => cov

/-- The scalar fields of one field of a node of type `parent`: descend non-node objects
(extending the path); a list's scalars (and lists) are values of the field itself, and its
non-node objects keep the field's path. -/
def scalars (tb : Tables) : Nat → Coverage → String → String → Json → Coverage
  | 0, cov, _, _, _ => { cov with exhausted := true }
  | fuel + 1, cov, parent, path, v =>
    match v with
    | .obj _ =>
      match J.nodeType? v with
      | some _ => cov
      | none => (J.fields v).foldl (fun cov (k, c) => scalars tb fuel cov parent (join path k) c) cov
    | .arr a => a.toList.foldl (fun cov c =>
        match c with
        | .obj _ => if (J.nodeType? c).isSome then cov else scalars tb fuel cov parent path c
        | _ => recordScalar tb cov parent path c) cov
    | _ => recordScalar tb cov parent path v

/-- The fields one field of a node of type `parent` is made of: the field itself, whatever it
holds, and the fields of the non-node objects it holds (extending the path; a list keeps it).
Each one's presence must be classified (`fieldClassified`), so an unclassified field holding
`[]`, `{}` or only non-node objects is recorded, as one holding a leaf is. -/
def fieldsOf (tb : Tables) : Nat → Coverage → String → String → Json → Coverage
  | 0, cov, _, _, _ => { cov with exhausted := true }
  | fuel + 1, cov, parent, path, v =>
    let cov := if fieldClassified tb parent path then cov
      else { cov with unclassifiedField := cov.unclassifiedField.insert (parent ++ "." ++ path) }
    match v with
    | .obj _ =>
      match J.nodeType? v with
      | some _ => cov
      | none => (J.fields v).foldl (fun cov (k, c) => fieldsOf tb fuel cov parent (join path k) c) cov
    | .arr a => a.toList.foldl (fun cov c => fieldsOf tb fuel cov parent path c) cov
    | _ => cov

/-- Is `j` an inline assembly block of the covered shape (its id among `covered`)? -/
def isCovered (covered : List Int) (j : Json) : Bool :=
  J.nodeType? j == some "InlineAssembly" && (J.id? j).any covered.contains

/-- Visit every node of `j`: record its type, its fields' presence, its child edges and its scalar
fields. Within assembly use only the Yul tables, with the narrower vocabulary for each
create2 block identified in `covered`. The decoder then checks the shape of each child. -/
def visit (tb : Tables) (covered : List Int) : Nat → Coverage → Json → Coverage
  | 0, cov, _ => { cov with exhausted := true }
  | fuel + 1, cov, j =>
    match j with
    | .obj _ =>
      let tb := if isCovered covered j then Tables.create2
        else if J.nodeType? j == some "InlineAssembly" then Tables.inlineYul
        else tb
      let fs := J.fields j
      let cov := match J.nodeType? j with
        | some t =>
          let cov := if tb.ownNodeTypes.contains t then cov
            else { cov with nodeTypes := cov.nodeTypes.insert t }
          fs.foldl (fun cov (k, c) =>
            if k == "nodeType" then cov
            else fieldsOf tb fuel (scalars tb fuel (edges tb fuel cov t k c) t k c) t k c) cov
        | none => cov
      fs.foldl (fun cov (_, c) => visit tb covered fuel cov c) cov
    | .arr a => a.toList.foldl (fun cov c => visit tb covered fuel cov c) cov
    | _ => cov

private def sorted (s : Std.HashSet String) : List String :=
  (s.toList.toArray.qsort (· < ·)).toList

/-- The reference translator's guard: the first unclassified thing, in its order, refuses. The
inline assembly blocks `covered` names (by id) are classified by `Tables.create2`. -/
def check (fuel : Nat) (covered : List Int) (ast : Json) : M Unit := do
  let cov := visit {} covered fuel {} ast
  if cov.exhausted then throw depthRefusal
  let types := sorted cov.nodeTypes
  let excluded := types.filter (nodeTypeStatus · == "excluded")
  unless excluded.isEmpty do
    refuse "excluded-node" ("excluded Solidity AST nodes present: " ++
      "; ".intercalate (excluded.map fun t => t ++ " (" ++ excludedReason t ++ ")"))
  let unimplemented := types.filter (nodeTypeStatus · == "unimplemented")
  unless unimplemented.isEmpty do
    refuse "unimplemented-node" ("unimplemented Solidity AST nodes present: " ++ ", ".intercalate unimplemented)
  unless cov.unclassifiedChild.isEmpty do
    refuse "unclassified-child-field" ("unclassified Solidity AST child fields present: " ++
      ", ".intercalate (sorted cov.unclassifiedChild))
  unless cov.unclassifiedScalar.isEmpty do
    refuse "unclassified-scalar-field" ("unclassified Solidity AST scalar fields present: " ++
      ", ".intercalate (sorted cov.unclassifiedScalar))
  unless cov.unknownValue.isEmpty do
    refuse "unknown-scalar-value" ("unknown Solidity AST source scalar values present: " ++
      ", ".intercalate (sorted cov.unknownValue))
  unless cov.unclassifiedField.isEmpty do
    refuse "unclassified-field" ("unclassified Solidity AST fields present: " ++
      ", ".intercalate (sorted cov.unclassifiedField))

end Certify.Frontend.Guard
