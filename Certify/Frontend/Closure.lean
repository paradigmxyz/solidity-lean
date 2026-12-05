import Certify.Frontend.Translate
import Certify.Schema.Document

/-!
# A frozen import closure, joined into one source unit

The Lean port of solidity-lean's `scripts/solc_closure.py` (the join `solc_ast_to_lean_source.py
--closure` translates): a closure is the listing the driver froze (`closure.json`: the entry, every
source with its SHA-256, the remappings and the closure's digest), a copy of exactly those files under
the closure's root, and solc's AST of every unit, which a 2.4 `solc_ast` document carries
(`SolcAstDoc.closure`). `load` checks the listing and the files, `join` makes the units one
`SourceUnit` the front end translates (`translate`): every unit's declarations, imported units first,
the import directives dropped and identical pragmas kept once.

The join has the closure's meaning exactly when every name resolves to the same declaration in both,
so it refuses, with the reference's messages:
* an import with an alias (`import "x" as X`, `import * as X from "x"`, `import {A as B} from "x"`),
  whose names exist only in the importer;
* two top-level declarations of the closure with one name, which the join would make one scope;
* a file-level using-for that is not global, which applies to its own file only;
* a pragma other than `pragma solidity` that not every unit has alike;
* an import that names no unit, a unit the listing does not name (solc read a source outside the
  closure), a listed source solc did not read, and a source the listing names twice or that does not
  match its SHA-256.
The certified contract must be one the entry declares (`Joined.select`).

Every record the join reads is decoded once into a structure with a derived `FromJson`: the
`solc_ast` document (`SolcAstDoc`, read through the schema's reader, which checks its digest, its
version and its whole form first, so the listing has exactly its fields, each of its type), solc's
units (`ClosureUnit`), each unit's children (`UnitNodes`, `Child`, `PragmaNode`) and the entry's
head (`UnitMeta`). The joined unit stays the JSON the translation reads (`Ast.lean` decodes it).
-/

namespace Certify.Frontend.Closure

open Lean

/-! ## The listing -/

/-- A source of the closure: its path under the closure's root and the SHA-256 of its bytes. -/
structure Source where
  path : String
  sha256 : String
  deriving FromJson, Repr, Inhabited, BEq

/-- An import remapping: in files under `context` (empty for all), an import starting with
`prefix` resolves under `path`. -/
structure Remapping where
  context : String
  «prefix» : String
  path : String
  deriving FromJson, Repr, Inhabited, BEq

/-- `closure.json`: the entry, every source, the remappings and the closure's digest. -/
structure Listing where
  entry : String
  sources : Array Source
  remappings : Array Remapping
  source_closure_sha256 : String
  deriving FromJson, Repr, Inhabited

/-- A refusal of the closure's input, with the reference's `--closure: `prefix. -/
def input (msg : String) : M α := refuse "input" ("--closure: " ++ msg)

/-- A refusal of the join. -/
def joinFail (msg : String) : M α := refuse "closure" ("--closure: " ++ msg)

/-- Python's `repr` of a list of strings. -/
def pyList (xs : List String) : String := "[" ++ ", ".intercalate (xs.map J.pyReprStr) ++ "]"

/-- Strings in Python's `sorted` order (code points, which is UTF-8 byte order). -/
def sortStrings (xs : List String) : List String := (xs.toArray.qsort (· < ·)).toList

/-- Python's `re.fullmatch(r"[0-9a-f]{64}", s)`. -/
def isSha256 (s : String) : Bool :=
  s.length == 64 && s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- A path inside the closure: not absolute, no backslash, no empty, `.` or `..` component. -/
def plainPath (p : String) : Bool :=
  !p.startsWith "/" && !p.contains '\\' && (p.splitOn "/").all fun s => s != "" && s != "." && s != ".."

/-- The listing, checked as the reference's `Closure.parse` checks it, in its order, past the
shape the schema's form checks (exactly its fields, each of its type, every digest a SHA-256). -/
def checkListing (l : Listing) : M Unit := do
  unless isSha256 l.source_closure_sha256 do input "source_closure_sha256 is not a lowercase SHA-256"
  let paths := l.sources.toList.map (·.path)
  if paths.isEmpty || paths.eraseDups.length != paths.length then
    input "closure.json lists no source, or a source twice"
  for s in l.sources do
    unless isSha256 s.sha256 do input s!"{s.path}: {J.pyReprStr s.sha256} is not a lowercase SHA-256"
    unless plainPath s.path do input s!"{J.pyReprStr s.path} is not a relative path inside the closure"
  unless paths.contains l.entry do input s!"the entry {J.pyReprStr l.entry} is not a source of the closure"

/-! ## The closure's digest -/

/-- The 32 bytes of a lowercase hex SHA-256. -/
def shaBytes (s : String) : ByteArray :=
  let v (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  let cs := s.toList.toArray
  (List.range (cs.size / 2)).foldl (fun b i => b.push (v cs[2 * i]! * 16 + v cs[2 * i + 1]!).toUInt8) .empty

/-- `n` as 8 big-endian bytes. -/
def u64 (n : Nat) : ByteArray :=
  [56, 48, 40, 32, 24, 16, 8, 0].foldl (fun b s => b.push (n >>> s).toUInt8) .empty

/-- A length-prefixed field: its byte length (`u64`) and its bytes. -/
def lenField (s : String) : ByteArray := u64 s.utf8ByteSize ++ s.toUTF8

/-- The closure's digest (solar-certify's `manifest::closure_sha256`): the bytes
`solar-certify closure 2` and a zero byte; the number of sources (`u64`); each source, sorted by
path, as its path (`lenField`) and the 32 bytes of its digest; the number of remappings; each
remapping, in order, as its context, prefix and path (`lenField` each). The listing names no path
twice (`checkListing`). -/
def closureSha256 (l : Listing) : String :=
  let sorted := l.sources.qsort (·.path < ·.path)
  let srcs := sorted.foldl (fun b s => b ++ lenField s.path ++ shaBytes s.sha256) (u64 sorted.size)
  let rems := l.remappings.foldl (fun b r => b ++ lenField r.context ++ lenField r.prefix ++ lenField r.path)
    (u64 l.remappings.size)
  Certify.Sha256.hexDigest ("solar-certify closure 2".toUTF8.push 0 ++ srcs ++ rems)

/-! ## solc's units -/

/-- One unit of solc's output: its path (the output's key), solc's source index and its AST. -/
structure ClosureUnit where
  path : String
  source_id : Nat
  ast : Json
  deriving FromJson, Inhabited

/-- What the join reads of a unit's AST: its id (what imports name) and its children. -/
structure UnitNodes where
  nodes : Option (Array Json) := none
  deriving FromJson

/-- A unit's id. -/
structure UnitId where
  id : Option Int := none
  deriving FromJson

/-- The entry unit's fields the joined unit keeps. -/
structure UnitMeta where
  id : Option Json := none
  src : Option Json := none
  license : Option Json := none
  deriving FromJson

/-- The foreign side of an import's symbol alias. -/
structure Foreign where
  name : Option String := none
  deriving FromJson, Inhabited

/-- An import's symbol alias: the foreign name and the local one, if any. -/
structure SymbolAlias where
  foreign : Option Foreign := none
  «local» : Option String := none
  deriving FromJson, Inhabited

/-- A child of a unit, as the join reads it: its kind, name and id, whether a using-for is
global, and an import's file, unit, unit alias and symbol aliases. -/
structure Child where
  nodeType : Option String := none
  name : Option String := none
  id : Option Int := none
  «global» : Option Bool := none
  file : Option String := none
  sourceUnit : Option Int := none
  unitAlias : Option String := none
  symbolAliases : Option (Array SymbolAlias) := none
  deriving FromJson, Inhabited

/-- A pragma directive's literals, such as `["abicoder", "v1"]`. -/
structure PragmaNode where
  literals : Array String
  deriving FromJson

/-- A child of a unit, decoded once: the node, its record, and its pragma's literals. -/
structure UnitItem where
  node : Json
  child : Child
  pragma : Option (List String)
  deriving Inhabited

def UnitItem.kind (i : UnitItem) : String := i.child.nodeType.getD ""
def UnitItem.isImport (i : UnitItem) : Bool := i.kind == "ImportDirective"
/-- The name, as the reference reads it: a nonempty string, else none. -/
def UnitItem.name? (i : UnitItem) : Option String := i.child.name.filter (!·.isEmpty)

/-- The kinds of a top-level declaration. -/
def topLevelDeclarations : List String :=
  ["ContractDefinition", "FunctionDefinition", "VariableDeclaration", "EventDefinition",
   "ErrorDefinition", "StructDefinition", "EnumDefinition", "UserDefinedValueTypeDefinition"]

/-- A child of `path`'s unit, decoded once. -/
def parseItem (path : String) (node : Json) : M UnitItem := do
  let .obj _ := node | joinFail s!"{path}: a child of the source unit that is not a node"
  let child ← match (fromJson? node : Except String Child) with
    | .ok c => pure c
    | .error e => input s!"{path}: a child of the source unit is not a solc AST node: {e}"
  let pragma ← if child.nodeType == some "PragmaDirective" then
      match (fromJson? node : Except String PragmaNode) with
      | .ok p => if p.literals.isEmpty then joinFail s!"{path}: a pragma without literals" else pure (some p.literals.toList)
      | .error _ => joinFail s!"{path}: a pragma without literals"
    else pure none
  return { node, child, pragma }

/-- The closure joined: one `SourceUnit` AST, and the contracts the entry itself declares (the only
ones a run of the closure may certify). -/
structure Joined where
  ast : Json
  entryContracts : List String

/-- Refuses a contract the entry does not declare. -/
def Joined.select (j : Joined) (contract entry : String) : M Unit :=
  unless j.entryContracts.contains contract do
    refuse "contract" s!"--closure: {J.pyReprStr contract} is not a contract the entry {entry} declares"

/-- The units, imported ones first: depth-first from each unit in path order, each unit's imports in
path order, each unit once (inside an import cycle, the path order decides). The depth is at most
the number of units, which `fuel` starts at. -/
def visit (deps : List (String × List String)) : Nat → String → List String × Array String →
    M (List String × Array String)
  | 0, _, _ => outOfFuel
  | fuel + 1, p, (seen, order) => do
    if seen.contains p then return (seen, order)
    let (seen, order) ← (sortStrings ((List.lookup p deps).getD [])).foldlM
      (fun st d => visit deps fuel d st) (p :: seen, order)
    return (seen, order.push p)

/-- The literals of a unit's file-local pragmas (all but `pragma solidity`), each once. -/
def fileLocal (items : List UnitItem) : List (List String) :=
  (items.filterMap fun i => i.pragma.filter (·.head? != some "solidity")).eraseDups

/-- The closure's units as one `SourceUnit` AST, imported units first (the reference's `join`, check
for check in its order). `units` is solc's output, every source it read. -/
def join (l : Listing) (units : Array ClosureUnit) : M Joined := do
  let listed := l.sources.toList.map (·.path)
  let read := units.toList.map (·.path)
  if read.eraseDups.length != read.length then
    input s!"solc's output names a source twice: {pyList read}"
  let diff := (read.filter (!listed.contains ·)) ++ (listed.filter (!read.contains ·))
  unless diff.isEmpty do
    joinFail s!"solc read other sources than the closure lists: {pyList (sortStrings diff)}"
  -- The units in the listing's order, as the reference's dict of them.
  let us : List ClosureUnit := listed.filterMap fun p => units.find? (·.path == p)
  for u in us do
    let .obj _ := u.ast | joinFail s!"solc output for {J.pyReprStr u.path} has no index and AST"
  let mut items : List (String × List UnitItem) := []
  for u in us do
    let some nodes := ((fromJson? u.ast : Except String UnitNodes).toOption.bind (·.nodes))
      | joinFail s!"{u.path}: the source unit has no list of nodes"
    items := items ++ [(u.path, ← nodes.toList.mapM (parseItem u.path))]
  let ids : List (Option Int × String) := us.map fun u =>
    (((fromJson? u.ast : Except String UnitId).toOption.bind (·.id)), u.path)
  let mut deps : List (String × List String) := []
  for (path, its) in items do
    let mut ds := []
    for i in its.filter (·.isImport) do
      let c := i.child
      let file := c.file.getD ""
      let ua := c.unitAlias.getD ""
      unless ua.isEmpty do
        joinFail s!"{path}: import {J.pyReprStr file} as {ua}: an aliased unit is not joined"
      for a in c.symbolAliases.getD #[] do
        let foreign := a.foreign.bind (·.name)
        if let some loc := a.local then
          if !loc.isEmpty && some loc != foreign then
            joinFail s!"{path}: import \{{foreign.getD "None"} as {loc}}: an aliased name is not joined"
      let some target := (ids.find? fun (id, _) => id.isSome && id == c.sourceUnit).map (·.2)
        | joinFail s!"{path}: import {J.pyReprStr file} resolves to no listed source"
      ds := ds ++ [target]
    deps := deps ++ [(path, ds)]
  let (_, order) ← (sortStrings listed).foldlM (fun st p => visit deps (listed.length + 1) p st) ([], #[])
  let order := order.toList
  let itemsOf (p : String) : List UnitItem := (List.lookup p items).getD []
  let some first := order.head? | input "closure.json lists no source, or a source twice"
  let firstLocal := fileLocal (itemsOf first)
  for path in order.drop 1 do
    let here := fileLocal (itemsOf path)
    let symm := (here.filter (!firstLocal.contains ·)) ++ (firstLocal.filter (!here.contains ·))
    if let some d := (sortStrings (symm.map (" ".intercalate ·))).head? then
      joinFail s!"{path} and {first} differ in the file-local pragma {J.pyReprStr d}, which the join would apply to every file"
  let mut seen : List (String × String × Option Int) := []
  let mut nodes : Array Json := #[]
  let mut pragmas : List (List String) := []
  for path in order do
    for i in itemsOf path do
      if i.isImport then continue
      if let some p := i.pragma then
        if pragmas.contains p then continue
        pragmas := pragmas ++ [p]
      if i.kind == "UsingForDirective" && i.child.global != some true then
        joinFail s!"{path}: a file-level using-for that is not global applies to its own file only"
      if topLevelDeclarations.contains i.kind then
        let some name := i.name? | joinFail s!"{path}: a top-level {i.kind} without a name"
        if let some (_, p0, id0) := seen.find? (·.1 == name) then
          if id0 != i.child.id then
            joinFail s!"two top-level declarations are named {J.pyReprStr name} ({p0}, {path})"
        seen := (name, path, i.child.id) :: seen.filter (·.1 != name)
      nodes := nodes.push i.node
  let some entry := us.find? (·.path == l.entry) | input s!"the entry {J.pyReprStr l.entry} is not a source of the closure"
  let m : UnitMeta := (fromJson? entry.ast).toOption.getD {}
  let declared := (itemsOf l.entry).filterMap fun i =>
    if i.kind == "ContractDefinition" then i.name? else none
  return {
    ast := Json.mkObj [("nodeType", "SourceUnit"), ("id", m.id.getD .null), ("absolutePath", l.entry),
      ("src", m.src.getD "0:0:0"), ("license", m.license.getD .null), ("exportedSymbols", Json.mkObj []),
      ("nodes", .arr nodes)]
    entryContracts := declared }

/-- The closure's identity in the source module: its digest, and each source with its SHA-256,
sorted by path (`importedClosureSha256`, `importedClosureSources`). -/
def identity (l : Listing) : String × List (String × String) :=
  (l.source_closure_sha256, ((l.sources.qsort (·.path < ·.path)).toList.map fun s => (s.path, s.sha256)))

/-! ## The document -/

/-- The solc that wrote an AST. -/
structure SolcPin where
  version : String
  sha256 : String
  deriving FromJson, Inhabited

/-- A closure run's part of the `solc_ast` document (`source::SolcClosure`): where the frozen files
are (relative to the document's directory), the listing (`closure.json`'s body) and every unit solc
read. -/
structure SolcClosure where
  root : String
  listing : Listing
  units : Array ClosureUnit
  deriving FromJson, Inhabited

/-- The `solc_ast` document's body (`source::SolcAst`): the source, the solc that wrote the AST, the
entry's AST, and the closure (`null` in a run of one file). -/
structure SolcAstDoc where
  source : Schema.SourceFile
  solc : SolcPin
  ast : Json
  closure : Option SolcClosure
  deriving FromJson, Inhabited

/-- A closure read and checked: its listing, solc's units, and the joined unit. -/
structure Loaded where
  listing : Listing
  joined : Joined

/-- Checks every listed file under `root`: a regular file (not a link) with the listed SHA-256. -/
def checkFiles (root : System.FilePath) (l : Listing) : IO (Except Refusal Unit) := do
  for s in l.sources do
    let file := root / s.path
    let isFile ← match ← file.symlinkMetadata.toBaseIO with
      | .ok m => pure (m.type == .file)
      | .error _ => pure false
    unless isFile do return input s!"{s.path} is missing or a symlink"
    let bytes ← IO.FS.readBinFile file
    unless Certify.Sha256.hexDigest bytes == s.sha256 do return input s!"{s.path} does not match its SHA-256"
  return .ok ()

/-- Reads a closure: the listing (`checkListing`), the files under `root` (`checkFiles`), the
listing's digest (`closureSha256`), and the joined units (`join`). -/
def load (root : System.FilePath) (c : SolcClosure) : IO (Except Refusal Loaded) := do
  let l := c.listing
  match checkListing l with
  | .error r => return .error r
  | .ok () =>
    if let .error r ← checkFiles root l then return .error r
    let d := closureSha256 l
    unless d == l.source_closure_sha256 do
      return input s!"source_closure_sha256 {l.source_closure_sha256} is not {d}, the digest of the listed sources and remappings"
    let ids := c.units.toList.map (·.source_id)
    unless (ids.zip (ids.drop 1)).all fun (a, b) => a < b do
      return input "solc's units are not in its source order"
    return (join l c.units).map fun j => { listing := l, joined := j }

/-- The translation of a closure: the joined unit's (`translate`), the request's contract among the
entry's own, with the closure's identity. -/
def translateClosure (loaded : Loaded) (contract ns : String) (omitted : List String := []) : M Translation := do
  loaded.joined.select contract loaded.listing.entry
  let ast := loaded.joined.ast
  let t ← translate ast.compress.utf8ByteSize loaded.listing.entry ast contract ns omitted
  return { t with closure := some (identity loaded.listing) }

/-- The solc the front end reads the AST of: solidity-lean's pin (`scripts/refinement/gen.sh`). -/
def pinnedSolc : String × String :=
  ("0.8.35", "fa8ac9a32d301ad023a36ee5a29f8e291fe3200c60244e43c142539e82a617f4")

/-- Refuses a `solc_ast` document that does not say the pinned solc wrote it. The version and
SHA-256 compared are the document's own record of its solc, not a check of a binary: Lean runs no
solc, so they authenticate nothing on their own. A document is the pinned solc's AST of its source
only as the request that names it by its SHA-256 says (the driver's record of its solc run), so
every reader takes it through the request (`CertifyRequest.document?`), never from a path of its
own. -/
def checkPin (d : SolcAstDoc) : M Unit :=
  unless d.solc.version == pinnedSolc.1 && d.solc.sha256 == pinnedSolc.2 do
    refuse "solc" s!"the AST was written by solc {(Json.str d.solc.version).compress} ({(Json.str d.solc.sha256).compress}), not the pinned {pinnedSolc.1} ({pinnedSolc.2})"

/-- The document's own entry agrees with its closure: its AST is the entry unit's, its source's
SHA-256 the entry's listed one. -/
def checkEntry (d : SolcAstDoc) (c : SolcClosure) (l : Listing) : M Unit := do
  let some u := c.units.find? (·.path == l.entry) | input s!"the entry {J.pyReprStr l.entry} is not a source of the closure"
  unless u.ast == d.ast do input s!"the solc_ast document's ast is not the entry {l.entry}'s unit"
  unless l.sources.any (fun s => s.path == l.entry && s.sha256 == d.source.sha256) do
    input s!"the solc_ast document's source {d.source.path} ({d.source.sha256}) is not the entry {l.entry} the closure lists"

/-- The translation of a closure run's `solc_ast` document `d` whose closure is `c`, its frozen
files under `dir` / `c.root`: the pin, the listing and the files (`load`), the document's entry
(`checkEntry`), the join and the translation (`translateClosure`). -/
def translateDoc (dir : System.FilePath) (d : SolcAstDoc) (c : SolcClosure) (contract ns : String)
    (omitted : List String := []) : IO (Except Refusal Translation) := do
  if let .error r := checkPin d then return .error r
  match ← load (dir / c.root) c with
  | .error r => return .error r
  | .ok loaded => return do
    checkEntry d c loaded.listing
    translateClosure loaded contract ns omitted

end Certify.Frontend.Closure
