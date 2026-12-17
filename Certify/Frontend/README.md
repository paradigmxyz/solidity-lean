# Certify/Frontend: the source front end

The source trust boundary of a certification: solc's analyzed AST of a Solidity source unit in,
SolidCore's syntax of it (`SolidCore.Solidity.SourceUnit`) out. The source model a certified
theorem speaks about is SolidCore's type checker's contract of that syntax, so this translation is
trusted. It decides only which SolidCore syntax a solc AST denotes; whether the result is a
well-typed program is the type checker's call (`importedContractAccepted`).

It is the Lean port of solidity-lean's `scripts/solc_ast_to_lean_source.py` (and replaces its
`harness_cache.py`, solar's `tools/certify/source_bind.sh` and the AST step of `rec_source.py`).
On solc's own output it translates each AST the reference accepts to the same terms, and refuses
with the reference's messages, except where the reference reads an AST wrongly; there it refuses:

- An identifier spelled as one of solc's builtins that SolidCore reads by name (`assert`,
  `require`, `abi`, `msg`, …, `Translate.builtinNames`) must reference the builtin (solc's
  negative declaration ids). One bound to a declaration of the source, such as a contract's own
  `function assert(bool)` or a parameter named `abi`, is refused. `abi.decode`'s type-list case
  applies only to the builtin `abi` (its declaration and the type `t_magic_abi`).
- A semantic field (a flag such as `stateVariable`, a kind, an operator, a visibility) must be
  there and of its type, and a boolean field takes only `true` and `false`. A missing field reads
  as `null`, never as a default.
- A semantic field only some nodes have must be there where the translation reads it: an event
  parameter's `indexed` and an address type name's `stateMutability` (which makes it payable).
  solc 0.8.35 leaves `stateMutability` out of three address type names: a mapping's key type, an
  `ElementaryTypeNameExpression`'s type name (`address(0)`) and the element type of an array type
  a local declaration names (`address[] memory xs`). There, and only there, an absent one reads as
  non-payable; the caller names the site (`Translate.TypeSite`). Everywhere else (state variables,
  parameters, returns, struct members, a local's own type, a mapping's value type, a `new`
  expression's type) it must be there. Its value is `payable` or `nonpayable` at every site.
- Inline assembly is classified field by field (below), not skipped. A Solidity reference
  must match a unique occurrence and declaration; an offset, an unconsumed reference or
  a narrow local whose stack word can have dirty upper bits is refused.
- A field's presence is classified on its own: a field nobody classified is refused even when it
  holds no leaf for the reference's walk to see (`[]`, `{}`, or only non-node objects).

## Files

| File | What it is |
| --- | --- |
| `Json.lean` | The `Refusal` record, the fuel's refusal, Python's `repr` of a string for messages, and what the guard reads of a node by name (`NodeTypeOf`, `IdOf`, derived records). |
| `Ast.lean` | solc's AST, typed: one record per node type deriving `FromJson` (`FunctionDefinitionJ`, `FunctionCallJ`, …) with the fields the translation reads; every record extends `HeadJ`, so `decode` reads every object once, through its record, into `Node`s (`Fields` per node type) and takes its head from that record. Also `collect` (functions and variables by id, over the decoded nodes), `omitFunctions`, and what `readAst` reads of solc's output. |
| `Guard.lean` | The coverage guard: every node type, child field and scalar field of the whole AST must be classified (the reference translator's tables), every field's presence too, whatever it holds (a classified field or the container of one), source scalars must be in their domains, and each inline assembly block has a separate closed vocabulary (`Tables.create2` or `Tables.inlineYul`). |
| `Yul.lean` | Turns solc's block into `Stmt.yul`, preserving control flow, reference indices, slots and builtin arities. SolidCore checks scratch initialization and the types. Not all blocks that typecheck can be proved by the symbolic evaluator. |
| `Translate.lean` | `translate : Nat → String → Json → String → String → List String → Except Refusal Translation`: the translation of the decoded nodes, one function per reference function, and `readAst` (a `SourceUnit`, `--standard-json` output or `--ast-compact-json` text). |
| `Reflect.lean` | The translation as `Expr`s, in exactly the form the elaborator gives the reference text (declared field types as type arguments, `OfNat` numerals at the field's type, `%[…]`'s `let` tree for lists of more than 32 elements). |
| `Command.lean` | `certify_source NS from "ast.json" contract "C" [omit ["C.f"]]`: a source module's whole body. |
| `Closure.lean` | A frozen import closure joined into one source unit: the Lean port of solidity-lean's `scripts/solc_closure.py` (`--closure`). Reads a 2.4 `solc_ast` document's `closure` through the schema's reader (`Certify.Schema`: digest, version and form checked, then decoded once into `SolcAstDoc`): the listing, `closure.json`'s body, and every unit solc read; re-checks each frozen file's SHA-256 and the closure's digest, orders the units by import, drops the import directives, keeps identical pragmas once, and refuses what the reference refuses with its messages. |
| `Part.lean` | `#certify source "<request>"`: the same from a `certify_request` and its digest-checked `solc_ast` document (pinned solc checked), bound to the request's source (the document's source SHA-256 is the request's, the request's source file holds bytes with it, and a closure lists its entry with it), with a `lean_report` that records the bound digests (`source_binding`). |
| `Check.lean` | `lake exe certify source`: translate an AST, or check a built module against it. |

## Shape of the translation

Every function is total and structurally recursive on a fuel argument that starts at the input's
byte length (a bound on its nesting depth): no `partial`, no tactics, no elaboration of text. The
translation reads decoded nodes (`Ast.lean`), never JSON; the children a function recurses into
are fields of the node at hand. Running out of fuel is a refusal (`depth`), never an acceptance.

The order of the passes:

1. `omitFunctions` drops the `--omit-function` functions from the JSON.
2. `decodeUnit` decodes the source unit's children once. Each object is read once, through its
   node type's record, which holds its head fields too; a record's node-valued fields are decoded in
   turn. A field of the wrong type is a
   refusal (`translate`, `malformed AST: …`), held until the guard has run.
3. From the decoded nodes, `collect` indexes functions and variables by id, and
   `create2Blocks` finds the ids of the inline assembly blocks of the create2 shape
   (`yulCreate2`) in the lists that hold them.
4. `Guard.check` walks the whole JSON. Every node outside a covered block is classified by the
   reference's tables. A create2 block uses `Tables.create2`; other inline assembly uses
   `Tables.inlineYul`. Neither allows metadata wildcards. An extra field or
   an unknown node anywhere in the block is refused like any other.
5. The decoding's refusal, if any; then the selected contract, the namespace, and each contract
   and source item in order, from the nodes decoded in step 2.

The guard classifies fields by their names and checks the values of the source scalars it has
domains for; it does not check the values of analysis and metadata fields. The records check the
type of every semantic scalar the translation reads. Some scalars stay `Scalar`, which decodes
from any value: a node's `name`, `id` and `referencedDeclaration`, a literal's text, and the
fields of solc's output that `readAst` reads. The translation checks each where it uses it, as
the reference does.

Each refusal is `{"stage":"frontend","class":K,"message":M}` with `M` the message and `K` one
of `input`, `solc`, `excluded-node`, `unimplemented-node`, `unclassified-child-field`,
`unclassified-scalar-field`, `unknown-scalar-value`, `unclassified-field`, `omit`, `contract`,
`namespace`,
`translate`, `depth`, and `closure` for a refused join.

## Outstanding typed-JSON debt

Every field the translation reads by name is read through a derived record, and
`Certify/Tests/Frontend/RawJson.lean` checks that no file here looks a JSON field up by name.
These still handle solc's JSON as JSON, and are debt to remove, not an approved exception:

- `Guard.check` walks the raw JSON object by object and field by field (`J.fields`), because it
  classifies the fields a record does not have; it reads a node's type and id through records
  (`NodeTypeOf`, `IdOf`).
- `omitFunctions` reads the AST through a record (`ItemJ`) but edits the JSON, replacing each
  contract's `nodes`, and hands JSON on to the decoder and the guard.
- The join (`Closure.lean`) copies JSON it does not read: each unit's AST (`ClosureUnit.ast`,
  `SolcAstDoc.ast`), each child of a unit (`UnitItem.node`) and the entry unit's head fields
  (`UnitMeta`), and builds the joined `SourceUnit` with `Json.mkObj`.
- `SourceOut.ast` passes a source's AST from `--standard-json` output to `translate` as it is.

The schema types solc's AST as a free-form value (`ast: Value`, form `any`), in a `solc_ast`
document and in each of its closure's `units`, so nothing before the front end checks it.

## The constants a source module defines

In namespace `NS` (`Certified.<name>.Src` for a run): `importedSourceName` (the source's path in
solc's input, the AST's `absolutePath`), `importedContractDecl<i>` for each contract of the source
unit in order, `importedContract`, `importedContracts`, `importedSourceUnit` and
`importedContractAccepted`. Their types and values are those of the module the reference
translator writes for the same AST, `Expr` for `Expr`; the one difference that cannot be removed
is the binder name of a long list's `let` (the elaborator's macro scope names the module), so the
check compares up to binder names and lists such constants under `binderNamesOnly`.

## A frozen import closure

A closure run's `solc_ast` document (version 2.4) carries `closure`: `root` (the directory of the
frozen files, relative to the document), `listing` (`closure.json`'s body: `entry`, `sources`
with their SHA-256, `remappings`, `source_closure_sha256`) and `units` (every source solc read,
each with its source index and AST). `Closure.translateDoc` checks the solc pin, the listing (the
reference's checks and messages), each file's SHA-256, the listing's digest (solar-certify's
`closure_sha256`), that the document's own AST and source are the entry's, then joins the units
(`Closure.join`: depth-first by import, each unit's imports in path order; refusals for an aliased
unit or name, two top-level declarations with one name, a non-global file-level using-for, units
differing in a file-local pragma, a unit without nodes, an import naming no unit, a unit the listing
does not name or a listed source solc did not read) and translates the result, with the request's
contract one the entry declares. The module then also defines `importedClosureSha256` and
`importedClosureSources` (sorted by path), as the reference's `lean_defs` does, and the source part
proves `importedClosureSha256_eq_request : importedClosureSha256 = "<request's source_closure_sha256>"`
by `rfl`, so a request whose digest is not the closure's fails to build. A plain run (no closure, no
digest in the request) is translated exactly as before.

## Checking a module against a source

    lake exe certify source --ast AST.json --contract C --namespace NS --module M [--ignore-source-name]
    lake exe certify source --closure SOLC_AST.json --contract C --namespace NS --module M

imports the built module `M` and checks that it defines exactly those constants in `NS`, each with
the type and value the translation of `AST.json` gives. This replaces `source_bind.sh`'s text
comparison (which regenerated the text with Python and diffed it). In a run driven by a request,
the module is `#certify source` itself, so there is nothing left to compare: the part reads the
`solc_ast` document the request names by its SHA-256, binds it to the request's source and its bytes,
checks the pinned solc, and Lean translates it.

## Tests

`Certify/Tests/Frontend/`: `Entry.lean` and `Closure.lean` (a whole source and a closure, through
both commands), `Builtins.lean` and `AbiDecode.lean` (builtin names bound to the source),
`SourceBind.lean` (the source part refuses another source's AST and a source file without the
request's bytes), `Fields.lean` (malformed semantic fields), `Context.lean` (the fields only some
nodes have), `Events.lean` (an event's or error's parameter list and its parameters' names,
malformed or empty),
`Create2.lean` (the covered block, and fields or nodes
added to it, empty ones included), `DecodeOnce.lean` (one decode per object) and `RawJson.lean` (no lookup by name). The fixtures are solc 0.8.35's ASTs of
`fixtures/sol/`, and edits of them.
