import Lean.Data.Json

/-!
# Document forms

A document read through JSON rather than a decoder of its own (a request's fields, the spec
export's terms) is first checked whole against its form here, as the schema's readers read it:
every object has exactly its fields (every field is required and always written), a constructor
without fields is its name, one with fields an object whose only key is its name, an `Option` is
`null` or the value, a pair a two-element array, an integer that can exceed 2^53 a canonical
decimal string, a word `0x` and lowercase hex without leading zeros, bytes lowercase hex, two
digits a byte, without `0x`, and a digest 64 lowercase hex digits. The forms mirror the schema's
types (`crates/certify-schema/src` in solar) field for field.
-/

namespace Certify.Schema

open Lean

/-- The form of a JSON value of the schema. -/
inductive Form where
  /-- A string. -/
  | str
  /-- An unsigned integer of `bits` bits (the schema's `u8`, `u16`, `u32` or `u64`), as a JSON
  number: Rust's reader refuses one that does not fit, and so does this check. -/
  | uint (bits : Nat)
  /-- A boolean. -/
  | bool
  /-- An integer that can exceed 2^53: a canonical decimal string. -/
  | int
  /-- A 256-bit word: `0x` and lowercase hex without leading zeros. -/
  | word
  /-- A SHA-256: 64 lowercase hex digits. -/
  | sha
  /-- Bytes (the schema's `Hex`): lowercase hex, two digits a byte, without `0x`; no bytes is the
  empty string. -/
  | hex
  /-- Any value (solc's AST): only its keys are checked, by `noDuplicateKeys`. -/
  | any
  /-- One of these strings. -/
  | enum (names : List String)
  /-- `null` or the value. -/
  | opt (f : Form)
  /-- An array of values. -/
  | arr (f : Form)
  /-- A two-element array. -/
  | pair (a b : Form)
  /-- An object with exactly these fields. -/
  | obj (fields : List (String × Form))
  /-- An object of any keys, each value of the form `f` (the schema's map, such as a request's
  `lean.budgets` by module name). -/
  | map (f : Form)
  /-- An externally tagged constructor: one without fields (`none`) is its name, one with fields
  an object whose only key is its name. -/
  | tagged (ctors : List (String × Option Form))
  /-- A named form of the definitions a check is given (for recursive types). -/
  | ref (name : String)
  deriving Inhabited

private def isLowerHex (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f')

private def short (j : Json) : String := (j.compress.take 80).toString

/-- Checks `j` against the form `f`; `defs` gives the forms `ref` names. -/
partial def Form.check (defs : List (String × Form)) (what : String) : Form → Json → Except String Unit
  | .str, .str _ => pure ()
  | .str, j => .error s!"{what}: expected a string, got {short j}"
  | .uint bits, j => match j.getNat? with
    | .ok n => if n < 2 ^ bits then pure () else .error s!"{what}: {n} does not fit in u{bits}"
    | .error _ => .error s!"{what}: expected a natural number, got {short j}"
  | .bool, .bool _ => pure ()
  | .bool, j => .error s!"{what}: expected a boolean, got {short j}"
  | .int, .str s =>
    match s.toInt? with
    | some i => if toString i == s then pure () else .error s!"{what}: integer {s.quote} is not canonical"
    | none => .error s!"{what}: {s.quote} is not a decimal integer"
  | .int, j => .error s!"{what}: expected a decimal string, got {short j}"
  | .word, .str s =>
    let ds := (s.drop 2).toString
    if s.startsWith "0x" && !ds.isEmpty && ds.length ≤ 64 && ds.all isLowerHex && (ds == "0" || ds.front != '0') then
      pure ()
    else .error s!"{what}: word {s.quote} is not 0x and lowercase hex without leading zeros"
  | .word, j => .error s!"{what}: expected a word string, got {short j}"
  | .sha, .str s =>
    if s.length == 64 && s.all isLowerHex then pure () else .error s!"{what}: {s.quote} is not a SHA-256"
  | .sha, j => .error s!"{what}: expected a SHA-256 string, got {short j}"
  | .hex, .str s =>
    if s.length % 2 == 0 && s.all isLowerHex then pure () else .error s!"{what}: {s.quote} is not lowercase hex bytes"
  | .hex, j => .error s!"{what}: expected a hex string, got {short j}"
  | .any, _ => pure ()
  | .enum ns, .str s => if ns.contains s then pure () else .error s!"{what}: unknown {s.quote}"
  | .enum _, j => .error s!"{what}: expected a name, got {short j}"
  | .opt _, .null => pure ()
  | .opt f, j => f.check defs what j
  | .arr f, .arr xs => do
    for h : i in [0:xs.size] do f.check defs s!"{what}[{i}]" xs[i]
  | .arr _, j => .error s!"{what}: expected an array, got {short j}"
  | .pair a b, .arr #[x, y] => do a.check defs s!"{what}.0" x; b.check defs s!"{what}.1" y
  | .pair _ _, j => .error s!"{what}: expected a pair, got {short j}"
  | .obj fs, j@(.obj kvs) => do
    for (k, _) in kvs.toArray do
      unless fs.any (·.1 == k) do .error s!"{what}: unknown field {k.quote}"
    for (k, f) in fs do
      match j.getObjVal? k with
      | .ok v => f.check defs s!"{what}.{k}" v
      | .error _ => .error s!"{what}: missing field {k.quote}"
  | .obj _, j => .error s!"{what}: expected an object, got {short j}"
  | .map f, .obj kvs => do
    for (k, v) in kvs.toArray do f.check defs s!"{what}.{k}" v
  | .map _, j => .error s!"{what}: expected an object, got {short j}"
  | .tagged cs, .str s =>
    match cs.find? (·.1 == s) with
    | some (_, none) => pure ()
    | some (_, some _) => .error s!"{what}: the constructor {s.quote} has fields"
    | none => .error s!"{what}: unknown constructor {s.quote}"
  | .tagged cs, j@(.obj kvs) =>
    match kvs.toArray with
    | #[(k, v)] =>
      match cs.find? (·.1 == k) with
      | some (_, some f) => f.check defs s!"{what}.{k}" v
      | some (_, none) => .error s!"{what}: the constructor {k.quote} has no fields, so it is written as its name"
      | none => .error s!"{what}: unknown constructor {k.quote}"
    | _ => .error s!"{what}: expected one constructor, got {short j}"
  | .tagged _, j => .error s!"{what}: expected a constructor, got {short j}"
  | .ref n, j => match defs.find? (·.1 == n) with
    | some (_, f) => f.check defs what j
    | none => .error s!"{what}: no form {n}"

namespace Form

/-- The schema's `u8`. -/
def u8 : Form := .uint 8
/-- The schema's `u16`. -/
def u16 : Form := .uint 16
/-- The schema's `u32`. -/
def u32 : Form := .uint 32
/-- The schema's `u64`. -/
def u64 : Form := .uint 64

/-! ## The forms of the documents read here (schema 2.4, 2.5's `asm_cert`, 2.6's `certify_request` and 2.7's `creation_code`) -/

/-- Every document kind of the schema through 2.6 (`lib.rs`'s `Kind`), in its order: what a request of 2.4 to
2.6 may name. -/
def kinds26 : List String := ["stage", "stage_manifest", "schedule", "interface", "spec_export", "loop_heads",
  "source_facts", "pins", "asm_cert", "lean_report", "replay_receipt", "admission", "verdict", "record",
  "run_manifest", "certify_request", "solc_ast", "binding_inventory", "binding_report", "loop_fuel",
  "loop_candidate", "backend_output", "loop_leaves", "spec_application", "source_differential"]

/-- Every document kind of the schema (`lib.rs`'s `Kind`), in its order: an envelope's `kind` and a
request's document reference name one of them. 2.7 adds `creation_code`. -/
def kinds : List String := kinds26 ++ ["creation_code"]

/-- The `creation_code` document's body (2.7, `creation::CreationCode`): the contract, its creation code
without constructor arguments, that code's SHA-256, and the ABI-encoded constructor arguments
appended at deployment (`""` when none). Every field required, no other. -/
def creationCode : Form :=
  .obj [("args_hex", .hex), ("contract", .str), ("init_hex", .hex), ("init_sha256", .sha)]

/-- `manifest::SourceFile`. -/
def sourceFile : Form := .obj [("path", .str), ("sha256", .sha)]

/-- `interface::Span`. -/
def span : Form :=
  (.obj [("column", .u32), ("end", .u32), ("file", .str), ("line", .u32), ("start", .u32)])

/-- `manifest::Remapping`. -/
def remapping : Form :=
  (.obj [("context", .str), ("path", .str), ("prefix", .str)])

/-- `spec::SpecClosure`: the files an export read and the remappings it resolved imports with. -/
def specClosure : Form :=
  (.obj [("remappings", (.arr remapping)), ("source_closure_sha256", .sha),
    ("sources", (.arr sourceFile))])

/-- `interface::Tag`. -/
def tag : Form :=
  (.obj [("span", span), ("tag", .str), ("text", .str)])

/-- `interface::WordType`. -/
def wordType : Form :=
  (.tagged [("bool", none), ("uint", some (.obj [("bits", .u16)])),
    ("int", some (.obj [("bits", .u16)])), ("enum", some (.obj [("count", .u16)])),
    ("fixedBytes", some (.obj [("bytes", .u8)]))])

/-- `interface::Param`. -/
def param : Form :=
  (.obj [("abi_type", .str), ("name", .str), ("words", (.opt (.arr wordType)))])

/-- `interface::Mutability`. -/
def mutability : Form :=
  (.enum ["pure", "view", "nonpayable", "payable"])

/-- `source::Bound`. -/
def bound : Form :=
  (.tagged [("literal", some .int), ("arg", some .u32), ("slot", some .int), ("other", some .str)])

/-- `loops::HeadTerm`. -/
def headTerm : Form :=
  (.tagged [("ssa", some .str), ("term", some .str)])

/-- `manifest::Slot`. -/
def slot : Form :=
  (.tagged [("ret", none), ("junk", none), ("value", some .u32)])

/-- `cert::FuelNumbers`. -/
def fuelNumbers : Form :=
  (.obj [("body", .int), ("entry", .int), ("exit", .int), ("exit_gas", .int), ("fuel", .int),
    ("gas", (.opt .int)), ("header", .u32), ("iterations", (.opt .int)),
    ("limit", (.tagged [("literal", some .int), ("arg", some .u32), ("slot", some .int)])),
    ("max_item_cost", .int), ("max_iterations", .int), ("memory", .int), ("per_iteration_gas", .int)])

/-- The words, formulas, output bytes, trees and leaves of `invariant.rs`, by name. -/
def invariantDefs : List (String × Form) := [
  ("WExpr", (.tagged [("caller", none), ("lit", some (.obj [("n", .int)])), ("arg", some (.obj [("i", .u32)])),
      ("init", some (.obj [("slot", .int)])),
      ("un", some (.obj [("a", (.ref "WExpr")), ("op", (.enum ["iszero", "not"]))])),
      ("bin", some (.obj [("a", (.ref "WExpr")), ("b", (.ref "WExpr")),
        ("op", (.enum ["add", "sub", "mul", "div", "lt", "gt", "eq", "and", "or", "xor", "shl", "shr", "byte",
          "mod"]))])),
      ("sinit", some (.obj [("k", (.ref "WExpr"))])),
      ("sel", some (.obj [("a", (.ref "WExpr")), ("b", (.ref "WExpr")), ("c", (.ref "WExpr"))])),
      ("hash", some (.obj [("a", (.ref "WExpr")), ("b", (.ref "WExpr"))]))])),
  ("F", (.tagged [("fact", some (.obj [("b", .bool), ("e", (.ref "WExpr"))])),
      ("le", some (.obj [("a", (.ref "WExpr")), ("b", (.ref "WExpr"))])),
      ("lt", some (.obj [("a", (.ref "WExpr")), ("b", (.ref "WExpr"))])),
      ("eq", some (.obj [("a", (.ref "WExpr")), ("b", (.ref "WExpr"))])),
      ("lin", some (.obj [("a", (.ref "WExpr")), ("b", (.ref "WExpr")), ("c", (.ref "WExpr")), ("d", (.ref "WExpr"))])),
      ("or", some (.obj [("f", (.ref "F")), ("g", (.ref "F"))])), ("not", some (.obj [("f", (.ref "F"))]))])),
  ("Tree", (.tagged [
      ("halt", some (.obj [("logs", .u32), ("ok", .bool),
        ("out", (.arr (.tagged [("lit", some (.obj [("b", .u8)])),
          ("byteOf", some (.obj [("e", (.ref "WExpr")), ("i", .u32)]))]))),
        ("writes", (.arr (.pair (.ref "WExpr") (.ref "WExpr"))))])),
      ("ite", some (.obj [("c", (.ref "WExpr")), ("e", (.ref "Tree")), ("t", (.ref "Tree"))]))])),
  ("Fact", (.obj [("b", .bool), ("e", (.ref "WExpr"))])),
  ("Leaf", (.obj [("facts", (.arr (.ref "Fact"))),
      ("out", (.tagged [("exit", some (.obj [("tree", (.ref "Tree"))])),
        ("back", some (.obj [("words", (.arr (.ref "WExpr")))]))]))])),
  ("Invariant", (.obj [("conjuncts", (.arr (.ref "F"))), ("measure", (.ref "WExpr"))]))]

/-- The `interface` document's body (`interface::Interface`). -/
def interface : Form :=
  (.obj [("concrete", .bool),
    ("constructor", (.opt (.obj [("inputs", (.arr param)), ("natspec", (.arr tag)), ("payable", .bool)]))),
    ("contract", .str), ("events", (.arr (.obj [("signature", .str), ("topic", (.opt .word))]))),
    ("fallback", (.opt mutability)),
    ("functions", (.arr (.obj [("declared_in", .str), ("inputs", (.arr param)), ("kind", (.enum ["function", "getter"])),
      ("mutability", mutability), ("name", .str), ("natspec", (.arr tag)), ("outputs", (.arr param)),
      ("selector", .u32), ("signature", .str), ("span", span)]))),
    ("immutables", (.arr (.obj [("abi_type", .str), ("id", .u32), ("name", .str)]))),
    ("linearization", (.arr .str)), ("natspec", (.arr tag)), ("receive", .bool),
    ("storage", (.arr (.obj [("declared_in", .str), ("name", .str), ("offset", .u32), ("slot", .int), ("type", .str)])))])

/-- The `source_facts` document's body (`source::SourceFacts`). -/
def sourceFacts : Form :=
  (.obj [("contract", .str),
    ("features", (.arr (.obj [("creation_only", .bool), ("detail", .str), ("feature", .str), ("span", span)]))),
    ("loops", (.arr (.obj [("body", (.arr .str)),
      ("counter", (.opt (.obj [("bits", .u16), ("checked", .bool), ("cmp", (.enum ["lt", "le", "ne", "gt", "ge"])),
        ("init", bound), ("limit", bound), ("step", (.enum ["increment", "decrement"])), ("var", .str)]))),
      ("creation_only", .bool), ("depth", .u32),
      ("exits", (.arr (.obj [("kind", (.enum ["break", "continue", "return", "revert", "require", "assert"])),
        ("span", span)]))),
      ("function", .str), ("invariants", (.arr .str)), ("kind", (.enum ["for", "while", "doWhile"])),
      ("parent", (.opt .u32)), ("span", span), ("trip_count", (.opt .int))]))),
    ("recursion", (.arr (.obj [("decreases", (.opt .str)), ("functions", (.arr .str)), ("span", span)])))])

/-- The `loop_heads` document's body (`loops::LoopHeads`). -/
def loopHeads : Form :=
  (.obj [("closure", (.opt specClosure)), ("compiler", .str), ("exporter_sha256", (.opt .sha)),
    ("functions", (.arr (.obj [("failures", (.arr .str)), ("function", .str),
      ("loops", (.arr (.obj [("occurrence", .u32), ("span", span),
        ("vars", (.arr (.obj [("entry", headTerm), ("entry_length", (.opt headTerm)), ("havocked", .bool),
          ("head", headTerm), ("head_length", (.opt headTerm)),
          ("kind", (.enum ["storage", "transient", "ghost", "model", "param", "return", "local"])),
          ("name", .str), ("offset", (.opt .u32)), ("slot", (.opt .int)), ("sort", .str),
          ("type", (.opt .str))])))]))),
      ("status", .str)]))),
    ("options", (.obj [("dry_run", .bool), ("infer", .bool), ("infer_absint", .bool),
      ("infer_bound_measures", .bool), ("only", (.opt .str)), ("strict", .bool)])),
    ("source", sourceFile)])

/-- The `solc_ast` document's body (`source::SolcAst`): the AST itself is solc's, any value. -/
def solcAst : Form :=
  (.obj [("ast", .any),
    ("closure", (.opt (.obj [
      ("listing", (.obj [("entry", .str), ("remappings", (.arr remapping)), ("source_closure_sha256", .sha),
        ("sources", (.arr sourceFile))])),
      ("root", .str), ("units", (.arr (.obj [("ast", .any), ("path", .str), ("source_id", .u64)])))]))),
    ("solc", (.obj [("sha256", .sha), ("version", .str)])), ("source", sourceFile)])

/-- The `stage_manifest` document's body (`manifest::StageManifest`). -/
def stageManifest : Form :=
  (.obj [("arguments", (.arr .str)),
    ("bytecode", (.obj [("code_end", .u64), ("hex", .hex), ("sha256", .sha)])),
    ("compiler", (.obj [("binary_sha256", .sha), ("commit", (.opt .str)), ("profile", .str), ("tree_clean", .bool),
      ("version", .str)])),
    ("contract", .str), ("data", (.arr (.obj [("key", .str), ("offset", .u64), ("size", .u64)]))),
    ("evm_version", .str),
    ("immutables", (.arr (.obj [("bytes", .u32), ("id", .u32), ("start", .u64)]))),
    ("namespace", .str), ("optimization", .str), ("remappings", (.arr remapping)),
    ("source_closure_sha256", (.opt .sha)), ("sources", (.arr sourceFile)),
    ("stages", (.arr (.obj [("definition", .str), ("file", .str), ("index", .u32),
      ("kind", (.enum ["mir", "sched", "evm"])), ("pass", .str), ("pass_run", .u32),
      ("previous", (.opt .str)), ("sha256", .sha)])))])

/-- The `schedule` document's body (`manifest::Schedule`). -/
def schedule : Form :=
  (.obj [("contract", .str),
    ("functions", (.arr (.obj [
      ("blocks", (.arr (.obj [("block", .u32), ("continues", (.opt .u32)), ("floating", .bool), ("layout", (.arr slot)),
        ("start", (.opt (.pair .u32 .u32)))]))),
      ("calls", (.arr (.obj [("below", (.arr slot)), ("block", .u32), ("return", (.opt .u32))]))),
      ("entry", (.opt .u32)), ("function", .u32), ("rebuilt", .bool), ("returns", .bool),
      ("unsupported", (.opt .str))])))])

/-- The `backend_output` document's body (`request::BackendOutput`). -/
def backendOutput : Form :=
  (.obj [("fork", .str), ("modules", (.arr (.obj [("name", .str), ("path", .str), ("sha256", .sha)])))])

/-- The routes of `cert::AsmRoute`, as the schema writes them: 2.5 adds the last three. -/
def asmRoutes : List String :=
  ["loop", "known", "contexts", "recursive", "runContexts", "knownContexts", "boundedMemory"]

/-- The routes schema 2.5 adds, which an `asm_cert` of 2.0 to 2.4 may not name. -/
def asmRoutes25 : List String := ["runContexts", "knownContexts", "boundedMemory"]

/-- `cert::MemFuel` (2.5): the block fuel of one call, `entry + words(len) * body + exit`. -/
def memFuel : Form := .obj [("body", .int), ("entry", .int), ("exit", .int)]

/-- `cert::MemBound` (2.5), field for field: the integers decimal strings, the blocks `u32`
numbers, and the decode `cert::LengthDecode`, whose one constructor is `solidityBytes`. -/
def memBound : Form :=
  .obj [("base", .int), ("blocks", .arr .u32), ("decode", .enum ["solidityBytes"]), ("fuel", memFuel),
    ("per_word", .int), ("slots", .arr .int)]

/-- The fields of `cert::v2_4::AsmCert`, the `asm_cert` of 2.0 to 2.4: every route name, so that one
2.5 adds is refused by the version's own check, with why. -/
def asmCertFields24 : List (String × Form) :=
  [("bytecode_sha256", .sha),
    ("cert", (.obj [("calls", .bool), ("costs", (.arr .u64)), ("creates", .bool), ("env", .bool),
      ("needs", (.arr .u32)), ("offsets", (.arr .u64)), ("reads", .bool), ("rets", (.arr .u32)),
      ("top", .int), ("turned", (.arr .u32)), ("types", (.arr (.arr (.opt .bool))))])),
    ("ctxs", (.opt (.arr (.arr (.obj [("labs", (.arr (.opt (.arr .u32)))), ("max", .u32), ("need", .u32), ("rets", (.arr .u32)),
      ("succ", (.arr (.pair .u32 .u32))), ("types", (.arr (.opt .bool)))]))))),
    ("frames", (.opt (.obj [("blocks", (.arr .u32)),
      ("calls", (.arr (.pair .u32 (.pair (.arr (.opt .bool)) (.opt .u32)))))]))),
    ("gas_bound", (.opt .int)), ("knowns", (.opt (.arr (.arr (.opt .int))))), ("maxs", (.arr .u32)),
    ("route", (.enum asmRoutes)), ("skipped", (.arr .u32)),
    ("stage", .str), ("stage_sha256", .sha)]

/-- The `asm_cert` body of 2.0 to 2.4 (`cert::v2_4::AsmCert`): without `mem`, so one with a `mem`
is refused as an unknown field. -/
def asmCert24 : Form := .obj asmCertFields24

/-- The `asm_cert` document's body (`cert::AsmCert`, 2.5): 2.4's fields and `mem`, the memory bound of
the route `boundedMemory`, always written. -/
def asmCert : Form := .obj (asmCertFields24 ++ [("mem", .opt memBound)])

/-- The `loop_fuel` document's body (`cert::LoopFuel`). -/
def loopFuel : Form :=
  (.obj [("final_evm_ir", .str), ("function", .str),
    ("outcome", (.tagged [("bounded", some fuelNumbers),
      ("outOfGas", some (.obj [("numbers", fuelNumbers), ("why", .str)])),
      ("unsupported", some (.obj [("why", .str)]))])),
    ("selector", (.opt .u32))])

/-- The `loop_candidate` document's body (`invariant::LoopCandidate`). -/
def loopCandidate : Form :=
  (.obj [("function", .str), ("invariant", (.ref "Invariant")), ("loop", .u32), ("selector", .u32),
    ("source", (.enum ["annotation", "inferred"])), ("source_invariant", (.opt (.ref "Invariant")))])

/-- The `loop_leaves` document's body (`invariant::LoopLeaves`). -/
def loopLeaves : Form :=
  (.obj [("cases", (.arr (.arr (.ref "Fact")))), ("entry", (.arr (.ref "Leaf"))),
    ("function", (.opt .str)),
    ("header", (.opt (.obj [("exits", (.arr (.ref "WExpr"))), ("inits", (.arr (.ref "WExpr"))), ("names", (.arr .str)),
      ("params", (.arr .str)), ("steps", (.arr (.ref "WExpr")))]))),
    ("iteration", (.arr (.ref "Leaf"))), ("loop", .u32), ("nargs", .u32), ("nhw", .u32),
    ("selector", .u32), ("tree", (.opt (.ref "Tree"))), ("tree_source", (.opt .str))])

/-- One module's Lean budget (`request::Budget`, 2.6): both fields required. -/
def budget : Form := .obj [("heartbeats", .u64), ("max_rec_depth", .u64)]

/-- A request's `lean` at 2.4 and 2.5 (`request::LeanOptions` before `budgets`). -/
def leanOptions25 : Form := .obj [("heartbeats", .u64), ("max_rec_depth", .opt .u64)]

/-- A request's `lean` at 2.6 (`request::LeanOptions`): 2.5's fields and `budgets`, each module's
own budget by its full name, always written (`{}` when no module has its own). -/
def leanOptions : Form := .obj [("budgets", .map budget), ("heartbeats", .u64), ("max_rec_depth", .opt .u64)]

/-- The `certify_request` document's body (`request::CertifyRequest`) whose documents are of the kinds `ks`,
with the `lean` form `lean`. -/
def certifyRequestWith (ks : List String) (lean : Form) : Form := .obj [("name", .str), ("contract", .str), ("module", .str),
  ("tier", .enum ["compiled", "functional", "open_functional", "certified", "lifecycle"]),
  ("source", sourceFile), ("documents", .arr (.obj [("kind", .enum ks), ("path", .str), ("sha256", .sha)])),
  ("constructor_args", .arr .int), ("lean", lean),
  ("report", .str),
  ("succeeds_witness", .opt (.obj [("function", .str), ("selector", .u32), ("arity", .u32), ("args", .arr .int),
    ("value", .int)])),
  ("routes", .arr (.obj [("function", .str), ("selector", .u32),
    ("route", .tagged [("generic", none), ("loopErasure", some (.obj [("loop", .u32)])),
      ("while", some (.obj [("loop", .u32)])), ("unrolled", some (.obj [("loop", .u32), ("iterations", .int)]))])])),
  ("any_caller", .bool), ("constructor_widths", .arr .u16),
  ("negative", .opt (.obj [("id", .str), ("expected_class", .str)])), ("source_closure_sha256", .opt .sha)]

/-- The `certify_request` document's body at 2.7 (`request::CertifyRequest`), the shape every
request is read in: 2.6's, whose documents may also be a `creation_code`. -/
def certifyRequest : Form := certifyRequestWith kinds leanOptions

/-- The `certify_request` document's body at 2.6: 2.5's with `lean.budgets`, its documents of the kinds
through 2.6 (`kinds26`, so no `creation_code`). -/
def certifyRequest26 : Form := certifyRequestWith kinds26 leanOptions

/-- The `certify_request` document's body at 2.4 and 2.5: 2.6's without `lean.budgets`. -/
def certifyRequest25 : Form := certifyRequestWith kinds26 leanOptions25

/-- The spec language of `spec.rs` (solidity-lean's `SolidCore.Spec`), by name: an `Int` of the
schema (a literal's `v`, a slot's `n`) is a decimal string, a `u8`, `u16` or `u32` (a width, an
index, a size, a shift, a selector, the fuel) a JSON number of the width `spec.rs` gives it. -/
def specDefs : List (String × Form) := [
  ("Ty", .tagged [("uint", some (.obj [("bits", .u16)])), ("int", some (.obj [("bits", .u16)])), ("bool", none),
    ("address", none), ("fixedBytes", some (.obj [("n", .u8)])), ("enum", some (.obj [("count", .u16)])),
    ("math", none)]),
  ("EnvVar", .enum ["sender", "value", "timestamp", "self", "time"]),
  ("UnOp", .enum ["neg", "not"]),
  ("BinOp", .enum ["add", "sub", "mul", "div", "mod", "pow", "band", "bor", "bxor", "eq", "ne", "lt", "le",
    "gt", "ge", "and", "or", "implies"]),
  ("Term", .tagged [("lit", some (.obj [("v", .int)])), ("arg", some (.obj [("i", .u32)])),
    ("ret", some (.obj [("i", .u32)])), ("var", some (.obj [("name", .str)])),
    ("env", some (.obj [("v", .ref "EnvVar")])),
    ("load", some (.obj [("place", .ref "Place"), ("offset", .ref "Term"), ("size", .u32), ("ty", .ref "Ty")])),
    ("len", some (.obj [("place", .ref "Place")])),
    ("ghost", some (.obj [("name", .str), ("keys", .arr (.ref "Term"))])),
    ("old", some (.obj [("e", .ref "Term")])),
    ("un", some (.obj [("op", .ref "UnOp"), ("e", .ref "Term")])),
    ("bin", some (.obj [("op", .ref "BinOp"), ("a", .ref "Term"), ("b", .ref "Term")])),
    ("shl", some (.obj [("e", .ref "Term"), ("k", .u32)])), ("shr", some (.obj [("e", .ref "Term"), ("k", .u32)])),
    ("ite", some (.obj [("c", .ref "Term"), ("a", .ref "Term"), ("b", .ref "Term")])),
    ("all", some (.obj [("x", .str), ("ty", .ref "Ty"), ("body", .ref "Term")])),
    ("ex", some (.obj [("x", .str), ("ty", .ref "Ty"), ("body", .ref "Term")])),
    ("call", some (.obj [("fn", .str), ("args", .arr (.ref "Term"))]))]),
  ("Place", .tagged [("slot", some (.obj [("n", .int)])),
    ("offset", some (.obj [("base", .ref "Place"), ("k", .ref "Term")])),
    ("entry", some (.obj [("base", .ref "Place"), ("key", .ref "Term")])),
    ("elem", some (.obj [("base", .ref "Place"), ("index", .ref "Term"), ("slots", .u32)])),
    ("packedElem", some (.obj [("base", .ref "Place"), ("index", .ref "Term"), ("perSlot", .u32)]))]),
  ("SpecFn", .obj [("name", .str), ("params", .arr (.pair .str (.ref "Ty"))), ("ret", .ref "Ty"),
    ("body", .ref "Term"), ("isOpaque", .bool)]),
  ("GhostSet", .pair .str (.pair (.arr (.ref "Term")) (.ref "Term"))),
  ("FnSpec", .obj [("name", .str), ("selector", .u32), ("params", .arr (.ref "Ty")), ("rets", .arr (.ref "Ty")),
    ("payable", .bool), ("requires", .arr (.ref "Term")), ("ensures", .arr (.ref "Term")),
    ("succeedsIf", .arr (.ref "Term")), ("ghostSets", .arr (.ref "GhostSet"))]),
  ("CtorSpec", .obj [("params", .arr (.ref "Ty")), ("requires", .arr (.ref "Term")), ("ensures", .arr (.ref "Term"))]),
  ("ContractSpec", .obj [("name", .str), ("fns", .arr (.ref "SpecFn")), ("invariants", .arr (.ref "Term")),
    ("ghosts", .arr .str), ("specs", .arr (.ref "FnSpec")), ("ctor", .opt (.ref "CtorSpec"))]),
  ("Bundle", .obj [("spec", .ref "ContractSpec"), ("fuel", .u32)])]

/-- The definitions every form may name: `invariantDefs` and `specDefs`. -/
def defs : List (String × Form) := invariantDefs ++ specDefs

/-- `spec::FnFacts`. -/
def fnFacts : Form := .obj [("name", .str), ("selector", .u32),
  ("slots", .obj [("flat", .arr .int), ("nested", .arr .int)]), ("succeeds_if_nonpayable", .bool),
  ("env", .arr (.ref "EnvVar")), ("unclassified", .arr .str)]

/-- `spec::FnGhostSets`: a function's name, its selector and its ghost assignments, Lean's
`String × Nat × List (String × List Term × Term)`, written `[name, [selector, sets]]`. -/
def fnGhostSets : Form := .pair .str (.pair .u32 (.arr (.ref "GhostSet")))

/-- `spec::ContractExport`. -/
def contractExport : Form := .obj [("name", .str), ("bundle", .ref "Bundle"), ("facts", .arr fnFacts),
  ("ctor_refused", .opt .str), ("ghost_refused", .arr (.pair .str .str)), ("ghost_sets", .arr fnGhostSets),
  ("ctor_ghost_sets", .arr (.ref "GhostSet")), ("ctor_ghost_sets_declared", .bool),
  ("ctor_export", .opt (.obj [("fns", .arr (.ref "SpecFn")), ("fuel", .u32), ("params", .arr (.ref "Ty")),
    ("requires", .arr (.ref "Term")), ("ensures", .arr (.ref "Term")), ("succeeds_if", .arr (.ref "Term"))]))]

/-- The `spec_export` document's body (`spec::SpecExport`). -/
def specExport : Form := .obj [
  ("manifest", .obj [("source", .str), ("sourceSha256", .sha), ("compiler", .str), ("options", .arr .str),
    ("bytecodeSha256", .str)]),
  ("contracts", .arr contractExport), ("trusted", .arr .str), ("closure", .opt specClosure)]

/-- The form of a kind's body, for every kind Lean reads: its whole body is checked here before
its reader decodes it, so a reader that uses only part of a document still reads it strictly. The
kinds Lean only writes (`lean_report`, `replay_receipt`) and those that mirror a Lean inductive
read whole and re-encoded to exactly what was read (`stage`) have no form here. -/
def ofKind? : String → Option Form
  | "interface" => some interface
  | "source_facts" => some sourceFacts
  | "loop_heads" => some loopHeads
  | "solc_ast" => some solcAst
  | "stage_manifest" => some stageManifest
  | "schedule" => some schedule
  | "backend_output" => some backendOutput
  | "asm_cert" => some asmCert
  | "loop_fuel" => some loopFuel
  | "loop_candidate" => some loopCandidate
  | "loop_leaves" => some loopLeaves
  | "certify_request" => some certifyRequest
  | "spec_export" => some specExport
  | "creation_code" => some creationCode
  | _ => none

end Form

/-- Checks a document's body against its form. -/
def checkForm (kind : String) (f : Form) (body : Json) : Except String Unit :=
  f.check Form.defs kind body

end Certify.Schema
