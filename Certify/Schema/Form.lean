import Lean.Data.Json

/-!
# Document forms

A document read through JSON rather than a decoder of its own (a request's fields, the spec
export's terms) is first checked whole against its form here, as the schema's readers read it:
every object has exactly its fields (every field is required and always written), a constructor
without fields is its name, one with fields an object whose only key is its name, an `Option` is
`null` or the value, a pair a two-element array, an integer that can exceed 2^53 a canonical
decimal string, a word `0x` and lowercase hex without leading zeros, and a digest 64 lowercase hex
digits. The forms mirror the schema's types (`crates/certify-schema/src` in solar) field for field.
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

/-! ## The forms of the documents read here -/

/-- Every document kind of the schema (`lib.rs`'s `Kind`), in its order: an envelope's `kind` and a
request's document reference name one of them. -/
def kinds : List String := ["stage", "stage_manifest", "schedule", "interface", "spec_export", "loop_heads",
  "source_facts", "pins", "asm_cert", "lean_report", "replay_receipt", "admission", "verdict", "record",
  "run_manifest", "certify_request", "solc_ast", "binding_inventory", "binding_report", "loop_fuel",
  "loop_candidate", "backend_output", "loop_leaves", "spec_application"]

/-- `manifest::SourceFile`. -/
def sourceFile : Form := .obj [("path", .str), ("sha256", .sha)]

/-- The `certify_request` document's body (`request::CertifyRequest`). -/
def certifyRequest : Form := .obj [("name", .str), ("contract", .str), ("module", .str),
  ("tier", .enum ["compiled", "functional", "open_functional", "certified", "lifecycle"]),
  ("source", sourceFile), ("documents", .arr (.obj [("kind", .enum kinds), ("path", .str), ("sha256", .sha)])),
  ("constructor_args", .arr .int), ("lean", .obj [("heartbeats", .u64), ("max_rec_depth", .opt .u64)]),
  ("report", .str),
  ("succeeds_witness", .opt (.obj [("function", .str), ("selector", .u32), ("arity", .u32), ("args", .arr .int),
    ("value", .int)])),
  ("routes", .arr (.obj [("function", .str), ("selector", .u32),
    ("route", .tagged [("generic", none), ("loopErasure", some (.obj [("loop", .u32)])),
      ("while", some (.obj [("loop", .u32)])), ("unrolled", some (.obj [("loop", .u32), ("iterations", .int)]))])])),
  ("any_caller", .bool), ("constructor_widths", .arr .u16),
  ("negative", .opt (.obj [("id", .str), ("expected_class", .str)]))]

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

/-- The definitions every form may name. -/
def defs : List (String × Form) := specDefs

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
  ("contracts", .arr contractExport), ("trusted", .arr .str)]

/-- The form of a kind's body, for the kinds this library reads through JSON: the
`certify_request` (also decoded field by field) and `spec_export`, whose spec terms tell a
decimal-string `Int` from a numeric `u32` before the derived decoders read them. -/
def ofKind? : String → Option Form
  | "certify_request" => some certifyRequest
  | "spec_export" => some specExport
  | _ => none

end Form

/-- Checks a document's body against its form. -/
def checkForm (kind : String) (f : Form) (body : Json) : Except String Unit :=
  f.check Form.defs kind body

end Certify.Schema
