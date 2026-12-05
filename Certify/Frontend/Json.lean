import Lean.Data.Json

/-!
# The front end's refusals and its view of JSON

A refusal carries the reference translator's (solidity-lean's
`scripts/solc_ast_to_lean_source.py`) message text, so the two refuse the same inputs with the same
messages. `J` holds what the passes over solc's JSON itself read (the coverage guard's node types
and fields) and Python's `repr` of a string, which the messages quote; the translation reads the
AST as typed nodes (`Ast.lean`).

Every walk over the JSON is structurally recursive on a fuel argument that starts at the input's
byte length, which bounds its nesting depth: the fuel never runs out on parsed input, and running
out is a refusal, never an acceptance.
-/

namespace Certify.Frontend

open Lean

/-- Why the front end refused an input: the phase (`kind`) and the reference translator's message. -/
structure Refusal where
  /-- One of: input, solc, excluded-node, unimplemented-node, unclassified-child-field,
  unclassified-scalar-field, unknown-scalar-value, unclassified-field, omit, contract, namespace,
  translate, depth, closure. -/
  kind : String
  message : String
  deriving Repr, Inhabited, BEq

/-- The refusal as a JSON record. -/
def Refusal.toJson (r : Refusal) : Json :=
  Json.mkObj [("stage", "frontend"), ("class", r.kind), ("message", r.message)]

/-- The front end's monad: a value, or a refusal. -/
abbrev M := Except Refusal

def refuse (kind msg : String) : M α := throw { kind, message := msg }

/-- A refusal of the translation proper (the reference translator's `fail`). -/
def fail (msg : String) : M α := refuse "translate" msg

def depthRefusal : Refusal :=
  { kind := "depth", message := "the AST nests deeper than its own size" }

def outOfFuel : M α := throw depthRefusal

namespace J

/-- An object's fields, in key order (none for anything else). -/
def fields (j : Json) : List (String × Json) :=
  match j with
  | .obj kvs => (kvs.foldl (fun (acc : Array (String × Json)) k v => acc.push (k, v)) #[]).toList
  | _ => []

/-- A node's type, as the guard reads it. -/
structure NodeTypeOf where
  nodeType : Option String := none
  deriving FromJson

/-- A node's id, as the guard reads it. -/
structure IdOf where
  id : Option Int := none
  deriving FromJson

/-- An object's `nodeType`, when it is a string. -/
def nodeType? (j : Json) : Option String :=
  match j with
  | .obj _ => (fromJson? j : Except String NodeTypeOf).toOption.bind (·.nodeType)
  | _ => none

/-- An object's `id`, when it is an integer. -/
def id? (j : Json) : Option Int :=
  match j with
  | .obj _ => (fromJson? j : Except String IdOf).toOption.bind (·.id)
  | _ => none

private def hex2 (n : Nat) : String :=
  let d := String.ofList (Nat.toDigits 16 n)
  if d.length < 2 then "0" ++ d else d

/-- Python's `repr` of a string (printable characters as themselves). -/
def pyReprStr (s : String) : String :=
  let q := if s.contains '\'' && !s.contains '"' then '"' else '\''
  let body := s.foldl (fun acc c =>
    if c == q then acc ++ "\\" ++ c.toString
    else if c == '\\' then acc ++ "\\\\"
    else if c == '\n' then acc ++ "\\n"
    else if c == '\r' then acc ++ "\\r"
    else if c == '\t' then acc ++ "\\t"
    else if c.toNat < 0x20 || c.toNat == 0x7f then acc ++ "\\x" ++ hex2 c.toNat
    else acc.push c) ""
  q.toString ++ body ++ q.toString

end J

/-- Python's `int(s)` of a nonempty ASCII digit string. -/
def digits? (s : String) : Option Nat :=
  if !s.isEmpty && s.all (fun c => '0' ≤ c && c ≤ '9') then some s.toNat! else none

end Certify.Frontend
