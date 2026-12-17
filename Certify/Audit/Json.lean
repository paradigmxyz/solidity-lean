/-! # JSON with ordered objects

The receipts of `certify replay` must be byte-identical to the ones the earlier Python accounting
wrote (`json.dump(rec, f, indent=2)` with Python's defaults), so this module keeps an object's keys
in the order they are given and prints them the way Python does: two-space indentation, `", "`
and `": "` separators, and every character outside printable ASCII escaped as `\uXXXX`. -/

namespace Certify.Audit

/-- A JSON value whose objects keep their keys in insertion order. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : Array JVal)
  | obj (kvs : Array (String × JVal))
  deriving Inhabited

instance : Coe String JVal := ⟨.str⟩
instance : Coe Bool JVal := ⟨.bool⟩
instance : OfNat JVal n := ⟨.num n⟩

namespace JVal

def ofNat (n : Nat) : JVal := .num n
def strs (xs : List String) : JVal := .arr (xs.toArray.map .str)
def opt (x : Option String) : JVal := match x with | some s => .str s | none => .null

private def hex4 (n : Nat) : String :=
  let d := Nat.toDigits 16 n
  String.ofList (List.replicate (4 - d.length) '0' ++ d)

/-- A string as Python's `json.dumps` writes it with `ensure_ascii`. -/
def quote (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    let n := c.toNat
    out := match c with
      | '"' => out ++ "\\\""
      | '\\' => out ++ "\\\\"
      | '\n' => out ++ "\\n"
      | '\r' => out ++ "\\r"
      | '\t' => out ++ "\\t"
      | '\x08' => out ++ "\\b"
      | '\x0c' => out ++ "\\f"
      | _ =>
        if 0x20 ≤ n ∧ n < 0x7f then out.push c
        else if n < 0x10000 then out ++ "\\u" ++ hex4 n
        else
          let m := n - 0x10000
          out ++ "\\u" ++ hex4 (0xd800 + m / 0x400) ++ "\\u" ++ hex4 (0xdc00 + m % 0x400)
  return out ++ "\""

/-- Python's `json.dumps(v, indent=2)` at nesting level `lvl`. -/
partial def pretty (v : JVal) (lvl : Nat := 0) : String :=
  let ind (k : Nat) := String.ofList (List.replicate (2 * k) ' ')
  match v with
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num n => toString n
  | .str s => quote s
  | .arr xs =>
    if xs.isEmpty then "[]" else
    "[\n" ++ ",\n".intercalate (xs.toList.map fun x => ind (lvl + 1) ++ pretty x (lvl + 1)) ++
      "\n" ++ ind lvl ++ "]"
  | .obj kvs =>
    if kvs.isEmpty then "{}" else
    "{\n" ++ ",\n".intercalate (kvs.toList.map fun (k, x) =>
      ind (lvl + 1) ++ quote k ++ ": " ++ pretty x (lvl + 1)) ++ "\n" ++ ind lvl ++ "}"

/-- Python's `json.dumps(v)`: one line. -/
partial def compact (v : JVal) : String :=
  match v with
  | .arr xs => "[" ++ ", ".intercalate (xs.toList.map compact) ++ "]"
  | .obj kvs => "{" ++ ", ".intercalate (kvs.toList.map fun (k, x) => quote k ++ ": " ++ compact x) ++ "}"
  | v => pretty v

end JVal

end Certify.Audit
