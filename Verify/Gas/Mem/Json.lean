import Lean.Data.Json
import Verify.Gas.Mem.Bound

/-!
# Reading a certificate's memory bound

The memory bound of an `asm_cert` document of the route `boundedMemory` (schema 2.5's
`cert::MemBound`, its `mem` field) as Rust's serde writes it: integers that can exceed 2^53 as
canonical decimal strings, the blocks as JSON numbers of 32 bits, the decode by name, and the
block fuel as its own object. The bound for `ERC20Mock`'s string getters, as the inference writes it:

```
{"slots": ["3", "4"], "decode": "solidityBytes", "base": "224", "per_word": "32", "blocks": [7, 14],
 "fuel": {"entry": "8", "body": "1", "exit": "0"}}
```

The reader is strict in the way the asm_cert reader of the certify driver is: the whole value is
first checked against its form (`Form.memBound`: every field and no other, each integer canonical
and at its width), then decoded once by the derived `FromJson` of `MemBoundDoc` (which alone would
ignore an unknown field), then converted by `MemBoundDoc.toMemBound`, which refuses a negative or
non-canonical integer, a slot of `2 ^ 256` or more (it would alias a lower slot), a decode other than `solidityBytes` (the only one `bytesLen` reads), and an
empty list of slots or blocks. The form check is defined here rather than imported: the driver's
`Form` lives in the `Certify` library, which nothing under `Verify` imports. Its cases are the
driver's, with the same messages, for the forms this document uses.

Duplicate keys are not seen here: `Json.parse` keeps the last of two equal keys, and the driver
refuses them on the document's text, before parsing, for the whole document.

The instance `FromJson MemBound` is `readMemBound`, so `fromJson?` at `MemBound` is the strict
reader. The tests below parse literal JSON text.
-/

namespace Verify.Gas.Mem.Json

open Lean

/-! ## The form check -/

/-- The form of a JSON value of the schema: the cases a memory bound takes. -/
inductive Form where
  /-- An unsigned integer of `bits` bits, as a JSON number. -/
  | uint (bits : Nat)
  /-- An integer that can exceed 2^53: a canonical decimal string. -/
  | int
  /-- One of these strings. -/
  | enum (names : List String)
  /-- An array of values. -/
  | arr (f : Form)
  /-- An object with exactly these fields. -/
  | obj (fields : List (String × Form))
  deriving Inhabited

private def short (j : Json) : String := (j.compress.take 80).toString

/-- Checks `j` against the form `f`. -/
partial def Form.check (what : String) : Form → Json → Except String Unit
  | .uint bits, j => match j.getNat? with
    | .ok n => if n < 2 ^ bits then pure () else .error s!"{what}: {n} does not fit in u{bits}"
    | .error _ => .error s!"{what}: expected a natural number, got {short j}"
  | .int, .str s =>
    match s.toInt? with
    | some i => if toString i == s then pure () else .error s!"{what}: integer {s.quote} is not canonical"
    | none => .error s!"{what}: {s.quote} is not a decimal integer"
  | .int, j => .error s!"{what}: expected a decimal string, got {short j}"
  | .enum ns, .str s => if ns.contains s then pure () else .error s!"{what}: unknown {s.quote}"
  | .enum _, j => .error s!"{what}: expected a name, got {short j}"
  | .arr f, .arr xs => do
    for h : i in [0:xs.size] do f.check s!"{what}[{i}]" xs[i]
  | .arr _, j => .error s!"{what}: expected an array, got {short j}"
  | .obj fs, j@(.obj kvs) => do
    for (k, _) in kvs.toArray do
      unless fs.any (·.1 == k) do .error s!"{what}: unknown field {k.quote}"
    for (k, f) in fs do
      match j.getObjVal? k with
      | .ok v => f.check s!"{what}.{k}" v
      | .error _ => .error s!"{what}: missing field {k.quote}"
  | .obj _, j => .error s!"{what}: expected an object, got {short j}"

/-- The schema's `u32`. -/
def Form.u32 : Form := .uint 32

/-- `cert::MemFuel`. -/
def Form.memFuel : Form := .obj [("body", .int), ("entry", .int), ("exit", .int)]

/-- `cert::MemBound`, field for field (`cert::LengthDecode` has the one constructor
`solidityBytes`). -/
def Form.memBound : Form :=
  .obj [("base", .int), ("blocks", .arr .u32), ("decode", .enum ["solidityBytes"]), ("fuel", .memFuel),
    ("per_word", .int), ("slots", .arr .int)]

/-! ## The document -/

/-- `cert::MemFuel` as the schema writes it. -/
structure MemFuelDoc where
  entry : String
  body : String
  exit : String
  deriving FromJson, ToJson, Repr, DecidableEq

/-- `cert::MemBound` as the schema writes it, field for field. -/
structure MemBoundDoc where
  slots : List String
  decode : String
  base : String
  per_word : String
  blocks : List Nat
  fuel : MemFuelDoc
  deriving FromJson, ToJson, Repr, DecidableEq

/-- A natural number written as a canonical decimal string: digits only, no leading zero, no sign. -/
def parseNat (what s : String) : Except String Nat :=
  match s.toNat? with
  | some n => if toString n == s then pure n else .error s!"{what}: not a canonical decimal integer: {s}"
  | none => .error s!"{what}: not a decimal integer: {s}"

/-- **The memory bound a document states**, refusing a negative or non-canonical integer, a decode
other than `solidityBytes`, a block past `u32`, and an empty list of slots or blocks. -/
def MemBoundDoc.toMemBound (d : MemBoundDoc) : Except String MemBound := do
  unless d.decode == "solidityBytes" do .error s!"mem: unknown decode {d.decode.quote}"
  if d.slots.isEmpty then .error "mem: the memory bound names no slot"
  if d.blocks.isEmpty then .error "mem: the memory bound names no block"
  unless d.blocks.all (· < 2 ^ 32) do .error "mem: a block does not fit in u32"
  let slots ← d.slots.mapM (parseNat "mem.slots")
  if let some s := slots.find? (2 ^ 256 ≤ ·) then
    .error s!"mem.slots: slot {s} is not below 2^256"
  let base ← parseNat "mem.base" d.base
  let perWord ← parseNat "mem.per_word" d.per_word
  let entry ← parseNat "mem.fuel.entry" d.fuel.entry
  let body ← parseNat "mem.fuel.body" d.fuel.body
  let exit ← parseNat "mem.fuel.exit" d.fuel.exit
  return { slots, base, perWord, blocks := d.blocks, entry, body, exit }

/-- **The strict reader**: the form, then the derived decoding, then `toMemBound`. -/
def readMemBound (j : Json) : Except String MemBound := do
  Form.memBound.check "mem" j
  let d : MemBoundDoc ← (fromJson? j).mapError ("mem: " ++ ·)
  d.toMemBound

instance : FromJson MemBound := ⟨readMemBound⟩

/-- The document of a memory bound, as the schema writes it. -/
def _root_.Verify.Gas.Mem.MemBound.toDoc (m : MemBound) : MemBoundDoc :=
  { slots := m.slots.map toString, decode := "solidityBytes", base := toString m.base,
    per_word := toString m.perWord, blocks := m.blocks,
    fuel := { entry := toString m.entry, body := toString m.body, exit := toString m.exit } }

/-! ## Tests -/

/-- JSON text read as a memory bound: `Json.parse`, then `fromJson?`. -/
def decodes (s : String) : Except String MemBound := do
  let j ← Json.parse s
  fromJson? j

/-- The bound, or none when it is refused. -/
def accepted (s : String) : Option MemBound := (decodes s).toOption

/-- Why it is refused, or the empty string when it is not. -/
def why (s : String) : String :=
  match decodes s with
  | .ok _ => ""
  | .error e => e

/-- **The inference's bound for `ERC20Mock` at `-Ogas`**, as serde's pretty printer writes
`MemBound` (its fields in declaration order). -/
def rustErc20MockGas : String := r#"{
  "slots": [
    "3",
    "4"
  ],
  "decode": "solidityBytes",
  "base": "224",
  "per_word": "32",
  "blocks": [
    7,
    14
  ],
  "fuel": {
    "entry": "8",
    "body": "1",
    "exit": "0"
  }
}
"#

/-- The same bound with its keys sorted, as the schema's `asm_cert` fixtures write a `mem`. -/
def sortedErc20MockGas : String :=
  r#"{"base": "224", "blocks": [7, 14], "decode": "solidityBytes", "fuel": {"body": "1", "entry": "8", "exit": "0"}, "per_word": "32", "slots": ["3", "4"]}"#

-- It decodes to `ozStrings` exactly, in either order.
#guard accepted rustErc20MockGas == some ozStrings
#guard accepted sortedErc20MockGas == some ozStrings

-- The `mem` of the schema's bounded-memory `asm_cert` fixture.
#guard accepted
    r#"{"base": "128", "blocks": [1], "decode": "solidityBytes", "fuel": {"body": "1", "entry": "3", "exit": "0"}, "per_word": "32", "slots": ["3"]}"# ==
  some { slots := [3], base := 128, perWord := 32, blocks := [1], entry := 3, body := 1, exit := 0 }

-- Written back, it is the document read.
#guard (Json.parse rustErc20MockGas).toOption == some (toJson ozStrings.toDoc)
#guard (readMemBound (toJson ozStrings.toDoc)).toOption == some ozStrings

-- An extra field is refused, at the top and in the fuel...
#guard why r#"{"slots": ["3", "4"], "decode": "solidityBytes", "base": "224", "per_word": "32", "blocks": [7, 14], "fuel": {"entry": "8", "body": "1", "exit": "0"}, "extra": "0"}"# ==
  "mem: unknown field \"extra\""
#guard why r#"{"slots": ["3", "4"], "decode": "solidityBytes", "base": "224", "per_word": "32", "blocks": [7, 14], "fuel": {"entry": "8", "body": "1", "exit": "0", "loop": "1"}}"# ==
  "mem.fuel: unknown field \"loop\""

-- ...where the derived decoding alone would ignore it.
#guard ((Json.parse r#"{"slots": ["3", "4"], "decode": "solidityBytes", "base": "224", "per_word": "32", "blocks": [7, 14], "fuel": {"entry": "8", "body": "1", "exit": "0"}, "extra": "0"}"#) >>=
    (fromJson? · : Json → Except String MemBoundDoc)).toOption.isSome

-- The inference's measured document, with its selectors, is not a memory bound.
#guard why r#"{"slots": ["3", "4"], "decode": "solidityBytes", "base": "224", "per_word": "32", "blocks": [7, 14], "fuel": {"entry": "8", "body": "1", "exit": "0"}, "selectors": ["0x6fdde03", "0x95d89b41"]}"# ==
  "mem: unknown field \"selectors\""

-- A missing field is refused.
#guard why r#"{"slots": ["3", "4"], "decode": "solidityBytes", "base": "224", "per_word": "32", "blocks": [7, 14]}"# ==
  "mem: missing field \"fuel\""
#guard why r#"{"slots": ["3", "4"], "decode": "solidityBytes", "base": "224", "per_word": "32", "blocks": [7, 14], "fuel": {"entry": "8", "body": "1"}}"# ==
  "mem.fuel: missing field \"exit\""

-- A decode other than `solidityBytes` is refused.
#guard why r#"{"slots": ["3", "4"], "decode": "other", "base": "224", "per_word": "32", "blocks": [7, 14], "fuel": {"entry": "8", "body": "1", "exit": "0"}}"# ==
  "mem.decode: unknown \"other\""

-- No slot, or no block, is refused.
#guard why r#"{"slots": [], "decode": "solidityBytes", "base": "224", "per_word": "32", "blocks": [7, 14], "fuel": {"entry": "8", "body": "1", "exit": "0"}}"# ==
  "mem: the memory bound names no slot"
#guard why r#"{"slots": ["3", "4"], "decode": "solidityBytes", "base": "224", "per_word": "32", "blocks": [], "fuel": {"entry": "8", "body": "1", "exit": "0"}}"# ==
  "mem: the memory bound names no block"

-- A negative integer is refused (it is a canonical integer of the schema, so after the form).
#guard why r#"{"slots": ["3", "4"], "decode": "solidityBytes", "base": "-1", "per_word": "32", "blocks": [7, 14], "fuel": {"entry": "8", "body": "1", "exit": "0"}}"# ==
  "mem.base: not a decimal integer: -1"
#guard why r#"{"slots": ["-3", "4"], "decode": "solidityBytes", "base": "224", "per_word": "32", "blocks": [7, 14], "fuel": {"entry": "8", "body": "1", "exit": "0"}}"# ==
  "mem.slots: not a decimal integer: -3"

-- A non-canonical or non-decimal integer is refused, as is one written as a JSON number.
#guard why r#"{"slots": ["3", "4"], "decode": "solidityBytes", "base": "0224", "per_word": "32", "blocks": [7, 14], "fuel": {"entry": "8", "body": "1", "exit": "0"}}"# ==
  "mem.base: integer \"0224\" is not canonical"
#guard why r#"{"slots": ["3", "4"], "decode": "solidityBytes", "base": "0xe0", "per_word": "32", "blocks": [7, 14], "fuel": {"entry": "8", "body": "1", "exit": "0"}}"# ==
  "mem.base: \"0xe0\" is not a decimal integer"
#guard why r#"{"slots": ["3", "4"], "decode": "solidityBytes", "base": 224, "per_word": "32", "blocks": [7, 14], "fuel": {"entry": "8", "body": "1", "exit": "0"}}"# ==
  "mem.base: expected a decimal string, got 224"

-- A block past `u32`, or written as a string, is refused.
#guard why r#"{"slots": ["3", "4"], "decode": "solidityBytes", "base": "224", "per_word": "32", "blocks": [7, 4294967296], "fuel": {"entry": "8", "body": "1", "exit": "0"}}"# ==
  "mem.blocks[1]: 4294967296 does not fit in u32"
#guard why r#"{"slots": ["3", "4"], "decode": "solidityBytes", "base": "224", "per_word": "32", "blocks": ["7", 14], "fuel": {"entry": "8", "body": "1", "exit": "0"}}"# ==
  "mem.blocks[0]: expected a natural number, got \"7\""

-- A slot of `2 ^ 256` or more is refused (`slotValue` would read it modulo `2 ^ 256`); `2 ^ 256 - 1` reads.
#guard why (r#"{"slots": [""# ++ toString (2 ^ 256) ++ r#""], "decode": "solidityBytes", "base": "224", "per_word": "32", "blocks": [7, 14], "fuel": {"entry": "8", "body": "1", "exit": "0"}}"#) ==
  s!"mem.slots: slot {2 ^ 256} is not below 2^256"
#guard (accepted (r#"{"slots": [""# ++ toString (2 ^ 256 - 1) ++ r#""], "decode": "solidityBytes", "base": "224", "per_word": "32", "blocks": [7, 14], "fuel": {"entry": "8", "body": "1", "exit": "0"}}"#)).map (·.slots) ==
  some [2 ^ 256 - 1]

-- `toMemBound` refuses on its own, without the form.
#guard (MemBoundDoc.toMemBound { ozStrings.toDoc with base := "-1" }).toOption.isNone
#guard (MemBoundDoc.toMemBound { ozStrings.toDoc with base := "1_0" }).toOption.isNone
#guard (MemBoundDoc.toMemBound { ozStrings.toDoc with decode := "other" }).toOption.isNone
#guard (MemBoundDoc.toMemBound { ozStrings.toDoc with slots := [] }).toOption.isNone
#guard (MemBoundDoc.toMemBound { ozStrings.toDoc with blocks := [] }).toOption.isNone
#guard (MemBoundDoc.toMemBound ozStrings.toDoc).toOption == some ozStrings

end Verify.Gas.Mem.Json
