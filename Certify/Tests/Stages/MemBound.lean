import Certify.Stages.MemBound

/-! # The memory bound's reader (Certify.Stages.MemBound)

Literal JSON text read as a memory bound: the inference's bound for ERC20Mock at -Ogas decodes to
Verify.Gas.Mem.ozStrings exactly, and every malformed variant is refused with its message. These are
the tests of the reader's first home, unchanged: Certify's form check gives the same messages. -/

namespace Certify.Tests.Stages.MemBound

open Lean Verify.Gas.Mem Certify.Stages.MemBound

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

-- `toMemBound` refuses on its own, without the form.
#guard (MemBoundDoc.toMemBound { ozStrings.toDoc with base := "-1" }).toOption.isNone
#guard (MemBoundDoc.toMemBound { ozStrings.toDoc with base := "1_0" }).toOption.isNone
#guard (MemBoundDoc.toMemBound { ozStrings.toDoc with decode := "other" }).toOption.isNone
#guard (MemBoundDoc.toMemBound { ozStrings.toDoc with slots := [] }).toOption.isNone
#guard (MemBoundDoc.toMemBound { ozStrings.toDoc with blocks := [] }).toOption.isNone
#guard (MemBoundDoc.toMemBound ozStrings.toDoc).toOption == some ozStrings

-- A slot is a word: 2^256 is refused on its own, 2^256 - 1 is read.
#guard (MemBoundDoc.toMemBound { ozStrings.toDoc with slots := [toString (2 ^ 256 : Nat)] }) ==
  .error "mem: a slot is not below 2^256"
#guard (MemBoundDoc.toMemBound { ozStrings.toDoc with slots := [toString (2 ^ 256 - 1 : Nat)] }).toOption.map (·.slots) ==
  some [2 ^ 256 - 1]

end Certify.Tests.Stages.MemBound
