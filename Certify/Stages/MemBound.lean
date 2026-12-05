import Lean.Data.Json
import Certify.Schema.Form
import Certify.Schema.AsmCert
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

The reader is strict in the way the asm_cert reader is: the whole value is first checked against
its form (Certify.Schema.Form.memBound: every field and no other, each integer canonical and at
its width), then decoded once by the derived FromJson of MemBoundDoc (which alone would ignore
an unknown field), then converted by MemBoundDoc.toMemBound, which refuses a negative or
non-canonical integer, a decode other than solidityBytes (the only one bytesLen reads), and an
empty list of slots or blocks. Inside an asm_cert, the whole body's form (Form.asmCert) checks
mem with the same form first, and the document's own check (Certify.Stages.readAsmCertBody)
refuses no slot, no block and a block past the program's with solar's reasons.

Duplicate keys are not seen here: Json.parse keeps the last of two equal keys, and the readers of
whole documents refuse them on the document's text, before parsing.

The instance FromJson MemBound is readMemBound, so fromJson? at MemBound is the strict reader.
Its tests are Certify.Tests.Stages.MemBound.
-/

namespace Certify.Stages.MemBound

open Lean Verify.Gas.Mem

/-! ## The document

`MemBoundDoc` and `MemFuelDoc`, the bound as the schema writes it, are declared with the `asm_cert`
body they belong to (`Certify.Schema.AsmCert`). -/

/-- A natural number written as a canonical decimal string: digits only, no leading zero, no sign. -/
def parseNat (what s : String) : Except String Nat :=
  match s.toNat? with
  | some n => if toString n == s then pure n else .error s!"{what}: not a canonical decimal integer: {s}"
  | none => .error s!"{what}: not a decimal integer: {s}"

/-- **The memory bound a document states**, refusing a negative or non-canonical integer, a decode
other than `solidityBytes`, a block past u32, a slot not below 2 ^ 256, and an empty list of slots or blocks. -/
def MemBoundDoc.toMemBound (d : MemBoundDoc) : Except String MemBound := do
  unless d.decode == "solidityBytes" do .error s!"mem: unknown decode {d.decode.quote}"
  if d.slots.isEmpty then .error "mem: the memory bound names no slot"
  if d.blocks.isEmpty then .error "mem: the memory bound names no block"
  unless d.blocks.all (· < 2 ^ 32) do .error "mem: a block does not fit in u32"
  let slots ← d.slots.mapM (parseNat "mem.slots")
  unless slots.all (· < 2 ^ 256) do .error "mem: a slot is not below 2^256"
  let base ← parseNat "mem.base" d.base
  let perWord ← parseNat "mem.per_word" d.per_word
  let entry ← parseNat "mem.fuel.entry" d.fuel.entry
  let body ← parseNat "mem.fuel.body" d.fuel.body
  let exit ← parseNat "mem.fuel.exit" d.fuel.exit
  return { slots, base, perWord, blocks := d.blocks, entry, body, exit }

/-- **The strict reader**: the form, then the derived decoding, then `toMemBound`. -/
def readMemBound (j : Json) : Except String MemBound := do
  Certify.Schema.checkForm "mem" Certify.Schema.Form.memBound j
  let d : MemBoundDoc ← (fromJson? j).mapError ("mem: " ++ ·)
  d.toMemBound

instance : FromJson MemBound := ⟨readMemBound⟩

/-- The document of a memory bound, as the schema writes it. -/
def _root_.Verify.Gas.Mem.MemBound.toDoc (m : MemBound) : MemBoundDoc :=
  { slots := m.slots.map toString, decode := "solidityBytes", base := toString m.base,
    per_word := toString m.perWord, blocks := m.blocks,
    fuel := { entry := toString m.entry, body := toString m.body, exit := toString m.exit } }

end Certify.Stages.MemBound
