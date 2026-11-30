import Std.Data.HashSet
/-!
# Duplicate keys

Lean's JSON parser keeps the last of two equal keys in an object. The interchange refuses such a
document instead (a reader must never see a merged object), so its text is scanned for them
before it is parsed: `noDuplicateKeys` walks the JSON grammar (objects, arrays, strings with
their escapes, and scalars) and fails at the first object that has a key twice. It does not
validate scalars; `Json.parse` does that afterwards.
-/

namespace Certify.Schema

/-- A scan of JSON text: the text and a byte position in it. -/
private structure Scan where
  s : String
  i : String.Pos.Raw

private abbrev ScanM := StateT Scan (Except String)

private def peek? : ScanM (Option Char) := do
  let st ← get
  return if st.i.byteIdx < st.s.utf8ByteSize then some (String.Pos.Raw.get st.s st.i) else none

private def bump : ScanM Unit :=
  modify fun st => { st with i := String.Pos.Raw.next st.s st.i }

private partial def skipWs : ScanM Unit := do
  match ← peek? with
  | some c => if c == ' ' || c == '\n' || c == '\t' || c == '\r' then bump; skipWs
  | none => pure ()

/-- A string's raw text between its quotes (escapes kept as written: two keys that differ only by
an escape are different texts but may decode equal, so escapes are decoded below). -/
private partial def str : ScanM String := do
  bump -- the opening quote
  let rec go (acc : String) : ScanM String := do
    match ← peek? with
    | none => throw "unterminated string"
    | some '"' => bump; return acc
    | some '\\' =>
      bump
      match ← peek? with
      | some 'u' =>
        bump
        let mut code := 0
        for _ in [0:4] do
          let some h ← peek? | throw "bad \\u escape"
          let d := if h.isDigit then h.toNat - '0'.toNat
            else if 'a' ≤ h && h ≤ 'f' then h.toNat - 'a'.toNat + 10
            else if 'A' ≤ h && h ≤ 'F' then h.toNat - 'A'.toNat + 10 else 16
          if d == 16 then throw "bad \\u escape"
          code := code * 16 + d
          bump
        go (acc.push (Char.ofNat code))
      | some c =>
        bump
        let d := match c with
          | 'n' => '\n' | 't' => '\t' | 'r' => '\r' | 'b' => '\x08' | 'f' => '\x0c' | c => c
        go (acc.push d)
      | none => throw "unterminated string"
    | some c => bump; go (acc.push c)
  go ""

private partial def value : ScanM Unit := do
  skipWs
  match ← peek? with
  | some '{' =>
    bump; skipWs
    let mut keys : Std.HashSet String := {}
    if (← peek?) == some '}' then bump; return
    repeat
      skipWs
      unless (← peek?) == some '"' do throw "expected a key"
      let k ← str
      if keys.contains k then throw s!"duplicate key {k.quote}"
      keys := keys.insert k
      skipWs
      unless (← peek?) == some ':' do throw "expected ':'"
      bump
      value
      skipWs
      match ← peek? with
      | some ',' => bump
      | some '}' => bump; break
      | _ => throw "expected ',' or '}'"
  | some '[' =>
    bump; skipWs
    if (← peek?) == some ']' then bump; return
    repeat
      value
      skipWs
      match ← peek? with
      | some ',' => bump
      | some ']' => bump; break
      | _ => throw "expected ',' or ']'"
  | some '"' => discard str
  | some _ =>
    -- A scalar: everything up to the next delimiter.
    repeat
      match ← peek? with
      | some c => if c == ',' || c == '}' || c == ']' || c == ' ' || c == '\n' || c == '\t' || c == '\r' then break else bump
      | none => break
  | none => throw "unexpected end of text"

/-- Fails when an object in the JSON text `s` has a key twice. -/
def noDuplicateKeys (s : String) : Except String Unit :=
  (value.run ⟨s, 0⟩).map (fun _ => ()) |>.mapError (s!"refused: " ++ ·)

end Certify.Schema
