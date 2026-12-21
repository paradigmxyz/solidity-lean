import Lean.Data.Json.Parser
import Std.Data.HashSet
/-!
# Duplicate keys

Lean's JSON parser keeps the last of two equal keys in an object. The interchange refuses such a
document instead (a reader must never see a merged object), so its text is checked for them
before it is parsed: `noDuplicateKeys` runs the grammar of `Lean.Json.Parser.anyCore`, with that
parser's own string, number and whitespace parsers, and fails at the first object in which two
keys decode to the same string. The keys are decoded by `Lean.Json.Parser.str` itself, so two
spellings of a key (an escape, a surrogate pair against the character it encodes, or two lone
surrogates, which that parser reads as U+FFFD) are one key here exactly when `Json.parse` would
merge them.
-/

namespace Certify.Schema

open Std.Internal.Parsec Std.Internal.Parsec.String

mutual

/-- The rest of an array after its `[`, as `Lean.Json.Parser.arrayCore` reads it. -/
private partial def dupArray : Parser Unit := do
  dupValue
  let c ← Std.Internal.Parsec.any
  if c == ']' then ws
  else if c == ',' then ws; dupArray
  else fail "unexpected character in array"

/-- The rest of an object after its `{`, as `Lean.Json.Parser.objectCore` reads it, failing at a
key `keys` already holds. -/
private partial def dupObject (keys : Std.HashSet String) : Parser Unit := do
  Lean.Json.Parser.lookahead (fun c => c == '"') "\""; skip
  let k ← Lean.Json.Parser.str; ws
  if keys.contains k then fail s!"duplicate key {k.quote}"
  Lean.Json.Parser.lookahead (fun c => c == ':') ":"; skip; ws
  dupValue
  let c ← Std.Internal.Parsec.any
  if c == '}' then ws
  else if c == ',' then ws; dupObject (keys.insert k)
  else fail "unexpected character in object"

/-- One value, as `Lean.Json.Parser.anyCore` reads it. -/
private partial def dupValue : Parser Unit := do
  let c ← peek!
  if c == '[' then
    skip; ws
    if (← peek!) == ']' then skip; ws else dupArray
  else if c == '{' then
    skip; ws
    if (← peek!) == '}' then skip; ws else dupObject {}
  else if c == '"' then
    skip; discard Lean.Json.Parser.str; ws
  else if c == 'f' then skipString "false"; ws
  else if c == 't' then skipString "true"; ws
  else if c == 'n' then skipString "null"; ws
  else if c == '-' || ('0' ≤ c && c ≤ '9') then discard Lean.Json.Parser.num; ws
  else fail "unexpected input"

end

/-- Fails when an object in the JSON text `s` has two keys that `Json.parse` reads as one. -/
def noDuplicateKeys (s : String) : Except String Unit :=
  match (ws *> dupValue <* eof : Parser Unit) ⟨s, s.startPos⟩ with
  | .success _ _ => .ok ()
  | .error _ e => .error s!"refused: {e}"

end Certify.Schema
