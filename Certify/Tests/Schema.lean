import Certify.Schema.Document

/-! Tests of the interchange's Lean side: SHA-256 against FIPS 180-4's vectors, version and
envelope checks, and strict field reading. -/

open Certify Certify.Schema Lean

/-- info: "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" -/
#guard_msgs in #eval Sha256.hexDigest "".toUTF8

/-- info: "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" -/
#guard_msgs in #eval Sha256.hexDigest "abc".toUTF8

/-- info: "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" -/
#guard_msgs in #eval Sha256.hexDigest "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8

/-- info: "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0" -/
#guard_msgs in #eval Sha256.hexDigest (ByteArray.mk (Array.replicate 1000000 (97 : UInt8)))

/-- info: Except.ok (1, 0) -/
#guard_msgs in #eval parseVersion "1.0"

/-- info: Except.error "version \"1.01\" is not MAJOR.MINOR" -/
#guard_msgs in #eval parseVersion "1.01"

#guard readable (2, 1) && !readable (2, 0) && !readable (1, 12) && !readable (2, 2) && !readable (3, 1)

/-- info: Except.error "expected a stage document, got pins" -/
#guard_msgs in #eval (openEnvelope "stage" (envelope "pins" (Json.mkObj [])) |>.map (·.compress))

/-- info: Except.error "envelope: unknown field \"extra\"" -/
#guard_msgs in #eval openEnvelope "pins" (Json.mkObj [("schema", "solar-certify"), ("version", "1.1"),
  ("kind", "pins"), ("body", Json.null), ("extra", 1)]) |>.map (·.compress)

/-- info: Except.error "solar-certify document version 1.13 is not readable at version 2.1" -/
#guard_msgs in #eval openEnvelope "pins" (Json.mkObj [("schema", "solar-certify"), ("version", "1.13"),
  ("kind", "pins"), ("body", Json.null)]) |>.map (·.compress)

/-- info: Except.error "integer \"007\" is not canonical" -/
#guard_msgs in #eval (fromJson? (Json.str "007") : Except String BigInt) |>.map (·.val)

/-- info: (entry_example, 6, 1, true, stage mismatch) -/
#guard_msgs in #eval show IO Unit from do
  let (r, _) ← readRequest "Certify/Tests/fixtures/certify_request.json"
  IO.println s!"({r.name}, {r.documents.size}, {r.routes.size}, {r.anyCaller}, {(r.negative.map (·.expectedClass)).getD ""})"

/-- info: Except.error "refused: duplicate key \"kind\"" -/
#guard_msgs in #eval noDuplicateKeys "{\"kind\": \"a\", \"body\": {\"x\": [1, {\"y\": 2}]}, \"kind\": \"b\"}"

/-- info: Except.error "refused: duplicate key \"a\"" -/
#guard_msgs in #eval noDuplicateKeys "{\"b\": [{\"a\": 1, \"\\u0061\": 2}]}"

#guard (noDuplicateKeys "{\"a\": {\"a\": [\"a\", {\"a\": null}]}, \"b\": \"}\\\"{\"}").isOk

-- Two spellings of a key are one key exactly when `Json.parse` reads them as one: a supplementary
-- character against its surrogate pair (either case of hex), two different supplementary characters,
-- and lone surrogates, which it reads as U+FFFD (never as NUL).
#guard [("\"😀\"", "\"\\ud83d\\ude00\""), ("\"\\uD83D\\uDE00\"", "\"😀\""),
    ("\"\\ud83d\\ude00\"", "\"\\ud83d\\ude01\""), ("\"\\ud800\"", "\"\\udfff\""),
    ("\"\\ud83d\"", "\"\\ufffd\""), ("\"\\ud83dx\"", "\"\\ufffdx\""), ("\"\\u0000\"", "\"\\ud800\""),
    ("\"a\"", "\"\\u0061\"")].all fun (a, b) =>
  let t := "{" ++ a ++ ": 1, " ++ b ++ ": 2}"
  let merged := match Json.parse t with
    | .ok (.obj kvs) => kvs.toArray.size == 1
    | _ => false
  (Json.parse t).isOk && (noDuplicateKeys t).isOk == !merged

/-- info: Except.error "refused: duplicate key \"😀\"" -/
#guard_msgs in #eval noDuplicateKeys "{\"😀\": 1, \"\\ud83d\\ude00\": 2}"

-- Every field of a request is required: the fixture without `negative` (or with a field twice) is
-- refused, not read with a default.
#eval show IO Unit from do
  let text ← IO.FS.readFile "Certify/Tests/fixtures/certify_request.json"
  let j ← IO.ofExcept (Json.parse text)
  let body := match j.getObjValD "body" with
    | .obj kvs => Json.mkObj (kvs.toArray.toList.filter (·.1 != "negative"))
    | b => b
  IO.FS.createDirAll ".lake"
  let cases := [("no negative", (j.setObjVal! "body" body).compress, "missing field \"negative\""),
    ("tier twice", text.replace "\"tier\": " "\"tier\": \"compiled\", \"tier\": ", "duplicate key \"tier\""),
    -- Each integer has the width request.rs gives it.
    ("heartbeats past u64", text.replace "\"heartbeats\": 2000000" "\"heartbeats\": 18446744073709551616",
      "18446744073709551616 does not fit in u64"),
    ("a constructor width past u16", text.replace "\"constructor_widths\": []" "\"constructor_widths\": [65536]",
      "65536 does not fit in u16"),
    ("a route selector past u32", text.replace "\"selector\": 2404511224\n" "\"selector\": 4294967296\n",
      "4294967296 does not fit in u32")]
  for (what, doc, needle) in cases do
    IO.FS.writeFile ".lake/certify-request-refused.json" doc
    let r ← (readRequest ".lake/certify-request-refused.json" >>= fun _ => pure "read").toBaseIO
    let msg := match r with
      | .ok s => s
      | .error e => toString e
    unless (msg.splitOn needle).length > 1 do
      throw (IO.userError s!"{what}: expected a refusal with {needle.quote}, got {msg}")
