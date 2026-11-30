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

#guard readable (1, 12) && readable (1, 0) && !readable (1, 13) && !readable (2, 0)

/-- info: Except.error "expected a stage document, got pins" -/
#guard_msgs in #eval (openEnvelope "stage" (envelope "pins" (Json.mkObj [])) |>.map (·.compress))

/-- info: Except.error "envelope: unknown field \"extra\"" -/
#guard_msgs in #eval openEnvelope "pins" (Json.mkObj [("schema", "solar-certify"), ("version", "1.1"),
  ("kind", "pins"), ("body", Json.null), ("extra", 1)]) |>.map (·.compress)

/-- info: Except.error "solar-certify document version 1.13 is not readable at version 1.12" -/
#guard_msgs in #eval openEnvelope "pins" (Json.mkObj [("schema", "solar-certify"), ("version", "1.13"),
  ("kind", "pins"), ("body", Json.null)]) |>.map (·.compress)

/-- info: Except.error "integer \"007\" is not canonical" -/
#guard_msgs in #eval (fromJson? (Json.str "007") : Except String BigInt) |>.map (·.val)

/-- info: (entry_example, 6, 1, true, stage mismatch) -/
#guard_msgs in #eval show IO Unit from do
  let (r, _) ← readRequest "Certify/Tests/fixtures/certify_request.json"
  IO.println s!"({r.name}, {r.documents.size}, {r.routes.size}, {r.anyCaller}, {(r.negative.map (·.expectedClass)).getD ""})"

