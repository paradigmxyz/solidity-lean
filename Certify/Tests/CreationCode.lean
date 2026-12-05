import Certify.Schema.CreationCode

/-! Tests of a request's `creation_code` document (schema 2.7,
`Certify.Schema.CertifyRequest.creationCode?`): a valid document is read once, typed, with the
request's reference to it; a request without one reads none; and each way a document can be wrong is
refused: an unknown or a missing field, hex that is uppercase, `0x`-prefixed, odd or empty, a digest
that is not `init_hex`'s, another contract, two documents, another version, a request of 2.6 naming
one, a file whose bytes are not the digest the request lists, a key twice, and `args_hex` that is not
the request's constructor arguments as 32-byte words (or arguments that are not static words). -/

namespace Certify.Tests.CreationCode

open Lean Certify Certify.Schema

def cdir : System.FilePath := ".lake/build/certify-tests/creation-code"

/-- The creation code the cases use, and its SHA-256 (computed outside Lean). -/
def initHex : String := "60806040525f5ffd"
def initSha : String := "f3c6fc43c1f10289edb55b06a8f672e7addb0955487f8eb7a308e2e347995b6c"
/-- The SHA-256 of other bytes (`60806040525f5ffe`), and of no bytes. -/
def otherSha : String := "6c1ef978ffa7e8eb5e4aab638603917bfcf3b1beda1f0a75865e8e0b7369dc2d"
def emptySha : String := "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

/-- Constructor argument words: 7, and 2^256 - 1, as ABI encoding writes them. -/
def word7 : String := String.ofList (List.replicate 63 '0') ++ "7"
def wordMax : String := String.ofList (List.replicate 64 'f')

/-- A `creation_code` body. -/
def body (contract := "C") (init := initHex) (sha := initSha) (args := "") : Json :=
  Json.mkObj [("contract", contract), ("init_hex", init), ("init_sha256", sha), ("args_hex", args)]

/-- A `creation_code` document's text at 2.7 (or `version`), as the schema's writer writes it. -/
def docText (b : Json) (version := "2.7") : String :=
  (documentText "creation_code" b).replace "\"version\": \"2.7\"" s!"\"version\": \"{version}\""

/-- Writes the case `name`: each `(file, text)` document beside a request for `contract` at
`version` with the constructor arguments `args`, naming each as a `creation_code` with its digest (or
`listed` for every one, when given). -/
def writeCase (name : String) (docs : List (String × String)) (args : List Json := []) (version := "2.7")
    (listed : Option String := none) : IO System.FilePath := do
  let d := cdir / name
  IO.FS.createDirAll d
  let mut refs : Array Json := #[]
  for (file, text) in docs do
    IO.FS.writeFile (d / file) text
    let sha := listed.getD (Sha256.hexDigest (← IO.FS.readBinFile (d / file)))
    refs := refs.push (Json.mkObj [("kind", "creation_code"), ("path", file), ("sha256", sha)])
  IO.FS.writeFile (d / "source.sol") "contract C {}\n"
  let src := Json.mkObj [("path", "source.sol"), ("sha256", Sha256.hexDigest (← IO.FS.readBinFile (d / "source.sol")))]
  let req := Json.mkObj [("name", name), ("contract", "C"), ("module", name), ("tier", "compiled"), ("source", src),
    ("documents", Json.arr refs), ("constructor_args", Json.arr args.toArray),
    ("lean", Json.mkObj [("budgets", Json.mkObj []), ("heartbeats", (200000 : Nat)), ("max_rec_depth", (100000 : Nat))]),
    ("report", "report.json"), ("succeeds_witness", Json.null), ("routes", Json.arr #[]),
    ("any_caller", false), ("constructor_widths", Json.arr #[]), ("negative", Json.null),
    ("source_closure_sha256", Json.null)]
  IO.FS.writeFile (d / "certify_request.json")
    ((documentText "certify_request" req).replace "\"version\": \"2.6\"" s!"\"version\": \"{version}\"")
  return d / "certify_request.json"

/-- What reading the case's creation code gives: what was read, `none`, or the refusal (paths
relative to the cases' directory). -/
def readCase (p : System.FilePath) : IO String := do
  try
    let (req, dir) ← readRequest p
    match ← req.creationCode? dir with
    | none => return "none"
    | some c =>
      let fileSha := Sha256.hexDigest (← IO.FS.readBinFile (dir / c.ref.path))
      return s!"read {c.doc.contract}: {c.init.size} bytes, sha {c.doc.init_sha256 == initSha}, " ++
        s!"{c.doc.args_hex.length / 64} argument words, ref {c.ref.kind} {c.ref.path} {c.ref.sha256 == fileSha}"
  catch e => return (toString e).replace s!"{cdir}/" ""

/-- The cases, each a name and its request. -/
def cases : IO (List (String × System.FilePath)) := do
  let one (b : Json) := [("creation_code.json", docText b)]
  let dupKey := (docText (body)).replace "\"contract\": \"C\"," "\"contract\": \"C\",\n    \"contract\": \"C\","
  return [
    ("valid", ← writeCase "valid" (one body)),
    ("valid with arguments", ← writeCase "valid_args" (one (body (args := word7 ++ wordMax)))
      [Json.str "7", Json.str (toString (2 ^ 256 - 1 : Nat))]),
    ("no document", ← writeCase "none" []),
    ("unknown field", ← writeCase "unknown" (one ((body).setObjVal! "deployer" "x"))),
    ("missing field", ← writeCase "missing" (one (Json.mkObj [("contract", "C"), ("init_hex", initHex),
      ("init_sha256", initSha)]))),
    ("uppercase init_hex", ← writeCase "upper" (one (body (init := "60806040525F5FFD")))),
    ("uppercase init_sha256", ← writeCase "upper_sha" (one (body (sha := initSha.toUpper)))),
    ("0x-prefixed init_hex", ← writeCase "prefixed" (one (body (init := "0x" ++ initHex)))),
    ("0x-prefixed args_hex", ← writeCase "prefixed_args" (one (body (args := "0x" ++ word7))) [Json.str "7"]),
    ("odd init_hex", ← writeCase "odd" (one (body (init := "60806040525f5ff")))),
    ("empty init_hex", ← writeCase "empty" (one (body (init := "") (sha := emptySha)))),
    ("sha mismatch", ← writeCase "sha" (one (body (sha := otherSha)))),
    ("wrong contract", ← writeCase "contract" (one (body (contract := "D")))),
    ("two documents", ← writeCase "two" [("a.json", docText body), ("b.json", docText body)]),
    ("version 2.6", ← writeCase "v26" [("creation_code.json", docText body "2.6")]),
    ("version 2.8", ← writeCase "v28" [("creation_code.json", docText body "2.8")]),
    ("a 2.6 request naming one", ← writeCase "request26" (one body) (version := "2.6")),
    ("the file is not the listed digest", ← writeCase "digest" (one body) (listed := some otherSha)),
    ("a key twice", ← writeCase "dup_key" [("creation_code.json", dupKey)]),
    ("args_hex without arguments", ← writeCase "args_extra" (one (body (args := word7)))),
    ("no args_hex for an argument", ← writeCase "args_none" (one body) [Json.str "7"]),
    ("args_hex another word", ← writeCase "args_word" (one (body (args := wordMax))) [Json.str "7"]),
    ("args_hex short", ← writeCase "args_short" (one (body (args := String.ofList (word7.toList.drop 2)))) [Json.str "7"]),
    ("args_hex a word more", ← writeCase "args_more" (one (body (args := word7 ++ word7))) [Json.str "7"]),
    ("a negative argument", ← writeCase "args_neg" (one (body (args := wordMax))) [Json.str "-1"]),
    ("an argument of 2^256", ← writeCase "args_big" (one (body (args := String.ofList (List.replicate 64 '0')))) [Json.str (toString (2 ^ 256 : Nat))])]

/--
info: valid: read C: 8 bytes, sha true, 0 argument words, ref creation_code creation_code.json true
valid with arguments: read C: 8 bytes, sha true, 2 argument words, ref creation_code creation_code.json true
no document: none
unknown field: unknown/creation_code.json: creation_code: unknown field "deployer"
missing field: missing/creation_code.json: creation_code: missing field "args_hex"
uppercase init_hex: upper/creation_code.json: creation_code.init_hex: "60806040525F5FFD" is not lowercase hex bytes
uppercase init_sha256: upper_sha/creation_code.json: creation_code.init_sha256: "F3C6FC43C1F10289EDB55B06A8F672E7ADDB0955487F8EB7A308E2E347995B6C" is not a SHA-256
0x-prefixed init_hex: prefixed/creation_code.json: creation_code.init_hex: "0x60806040525f5ffd" is not lowercase hex bytes
0x-prefixed args_hex: prefixed_args/creation_code.json: creation_code.args_hex: "0x0000000000000000000000000000000000000000000000000000000000000007" is not lowercase hex bytes
odd init_hex: odd/creation_code.json: creation_code.init_hex: "60806040525f5ff" is not lowercase hex bytes
empty init_hex: empty/creation_code.json: creation_code: init_hex is empty
sha mismatch: sha/creation_code.json: creation_code: init_sha256 6c1ef978ffa7e8eb5e4aab638603917bfcf3b1beda1f0a75865e8e0b7369dc2d is not the SHA-256 of init_hex's bytes, f3c6fc43c1f10289edb55b06a8f672e7addb0955487f8eb7a308e2e347995b6c
wrong contract: contract/creation_code.json: the creation_code document is about "D"; the request certifies "C"
two documents: the request names 2 creation_code documents; it names at most one
version 2.6: v26/creation_code.json: solar-certify document version 2.6 is not readable at version 2.7
version 2.8: v28/creation_code.json: solar-certify document version 2.8 is not readable at version 2.7
a 2.6 request naming one: version 2.6: certify_request.documents[0].kind: unknown "creation_code"
the file is not the listed digest: digest/creation_code.json: SHA-256 b27cbb9d60948eae07b1c8d09bd684036a029e75c983fc747b5fa1e8ed624610, the request names 6c1ef978ffa7e8eb5e4aab638603917bfcf3b1beda1f0a75865e8e0b7369dc2d
a key twice: dup_key/creation_code.json: refused: duplicate key "contract"
args_hex without arguments: args_extra/creation_code.json: creation_code: args_hex has 64 hex digits; the request's 0 constructor arguments are 0
no args_hex for an argument: args_none/creation_code.json: creation_code: args_hex has 0 hex digits; the request's 1 constructor arguments are 64
args_hex another word: args_word/creation_code.json: creation_code: args_hex word 0 is ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff; the request's constructor_args[0] is 0000000000000000000000000000000000000000000000000000000000000007
args_hex short: args_short/creation_code.json: creation_code: args_hex has 62 hex digits; the request's 1 constructor arguments are 64
args_hex a word more: args_more/creation_code.json: creation_code: args_hex has 128 hex digits; the request's 1 constructor arguments are 64
a negative argument: args_neg/creation_code.json: creation_code: the request's constructor_args[0] -1 is not a static word (0 ≤ v < 2^256), so it is not one word of args_hex
an argument of 2^256: args_big/creation_code.json: creation_code: the request's constructor_args[0] 115792089237316195423570985008687907853269984665640564039457584007913129639936 is not a static word (0 ≤ v < 2^256), so it is not one word of args_hex
-/
#guard_msgs in #eval show IO Unit from do
  for (what, p) in ← cases do
    IO.println s!"{what}: {← readCase p}"

/-- info: "0000000000000000000000000000000000000000000000000000000000000007" -/
#guard_msgs in #eval wordHex 7

/-- info: [some #[96, 128, 95], none, none, none, some #[]] -/
#guard_msgs in #eval ["60805f", "6080F5", "0x60", "608", ""].map fun s => (bytesOfLowerHex? s).map (·.data)

end Certify.Tests.CreationCode
