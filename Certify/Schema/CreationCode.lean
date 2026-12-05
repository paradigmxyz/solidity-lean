import Lean.Data.Json
import Certify.Schema.Document

/-!
# A request's creation code (`creation_code`, schema 2.7)

A request may name one `creation_code` document: the contract's creation code as deployed, without
constructor arguments (`init_hex`), that code's SHA-256 (`init_sha256`), and the ABI-encoded
constructor arguments appended at deployment (`args_hex`, `""` when none). A request without one
keeps its runtime-only meaning; no part or statement reads it yet.

It is read once, through the same path as the request's other documents (`readChecked`): its bytes
read, checked against the SHA-256 the request lists, parsed from those same bytes (no key twice),
its envelope opened at 2.7, the only version that has the kind, and its whole body checked against
`Form.creationCode` (every field, none other; the hex lowercase, even, without `0x`). The body is then
decoded once into `CreationCodeDoc` and checked against the request: about the request's contract
(`CertifyRequest.bindDocument`), `init_hex` nonempty and `init_sha256` its bytes' digest, and `args_hex`
exactly the request's `constructor_args` as 32-byte big-endian words, which stay the source: a request
whose arguments are not all static words (`0 ≤ v < 2^256`) is refused with a creation code. The
typed value keeps the request's reference (kind, path, SHA-256) so a report can list the document.
-/

namespace Certify.Schema

open Lean

/-- The `creation_code` document's body (2.7, `creation::CreationCode`) as the schema writes it, field for
field (`Form.creationCode` checks its whole shape before it is decoded). -/
structure CreationCodeDoc where
  /-- The contract, the request's. -/
  contract : String
  /-- The creation code without constructor arguments: lowercase hex, without `0x`, never empty. -/
  init_hex : String
  /-- The SHA-256 of the bytes `init_hex` encodes. -/
  init_sha256 : String
  /-- The ABI-encoded constructor arguments appended at deployment, `""` when none. -/
  args_hex : String
  deriving Repr, Inhabited, DecidableEq, FromJson, ToJson

instance : AboutContract CreationCodeDoc := ⟨(.contract ·.contract)⟩

/-- A request's `creation_code` document as read (`CertifyRequest.creationCode?`): the request's reference to it
(its kind, its path relative to the request, and the SHA-256 of the bytes read, which the request
lists), its body, and the creation code's bytes. -/
structure CreationCode where
  ref : DocumentRef
  doc : CreationCodeDoc
  /-- The bytes `doc.init_hex` encodes, whose SHA-256 is `doc.init_sha256`. -/
  init : ByteArray
  deriving Inhabited

/-- A lowercase hex digit's value. -/
private def lowerHexDigit? (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10).toUInt8
  else none

/-- The bytes of lowercase hex without `0x`, two digits a byte; `none` for anything else. -/
def bytesOfLowerHex? (s : String) : Option ByteArray := Id.run do
  let cs := s.toList.toArray
  if cs.size % 2 != 0 then return none
  let mut out := ByteArray.empty
  for i in [0:cs.size / 2] do
    match lowerHexDigit? cs[2 * i]!, lowerHexDigit? cs[2 * i + 1]! with
    | some hi, some lo => out := out.push (hi * 16 + lo)
    | _, _ => return none
  return some out

/-- A word as ABI encoding writes it: 32 bytes big-endian, 64 lowercase hex digits. -/
def wordHex (n : Nat) : String :=
  let d := Nat.toDigits 16 n
  String.ofList (List.replicate (64 - d.length) '0' ++ d)

/-- Refused unless `argsHex` is exactly the constructor arguments `args` as 32-byte big-endian words:
each argument a static word (`0 ≤ v < 2^256`), `argsHex` `64 * args.size` hex digits, and its word `i`
argument `i`. -/
def checkCreationArgs (args : Array BigInt) (argsHex : String) : Except String Unit := do
  let mut words : Array Nat := #[]
  for h : i in [0:args.size] do
    let a := args[i].val
    if a < 0 || a ≥ 2 ^ 256 then
      .error s!"the request's constructor_args[{i}] {a} is not a static word (0 ≤ v < 2^256), so it is not one word of args_hex"
    words := words.push a.toNat
  let cs := argsHex.toList
  unless cs.length == 64 * words.size do
    .error s!"args_hex has {cs.length} hex digits; the request's {words.size} constructor arguments are {64 * words.size}"
  for h : i in [0:words.size] do
    let got := String.ofList ((cs.drop (64 * i)).take 64)
    let want := wordHex words[i]
    unless got == want do
      .error s!"args_hex word {i} is {got}; the request's constructor_args[{i}] is {want}"

/-- Refused unless the decoded body `d` is consistent with itself and the request `req`: `init_hex`
nonempty lowercase hex bytes whose SHA-256 is `init_sha256`, and `args_hex` the request's constructor
arguments (`checkCreationArgs`). The contract is bound by `CertifyRequest.bindDocument`. Gives the init
code's bytes. -/
def CreationCodeDoc.check (req : CertifyRequest) (d : CreationCodeDoc) : Except String ByteArray := do
  if d.init_hex.isEmpty then .error "creation_code: init_hex is empty"
  let some init := bytesOfLowerHex? d.init_hex | .error "creation_code: init_hex is not lowercase hex bytes"
  let got := Sha256.hexDigest init
  unless got == d.init_sha256 do
    .error s!"creation_code: init_sha256 {d.init_sha256} is not the SHA-256 of init_hex's bytes, {got}"
  (checkCreationArgs req.constructorArgs d.args_hex).mapError ("creation_code: " ++ ·)
  return init

/-- The one `creation_code` document the request `req` names (its references relative to `dir`), read
once (`readChecked`: its bytes against the SHA-256 the request lists, parsed from those bytes, the
envelope at 2.7 and the body against `Form.creationCode`), decoded once into `CreationCodeDoc`, bound to
the request's contract and checked (`CreationCodeDoc.check`); `none` when the request names none, an
error when it names several. -/
def CertifyRequest.creationCode? (req : CertifyRequest) (dir : System.FilePath) : IO (Option CreationCode) := do
  match req.documents.filter (·.kind == "creation_code") with
  | #[] => return none
  | #[r] =>
    let p := dir / r.path
    let body ← readChecked p "creation_code" r.sha256
    let d ← IO.ofExcept (req.decodeBound CreationCodeDoc p "creation_code" body)
    let init ← IO.ofExcept ((d.check req).mapError (s!"{p}: " ++ ·))
    return some { ref := r, doc := d, init }
  | ds => throw <| IO.userError s!"the request names {ds.size} creation_code documents; it names at most one"

end Certify.Schema
