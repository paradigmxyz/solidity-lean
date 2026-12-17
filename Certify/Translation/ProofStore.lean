import Certify.Translation.ReceiptJson
import Certify.Translation.ProofData
import Certify.Translation.Binding
import Certify.Translation.Advice

/-!
# Transport a proof without trusting a proof store

The input list is pinned outside the store. The verifier rebuilds the expected
claim and its companion from those inputs, not from the prover's report.
Only a graph of data can add declarations. The graph cannot select imports,
supply axioms or shadow the library. Fresh replay checks the *union* of the
reachable closures. Reachability must account for exactly the whole graph.

Final.olean is an output, never deserialized by this verifier. It is rebuilt
from the same graph as the replay. Compare the bytes themselves, not only a
digest that could have been refreshed alongside an unrelated proof.
-/

namespace Certify.Translation
open Lean

/-- Solver answers are untrusted data. A caller pinning the inputs
also pins these answers; no executable path is accepted from disk. -/
structure Request where
  file : String
  sha256 : String
  hints : Option (List Advice.Suggested) := none
  sourceText : Bool := false
  violation : Option Violation := none

def Request.json (r : Request) : Json :=
  let ref := Json.mkObj [("file", toJson r.file), ("sha256", toJson r.sha256)]
  let ref := if r.sourceText then ref.setObjVal! "sourceText" (.bool true) else ref
  let ref := match r.hints with
    | none => ref
    | some data => ref.setObjVal! "hints" (toJson data)
  match r.violation with
  | none => ref
  | some v => ref.setObjVal! "violation" (toJson v)

/-- Check the whole object, not just the fields the decoder recognized.
A misspelled opt-in must not select a less demanding theorem. -/
def Request.decode (j : Json) : Except String Request := do
  let file ← (← j.getObjVal? "file").getStr?
  let sha256 ← (← j.getObjVal? "sha256").getStr?
  let hints ← (j.getObjVal? "hints").toOption.mapM fromJson?
  let sourceText ← ((j.getObjVal? "sourceText").toOption.getD (.bool false)).getBool?
  let violation ← (j.getObjVal? "violation").toOption.mapM fromJson?
  let r : Request := { file, sha256, hints, sourceText, violation }
  unless r.json == j do throw "unrecognized or noncanonical translation request"
  return r

instance : FromJson Request := ⟨Request.decode⟩

def Request.batch (j : Json) : Except String (List Request) := do
  (← j.getArr?).toList.mapM decode

inductive Store where
  | memory
  | record (dir : System.FilePath)
  | verify (dir : System.FilePath)
  /-- A separate handoff. No serialized result may exist in this input. -/
  | resume (fromDir : System.FilePath) (proofPin : String) (toDir : System.FilePath)

namespace Store
open Audit

def verifying : Store → Bool
  | .verify _ | .resume .. => true
  | _ => false

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError s!"proof store: {msg}")

private def asBytes (j : Json) := (j.compress ++ "\n").toUTF8

def readFile (dir : System.FilePath) (name : String) (limit : Nat) : IO ByteArray := do
  let file := dir / name
  let m ← file.symlinkMetadata
  unless m.type == .file && m.byteSize.toNat ≤ limit do fail s!"not a regular file within limit: {name}"
  IO.FS.readBinFile file

def inputList (requests : List Request) : ByteArray :=
  asBytes <| toJson <| requests.map fun r =>
    {r with file := s!"objects/{r.sha256}/certify_request.json"}.json

private def copy (fromDir toDir : System.FilePath) (name sha : String) : IO Unit := do
  unless Frontend.Closure.plainPath name && !name.contains ':' && !name.contains (Char.ofNat 0) do
    fail s!"bad input path: {name}"
  let path ← relativeTo (fromDir / "certify_request.json") name
  let data ← IO.FS.readBinFile path
  unless Sha256.hexDigest data == sha do fail s!"input changed: {name}"
  let dest := toDir / name
  IO.FS.createDirAll (dest.parent.getD toDir)
  if ← dest.pathExists then
    unless (← IO.FS.readBinFile dest) == data do fail s!"conflicting inputs: {name}"
  else IO.FS.writeBinFile dest data

/-- Copy only the input closure. Check the bytes actually copied against
the same pins the checker used. Never copy a proof module out of a staging directory. -/
private def snapshot (dir : System.FilePath) (request : System.FilePath) (i : Input) : IO Unit := do
  let (r, src, sha) ← pinnedRequest request i.request
  let dest := dir / "objects" / sha
  IO.FS.createDirAll dest
  let data ← IO.FS.readBinFile request
  unless Sha256.hexDigest data == sha do fail "request changed"
  IO.FS.writeBinFile (dest / "certify_request.json") data
  copy src dest r.source.path r.source.sha256
  for doc in i.documents do
    copy src dest doc.path doc.sha256
    if doc.kind == "stage_manifest" then
      let parent := (System.FilePath.mk doc.path).parent
      for row in i.manifest.stages do
        let file := (parent.map fun p => (p / row.file).toString).getD row.file
        copy src dest file row.sha256
  if let .closure .. := i.origin then
    for file in i.manifest.sources do
      copy src dest ("closure/" ++ file.path) file.sha256

structure Payload where
  constants : Array ConstantInfo
  tape : ByteArray

private def decodePayload (base : Environment) (bytes : ByteArray) : IO Payload := do
  let some text := String.fromUTF8? bytes | fail "proof is not UTF-8"
  let doc ← IO.ofExcept <| Json.parse text
  let t : ProofData.Tape ← IO.ofExcept <| fromJson? doc
  let rows ← IO.ofExcept <| ProofData.decode t
  for c in rows do
    if base.contains c.name then fail s!"declaration already present: {c.name}"
  -- Require a canonical graph as well as canonical JSON. This rejects
  -- trailing records, unused nodes and alternate field spellings.
  let regenerated ← IO.ofExcept <| ProofData.encode rows
  unless asBytes (toJson regenerated) == bytes do fail "noncanonical proof"
  return ⟨rows, bytes⟩

private def planOf (env : Environment) : IO Replay.Plan :=
  IO.ofExcept (Replay.plan env `Translation.Batch.final `Translation.Batch.Statement none none)

def own (base : Environment) (p : Replay.Plan) : Array Name :=
  p.names.filter fun n => !base.contains n

private def checkExact (base : Environment) (p : Replay.Plan) (data : Payload) : IO Unit := do
  unless own base p == data.constants.map (·.name) do
    fail "proof graph does not cover exactly the reachable declarations"

private def limit : Nat := 64 * 1024 * 1024

/-- Construct the replay plan from the data that will actually be checked.
In verify mode, the library is fixed and there is no proof emitter. -/
def plan (mode : Store) (base generated : Environment) (leaves : List Binding.Leaf) :
    IO (Replay.Plan × Option Payload) := do
  match mode with
  | .memory => return (← planOf generated, none)
  | .record _ =>
    let p ← planOf generated
    let localDecls := (own base p).map fun n => p.closure[n]!
    let t ← IO.ofExcept <| ProofData.encode localDecls
    let bytes := asBytes (toJson t)
    unless bytes.size ≤ limit do fail "proof exceeds the portable format limit"
    let data ← decodePayload base bytes
    checkExact base p data
    -- The names and the statements are unchanged. Replace the generated
    -- declarations themselves so the *decoded* terms enter the empty kernel.
    let closure := data.constants.foldl (fun cs c => cs.insert c.name c) p.closure
    return ({p with closure}, some data)
  | .verify dir | .resume dir .. =>
    let tape ← readFile dir "Proof.json" limit
    if let .resume _ pin _ := mode then
      unless Sha256.hexDigest tape == pin do fail "proposal proof SHA-256 mismatch"
      if (← (dir / "Final.olean").pathExists) || (← (dir / "manifest.json").pathExists) then
        fail "expected a proposal, not a proof store"
    let data ← decodePayload base tape
    let delta := data.constants.foldl (fun cs c => cs.insert c.name c)
      ({} : Std.HashMap Name ConstantInfo)
    -- Do not install untrusted declarations or pay for a preliminary
    -- kernel run in a populated environment. The union below is just a
    -- lookup table; only replay in the empty kernel can accept it.
    let find := fun n => delta[n]? <|> base.find? n
    -- Only the submitted data can provide the roots. This is a cheap
    -- refusal, not an acceptance path. Replay will inspect them again.
    IO.ofExcept <| (Binding.checkStatements leaves fun n => delta[n]?).mapError
      fun err => "submitted claims: " ++ err
    let p ← IO.ofExcept <|
      Replay.planWith find `Translation.Batch.final `Translation.Batch.Statement none none
    checkExact base p data
    return (p, some data)

/-- Transfer *data* between a worker and the checker. Neither a serialized
module nor a successful verdict exists before the receiving kernel checks
the entire closure. A fresh directory is mandatory, including on resume. -/
private def saveInputs (dir : System.FilePath) (files : Array (Request × Input))
    (delta : Payload) (list : ByteArray) : IO Unit := do
  IO.FS.createDir dir
  for (ref, i) in files do snapshot dir ref.file i
  IO.FS.writeBinFile (dir / "Proof.json") delta.tape
  IO.FS.writeBinFile (dir / "inputs.json") list

def proposal (dir : System.FilePath) (files : Array (Request × Input))
    (data : Option Payload) : IO Json := do
  let some delta := data | fail "missing proposal"
  let list := inputList (files.toList.map (·.1))
  if list.size > 4 * 1024 * 1024 then fail "input list exceeds verification limit"
  saveInputs dir files delta list
  return Json.mkObj [("ok", .bool false), ("result", .str "proposal_only"),
    ("requests", toJson files.size), ("inputs_sha256", .str (Sha256.hexDigest list)),
    ("proof_sha256", .str (Sha256.hexDigest delta.tape))]

private def moduleBytes (data : Payload) : IO ByteArray :=
  IO.FS.withTempDir fun tmp => do
    let path := tmp / "Final.olean"
    let mod : ModuleData := {
      isModule := false, imports := #[{ module := `Certify.Translation.Entry }]
      constNames := data.constants.map (·.name), constants := data.constants
      extraConstNames := #[], entries := #[] }
    saveModuleData path `Final mod
    IO.FS.readBinFile path

private def compareFile (dir : System.FilePath) (name : String) (expected : ByteArray) : IO Unit := do
  let bytes ← readFile dir name expected.size
  unless bytes == expected do fail s!"{name} differs from the replay"

/-- Call only after empty-kernel replay and the literal subject check.
No information from a stored manifest can affect the expected manifest.
An alternative proof with the same conclusion still has to replay, and
must have its *own* matching artifact and manifest. -/
def finish (mode : Store) (files : Array (Request × Input)) (data : Option Payload)
    (binding : Json) (proofs : Array Name) (log : String) : IO Json := do
  if let .memory := mode then return .null
  let some delta := data | fail "no declarations after replay"
  let olean ← moduleBytes delta
  let list := inputList (files.toList.map (·.1))
  if list.size > 4 * 1024 * 1024 then fail "input list exceeds verification limit"
  let inputs := Sha256.hexDigest list
  let final := Sha256.hexDigest olean
  let proof := Sha256.hexDigest delta.tape
  let manifest := asBytes (Json.mkObj [
    ("format", toJson "translation-replay-v1"), ("binding", binding),
    ("inputs_sha256", toJson inputs), ("proof_sha256", toJson proof),
    ("final_olean_sha256", toJson final), ("declarations", toJson delta.constants.size),
    ("replay", toJson log), ("proof_names_sha256", toJson (Sha256.hexDigest
      (asBytes (toJson (proofs.map toString)))))])
  match mode with
  | .record dir | .resume _ _ dir =>
    -- Require a fresh directory. The manifest is the last file written.
    saveInputs dir files delta list
    IO.FS.writeBinFile (dir / "Final.olean") olean
    IO.FS.writeBinFile (dir / "manifest.json") manifest
  | .verify dir =>
    compareFile dir "inputs.json" list
    compareFile dir "Proof.json" delta.tape
    compareFile dir "Final.olean" olean
    compareFile dir "manifest.json" manifest
  | .memory => fail "unexpected in-memory replay"
  -- Making a new store, even from a checked proposal, does not verify
  -- an existing artifact. That is the job of a subsequent verify.
  let reopened := match mode with
    | .verify _ => true
    | _ => false
  return Json.mkObj [("verified_store", .bool reopened), ("inputs_sha256", toJson inputs),
    ("proof_sha256", toJson proof),
    ("declarations", toJson delta.constants.size), ("proof_bytes", toJson delta.tape.size),
    ("final_olean_sha256", toJson final), ("manifest_sha256", toJson (Sha256.hexDigest manifest))]

end Store
end Certify.Translation
