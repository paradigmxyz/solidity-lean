import Certify.Command
import Certify.Stages.AsmCert
import Certify.Data.Stage

/-! Each `asm_cert` document a reader selects from is read from its bytes once, decoded once at its
version into its typed value, and what the reader states is that value's. Two certificates built
here in Lean, the main one (route `loop`) at 2.4, which is upgraded, and an every-caller run's
contexts one (route `contexts`) at 2.5, are named by a request; the count of documents read
(`Certify.Schema.asmCertReads`) is taken around each reader:

* `asmCertOfRequest` and `readAsmCert` on the request read each document once and select the main
  one by its typed route; a bare document is read once; a request naming none is refused;
* a part (`PartM.asmCerts`) reads each once and notes it; the part then replaces both files with
  documents of other routes while it runs, and states what it read: the routes it reports are the
  originals', and its report's `documents` names the bytes it read, not the replacements';
* the JSON readers refuse the kind: `openEnvelope` and `readChecked` never open an `asm_cert`
  without its version.

The request names a `stage_manifest` whose last EVM IR stage, `Evm5.json`, and bytecode the
certificates name, since a certificate is read only for the stage and bytecode it names. -/

open Lean Elab Command Certify Certify.Schema Certify.Stages

namespace Certify.Tests.AsmCertReads

def rdir : System.FilePath := ".lake/build/certify-tests/asm-cert-reads"

def hex (c : Char) : String := String.ofList (List.replicate 64 c)

/-- The certificate both documents carry: one block, which the routes read no further. -/
def cert0 : AsmCertCert :=
  { offsets := [0], needs := [0], top := "0", turned := [], costs := [3], types := [[]], rets := [],
    env := false, reads := false, calls := false, creates := false }

/-- The stage document `Evm5.json`'s bytes (the certificates' binding reads only their digest) and the
runtime bytecode. -/
def stageBytes : ByteArray := "{\"stage\": \"Evm5\"}\n".toUTF8
def code : ByteArray := ⟨#[0x5f, 0x5f, 0xfd]⟩

/-- The stage manifest of the fixture request's contract `Entry`: `Evm5.json` and the bytecode. -/
def manifest : Certify.Data.StageManifest :=
  { contract := "Entry", ns := "Certify.Tests.AsmCertReads.Gen", sources := [],
    compiler := { version := "lean", commit := none, treeClean := false,
                  binarySha256 := hex '0', profile := "release" },
    arguments := [], evmVersion := "osaka", optimization := "Gas",
    stages := [{ file := "Evm5.json", sha256 := Sha256.hexDigest stageBytes, definition := "evm5",
                 kind := "evm", index := 5, pass := "block-cse", passRun := 0, previous := none }],
    bytecode := { hex := "5f5ffd", sha256 := Sha256.hexDigest code, codeEnd := 3 },
    data := [], immutables := [], remappings := [], sourceClosureSha256 := none }

/-- The main certificate, as 2.4 writes it (without `mem`). -/
def mainBody (route : String) : AsmCertJ24 :=
  { stage := "Evm5.json", stage_sha256 := Sha256.hexDigest stageBytes, bytecode_sha256 := Sha256.hexDigest code,
    route, cert := cert0,
    maxs := [0], knowns := if route == "known" then some [[]] else none, ctxs := none, frames := none,
    skipped := [], gas_bound := none }

/-- The contexts certificate of an every-caller run, as 2.5 writes it. -/
def ctxBody : AsmCertJ :=
  { stage := "Evm5.json", stage_sha256 := Sha256.hexDigest stageBytes, bytecode_sha256 := Sha256.hexDigest code,
    route := "contexts",
    cert := cert0, maxs := [0], knowns := none,
    ctxs := some [[{ need := 0, max := 0, types := [], labs := [], succ := [], rets := [] }]],
    frames := none, skipped := [], gas_bound := none, mem := none }

/-- A document's text at version `v`. -/
def textAt (v : String) (body : Json) : String :=
  (documentText "asm_cert" body).replace "\"version\": \"2.4\"" s!"\"version\": \"{v}\""

def sha (p : System.FilePath) : IO String := return Sha256.hexDigest (← IO.FS.readBinFile p)

/-- Writes the stage document, the stage manifest, the two certificates and a request naming the
manifest and `files`, as the fixture request with those documents. -/
def writeRun (name : String) (files : List String) : IO Unit := do
  IO.FS.createDirAll rdir
  IO.FS.writeBinFile (rdir / "Evm5.json") stageBytes
  writeDocument (rdir / "stages.json") "stage_manifest" (toJson manifest)
  IO.FS.writeFile (rdir / "main.json") (textAt "2.4" (toJson (mainBody "loop")))
  IO.FS.writeFile (rdir / "ctx.json") (textAt "2.5" (toJson ctxBody))
  let j ← IO.ofExcept (parseDocument (← IO.FS.readFile "Certify/Tests/fixtures/certify_request.json"))
  let body ← IO.ofExcept (openEnvelope "certify_request" j)
  let mref := Json.mkObj [("kind", Json.str "stage_manifest"), ("path", Json.str "stages.json"),
    ("sha256", Json.str (← sha (rdir / "stages.json")))]
  let refs ← files.mapM fun (f : String) => do
    return Json.mkObj [("kind", Json.str "asm_cert"), ("path", Json.str f), ("sha256", Json.str (← sha (rdir / f)))]
  let refs := mref :: refs
  writeDocument (rdir / s!"{name}.json") "certify_request"
    ((body.setObjVal! "name" name).setObjVal! "documents" (Json.arr refs.toArray))

/-- The stage and bytecode the certificates are for, as a command on an export names them. -/
def target : AsmTarget :=
  { stage := "Evm5.json", stageSha256 := Sha256.hexDigest stageBytes, bytecodeSha256 := Sha256.hexDigest code }

/-- The documents read while `k` runs. -/
def reads {α} (k : IO α) : IO (α × Nat) := do
  let n ← asmCertReads.get
  let a ← k
  return (a, (← asmCertReads.get) - n)

/-- info: asmCertOfRequest: route loop, 2 documents read
readAsmCert on the request: route loop, 2 documents read
readAsmCert on a bare document: route contexts, 1 document read
a request naming no asm_cert: the request names no asm_cert document of route loop, known or recursive, 0 documents read
openEnvelope: an asm_cert is read by its version's typed reader (Certify.Schema.openAsmCert), not as JSON
readChecked: refused -/
#guard_msgs in #eval show IO Unit from do
  writeRun "both" ["main.json", "ctx.json"]
  writeRun "none" []
  let (req, dir) ← readRequest (rdir / "both.json")
  let (d, n) ← reads (asmCertOfRequest req dir)
  let d ← IO.ofExcept (d.mapError (·.message))
  IO.println s!"asmCertOfRequest: route {d.route.name}, {n} documents read"
  let (d, n) ← reads (readAsmCert (rdir / "both.json") target)
  let d ← IO.ofExcept (d.mapError (·.message))
  IO.println s!"readAsmCert on the request: route {d.route.name}, {n} documents read"
  let (d, n) ← reads (readAsmCert (rdir / "ctx.json") target)
  let d ← IO.ofExcept (d.mapError (·.message))
  IO.println s!"readAsmCert on a bare document: route {d.route.name}, {n} document read"
  let (req0, dir0) ← readRequest (rdir / "none.json")
  let (d, n) ← reads (asmCertOfRequest req0 dir0)
  match d with
  | .ok _ => throw (IO.userError "a request naming no asm_cert gave one")
  | .error f => IO.println s!"a request naming no asm_cert: {f.message}, {n} documents read"
  let j ← IO.ofExcept (parseDocument (← IO.FS.readFile (rdir / "main.json")))
  match openEnvelope "asm_cert" j with
  | .ok _ => throw (IO.userError "openEnvelope opened an asm_cert")
  | .error e => IO.println s!"openEnvelope: {e}"
  match ← (readChecked (rdir / "main.json") "asm_cert" (← sha (rdir / "main.json"))).toBaseIO with
  | .ok _ => throw (IO.userError "readChecked opened an asm_cert")
  | .error _ => IO.println "readChecked: refused"

#eval show IO Unit from do
  writeRun "part" ["main.json", "ctx.json"]
  IO.FS.writeFile (rdir / "main.sha256") (← sha (rdir / "main.json"))
  IO.FS.writeFile (rdir / "ctx.sha256") (← sha (rdir / "ctx.json"))

set_option certify.reportDir ".lake/build/certify-tests/asm-cert-reads"

-- The part reads its certificates, then replaces both files with documents of other routes.
run_cmd runPart "asm_cert_reads" ".lake/build/certify-tests/asm-cert-reads/part.json" do
  let n ← (asmCertReads.get : IO Nat)
  let ds ← PartM.asmCerts
  let read := (← (asmCertReads.get : IO Nat)) - n
  IO.FS.writeFile (rdir / "main.json") (textAt "2.4" (toJson (mainBody "known")))
  IO.FS.writeFile (rdir / "ctx.json") (textAt "2.4" (toJson (mainBody "recursive")))
  let main ← match ds.filter (·.2.isMain) with
    | #[(_, a)] => match a.toDoc with
      | .ok d => pure d
      | .error f => throwError f.message
    | _ => throwError "not one main certificate"
  PartM.probe "read" (toJson read)
  PartM.probe "routes" (toJson (ds.map (·.2.route)))
  PartM.probe "main" (toJson main.route.name)

/-- A document the report says the part read. -/
structure ReadDoc where
  kind : String
  path : String
  sha256 : String
  deriving FromJson

/-- The part's probes. -/
structure Probes where
  documents : Array ReadDoc
  read : Nat
  routes : Array String
  main : String
  deriving FromJson

/-- The part's `lean_report` body, as the test reads it. -/
structure Report where
  probes : Probes
  deriving FromJson

/-- info: read 2 documents once each; routes #[loop, contexts], main loop; the report names the bytes read: true, the replacements: false -/
#guard_msgs in #eval show IO Unit from do
  let p := rdir / "Certify.Tests.AsmCertReads.report.json"
  let s ← IO.FS.readFile p
  IO.FS.removeFile p
  let r : Report ← IO.ofExcept (Json.parse s >>= openEnvelope "lean_report" >>= fromJson?)
  let asm := r.probes.documents.filter (·.kind == "asm_cert")
  if asm.isEmpty then throw (IO.userError "the report names no asm_cert")
  let mainSha ← IO.FS.readFile (rdir / "main.sha256")
  let ctxSha ← IO.FS.readFile (rdir / "ctx.sha256")
  -- The replacements are in place, and differ from what the part read.
  let nowMain ← sha (rdir / "main.json")
  let nowCtx ← sha (rdir / "ctx.json")
  unless nowMain != mainSha && nowCtx != ctxSha do throw (IO.userError "a replacement has the original's digest")
  let named := asm.map (fun d => (d.path, d.sha256))
  let original := named == #[("main.json", mainSha), ("ctx.json", ctxSha)]
  let replaced := named.any (fun (_, h) => h == nowMain || h == nowCtx)
  IO.println s!"read {r.probes.read} documents once each; routes {r.probes.routes}, main {r.probes.main}; the report names the bytes read: {original}, the replacements: {replaced}"

end Certify.Tests.AsmCertReads
