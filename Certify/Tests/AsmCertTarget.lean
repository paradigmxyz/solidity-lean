import Certify.Command
import Certify.Stages.AsmCert
import Certify.Data.Stage

/-! A certificate is accepted only for the stage and bytecode it names. An `asm_cert` states the stage
it is for (`stage`, the stage document's file), that document's SHA-256 (`stage_sha256`) and the
runtime bytecode's (`bytecode_sha256`); each is checked against what the certificate is used for, and a
mismatch is refused with the class `asm_target` (`Certify.Stages.asmTargetKind`). Controls, each
against the genuine certificate, which is accepted:

* the typed check (`AsmCertJ.toDocFor`): a certificate naming another stage, another stage digest,
  another bytecode digest or no stage is refused, each with its reason;
* a request's certificates (`asmCertOfRequest`, through `CertifyRequest.asmCerts`), bound to the
  request's `stage_manifest`: its last EVM IR stage `Evm5.json` and its bytecode. A certificate for
  `Evm4.json` (an earlier stage the manifest lists, with that stage's own digest), for another stage
  digest or another bytecode is refused, as is a request with no `stage_manifest`, and one whose stage
  document's bytes are not the ones the manifest's digest names;
* a command's target (`exportAsmTarget`) from an export's `Manifest` (`Gen`): the row of the program
  it checks and the export's bytecode, the same target as the request's; an export whose bytecode is
  not the bytes its digest names is refused, and so is a program the manifest does not list;
  `readAsmCert` on a bare document and on a request takes that target;
* a schedule-only manifest (no EVM IR stage): a request's certificates are bound to its schedule,
  its last checked stage, and a certificate for another stage or schedule digest is refused. -/

open Lean Elab Command Certify Certify.Schema Certify.Stages

namespace Certify.Tests.AsmCertTarget

def tdir : System.FilePath := ".lake/build/certify-tests/asm-cert-target"

def hex (c : Char) : String := String.ofList (List.replicate 64 c)

/-- The stage documents' bytes (the binding reads only their digest) and the runtime bytecode. -/
def evm4Bytes : ByteArray := "{\"stage\": \"Evm4\"}\n".toUTF8
def evm5Bytes : ByteArray := "{\"stage\": \"Evm5\"}\n".toUTF8
def code : ByteArray := ⟨#[0x5f, 0x5f, 0xfd]⟩

/-- What the genuine certificate is for: the last EVM IR stage and the bytecode. -/
def target : AsmTarget :=
  { stage := "Evm5.json", stageSha256 := Sha256.hexDigest evm5Bytes, bytecodeSha256 := Sha256.hexDigest code }

def cert0 : AsmCertCert :=
  { offsets := [0], needs := [0], top := "0", turned := [], costs := [3], types := [[]], rets := [],
    env := false, reads := false, calls := false, creates := false }

/-- The genuine certificate: route `loop`, for `Evm5.json` and the bytecode. -/
def genuine : AsmCertJ :=
  { stage := "Evm5.json", stage_sha256 := Sha256.hexDigest evm5Bytes, bytecode_sha256 := Sha256.hexDigest code,
    route := "loop", cert := cert0, maxs := [0], knowns := none, ctxs := none, frames := none,
    skipped := [], gas_bound := none, mem := none }

/-- The controls: the genuine certificate, and one for another stage (an earlier one the manifest
lists, with its own digest), another stage digest, another bytecode digest, and no stage. -/
def controls : List (String × AsmCertJ) :=
  [("genuine", genuine),
   ("another stage", { genuine with stage := "Evm4.json", stage_sha256 := Sha256.hexDigest evm4Bytes }),
   ("another stage digest", { genuine with stage_sha256 := hex 'c' }),
   ("another bytecode digest", { genuine with bytecode_sha256 := hex 'd' }),
   ("no stage", { genuine with stage := "" })]

/-- What the typed check says of a certificate: accepted (with its route), or refused with its class
and the start of each reason it gives. -/
def verdict (x : Except Failure AsmCertDoc) : String :=
  match x with
  | .ok d => s!"accepted, route {d.route.name}"
  | .error f =>
    let reasons := (f.message.splitOn ": the asm_cert is not for the stage and bytecode it is used for: ").getLast!
    s!"refused {f.kind}: {(reasons.splitOn "; ").map fun r => " ".intercalate ((r.splitOn " ").take 6)}"

/-- info: genuine: accepted, route loop
another stage: refused asm_target: [the asm_cert is for the stage, the asm_cert names the stage digest]
another stage digest: refused asm_target: [the asm_cert names the stage digest]
another bytecode digest: refused asm_target: [the asm_cert names the bytecode digest]
no stage: refused asm_target: [the asm_cert names no stage] -/
#guard_msgs in #eval show IO Unit from do
  if controls.length != 5 then throw (IO.userError "a control is missing")
  for (n, d) in controls do IO.println s!"{n}: {verdict (d.toDocFor target)}"

/-! ## A request's certificates, bound to its `stage_manifest` -/

/-- The stage manifest of the fixture request's contract `Entry`: `Evm4.json`, then `Evm5.json`, the
last EVM IR stage, and the bytecode. -/
def manifest : Certify.Data.StageManifest :=
  { contract := "Entry", ns := "Certify.Tests.AsmCertTarget.Gen", sources := [],
    compiler := { version := "lean", commit := none, treeClean := false, binarySha256 := hex '0',
                  profile := "release" },
    arguments := [], evmVersion := "osaka", optimization := "Gas",
    stages := [
      { file := "Evm4.json", sha256 := Sha256.hexDigest evm4Bytes, definition := "evm4", kind := "evm",
        index := 4, pass := "terminal-dedup", passRun := 0, previous := none },
      { file := "Evm5.json", sha256 := Sha256.hexDigest evm5Bytes, definition := "evm5", kind := "evm",
        index := 5, pass := "block-cse", passRun := 0, previous := some "Evm4.json" }],
    bytecode := { hex := "5f5ffd", sha256 := Sha256.hexDigest code, codeEnd := 3 },
    data := [], immutables := [], remappings := [], sourceClosureSha256 := none }

def sha (p : System.FilePath) : IO String := return Sha256.hexDigest (← IO.FS.readBinFile p)

/-- Whether the text `s` says `what`. -/
def mentions (s what : String) : Bool := (s.splitOn what).length > 1

/-- An `asm_cert` body as a document of version 2.6. -/
def text26 (body : Json) : String :=
  "{\n  \"schema\": " ++ quoteJson schemaId ++ ",\n  \"version\": \"2.6\",\n  \"kind\": \"asm_cert\",\n  \"body\": " ++
    canonical body 1 ++ "\n}\n"

/-- Writes the case `name` in its own directory: the stage documents (`evm5`, the bytes written as
`Evm5.json`, and `stages`), the stage manifest `m`, the certificate `d` and a request naming them
(the manifest only when `withManifest`), as the fixture request with those documents. -/
def writeCase (name : String) (d : AsmCertJ) (withManifest : Bool := true) (evm5 : ByteArray := evm5Bytes)
    (m : Certify.Data.StageManifest := manifest) (stages : List (String × ByteArray) := []) :
    IO System.FilePath := do
  let dir := tdir / name
  IO.FS.createDirAll dir
  IO.FS.writeBinFile (dir / "Evm4.json") evm4Bytes
  IO.FS.writeBinFile (dir / "Evm5.json") evm5
  for (f, b) in stages do IO.FS.writeBinFile (dir / f) b
  writeDocument (dir / "stages.json") "stage_manifest" (toJson m)
  IO.FS.writeFile (dir / "asm_cert.json") (text26 (toJson d))
  let j ← IO.ofExcept (parseDocument (← IO.FS.readFile "Certify/Tests/fixtures/certify_request.json"))
  let body ← IO.ofExcept (openEnvelope "certify_request" j)
  let ref (kind file : String) : IO Json := do
    return Json.mkObj [("kind", Json.str kind), ("path", Json.str file), ("sha256", Json.str (← sha (dir / file)))]
  let mut refs : Array Json := #[]
  if withManifest then refs := refs.push (← ref "stage_manifest" "stages.json")
  refs := refs.push (← ref "asm_cert" "asm_cert.json")
  writeDocument (dir / "request.json") "certify_request"
    ((body.setObjVal! "name" name).setObjVal! "documents" (Json.arr refs))
  return dir / "request.json"

/-- What a reader that may throw says: accepted (with the route), or refused with its class (a thrown
refusal record's kind) and whether its message (the record's `message`) says `what`. -/
def outcome (k : IO (Except Failure AsmCertDoc)) (what : String := "") : IO String := do
  match ← k.toBaseIO with
  | .ok (.ok d) => return s!"accepted, route {d.route.name}"
  | .ok (.error f) => return s!"refused {f.kind}, says it: {mentions f.message what}"
  | .error e =>
    let t := toString e
    return s!"refused {(refusalKind? t).getD "(no class)"}, says it: {mentions (refusalMessage t) what}"

/-- info: request, genuine: accepted, route loop
request, another stage: refused asm_target, says it: true
request, another stage digest: refused asm_target, says it: true
request, another bytecode digest: refused asm_target, says it: true
request, no stage: refused asm_target, says it: true
request without a stage_manifest: refused asm_target, says it: true
request whose stage document is not the manifest's: refused asm_target, says it: true -/
#guard_msgs in #eval show IO Unit from do
  let whats : List String :=
    ["", "is for the stage \"Evm4.json\", but it is used for the stage \"Evm5.json\"",
     s!"names the stage digest {hex 'c'}", s!"names the bytecode digest {hex 'd'}", "names no stage"]
  for ((n, d), what) in controls.zip whats do
    let (req, dir) ← readRequest (← writeCase (n.replace " " "_") d)
    IO.println s!"request, {n}: {← outcome (asmCertOfRequest req dir) what}"
  let (req, dir) ← readRequest (← writeCase "no_manifest" genuine (withManifest := false))
  IO.println s!"request without a stage_manifest: {← outcome (asmCertOfRequest req dir) "no stage_manifest"}"
  let (req, dir) ← readRequest (← writeCase "tampered" genuine (evm5 := "{}".toUTF8))
  IO.println s!"request whose stage document is not the manifest's: {← outcome (asmCertOfRequest req dir) "the stage document Evm5.json has the digest"}"

/-! ## A schedule-only target: the schedule is the last checked stage

A manifest whose EVM IR passes ran none lists the first lowered MIR and then the schedule (kind
`sched`), the program the bytecode is assembled from: its certificate is bound to the schedule's
document and digest. A certificate for the first lowered MIR, for another schedule digest or for an
EVM IR stage the manifest does not list is refused; a manifest listing the schedule and then an EVM IR
stage binds to the EVM IR stage, refusing the schedule's certificate; and a manifest listing neither
names no stage a certificate could be for. -/

def stage0Bytes : ByteArray := "{\"stage\": \"Stage0\"}\n".toUTF8
def schedBytes : ByteArray := "{\"stage\": \"Sched\"}\n".toUTF8

def stage0Row : Certify.Data.StageEntry :=
  { file := "Stage0.json", sha256 := Sha256.hexDigest stage0Bytes, definition := "stage0", kind := "mir",
    index := 0, pass := "lower-evm-shaped", passRun := 0, previous := none }
def schedRow : Certify.Data.StageEntry :=
  { file := "Sched.json", sha256 := Sha256.hexDigest schedBytes, definition := "sched", kind := "sched",
    index := 1, pass := "schedule", passRun := 0, previous := some "Stage0.json" }

/-- The schedule-only manifest: `Stage0.json`, then `Sched.json`, its last checked stage. -/
def schedManifest : Certify.Data.StageManifest := { manifest with stages := [stage0Row, schedRow] }

/-- The schedule, then an EVM IR stage after it, `Evm5.json`: the last checked stage is the EVM IR's. -/
def schedEvmManifest : Certify.Data.StageManifest :=
  { manifest with stages := [stage0Row, schedRow,
      { file := "Evm5.json", sha256 := Sha256.hexDigest evm5Bytes, definition := "evm5", kind := "evm",
        index := 2, pass := "block-cse", passRun := 0, previous := some "Sched.json" }] }

/-- A manifest of the first lowered MIR alone. -/
def mirManifest : Certify.Data.StageManifest := { manifest with stages := [stage0Row] }

/-- The schedule's certificate. -/
def schedGenuine : AsmCertJ := { genuine with stage := "Sched.json", stage_sha256 := Sha256.hexDigest schedBytes }

def schedStages : List (String × ByteArray) := [("Stage0.json", stage0Bytes), ("Sched.json", schedBytes)]

/-- info: schedule-only, the schedule's: accepted, route loop
schedule-only, the first lowered MIR's: refused asm_target, says it: true
schedule-only, another schedule digest: refused asm_target, says it: true
schedule-only, an EVM IR stage's: refused asm_target, says it: true
schedule then EVM IR, the schedule's: refused asm_target, says it: true
schedule then EVM IR, the EVM IR stage's: accepted, route loop
the first lowered MIR alone: refused asm_target, says it: true -/
#guard_msgs in #eval show IO Unit from do
  let cases : List (String × String × AsmCertJ × Certify.Data.StageManifest × String) :=
    [("sched_genuine", "schedule-only, the schedule's", schedGenuine, schedManifest, ""),
     ("sched_mir", "schedule-only, the first lowered MIR's",
       { schedGenuine with stage := "Stage0.json", stage_sha256 := Sha256.hexDigest stage0Bytes }, schedManifest,
       "is for the stage \"Stage0.json\", but it is used for the stage \"Sched.json\""),
     ("sched_digest", "schedule-only, another schedule digest", { schedGenuine with stage_sha256 := hex 'c' },
       schedManifest, s!"names the stage digest {hex 'c'}"),
     ("sched_evm", "schedule-only, an EVM IR stage's", genuine, schedManifest,
       "is for the stage \"Evm5.json\", but it is used for the stage \"Sched.json\""),
     ("sched_then_evm", "schedule then EVM IR, the schedule's", schedGenuine, schedEvmManifest,
       "is for the stage \"Sched.json\", but it is used for the stage \"Evm5.json\""),
     ("sched_then_evm_genuine", "schedule then EVM IR, the EVM IR stage's", genuine, schedEvmManifest, ""),
     ("mir_only", "the first lowered MIR alone", schedGenuine, mirManifest, "lists no EVM IR stage or schedule")]
  for (dirName, n, d, m, what) in cases do
    let (req, dir) ← readRequest (← writeCase dirName d (m := m) (stages := schedStages))
    IO.println s!"{n}: {← outcome (asmCertOfRequest req dir) what}"

/-! ## A command's target, from an export's `Manifest` -/

namespace Gen

def bytecode : List Nat := [0x5f, 0x5f, 0xfd]

namespace Manifest

def stages : List (String × String × String × String) :=
  [("Evm4", "evm4", "terminal-dedup", Sha256.hexDigest evm4Bytes),
   ("Evm5", "evm5", "block-cse", Sha256.hexDigest evm5Bytes),
   ("Bytecode", "bytecode", "assemble", Sha256.hexDigest code)]

def bytecodeHex : String := "5f5ffd"

def bytecodeSha256 : String := Sha256.hexDigest code

end Manifest

end Gen

-- An export whose manifest names another digest for its bytecode.
namespace BadCode

def bytecode : List Nat := [0x5f, 0x5f, 0xfd]

namespace Manifest

def stages : List (String × String × String × String) := Gen.Manifest.stages

def bytecodeHex : String := "5f5ffd"

def bytecodeSha256 : String := hex 'e'

end Manifest

end BadCode

/-- What `exportAsmTarget` says of the program `p` of the export `gen`: the target's stage and whether
it is the request's (`target`), or the refusal's class and whether its message says `what`. -/
def exportOutcome (gen p : Name) (what : String := "") : CommandElabM String := do
  try
    let t ← exportAsmTarget gen p
    return s!"{t.stage}, the request's target: {t == target}"
  catch e =>
    let m ← e.toMessageData.toString
    return s!"refused {(refusalKind? m).getD "(no class)"}, says it: {mentions (refusalMessage m) what}"

/-- info: export Gen, evm5: Evm5.json, the request's target: true
export Gen, evm4: Evm4.json, the request's target: false
export Gen, evm9: refused asm_target, says it: true
export BadCode, evm5: refused asm_target, says it: true -/
#guard_msgs in run_cmd do
  let a ← exportOutcome `Certify.Tests.AsmCertTarget.Gen `Certify.Tests.AsmCertTarget.Gen.evm5
  let b ← exportOutcome `Certify.Tests.AsmCertTarget.Gen `Certify.Tests.AsmCertTarget.Gen.evm4
  let c ← exportOutcome `Certify.Tests.AsmCertTarget.Gen `Certify.Tests.AsmCertTarget.Gen.evm9 "no row is the stage Certify.Tests.AsmCertTarget.Gen.evm9"
  let d ← exportOutcome `Certify.Tests.AsmCertTarget.BadCode `Certify.Tests.AsmCertTarget.BadCode.evm5 s!"names {hex 'e'}"
  logInfo s!"export Gen, evm5: {a}\nexport Gen, evm4: {b}\nexport Gen, evm9: {c}\nexport BadCode, evm5: {d}"

/-- info: bare, genuine: accepted, route loop
bare, another stage: refused asm_target, says it: true
bare, another stage digest: refused asm_target, says it: true
bare, another bytecode digest: refused asm_target, says it: true
bare, no stage: refused asm_target, says it: true
request for the export's evm4: refused asm_target, says it: true
request for the export's evm5: accepted, route loop -/
#guard_msgs in run_cmd do
  let t5 ← exportAsmTarget `Certify.Tests.AsmCertTarget.Gen `Certify.Tests.AsmCertTarget.Gen.evm5
  let t4 ← exportAsmTarget `Certify.Tests.AsmCertTarget.Gen `Certify.Tests.AsmCertTarget.Gen.evm4
  let mut out : Array String := #[]
  for (n, d) in controls do
    let p := tdir / s!"bare_{n.replace " " "_"}.json"
    IO.FS.writeFile p (text26 (toJson d))
    out := out.push s!"bare, {n}: {← outcome (readAsmCert p t5) "the asm_cert"}"
  -- The genuine certificate's request, for a program it is not for, and for the one it is for.
  let p := tdir / "genuine" / "request.json"
  out := out.push s!"request for the export's evm4: {← outcome (readAsmCert p t4) "but it is used for the stage \"Evm4.json\""}"
  out := out.push s!"request for the export's evm5: {← outcome (readAsmCert p t5)}"
  logInfo ("\n".intercalate out.toList)

/-! ## A stage's exact identity

A command's program is matched to the row of `Manifest.stages` whose definition, in the export's
namespace, is that program's full name, compared as names: never by its last component. The export
`Two` lists `evm1` and `Nested.evm1`, each with its own document: `Two.evm1` binds to `Evm1.json` and
`Two.Nested.evm1` to `NestedEvm1.json`, and each one's certificate is refused for the other. An export
listing only `evm1` gives `Nested.evm1` no target, one listing only `Nested.evm1` gives `evm1` none, a
manifest listing a definition twice, or two definitions with the same stage document, is refused,
and so is a definition that is not exactly a name. -/

def evm1Bytes : ByteArray := "{\"stage\": \"Evm1\"}\n".toUTF8
def nestedBytes : ByteArray := "{\"stage\": \"NestedEvm1\"}\n".toUTF8

def evm1Row : String × String × String × String := ("Evm1", "evm1", "block-layout", Sha256.hexDigest evm1Bytes)
def nestedRow : String × String × String × String :=
  ("NestedEvm1", "Nested.evm1", "block-layout", Sha256.hexDigest nestedBytes)

namespace Two
def bytecode : List Nat := [0x5f, 0x5f, 0xfd]
namespace Manifest
def stages : List (String × String × String × String) := [evm1Row, nestedRow]
def bytecodeHex : String := "5f5ffd"
def bytecodeSha256 : String := Sha256.hexDigest code
end Manifest
end Two

namespace OnlyEvm1
def bytecode : List Nat := Two.bytecode
namespace Manifest
def stages : List (String × String × String × String) := [evm1Row]
def bytecodeHex : String := "5f5ffd"
def bytecodeSha256 : String := Sha256.hexDigest code
end Manifest
end OnlyEvm1

namespace OnlyNested
def bytecode : List Nat := Two.bytecode
namespace Manifest
def stages : List (String × String × String × String) := [nestedRow]
def bytecodeHex : String := "5f5ffd"
def bytecodeSha256 : String := Sha256.hexDigest code
end Manifest
end OnlyNested

-- `evm1` listed twice.
namespace TwiceDefn
def bytecode : List Nat := Two.bytecode
namespace Manifest
def stages : List (String × String × String × String) :=
  [evm1Row, ("Evm1b", "evm1", "block-layout", Sha256.hexDigest nestedBytes)]
def bytecodeHex : String := "5f5ffd"
def bytecodeSha256 : String := Sha256.hexDigest code
end Manifest
end TwiceDefn

-- `evm2`'s row names `evm1`'s document (`Evm1.json`).
namespace TwiceFile
def bytecode : List Nat := Two.bytecode
namespace Manifest
def stages : List (String × String × String × String) :=
  [evm1Row, ("Evm1.json", "evm2", "block-layout", Sha256.hexDigest nestedBytes)]
def bytecodeHex : String := "5f5ffd"
def bytecodeSha256 : String := Sha256.hexDigest code
end Manifest
end TwiceFile

-- A definition that reads as `Nested.evm1` only after its text is cut (a trailing dot).
namespace NotAName
def bytecode : List Nat := Two.bytecode
namespace Manifest
def stages : List (String × String × String × String) :=
  [evm1Row, ("NestedEvm1", "Nested.evm1.", "block-layout", Sha256.hexDigest nestedBytes)]
def bytecodeHex : String := "5f5ffd"
def bytecodeSha256 : String := Sha256.hexDigest code
end Manifest
end NotAName

def evm1Target : AsmTarget :=
  { stage := "Evm1.json", stageSha256 := Sha256.hexDigest evm1Bytes, bytecodeSha256 := Sha256.hexDigest code }
def nestedTarget : AsmTarget :=
  { stage := "NestedEvm1.json", stageSha256 := Sha256.hexDigest nestedBytes, bytecodeSha256 := Sha256.hexDigest code }

/-- The `Manifest.stages` refusal of the export `gen` for the reason `m`, as the record's message
words it. -/
def rowsRefusal (gen : Name) (m : String) : String :=
  s!"{asmTargetKind}: {gen ++ `Manifest ++ `stages}: {m}"

/-- What `exportAsmTarget` says of the program `prog` of the export `gen`, compared with what it
should say: the target `want`, or a refusal of the class `asm_target` whose message (decoded from the
record) is `why`. -/
def exactOutcome (gen prog : Name) (want : Except String AsmTarget) : CommandElabM String := do
  let got ← try
      pure (Except.ok (← exportAsmTarget gen prog))
    catch e =>
      let m ← e.toMessageData.toString
      pure (Except.error ((refusalKind? m).getD "(no class)", refusalMessage m))
  match got, want with
  | .ok t, .ok w => return s!"{t.stage}, its own row: {t == w}"
  | .ok t, .error _ => return s!"{t.stage}, but it should be refused"
  | .error (k, m), .error w => return s!"refused {k}, the expected reason: {m == w}"
  | .error (k, _), .ok _ => return s!"refused {k}, but it has a row"

/-- info: Two, evm1: Evm1.json, its own row: true
Two, Nested.evm1: NestedEvm1.json, its own row: true
OnlyEvm1, evm1: Evm1.json, its own row: true
OnlyEvm1, Nested.evm1: refused asm_target, the expected reason: true
OnlyNested, Nested.evm1: NestedEvm1.json, its own row: true
OnlyNested, evm1: refused asm_target, the expected reason: true
TwiceDefn, evm1: refused asm_target, the expected reason: true
TwiceFile, evm1: refused asm_target, the expected reason: true
NotAName, Nested.evm1: refused asm_target, the expected reason: true -/
#guard_msgs in run_cmd do
  let ns := `Certify.Tests.AsmCertTarget
  let cases : List (String × Name × Name × Except String AsmTarget) :=
    [("Two, evm1", ns ++ `Two, ns ++ `Two.evm1, .ok evm1Target),
     ("Two, Nested.evm1", ns ++ `Two, ns ++ `Two.Nested.evm1, .ok nestedTarget),
     ("OnlyEvm1, evm1", ns ++ `OnlyEvm1, ns ++ `OnlyEvm1.evm1, .ok evm1Target),
     ("OnlyEvm1, Nested.evm1", ns ++ `OnlyEvm1, ns ++ `OnlyEvm1.Nested.evm1,
       .error (rowsRefusal (ns ++ `OnlyEvm1) s!"no row is the stage {ns ++ `OnlyEvm1.Nested.evm1}")),
     ("OnlyNested, Nested.evm1", ns ++ `OnlyNested, ns ++ `OnlyNested.Nested.evm1, .ok nestedTarget),
     ("OnlyNested, evm1", ns ++ `OnlyNested, ns ++ `OnlyNested.evm1,
       .error (rowsRefusal (ns ++ `OnlyNested) s!"no row is the stage {ns ++ `OnlyNested.evm1}")),
     ("TwiceDefn, evm1", ns ++ `TwiceDefn, ns ++ `TwiceDefn.evm1,
       .error (rowsRefusal (ns ++ `TwiceDefn) s!"2 rows are the stage {ns ++ `TwiceDefn.evm1}")),
     ("TwiceFile, evm1", ns ++ `TwiceFile, ns ++ `TwiceFile.evm1,
       .error (rowsRefusal (ns ++ `TwiceFile) s!"the stage document \"Evm1.json\" of {ns ++ `TwiceFile.evm1} is listed by 2 rows")),
     ("NotAName, Nested.evm1", ns ++ `NotAName, ns ++ `NotAName.Nested.evm1,
       .error (rowsRefusal (ns ++ `NotAName) "the row \"NestedEvm1\" has the definition \"Nested.evm1.\", which is not exactly a name"))]
  let mut out : Array String := #[]
  for (n, gen, prog, want) in cases do
    out := out.push s!"{n}: {← exactOutcome gen prog want}"
  logInfo ("\n".intercalate out.toList)

/-- The certificate route `loop` for the target `t`. -/
def certFor (t : AsmTarget) : AsmCertJ :=
  { genuine with stage := t.stage, stage_sha256 := t.stageSha256, bytecode_sha256 := t.bytecodeSha256 }

/-- info: evm1's certificate for Two.evm1: accepted, route loop
evm1's certificate for Two.Nested.evm1: refused asm_target, the expected reasons: true
Nested.evm1's certificate for Two.Nested.evm1: accepted, route loop
Nested.evm1's certificate for Two.evm1: refused asm_target, the expected reasons: true -/
#guard_msgs in run_cmd do
  let ns := `Certify.Tests.AsmCertTarget
  let t1 ← exportAsmTarget (ns ++ `Two) (ns ++ `Two.evm1)
  let t2 ← exportAsmTarget (ns ++ `Two) (ns ++ `Two.Nested.evm1)
  -- Each certificate is the one for its own stage, as `evm1Target` and `nestedTarget` state it, not
  -- the target the function under test gives.
  let c1 := certFor evm1Target
  let c2 := certFor nestedTarget
  let check (d : AsmCertJ) (t : AsmTarget) : String :=
    match d.toDocFor t, d.checkTarget t with
    | .ok x, _ => s!"accepted, route {x.route.name}"
    | .error f, .error e => s!"refused {f.kind}, the expected reasons: {f.message == e}"
    | .error f, .ok () => s!"refused {f.kind}, but it names its target"
  logInfo s!"evm1's certificate for Two.evm1: {check c1 t1}
evm1's certificate for Two.Nested.evm1: {check c1 t2}
Nested.evm1's certificate for Two.Nested.evm1: {check c2 t2}
Nested.evm1's certificate for Two.evm1: {check c2 t1}"

end Certify.Tests.AsmCertTarget
