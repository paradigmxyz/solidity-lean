import Certify.Loop.Part.Resources

-- The part's report goes under the build directory, not beside the request.
set_option certify.reportDir ".lake/build/certify-tests/reports"

/-! `loop_resources` reads each `asm_cert` document once, typed (`Certify.Stages.readAsmCertBody`), and
takes the function's main certificate by that decoded route: `loop`, `known` or `recursive`, never
an execution route's (`runContexts`, `knownContexts`, `boundedMemory`) or an every-caller run's
`contexts` one. A request for `Bump` whose one loop function's run names a `recursive` certificate
and a `runContexts` one has one main certificate, so the part goes on to the block search (which
refuses this module's empty final EVM IR, `no block 0`), as it does with only the `runContexts`
certificate; one that names two recursive certificates is refused as naming several. The schema 2.5
fixtures are restated (typed, at version 2.6) for `Bump`'s stage `Evm4.json` and bytecode, which the
request's `stage_manifest` names, since a certificate is accepted only for the stage and bytecode it
names: a certificate restated for another stage, another stage digest or another bytecode is refused
with the class `asm_target` before any certificate is selected. -/

namespace Certify.Tests.Loop.ResourcesCert

open Lean Elab Command Certify Certify.Data Certify.Schema

def tdir : System.FilePath := ".lake/certify-loop-resources-cert"

/-- The final EVM IR stage and the runtime bytes the part names, as constants. -/
def gen.evm4 : SolarTV.EVM.Program.Program := { blocks := [] }
def gen.bytecode : List Nat := [0x5f, 0x5f, 0xfd]

def fixtureBody (path kind : String) : IO Json := do
  readChecked path kind (Sha256.hexDigest (← IO.FS.readBinFile path))

/-- The stage document `Evm4.json`'s bytes: what its digest is taken of (the certificate's binding
reads no more of it). -/
def stageBytes : ByteArray := "{\"stage\": \"Evm4\"}\n".toUTF8

/-- How a case's certificates are restated: for `Bump`'s stage and bytecode, or for another stage,
another stage digest or another bytecode. -/
inductive Target where
  | genuine | otherStage | stageDigest | bytecode
  deriving BEq

/-- The schema 2.5 fixture `c`, decoded once at its version into its typed value, restated for the
stage `Evm4.json` (digest of `stageBytes`) and the bytes `5f5ffd`, or as `t` names, at version 2.6. -/
def restated (c : String) (t : Target) : IO String := do
  let j ← IO.ofExcept (parseDocument (← IO.FS.readFile s!"Certify/Tests/fixtures/v2.5/{c}.json"))
  let a ← IO.ofExcept (openAsmCert j)
  let a := { a with
    stage := if t == Target.otherStage then "Evm3.json" else "Evm4.json",
    stage_sha256 := if t == Target.stageDigest then String.ofList (List.replicate 64 '5') else Sha256.hexDigest stageBytes,
    bytecode_sha256 := Sha256.hexDigest (if t == Target.bytecode then ByteArray.mk #[0x00] else ByteArray.mk #[0x5f, 0x5f, 0xfd]) }
  return "{\n  \"schema\": " ++ quoteJson schemaId ++ ",\n  \"version\": \"2.6\",\n  \"kind\": \"asm_cert\",\n  \"body\": " ++
    canonical (toJson a) 1 ++ "\n}\n"

/-- Writes the case `name`: the manifest of `Bump` (in this module's `gen` namespace) listing
`Evm4.json` as an EVM IR stage, the fixture `loop_fuel` of `Bump.bump`, the fixture `interface`
as `Bump`'s with `bump`'s selector, the `asm_cert` fixtures `certs`, and a request for `Bump`
routing `Bump.bump` on the loop route, naming them all with their real digests. -/
def writeCase (name : String) (certs : List String) (t : Target := .genuine) : IO Unit := do
  let d := tdir / name
  IO.FS.createDirAll d
  let sha (p : System.FilePath) : IO String := return Sha256.hexDigest (← IO.FS.readBinFile p)
  let bytes := ByteArray.mk #[0x5f, 0x5f, 0xfd]
  let compiler : Compiler :=
    { version := "test", commit := none, treeClean := true,
      binarySha256 := String.ofList (List.replicate 64 '0'), profile := "release" }
  let e4 : StageEntry :=
    { file := "Evm4.json", sha256 := Sha256.hexDigest stageBytes, definition := "evm4",
      kind := "evm", index := 4, pass := "legalize-revert", passRun := 0, previous := none }
  let m : StageManifest :=
    { contract := "Bump", ns := "Certify.Tests.Loop.ResourcesCert.gen", sources := [], compiler,
      arguments := [], evmVersion := "osaka", optimization := "gas", stages := [e4],
      bytecode := { hex := "5f5ffd", sha256 := Sha256.hexDigest bytes, codeEnd := 3 }, data := [],
      immutables := [], remappings := [], sourceClosureSha256 := none }
  writeDocument (d / "stages.json") "stage_manifest" (toJson m)
  IO.FS.writeBinFile (d / "Evm4.json") stageBytes
  writeDocument (d / "loop_fuel.json") "loop_fuel" (← fixtureBody "Certify/Tests/fixtures/loop_fuel.json" "loop_fuel")
  let iface := (← IO.FS.readFile "Certify/Tests/fixtures/interface.json")
    |>.replace "\"contract\": \"Entry\"" "\"contract\": \"Bump\"" |>.replace "2404511224" "1807200729"
  IO.FS.writeFile (d / "interface.json") iface
  let mut refs : Array Json := #[]
  for (kind, file) in [("stage_manifest", "stages.json"), ("loop_fuel", "loop_fuel.json"), ("interface", "interface.json")] do
    refs := refs.push (Json.mkObj [("kind", kind), ("path", file), ("sha256", ← sha (d / file))])
  for (c, i) in certs.zipIdx do
    let file := s!"asm_cert_{i}.json"
    -- The schema 2.5 fixture, typed and restated for the case's target at 2.6, which keeps every 2.5
    -- field (a 2.4 writer would drop the route's 2.5 fields).
    IO.FS.writeFile (d / file) (← restated c t)
    refs := refs.push (Json.mkObj [("kind", "asm_cert"), ("path", file), ("sha256", ← sha (d / file))])
  writeDocument (d / "certify_request.json") "certify_request" (Json.mkObj [("name", name),
    ("contract", "Bump"), ("module", name), ("tier", "compiled"),
    ("source", Json.mkObj [("path", "stages.json"), ("sha256", ← sha (d / "stages.json"))]),
    ("documents", Json.arr refs), ("constructor_args", Json.arr #[]),
    ("lean", Json.mkObj [("budgets", Json.mkObj []), ("heartbeats", (200000 : Nat)), ("max_rec_depth", (100000 : Nat))]),
    ("report", "report.json"), ("succeeds_witness", Json.null),
    ("routes", Json.arr #[Json.mkObj [("function", "Bump.bump"), ("selector", (1807200729 : Nat)),
      ("route", Json.mkObj [("loopErasure", Json.mkObj [("loop", (0 : Nat))])])]]),
    ("any_caller", false), ("constructor_widths", Json.arr #[]), ("negative", Json.null),
    ("source_closure_sha256", Json.null)])

#eval show IO Unit from do
  writeCase "recursive_and_run" ["asm_cert_recursive", "asm_cert_run_contexts"]
  writeCase "run_only" ["asm_cert_run_contexts"]
  writeCase "two_recursive" ["asm_cert_recursive", "asm_cert_recursive"]
  writeCase "other_stage" ["asm_cert_recursive"] Target.otherStage
  writeCase "stage_digest" ["asm_cert_recursive"] Target.stageDigest
  writeCase "bytecode" ["asm_cert_recursive"] Target.bytecode

/-- A theorem of the part's report: why it was not checked. -/
structure Theorem where
  why : Option String := none
  deriving FromJson

/-- The part's report: its theorems. -/
structure Report where
  theorems : Array Theorem
  deriving FromJson

/-- Why the part's last run refused (its report's first `why`), and the report removed. -/
def lastWhy : IO String := do
  let p : System.FilePath := ".lake/build/certify-tests/reports/Certify.Tests.Loop.ResourcesCert.report.json"
  let r : Report ← IO.ofExcept (fromJson? (← readChecked p "lean_report" (Sha256.hexDigest (← IO.FS.readBinFile p))))
  IO.FS.removeFile p
  return (r.theorems.filterMap (·.why)).toList.headD "none"

#guard_msgs (drop error) in
certify_loop_resources_part ".lake/certify-loop-resources-cert/recursive_and_run/certify_request.json"

/-- info: internal: no block 0 -/
#guard_msgs in run_cmd do logInfo (← lastWhy)

#guard_msgs (drop error) in
certify_loop_resources_part ".lake/certify-loop-resources-cert/run_only/certify_request.json"

/-- info: internal: no block 0 -/
#guard_msgs in run_cmd do logInfo (← lastWhy)

#guard_msgs (drop error) in
certify_loop_resources_part ".lake/certify-loop-resources-cert/two_recursive/certify_request.json"

/-- info: the request names several asm_cert documents of route loop, known or recursive -/
#guard_msgs in run_cmd do logInfo (← lastWhy)

/-- The refusal of the last run: whether it has the class `asm_target`, and whether its message says
`what`. -/
def lastTarget (what : String) : IO String := do
  let p : System.FilePath := ".lake/build/certify-tests/reports/Certify.Tests.Loop.ResourcesCert.report.json"
  let r : Report ← IO.ofExcept (fromJson? (← readChecked p "lean_report" (Sha256.hexDigest (← IO.FS.readBinFile p))))
  IO.FS.removeFile p
  let why := refusalMessage ((r.theorems.filterMap (·.why)).toList.headD "none")
  return s!"asm_target: {decide ((why.splitOn "asm_target: ").length > 1)}, says it: {decide ((why.splitOn what).length > 1)}"

-- A certificate for another stage, another stage digest or another bytecode is refused.
#guard_msgs (drop error) in
certify_loop_resources_part ".lake/certify-loop-resources-cert/other_stage/certify_request.json"

/-- info: asm_target: true, says it: true -/
#guard_msgs in run_cmd do logInfo (← lastTarget "is for the stage \"Evm3.json\", but it is used for the stage \"Evm4.json\"")

#guard_msgs (drop error) in
certify_loop_resources_part ".lake/certify-loop-resources-cert/stage_digest/certify_request.json"

/-- info: asm_target: true, says it: true -/
#guard_msgs in run_cmd do logInfo (← lastTarget "names the stage digest 5555")

#guard_msgs (drop error) in
certify_loop_resources_part ".lake/certify-loop-resources-cert/bytecode/certify_request.json"

/-- info: asm_target: true, says it: true -/
#guard_msgs in run_cmd do logInfo (← lastTarget "names the bytecode digest")

end Certify.Tests.Loop.ResourcesCert
