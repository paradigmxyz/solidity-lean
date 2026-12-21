import Certify.Negative.Run

/-! # `certify negatives` passes only on cases it ran

A run whose `--only` names no case it makes, or whose route plans no case it can run, used to
print `ok: true` with `cases: 0` and exit 0. Each must refuse: an unknown route is a usage
error, an unmatched selector and a run whose every case was skipped exit 1 with `ok: false`. The
run here is a request with one stage document (the lowered MIR fixture) and its manifest, written to
a scratch directory; none of these runs reaches a case, so no worker runs. -/

open Lean Certify Certify.Schema Certify.Data Certify.Negative

namespace Certify.Tests.Negative.RunGates

/-- What the test reads of the command's result line. -/
structure Summary where
  ok : Bool
  cases : Option Nat := none
  deriving FromJson

/-- A run in `dir`: `stages/Stage0.json` (the lowered MIR fixture), `stages/stages.json` (the
manifest fixture with that one stage) and `certify_request.json` naming the manifest. -/
def writeRun (dir : System.FilePath) : IO System.FilePath := do
  IO.FS.createDirAll (dir / "stages")
  IO.FS.writeFile (dir / "stages" / "Stage0.json") (← IO.FS.readFile "Certify/Tests/Data/fixtures/stage.json")
  let ssha := Sha256.hexDigest (← IO.FS.readBinFile (dir / "stages" / "Stage0.json"))
  let mj ← IO.ofExcept (openEnvelope "stage_manifest"
    (← IO.ofExcept (parseDocument (← IO.FS.readFile "Certify/Tests/Data/fixtures/stage_manifest.json"))))
  let m ← IO.ofExcept (fromJson? mj : Except String StageManifest)
  let some e := m.stages.head? | throw (IO.userError "the manifest fixture names no stage")
  let m := { m with stages := [{ e with file := "Stage0.json", sha256 := ssha, previous := none }] }
  writeDocument (dir / "stages" / "stages.json") "stage_manifest" (toJson m)
  let msha := Sha256.hexDigest (← IO.FS.readBinFile (dir / "stages" / "stages.json"))
  let req : CertifyRequest := {
    name := "gates", contract := m.contract, module := "Certified.gates", tier := .compiled,
    source := { path := "stages/stages.json", sha256 := msha },
    documents := #[{ kind := "stage_manifest", path := "stages/stages.json", sha256 := msha }],
    constructorArgs := #[], lean := { heartbeats := 200000, maxRecDepth := none }, report := "report.json" }
  writeDocument (dir / "certify_request.json") "certify_request" (toJson req)
  return dir / "certify_request.json"

/-- `certify negatives ARGS`: its exit code and its result line, decoded. -/
def negatives (args : List String) : IO String := do
  let (out, code) ← IO.FS.withIsolatedStreams (Certify.Negative.main args)
  let line := (out.splitOn "\n").filter (!·.isEmpty) |>.getLast?.getD ""
  return match Json.parse line >>= fromJson? (α := Summary) with
    | .ok s => s!"exit {code}, ok {s.ok}, cases {s.cases.getD 0}"
    | .error e => s!"exit {code}, no result: {e}"

/-- info: --only NoSuchCase: exit 1, ok false, cases 0
--route bogus: exit 2, ok false, cases 0
--route any without --tree: exit 1, ok false, cases 0 -/
#guard_msgs in
#eval show IO Unit from do
  let dir ← IO.FS.createTempDir
  try
    let req := (← writeRun dir).toString
    let work := (dir / "work").toString
    IO.println s!"--only NoSuchCase: {← negatives [req, "--only", "NoSuchCase", "--work", work]}"
    IO.println s!"--route bogus: {← negatives [req, "--route", "bogus", "--work", work]}"
    IO.println s!"--route any without --tree: {← negatives [req, "--route", "any", "--work", work]}"
  finally
    IO.FS.removeDirAll dir

end Certify.Tests.Negative.RunGates
