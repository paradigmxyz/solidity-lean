import Certify.SpecConnect.SpecExport
import Certify.Frontend.Closure

/-! # A spec export's closure, checked as solar's reader checks it

`decodeSpecExport` refuses a closure that lists a source twice, or whose `source_closure_sha256` is
not the digest of its sources and remappings (`manifest::closure_sha256`). The 2.4 fixture's
closure, whose digest solar wrote, reads; so does a closure of two sources given out of order and a
remapping, whose digest the front end's copy of the digest (`Frontend.Closure.closureSha256`)
gives. The same closures with a source listed twice (with its digest or another), or with another
digest, are refused, with solar's words. -/

open Lean Certify Certify.SpecConnect Certify.SpecConnect.SpecJson

namespace Certify.Tests.SpecExportClosure

/-- The body of the 2.4 fixture with a closure. -/
def fixtureBody : IO Json := do
  let text ← IO.FS.readFile "Certify/Tests/fixtures/spec_export_closure.json"
  IO.ofExcept (Schema.parseDocument text >>= Schema.openEnvelope "spec_export")

/-- What the reader makes of `body` with the closure `c`: the paths it read, or its refusal. -/
def readWith (body : Json) (c : SpecClosureJ) : String :=
  match decodeSpecExport (body.setObjVal! "closure" (toJson c)) with
  | .ok e => s!"read {(e.closure.map fun c => c.sources.map (·.path)).getD []}"
  | .error e => e

/-- A closure of two sources, out of order, and a remapping, with the front end's digest of it. -/
def twoSources : SpecClosureJ :=
  let sources : List SourceFileJ :=
    [{ path := "lib/B.sol", sha256 := String.ofList (List.replicate 64 'b') },
     { path := "A.sol", sha256 := String.ofList (List.replicate 64 'a') }]
  let remappings : List RemappingJ := [{ context := "", «prefix» := "lib/", path := "lib/" }]
  let listing : Frontend.Closure.Listing :=
    { entry := "A.sol", sources := (sources.map fun s => { path := s.path, sha256 := s.sha256 }).toArray,
      remappings := (remappings.map fun r => { context := r.context, «prefix» := r.«prefix», path := r.path }).toArray,
      source_closure_sha256 := "" }
  { sources, remappings, source_closure_sha256 := Frontend.Closure.closureSha256 listing }

/-- info: ["the fixture: read [Entry.sol]",
  "the fixture, listed twice: spec_export: Certify.SpecConnect.SpecJson.SpecExportJ.closure: source Entry.sol is listed twice",
  "the fixture, listed twice with another digest: spec_export: Certify.SpecConnect.SpecJson.SpecExportJ.closure: source Entry.sol is listed twice",
  "the fixture, another digest: spec_export: Certify.SpecConnect.SpecJson.SpecExportJ.closure: source_closure_sha256 0000000000000000000000000000000000000000000000000000000000000000 is not 5d2d9e11b8fe1fa64f3db07e4f36703f41f05f25a180329ce99818e175cf10e9, the digest of its sources and remappings",
  "two sources: read [lib/B.sol, A.sol]",
  "two sources, one listed twice: spec_export: Certify.SpecConnect.SpecJson.SpecExportJ.closure: source A.sol is listed twice",
  "two sources, without the remapping: spec_export: Certify.SpecConnect.SpecJson.SpecExportJ.closure: source_closure_sha256 6e40e4222de8c5cee3a36192625a37e4c94a85a28f4b978a006602b6e5e1937f is not 99e4cb5972a6588e9ad0df3dc601ab8b4ab6217c487bfe7ac13792ad8b054647, the digest of its sources and remappings"] -/
#guard_msgs in #eval show IO (List String) from do
  let body ← fixtureBody
  let some c := (← IO.ofExcept (decodeSpecExport body)).closure | throw (IO.userError "the fixture has no closure")
  let zeros := String.ofList (List.replicate 64 '0')
  let other := c.sources.map fun s => { s with sha256 := String.ofList (List.replicate 64 'e') }
  let t := twoSources
  return [s!"the fixture: {readWith body c}",
    s!"the fixture, listed twice: {readWith body { c with sources := c.sources ++ c.sources }}",
    s!"the fixture, listed twice with another digest: {readWith body { c with sources := c.sources ++ other }}",
    s!"the fixture, another digest: {readWith body { c with source_closure_sha256 := zeros }}",
    s!"two sources: {readWith body t}",
    s!"two sources, one listed twice: {readWith body { t with sources := t.sources ++ t.sources.drop 1 }}",
    s!"two sources, without the remapping: {readWith body { t with remappings := [] }}"]

end Certify.Tests.SpecExportClosure
