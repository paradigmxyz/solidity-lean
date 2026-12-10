import Certify.Data.CallerRoute

/-! Tests that the caller route's facts come only from documents about the requested contract:
the `interface` of `Entry` with the `source_facts` of another contract (`Bump`) is refused when
the facts are read, before any route is chosen from them; with `source_facts` about `Entry` the
facts are read, and keep the contract they are about. -/

open Lean Certify Certify.Data Certify.Schema Certify.Data.CallerRoute

def rdir : System.FilePath := ".lake/certify-data-bind-route"

def fixtureBody (path kind : String) : IO Json := do
  readChecked path kind (Sha256.hexDigest (← IO.FS.readBinFile path))

/-- Writes the case `name`: the fixture `interface` (of `Entry`), `facts` as its `source_facts`,
and a request for `Entry` naming both with their real digests. -/
def writeRoute (name : String) (facts : Json) : IO Unit := do
  let d := rdir / name
  IO.FS.createDirAll d
  writeDocument (d / "interface.json") "interface" (← fixtureBody "Certify/Tests/fixtures/interface.json" "interface")
  writeDocument (d / "source_facts.json") "source_facts" facts
  let isha := Sha256.hexDigest (← IO.FS.readBinFile (d / "interface.json"))
  let fsha := Sha256.hexDigest (← IO.FS.readBinFile (d / "source_facts.json"))
  writeDocument (d / "certify_request.json") "certify_request" (Json.mkObj [("name", name),
    ("contract", "Entry"), ("module", name), ("tier", "certified"),
    ("source", Json.mkObj [("path", "interface.json"), ("sha256", isha)]),
    ("documents", Json.arr #[Json.mkObj [("kind", "interface"), ("path", "interface.json"), ("sha256", isha)],
      Json.mkObj [("kind", "source_facts"), ("path", "source_facts.json"), ("sha256", fsha)]]),
    ("constructor_args", Json.arr #[]),
    ("lean", Json.mkObj [("budgets", Json.mkObj []), ("heartbeats", (200000 : Nat)), ("max_rec_depth", (100000 : Nat))]),
    ("report", "report.json"), ("succeeds_witness", Json.null), ("routes", Json.arr #[]),
    ("any_caller", false), ("constructor_widths", Json.arr #[]), ("negative", Json.null),
    ("source_closure_sha256", Json.null)])

#eval show IO Unit from do
  let facts ← fixtureBody "Certify/Tests/fixtures/source_facts.json" "source_facts"
  writeRoute "other" facts
  writeRoute "own" (facts.setObjVal! "contract" "Entry")

/-- What reading the case's facts for the caller route gives. -/
def routeFacts (case : String) : IO String := do
  let (req, dir) ← readRequest (rdir / case / "certify_request.json")
  try
    discard <| factsOfDocuments req dir
    let some f ← Doc.read? Doc.SourceFacts req dir "source_facts" | return "no facts"
    return s!"read {f.features.size} features"
  catch e => return if ((toString e).splitOn "is about \"Bump\"").length > 1 then "refused: about Bump" else s!"refused: {e}"

/-- info: refused: about Bump
read 1 features -/
#guard_msgs in #eval show IO Unit from do
  IO.println (← routeFacts "other")
  IO.println (← routeFacts "own")

-- The facts keep the contract they are about.
/-- info: Entry -/
#guard_msgs in #eval show IO Unit from do
  let (req, dir) ← readRequest (rdir / "own" / "certify_request.json")
  let some f ← Doc.read? Doc.SourceFacts req dir "source_facts" | throw <| IO.userError "no facts"
  IO.println f.contract
