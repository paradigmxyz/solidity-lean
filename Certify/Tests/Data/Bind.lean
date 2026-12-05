import Certify.Data.Spec
import Certify.Data.Documents

/-! Tests that every document a part reads is bound to the contract the request certifies: a
correctly pinned stage manifest of another contract declares nothing, a `spec_export` that does
not export the requested contract (no contract at all, or only another one) declares nothing,
and `source_facts` about another contract are refused when read, in a part and in `IO`. The same
documents about the requested contract are read. -/

open Lean Certify Certify.Data Certify.Schema

def bdir : System.FilePath := ".lake/certify-data-bind"

/-- Writes the request `name` for `contract`, naming each `(kind, file, body)` document, written
beside it with its real digest. -/
def writeBound (name contract : String) (docs : List (String × String × Json)) : IO Unit := do
  let d := bdir / name
  IO.FS.createDirAll d
  let mut refs : Array Json := #[]
  let mut src := Json.null
  for (kind, file, body) in docs do
    writeDocument (d / file) kind body
    let sha := Sha256.hexDigest (← IO.FS.readBinFile (d / file))
    refs := refs.push (Json.mkObj [("kind", kind), ("path", file), ("sha256", sha)])
    if src.isNull then src := Json.mkObj [("path", file), ("sha256", sha)]
  writeDocument (d / "certify_request.json") "certify_request" (Json.mkObj [("name", name),
    ("contract", contract), ("module", name), ("tier", "compiled"), ("source", src),
    ("documents", Json.arr refs), ("constructor_args", Json.arr #[]),
    ("lean", Json.mkObj [("budgets", Json.mkObj []), ("heartbeats", (200000 : Nat)), ("max_rec_depth", (100000 : Nat))]),
    ("report", "report.json"), ("succeeds_witness", Json.null), ("routes", Json.arr #[]),
    ("any_caller", false), ("constructor_widths", Json.arr #[]), ("negative", Json.null),
    ("source_closure_sha256", Json.null)])

/-- A stage manifest of the contract `C` that lists no program stage. -/
def manifestOfC (ns : String) : Json :=
  let bytes := ByteArray.mk #[0x5f, 0x5f, 0xfd]
  let compiler : Compiler :=
    { version := "test", commit := none, treeClean := true,
      binarySha256 := String.ofList (List.replicate 64 '0'), profile := "release" }
  let m : StageManifest :=
    { contract := "C", ns, sources := [], arguments := [], evmVersion := "osaka",
      optimization := "gas", stages := [], data := [], immutables := [], remappings := [],
      sourceClosureSha256 := none, compiler,
      bytecode := { hex := "5f5ffd", sha256 := Sha256.hexDigest bytes, codeEnd := 3 } }
  toJson m

/-- A fixture document's body, read after its digest checks. -/
def fixtureBody (path kind : String) : IO Json := do
  readChecked path kind (Sha256.hexDigest (← IO.FS.readBinFile path))

def specBody : IO Json := fixtureBody "Certify/Tests/Data/fixtures/spec_export.json" "spec_export"
def factsBody : IO Json := fixtureBody "Certify/Tests/fixtures/source_facts.json" "source_facts"

#eval show IO Unit from do
  writeBound "stage_other" "Other" [("stage_manifest", "stages.json", manifestOfC "Certify.Tests.BindOther")]
  writeBound "stage_ok" "C" [("stage_manifest", "stages.json", manifestOfC "Certify.Tests.BindOk")]
  writeBound "spec_none" "Entry" [("spec_export", "spec_export.json", (← specBody).setObjVal! "contracts" (Json.arr #[]))]
  writeBound "spec_other" "Other" [("spec_export", "spec_export.json", ← specBody)]
  writeBound "spec_ok" "Entry" [("spec_export", "spec_export.json", ← specBody)]
  writeBound "facts_other" "Entry" [("source_facts", "source_facts.json", ← factsBody)]
  writeBound "facts_ok" "Bump" [("source_facts", "source_facts.json", ← factsBody)]

/-- The report of this module's last part in the case `case` says `what`, and the case declared
nothing under `n`. -/
def refusedWith (case what : String) (n : Name) : Lean.Elab.Command.CommandElabM Unit := do
  if (← getEnv).contains n then throwError "{case}: {n} was declared"
  let p := bdir / case / "Certify.Tests.Data.Bind.report.json"
  let r ← IO.FS.readFile p
  IO.FS.removeFile p
  unless (r.splitOn what).length > 1 do throwError "{case}: the report does not say {what}"

-- A stage manifest of `C` for a request that certifies `Other`: nothing declared.
#guard_msgs (drop error) in
certify_stage ".lake/certify-data-bind/stage_other/certify_request.json" for "Manifest"
run_cmd refusedWith "stage_other" "is about \\\"C\\\"" `Certify.Tests.BindOther.Manifest.stages

-- The same manifest for a request that certifies `C` declares it.
certify_stage ".lake/certify-data-bind/stage_ok/certify_request.json" for "Manifest"
example : Certify.Tests.BindOk.Manifest.stages.map (·.1) = ["Bytecode"] := rfl

-- An export with no contract: no metadata, no bundle, no well-formedness proof.
#guard_msgs (drop error) in
#certify spec ".lake/certify-data-bind/spec_none/certify_request.json"
run_cmd refusedWith "spec_none" "exports []" `Certified.spec_none.gen.Entry.Spec.manifest

-- An export of `Entry` for a request that certifies `Other`: refused.
#guard_msgs (drop error) in
#certify spec ".lake/certify-data-bind/spec_other/certify_request.json"
run_cmd refusedWith "spec_other" "the request certifies \\\"Other\\\"" `Certified.spec_other.gen.Other.Spec.manifest

-- The export of the requested contract declares its bundle and proves it well formed.
#certify spec ".lake/certify-data-bind/spec_ok/certify_request.json"
example : Certified.spec_ok.gen.Entry.Spec.Entry.WF = true := Certified.spec_ok.gen.Entry.Spec.Entry_wf

/-- What reading the case's `source_facts` gives, in `IO` (`Doc.read?`). -/
def readFacts (case : String) : IO String := do
  let p := bdir / case / "certify_request.json"
  let (req, dir) ← readRequest p
  try
    match ← Doc.read? Doc.SourceFacts req dir "source_facts" with
    | some f => return s!"read {f.features.size} features"
    | none => return "none"
  catch e => return if ((toString e).splitOn "is about \"Bump\"").length > 1 then "refused: about Bump" else s!"refused: {e}"

/-- info: refused: about Bump
read 1 features -/
#guard_msgs in #eval show IO Unit from do
  IO.println (← readFacts "facts_other")
  IO.println (← readFacts "facts_ok")

-- In a part (`PartM.document?`), the same.
syntax "certify_bind_facts " str : command
elab_rules : command
  | `(certify_bind_facts $r) => runPart "bind" r.getString do
    let some f ← PartM.document? Doc.SourceFacts "source_facts" | throwError "no source_facts"
    PartM.record { name := "facts", status := .checked, statement := some s!"{f.features.size} features" }

#guard_msgs (drop error) in
certify_bind_facts ".lake/certify-data-bind/facts_other/certify_request.json"
run_cmd refusedWith "facts_other" "is about \\\"Bump\\\"" `facts

certify_bind_facts ".lake/certify-data-bind/facts_ok/certify_request.json"
run_cmd do
  let p := bdir / "facts_ok" / "Certify.Tests.Data.Bind.report.json"
  let r ← IO.FS.readFile p
  IO.FS.removeFile p
  unless (r.splitOn "\"status\": \"checked\"").length > 1 && (r.splitOn "\"statement\": \"1 features\"").length > 1 do
    throwError "facts_ok: the part did not read the facts about Bump: {r}"
