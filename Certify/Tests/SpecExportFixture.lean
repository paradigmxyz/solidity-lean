import Certify.SpecConnect.SpecExport

/-! # The spec bundle from `spec_export` documents

solar's own fixtures (its `crates/certify-schema/tests/fixtures/spec_export.json`, schema 2.4, and
`v2.0/spec_export.json`, copied here as `spec_export_v2_0.json`): integers as decimal strings, one
contract with ghosts whose ghost transition is in `ghost_sets` (the bundle's `FnSpec.ghostSets` stay
empty), declared constructor ghost assignments and no constructor export. Then the 2.0 fixture and
documents changed in one place each, which the reader refuses, and documents with a constructor
export or a constructor refusal. -/

open Lean SolidCore.Spec Certify.SpecConnect

certify_spec_bundle Certify.Tests.Fixture.Entry from "Certify/Tests/fixtures/spec_export.json"

-- The fixture's contract, as its JSON says (the literal and the slot were decimal strings).
example : Certify.Tests.Fixture.Entry.fuel = 64 := rfl
example : Certify.Tests.Fixture.Entry.spec.name = "Entry" := rfl
example : (Certify.Tests.Fixture.Entry.spec.specs.map (·.selector)) = [2404511224] := rfl
example : (Certify.Tests.Fixture.Entry.spec.specs.map (·.params)) = [[.bool, .uint 256]] := rfl
example : (Certify.Tests.Fixture.Entry.spec.specs.map (·.ensures.length)) = [1] := rfl
-- The ghost transition is the document's `ghost_sets`, not the bundle's.
example : (Certify.Tests.Fixture.Entry.spec.specs.map (·.ghostSets)) = [[]] := rfl
example : Certify.Tests.Fixture.Entry_ghostSets =
    [("Entry.echo", 2404511224, [("calls", [.env .sender], .bin .add (.ghost "calls" [.env .sender]) (.lit 1))])] := rfl
example : Certify.Tests.Fixture.Entry_ghostRefused = [] := rfl
example : Certify.Tests.Fixture.Entry_ctorGhostSets = [("deployed", [], .lit 1)] := rfl
-- No constructor export and no refusal: neither `_ctor` nor `_ctorRefused`.
#eval show MetaM Unit from do
  for n in [`Certify.Tests.Fixture.Entry_ctor, `Certify.Tests.Fixture.Entry_ctorRefused] do
    if (← getEnv).contains n then throwError "unexpected {n}"

namespace Certify.Tests.SpecExportFixture

/-- The 2.4 fixture's path. -/
def fixture : System.FilePath := "Certify/Tests/fixtures/spec_export.json"

/-- What the reader makes of the document `text`: `ok` and the contract, or its refusal. -/
def readText (text : String) : String :=
  match Schema.parseDocument text >>= Schema.openEnvelope "spec_export" >>= (contractOfJson · "") with
  | .ok c => s!"ok {c.name}"
  | .error e => e

/-- `j` without the field `k`. -/
def dropKey (k : String) : Json → Json
  | .obj kvs => Json.mkObj (kvs.toArray.toList.filter (·.1 != k))
  | j => j

/-- The 2.4 fixture's text with `f` applied to its contract. -/
def withContract (f : Json → Json) : IO String := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile fixture))
  let body := j.getObjValD "body"
  let some c := (body.getObjValD "contracts").getArr?.toOption.bind (·[0]?) | throw (IO.userError "no contract")
  return (j.setObjVal! "body" (body.setObjVal! "contracts" (Json.arr #[f c]))).compress

/-- Whether `s` contains `t`. -/
def has (s t : String) : Bool := (s.splitOn t).length > 1

/-- Fails unless the reader's answer for `text` contains `needle`. -/
def expect (what text needle : String) : IO Unit := do
  let e := readText text
  unless has e needle do throw (IO.userError s!"{what}: expected {needle.quote}, got {e}")

#eval show IO Unit from do
  expect "the 2.4 fixture" (← IO.FS.readFile fixture) "ok Entry"
  -- 2.0 has no decoder here: solar's 2.0 fixture is refused, not read as 2.4.
  expect "the 2.0 fixture" (← IO.FS.readFile "Certify/Tests/fixtures/spec_export_v2_0.json")
    "version 2.0 is not readable at version 2.4"
  -- Every 2.4 field is required.
  expect "no ghost_sets" (← withContract (dropKey "ghost_sets")) "missing field \"ghost_sets\""
  expect "a fact without unclassified" (← withContract fun c =>
    c.setObjVal! "facts" (Json.arr (((c.getObjValD "facts").getArr?.toOption.getD #[]).map (dropKey "unclassified"))))
    "missing field \"unclassified\""
  -- A ghost transition is stated only for a contract with ghosts, and only of a function it specifies.
  expect "ghost_sets without ghosts" (← withContract fun c =>
    let b := c.getObjValD "bundle"
    c.setObjVal! "bundle" (b.setObjVal! "spec" ((b.getObjValD "spec").setObjVal! "ghosts" (Json.arr #[]))))
    "the contract has no ghosts"
  expect "ghost_sets of another function" (← withContract fun c =>
    c.setObjVal! "ghost_sets" (Json.arr #[Json.arr #["Entry.other", Json.arr #[2404511224, Json.arr #[]]]]))
    "is not a function the bundle specifies"
  -- A selector is a number, never a string.
  expect "a string selector" (← withContract fun c =>
    c.setObjVal! "ghost_sets" (Json.arr #[Json.arr #["Entry.echo", Json.arr #["2404511224", Json.arr #[]]]]))
    "expected a natural number"
  -- Each integer has the width spec.rs gives it: a selector past u32 (with the ghost transition that
  -- names it cleared) and a type's width past u16 are refused, the largest u32 selector is read.
  let setSel (n : Nat) (c : Json) : Json :=
    let b := c.getObjValD "bundle"
    let sp := b.getObjValD "spec"
    let sel (f : Json) := f.setObjVal! "selector" (toJson n)
    let specs := ((sp.getObjValD "specs").getArr?.toOption.getD #[]).map sel
    let facts := ((c.getObjValD "facts").getArr?.toOption.getD #[]).map sel
    ((c.setObjVal! "bundle" (b.setObjVal! "spec" (sp.setObjVal! "specs" (Json.arr specs)))).setObjVal! "facts"
      (Json.arr facts)).setObjVal! "ghost_sets" (Json.arr #[])
  expect "a selector past u32" (← withContract (setSel (2 ^ 32))) "4294967296 does not fit in u32"
  expect "the largest u32 selector" (← withContract (setSel (2 ^ 32 - 1))) "ok Entry"
  expect "a width past u16" ((← IO.FS.readFile fixture).replace "\"bits\": 256" "\"bits\": 65536")
    "65536 does not fit in u16"
  -- A body with two contracts names the one it means: unnamed, it is refused, not read as its first.
  let two ← do
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile fixture))
    let body := j.getObjValD "body"
    let some c := (body.getObjValD "contracts").getArr?.toOption.bind (·[0]?) | throw (IO.userError "no contract")
    let b := c.getObjValD "bundle"
    let other := (c.setObjVal! "name" "Another").setObjVal! "bundle"
      (b.setObjVal! "spec" ((b.getObjValD "spec").setObjVal! "name" "Another"))
    pure (body.setObjVal! "contracts" (Json.arr #[c, other]))
  let pick (n : String) : String := match contractOfJson two n with
    | .ok c => s!"ok {c.name}"
    | .error e => e
  unless has (pick "") "the document has 2 contracts (Entry, Another), so a contract must be named" do
    throw (IO.userError s!"two contracts, unnamed: {pick ""}")
  unless pick "Another" == "ok Another" && pick "Entry" == "ok Entry" do
    throw (IO.userError s!"two contracts, named: {pick "Another"}, {pick "Entry"}")
  unless has (pick "Third") "no contract Third" do throw (IO.userError s!"an unknown name: {pick "Third"}")
  -- A key twice is refused before the text is parsed.
  expect "ghost_sets twice" (((← IO.FS.readFile fixture).replace "\"ghost_sets\": [" "\"ghost_sets\": [], \"ghost_sets\": ["))
    "duplicate key \"ghost_sets\""

end Certify.Tests.SpecExportFixture

/-- A contract without ghosts: no ghost transition, a constructor export, declared constructor ghost
assignments, or (`refused`) the constructor's refusal instead of its export. -/
def Certify.Tests.SpecExportFixture.derived (refused : Bool) : Json := Json.mkObj [
    ("schema", "solar-certify"), ("version", "2.4"), ("kind", "spec_export"),
    ("body", Json.mkObj [("manifest", Json.mkObj [("source", "x.sol"), ("sourceSha256", String.ofList (List.replicate 64 '0')),
        ("compiler", "test"), ("options", Json.arr #[]), ("bytecodeSha256", "")]), ("trusted", Json.arr #[]), ("closure", Json.null),
      ("contracts", Json.arr #[Json.mkObj [
      ("facts", Json.arr #[]), ("ctor_refused", if refused then Json.str "constructor: calls a function" else Json.null),
      ("ghost_refused", Json.arr #[]), ("ghost_sets", Json.arr #[]),
      ("name", "Derived"),
      ("bundle", Json.mkObj [("fuel", 0), ("spec", Json.mkObj [("name", "Derived"), ("fns", Json.arr #[]),
        ("invariants", Json.arr #[]), ("ghosts", Json.arr #[]), ("specs", Json.arr #[]), ("ctor", Json.null)])]),
      ("ctor_export", if refused then Json.null else Json.mkObj [("fns", Json.arr #[]), ("fuel", 0), ("params", Json.arr #[]),
        ("requires", Json.arr #[]),
        ("ensures", Json.arr #[Json.mkObj [("bin", Json.mkObj [("op", "eq"),
          ("a", Json.mkObj [("load", Json.mkObj [("place", Json.mkObj [("slot", Json.mkObj [("n", "1")])]),
            ("offset", Json.mkObj [("lit", Json.mkObj [("v", "0")])]), ("size", 32),
            ("ty", Json.mkObj [("uint", Json.mkObj [("bits", 256)])])])]),
          ("b", Json.mkObj [("lit", Json.mkObj [("v", "1")])])])]]),
        ("succeeds_if", Json.arr #[])]),
      ("ctor_ghost_sets", Json.arr #[]), ("ctor_ghost_sets_declared", Json.bool !refused)]])])]

#eval show IO Unit from do
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile ".lake/certify-spec-export-ctor.json" (Certify.Tests.SpecExportFixture.derived false).compress
  IO.FS.writeFile ".lake/certify-spec-export-ctor-refused.json" (Certify.Tests.SpecExportFixture.derived true).compress

certify_spec_bundle Certify.Tests.Fixture.Derived from ".lake/certify-spec-export-ctor.json"

/-- The constructor spec, as solar-verify's module states it (`Derived_ctor` of a contract whose
constructor sets slot 1 to 1). -/
example : Certify.Tests.Fixture.Derived_ctor =
    (([] : List SpecFn), 0, ([] : List Ty), ([] : List SolidCore.Spec.Term),
      [(.bin .eq (.load (.slot 1) (.lit 0) 32 (.uint 256)) (.lit 1))], ([] : List SolidCore.Spec.Term)) := rfl
example : Certify.Tests.Fixture.Derived_ctorGhostSets = [] := rfl

certify_spec_bundle Certify.Tests.Fixture.Refused from ".lake/certify-spec-export-ctor-refused.json"

example : Certify.Tests.Fixture.Refused_ctorRefused = "constructor: calls a function" := rfl
-- No ghosts: no `_ghostSets` or `_ghostRefused`; constructor ghost assignments not declared.
#eval show MetaM Unit from do
  for n in [`Certify.Tests.Fixture.Refused_ctor, `Certify.Tests.Fixture.Refused_ghostSets,
      `Certify.Tests.Fixture.Refused_ghostRefused, `Certify.Tests.Fixture.Refused_ctorGhostSets,
      `Certify.Tests.Fixture.Derived_ghostSets, `Certify.Tests.Fixture.Derived_ctorRefused] do
    if (← getEnv).contains n then throwError "unexpected {n}"
