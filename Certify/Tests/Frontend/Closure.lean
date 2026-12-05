import Certify.Frontend

/-! Tests of the closure join (`Certify.Frontend.Closure`), the Lean port of solidity-lean's
`scripts/solc_closure.py`: the listing's refusals and the join's, each with the reference's message,
on small units with exactly the fields the join reads; the closure digest of OpenZeppelin v5.0.2's
ERC20Mock closure (the driver's `c2ffb869…`); and `#certify source` over a closure run's request
(fixtures/closure: the reference test's Base/Top closure, solc 0.8.35's units in a 2.4 `solc_ast`),
whose module binds `importedClosureSha256` to the request's digest by a kernel-checked `rfl`, and
fails to build that binding for a request naming another digest. -/

namespace Certify.Tests.Frontend.Closure

open Lean Certify.Frontend Certify.Frontend.Closure

def j (s : String) : Json := (Json.parse s).toOption.getD .null

/-- The verdict: `ok`, or the refusal's message. -/
def verdict {α} (x : M α) : String := match x with
  | .ok _ => "ok"
  | .error r => r.message

def sha (c : Char) : String := String.ofList (List.replicate 64 c)

def listing (paths : List String) (entry := "Top.sol") : Listing :=
  { entry, sources := (paths.map fun p => { path := p, sha256 := sha '1' }).toArray, remappings := #[],
    source_closure_sha256 := sha 'a' }

def pragmaSol : String := r#"{"nodeType": "PragmaDirective", "id": 1, "literals": ["solidity", "^", "0.8", ".20"]}"#
def pragmaAbi : String := r#"{"nodeType": "PragmaDirective", "id": 9, "literals": ["abicoder", "v1"]}"#
def contractNode (name : String) (id : Nat) : String :=
  "{\"nodeType\": \"ContractDefinition\", \"id\": " ++ toString id ++ ", \"name\": \"" ++ name ++ "\"}"
def importNode (unit : Nat) (ua : String := "") (sym : String := r#"[{"foreign": {"name": "Base"}, "local": null}]"#) : String :=
  "{\"nodeType\": \"ImportDirective\", \"id\": 5, \"file\": \"./lib/Base.sol\", \"sourceUnit\": " ++ toString unit ++
    ", \"unitAlias\": \"" ++ ua ++ "\", \"symbolAliases\": " ++ sym ++ "}"

def unit (path : String) (sid id : Nat) (nodes : List String) : ClosureUnit :=
  { path, source_id := sid, ast := j ("{\"nodeType\": \"SourceUnit\", \"id\": " ++ toString id ++
      ", \"src\": \"0:1:" ++ toString sid ++ "\", \"nodes\": [" ++ ", ".intercalate nodes ++ "]}") }

def base (extra : List String := []) : ClosureUnit := unit "lib/Base.sol" 0 3 ([pragmaSol, contractNode "Base" 2] ++ extra)
def top (imp : String := importNode 3) (extra : List String := []) : ClosureUnit :=
  unit "Top.sol" 1 7 ([pragmaSol, imp, contractNode "Top" 6] ++ extra)

def two : Listing := listing ["lib/Base.sol", "Top.sol"]

/-- The names of the joined unit's children, in order. -/
structure Named where
  nodeType : String
  name : Option String := none
  deriving FromJson

structure Nodes where
  nodes : Array Named
  deriving FromJson

def joinedNames (x : M Joined) : List String := match x with
  | .ok jn => match (fromJson? jn.ast : Except String Nodes) with
    | .ok n => n.nodes.toList.map fun c => c.name.getD c.nodeType
    | .error e => [e]
  | .error r => [r.message]

-- Base, imported, first; the import dropped; the pragma once; only Top is the entry's.
#guard joinedNames (join two #[base, top]) == ["PragmaDirective", "Base", "Top"]
#guard (match join two #[base, top] with | .ok jn => jn.entryContracts | .error _ => []) == ["Top"]
-- The units' order in solc's output or the listing does not matter.
#guard joinedNames (join (listing ["Top.sol", "lib/Base.sol"]) #[top, base]) == ["PragmaDirective", "Base", "Top"]

#guard verdict (join two #[base, top (importNode 3 "X" "[]")]) ==
  "--closure: Top.sol: import './lib/Base.sol' as X: an aliased unit is not joined"
#guard verdict (join two #[base, top (importNode 3 "" r#"[{"foreign": {"name": "Base"}, "local": "B"}]"#)]) ==
  "--closure: Top.sol: import {Base as B}: an aliased name is not joined"
-- A local name equal to the foreign one is no alias.
#guard verdict (join two #[base, top (importNode 3 "" r#"[{"foreign": {"name": "Base"}, "local": "Base"}]"#)]) == "ok"
#guard verdict (join two #[base, top (importNode 99)]) ==
  "--closure: Top.sol: import './lib/Base.sol' resolves to no listed source"
#guard verdict (join (listing ["Top.sol"]) #[base, top]) ==
  "--closure: solc read other sources than the closure lists: ['lib/Base.sol']"
#guard verdict (join two #[top]) ==
  "--closure: solc read other sources than the closure lists: ['lib/Base.sol']"
#guard verdict (join two #[base, { top with ast := j r#"{"nodeType": "SourceUnit", "id": 7, "src": "0:0:0"}"# }]) ==
  "--closure: Top.sol: the source unit has no list of nodes"
#guard verdict (join two #[base, { top with ast := j r#"{"nodeType": "SourceUnit", "id": 7, "nodes": {}}"# }]) ==
  "--closure: Top.sol: the source unit has no list of nodes"
#guard verdict (join two #[base [r#"{"nodeType": "FunctionDefinition", "id": 10, "name": "f"}"#],
    top (extra := [r#"{"nodeType": "FunctionDefinition", "id": 11, "name": "f"}"#])]) ==
  "--closure: two top-level declarations are named 'f' (lib/Base.sol, Top.sol)"
#guard verdict (join two #[base, top (extra := [r#"{"nodeType": "UsingForDirective", "id": 12, "global": false}"#])]) ==
  "--closure: Top.sol: a file-level using-for that is not global applies to its own file only"
#guard verdict (join two #[base, top (extra := [r#"{"nodeType": "UsingForDirective", "id": 12, "global": true}"#])]) == "ok"
#guard verdict (join two #[base [pragmaAbi], top]) ==
  "--closure: Top.sol and lib/Base.sol differ in the file-local pragma 'abicoder v1', which the join would apply to every file"
-- Alike in every unit, a file-local pragma joins, once.
#guard joinedNames (join two #[base [pragmaAbi], top (extra := [pragmaAbi])]) ==
  ["PragmaDirective", "Base", "PragmaDirective", "Top"]
#guard verdict (do (← join two #[base, top]).select "Base" "Top.sol") ==
  "--closure: 'Base' is not a contract the entry Top.sol declares"
-- An import cycle (solc accepts it): inside it, the path order decides.
#guard joinedNames (join two #[unit "lib/Base.sol" 0 3 [r#"{"nodeType": "ImportDirective", "id": 4, "file": "../Top.sol", "sourceUnit": 7, "unitAlias": "", "symbolAliases": []}"#, contractNode "Base" 2], top]) ==
  ["Base", "PragmaDirective", "Top"]

-- The listing past its form, as the reference's Closure.parse refuses it.
def checked (f : Listing → Listing) : String := verdict (checkListing (f two))
#guard checked id == "ok"
#guard checked ({ · with source_closure_sha256 := "xyz" }) ==
  "--closure: source_closure_sha256 is not a lowercase SHA-256"
#guard checked ({ · with entry := "Other.sol" }) ==
  "--closure: the entry 'Other.sol' is not a source of the closure"
#guard checked (fun l => { l with sources := l.sources.map fun s => { s with path := "Top.sol" } }) ==
  "--closure: closure.json lists no source, or a source twice"
#guard checked ({ · with sources := #[] }) == "--closure: closure.json lists no source, or a source twice"
#guard checked (fun l => { l with sources := l.sources.modify 0 fun s => { s with path := "../Base.sol" } }) ==
  "--closure: '../Base.sol' is not a relative path inside the closure"
#guard checked (fun l => { l with sources := l.sources.modify 0 fun s => { s with sha256 := sha 'A' } }) ==
  "--closure: lib/Base.sol: '" ++ sha 'A' ++ "' is not a lowercase SHA-256"

-- The listing's shape is the schema's form: the reader refuses a listing with a field too many,
-- without one, or with a field of another type, before the join reads it.
def formVerdict (edit : String → String) : IO String := do
  let text ← IO.FS.readFile "Certify/Tests/Frontend/fixtures/closure/solc_ast.json"
  let body ← IO.ofExcept (Certify.Schema.parseDocument (edit text) >>= Certify.Schema.openEnvelope "solc_ast")
  return match Certify.Schema.checkForm "solc_ast" Certify.Schema.Form.solcAst body with
    | .ok () => "ok"
    | .error e => e

/--
info: ok
solc_ast.closure.listing: unknown field "extra"
solc_ast.closure.listing: missing field "remappings"
solc_ast.closure.listing.sources[0].sha256: expected a SHA-256 string, got 7
-/
#guard_msgs in #eval show IO Unit from do
  IO.println (← formVerdict id)
  IO.println (← formVerdict (·.replace r#""entry": "Top.sol""# r#""extra": 1, "entry": "Top.sol""#))
  IO.println (← formVerdict (·.replace (r#""remappings": [],"# ++ "\n") ""))
  IO.println (← formVerdict (·.replace r#""cd40f5011b1ba4b2759f665eb666da6ee98a6ecb066f21e131f7739e56adeb8f""# "7"))

-- The digest is solar-certify's manifest::closure_sha256: OpenZeppelin v5.0.2's ERC20Mock closure.
#guard closureSha256
  { entry := "contracts/mocks/token/ERC20Mock.sol", remappings := #[],
    source_closure_sha256 := "",
    sources := #[
      { path := "contracts/interfaces/draft-IERC6093.sol", sha256 := "4aea87243e6de38804bf8737bf86f750443d3b5e63dd0fd0b7ad92f77cdbd3e3" },
      { path := "contracts/token/ERC20/IERC20.sol", sha256 := "6f2faae462e286e24e091d7718575179644dc60e79936ef0c92e2d1ab3ca3cee" },
      { path := "contracts/token/ERC20/extensions/IERC20Metadata.sol", sha256 := "1d079c20a192a135308e99fa5515c27acfbb071e6cdb0913b13634e630865939" },
      { path := "contracts/utils/Context.sol", sha256 := "847fda5460fee70f56f4200f59b82ae622bb03c79c77e67af010e31b7e2cc5b6" },
      { path := "contracts/token/ERC20/ERC20.sol", sha256 := "2d874da1c1478ed22a2d30dcf1a6ec0d09a13f897ca680d55fb49fbcc0e0c5b1" },
      { path := "contracts/mocks/token/ERC20Mock.sol", sha256 := "fb8983f5a9605b1f870158696d1cbf386be6e5f399fd9323d812399eec2d61e1" }] } ==
  "c2ffb86972a8cf20fcf70019d44a5e10b576e9ee6ca386dca4db70744f738f0b"


end Certify.Tests.Frontend.Closure

/-! ## A closure run's source part -/

#certify source "Certify/Tests/Frontend/fixtures/closure/certify_request.json"

example : Certified.closure_t.Src.importedSourceName = "Top.sol" := rfl
example : Certified.closure_t.Src.importedClosureSha256 =
    "895325a45f645166663f1812a6243c97b9058401270eea8a0c3a5cf2e5c8d33b" := rfl
example : Certified.closure_t.Src.importedClosureSources =
    [("Top.sol", "d55a160e765eb78e633d121051223e7807173c3d0ba055a5189d10e902f324d7"),
     ("lib/Base.sol", "cd40f5011b1ba4b2759f665eb666da6ee98a6ecb066f21e131f7739e56adeb8f")] := rfl
example : Certified.closure_t.Src.importedContract = Certified.closure_t.Src.importedContractDecl1 := rfl
#guard Certified.closure_t.Src.importedContractAccepted

/-- info: 'Certified.closure_t.Src.importedClosureSha256_eq_request' does not depend on any axioms -/
#guard_msgs in #print axioms Certified.closure_t.Src.importedClosureSha256_eq_request

-- A request naming another digest: the module's binding does not check, so the module fails.
#guard_msgs (drop error) in
#certify source "Certify/Tests/Frontend/fixtures/closure/certify_request_bad.json"

run_cmd do
  let env ← Lean.getEnv
  unless env.contains `Certified.closure_bad.Src.importedClosureSources do
    throwError "the closure's identity is missing"
  -- After its error (which fails the module), the failed theorem is at most a constant without a
  -- checked value.
  if let some (.thmInfo t) := env.find? `Certified.closure_bad.Src.importedClosureSha256_eq_request then
    if !t.value.hasSorry then
      throwError "a request naming another digest bound the closure"

namespace Certify.Tests.Frontend.ClosurePart

open Lean

structure ReportTheorem where
  name : String
  status : String
  deriving FromJson

structure ReportBody where
  theorems : Array ReportTheorem
  deriving FromJson

/-- info: true -/
#guard_msgs in #eval show IO Unit from do
  let p : System.FilePath := "Certify/Tests/Frontend/fixtures/closure/Certify.Tests.Frontend.Closure.report.json"
  let s ← IO.FS.readFile p
  IO.FS.removeFile p
  let b ← IO.ofExcept (Json.parse s >>= Certify.Schema.openEnvelope "lean_report")
  let r ← IO.ofExcept (fromJson? b : Except String ReportBody)
  IO.println (r.theorems.any fun t =>
    t.name == "Certified.closure_bad.Src.importedClosureSha256_eq_request" && t.status == "failed")

end Certify.Tests.Frontend.ClosurePart
