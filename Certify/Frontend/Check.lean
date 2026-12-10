import Certify.Frontend.Command
import Certify.Frontend.Closure

/-!
# `lake exe certify source`

    certify source --ast FILE --contract C --namespace NS [--module M] [--omit C.f]… [--ignore-source-name]
    certify source --closure DOC --contract C --namespace NS [--module M] [--omit C.f]…

Translates solc's AST in FILE (`translate`), or the frozen import closure a 2.4 `solc_ast` document
DOC holds, its files under DOC's directory / its `root` (`Closure.translateDoc`). Without `--module` it prints the verdict: the
contracts and items, or the refusal. With `--module M` it imports the built module M and checks
that M defines, in namespace NS, exactly the constants `certify_source` would add, each with the
same type and the same value (`Expr` equality up to binder names: a list literal of more than 32
elements elaborates to `let`s whose names carry the elaborating module's macro scope, so they
cannot agree across modules; constants that differ only so are listed under `binderNamesOnly`), `importedSourceName`'s
value aside under `--ignore-source-name` (the path the source was read from). This is the check
that a source module is the front end's translation of the source (formerly
`tools/certify/source_bind.sh` and `rec_source.py`'s comparison), on terms instead of text.

Prints one JSON object; exits 0 when it holds, 1 when it does not, 2 on a usage or input error.
-/

namespace Certify.Frontend

open Lean Meta

structure SourceArgs where
  ast : Option String := none
  closure : Option String := none
  contract : Option String := none
  ns : Option String := none
  module : Option String := none
  omitted : List String := []
  ignoreSourceName : Bool := false

def parseSourceArgs : List String → SourceArgs → Except String SourceArgs
  | [], a => .ok a
  | "--ast" :: v :: r, a => parseSourceArgs r { a with ast := some v }
  | "--closure" :: v :: r, a => parseSourceArgs r { a with closure := some v }
  | "--contract" :: v :: r, a => parseSourceArgs r { a with contract := some v }
  | "--namespace" :: v :: r, a => parseSourceArgs r { a with ns := some v }
  | "--module" :: v :: r, a => parseSourceArgs r { a with module := some v }
  | "--omit" :: v :: r, a => parseSourceArgs r { a with omitted := a.omitted ++ [v] }
  | "--ignore-source-name" :: r, a => parseSourceArgs r { a with ignoreSourceName := true }
  | x :: _, _ => .error s!"unexpected argument {x}"

private def out (j : Json) (code : UInt32) : IO UInt32 := do
  IO.println j.compress
  return code

private def usage (msg : String) : IO UInt32 :=
  out (Json.mkObj [("ok", false), ("error", "usage"), ("message", msg)]) 2

/-- The first place two terms differ, as a short description. -/
partial def firstDiff (a b : Lean.Expr) (path : String := "") : String :=
  match a, b with
  | .app f x, .app g y =>
    if f == g then firstDiff x y (path ++ ".arg") else firstDiff f g (path ++ ".fn")
  | .letE _ t v e _, .letE _ t' v' e' _ =>
    if t != t' then firstDiff t t' (path ++ ".letType")
    else if v != v' then firstDiff v v' (path ++ ".letValue") else firstDiff e e' (path ++ ".letBody")
  | _, _ =>
    let s (e : Lean.Expr) := (toString e).take 300
    s!"at {if path.isEmpty then "root" else path}: module {s a} / translation {s b}"

def namespaceName (ns : String) : Lean.Name :=
  (ns.splitOn ".").foldl (fun n s => Lean.Name.mkStr n s) .anonymous

/-- Check module `m` against the translation `t` in namespace `ns`. -/
def checkModule (m ns : Lean.Name) (t : Translation) (ignoreSourceName : Bool) : IO (List Json × List String) := do
  initSearchPath (← findSysroot)
  -- Environment extensions (instances) are needed to elaborate importedContractAccepted.
  unsafe Lean.enableInitializersExecution
  let env ← importModules #[{ module := m }] {} (loadExts := true)
  let some modIdx := env.getModuleIdx? m | return ([Json.mkObj [("name", toString m), ("what", "module not found")]], [])
  let expected := Reflect.constants ns t
  let su := ns ++ `importedSourceUnit
  let acc := ns ++ `importedContractAccepted
  let ctx : Core.Context := { fileName := "<certify source>", fileMap := default }
  let (accVal, _) ← (MetaM.run' do
      mkAppM ``SolidCore.Solidity.TypeCheck.Result.isOk
        #[← mkAppM ``SolidCore.Solidity.TypeCheck.TypecheckedInput.checkedSourceUnit #[mkConst su]]).toIO ctx { env }
  let expected := expected ++ [(acc, mkConst ``Bool, accVal)]
  let mut problems : Array Json := #[]
  let mut binderOnly : Array String := #[]
  for (n, ty, v) in expected do
    match env.find? n with
    | none => problems := problems.push (Json.mkObj [("name", toString n), ("what", "missing")])
    | some ci =>
      if env.getModuleIdxFor? n != some modIdx then
        problems := problems.push (Json.mkObj [("name", toString n), ("what", "not defined by the module")])
      unless ci.isDefinition do
        problems := problems.push (Json.mkObj [("name", toString n), ("what", "not a definition")])
      unless ci.levelParams.isEmpty do
        problems := problems.push (Json.mkObj [("name", toString n), ("what", "universe parameters")])
      unless ci.type == ty do
        problems := problems.push (Json.mkObj [("name", toString n), ("what", "type"), ("detail", firstDiff ci.type ty)])
      let skip := ignoreSourceName && n == ns ++ `importedSourceName
      match ci.value? with
      | some cv =>
        if !skip && !(cv == v) then
          problems := problems.push (Json.mkObj [("name", toString n), ("what", "value"),
            ("detail", firstDiff cv v)])
        else if !skip && !cv.equal v then
          binderOnly := binderOnly.push (toString n)
      | none => problems := problems.push (Json.mkObj [("name", toString n), ("what", "no value")])
  -- Nothing else in the namespace: the module defines exactly these constants (and, for a closure,
  -- the source part's binding of its digest to the request's, `importedClosureSha256_eq_request`).
  let names := expected.map (·.1) ++ (if t.closure.isSome then [ns ++ `importedClosureSha256_eq_request] else [])
  let extra := (env.header.moduleData[modIdx]!).constNames.toList.filter fun n =>
    ns.isPrefixOf n && !n.isInternal && !names.contains n
  for n in extra do
    problems := problems.push (Json.mkObj [("name", toString n), ("what", "extra constant")])
  return (problems.toList, binderOnly.toList)

/-- A 2.4 `solc_ast` document holding a closure: its envelope and form checked, decoded once. -/
def readClosureDoc (file : String) : IO (Closure.SolcAstDoc × Closure.SolcClosure) := do
  let text ← IO.FS.readFile file
  let body ← IO.ofExcept (Schema.parseDocument text >>= Schema.openEnvelope "solc_ast")
  IO.ofExcept (Schema.checkForm "solc_ast" Schema.Form.solcAst body)
  let d ← IO.ofExcept (fromJson? body : Except String Closure.SolcAstDoc)
  let some c := d.closure | throw <| IO.userError "the solc_ast document holds no source closure"
  return (d, c)

def sourceMain (args : List String) : IO UInt32 := do
  let a ← match parseSourceArgs args {} with
    | .ok a => pure a
    | .error e => return ← usage e
  if a.ast.isSome && a.closure.isSome then return ← usage "give exactly one of SOURCE and --closure DIR"
  let some contract := a.contract | usage "--contract C is required"
  let ns := a.ns.getD "SolidCore.Solidity.SolcAstImport.Generated"
  let mut result : Except Refusal Translation := .error default
  match a.closure with
  | some doc =>
    match ← (readClosureDoc doc).toBaseIO with
    | .error e => return ← usage s!"{doc}: {e}"
    | .ok (d, c) => result ← Closure.translateDoc ((System.FilePath.mk doc).parent.getD ".") d c contract ns a.omitted
  | none =>
    let some astFile := a.ast | return ← usage "--ast FILE is required"
    let text ← try IO.FS.readFile astFile catch e => return ← usage s!"cannot read {astFile}: {e}"
    result := translateText text contract ns a.omitted
  match result with
  | .error r =>
    out (Json.mkObj [("ok", false), ("command", "source"), ("refusal", r.toJson)]) 1
  | .ok t =>
    let base : List (String × Json) := ([("command", "source"), ("sourceName", t.sourceName),
      ("contracts", toJson (t.contracts.toList.map (·.name))), ("selected", t.selected),
      ("items", t.items.length)] : List (String × Json)) ++ (match t.closure with
        | some (digest, sources) => [("closureSha256", Json.str digest), ("closureSources", toJson sources.length)]
        | none => [])
    match a.module with
    | none => out (Json.mkObj ([("ok", Json.bool true)] ++ base)) 0
    | some m =>
      let (problems, binderOnly) ← checkModule (namespaceName m) (namespaceName ns) t a.ignoreSourceName
      out (Json.mkObj ([("ok", Json.bool problems.isEmpty)] ++ base ++
        [("module", Json.str m), ("namespace", Json.str ns), ("problems", toJson problems), ("binderNamesOnly", toJson binderOnly)])) (if problems.isEmpty then 0 else 1)

end Certify.Frontend
