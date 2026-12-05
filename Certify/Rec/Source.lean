import Lean
import Certify.Rec.Final
import Certify.Schema.Sha256
import Certify.Frontend.Part

/-!
# Binding the recursion route's source AST

The recursion route's source proofs (`Verify/Phase3/RecSource`) are about the SolidCore AST of
`Verify.Phase3.RecSource.Ast`. That AST is bound to a run's Solidity source here, in Lean, by
generating the front end's AST of the source and comparing: solc's AST of the source is the
`solc_ast` document the run's `certify_request` names, read only through the request (its
SHA-256 the one the request names, `CertifyRequest.document?`), whose source is the request's
source, whose bytes the request's source file holds; the front end translates that AST
(`Certify.Frontend.translate`, as `#certify source` does) into the declarations the committed
module must hold, and the committed namespace must declare exactly those (the AST inventory:
`importedSourceName`, one `importedContractDecl<i>` per contract, `importedContract`,
`importedContracts`, `importedSourceUnit`, `importedContractAccepted`), each a definition with
that type and value. The recorded source name carries the source's digest, so a source that differs
anywhere, comments included, is refused.

What this rests on: Lean does not run solc, and a `solc_ast` document's own fields (its source's
digest, its solc's version and digest, the source name inside its AST) are labels anyone can write.
The document is solc's AST of the source only because the request names it by its SHA-256, and
the request is the driver's record of the run: the driver ran the pinned solc on the source's bytes
and wrote that document (solar's `certify::solc::solc_ast`). So no AST is read from a path the
request does not name, and the binding's record gives the request's SHA-256 and the document's.

* `expectedDecls env ns t`: the declarations the front end's translation `t` gives namespace `ns`;
* `inventoryProblem env committed expected`: the first difference, or `none`;
* `bind env committed req ref doc bytes`: the binding of the committed namespace to the request's
  source, whose bytes are `bytes`, through the request's `solc_ast` document `doc` (named by `ref`);
* `bindRequest env committed path`: `bind` on the request at `path`, read once;
* `rec_source_bind COMMITTED request "REQ"`: the command; it refuses with the JSON record
  `{"ok":false,"step":"source","reason":"<file> is not the front end's AST of <source>: …"}`;
* `rec_source_ast NS source_name "S" contract "C" := UNIT`: defines the AST namespace `NS` from the
  front end's `SourceUnit` value `UNIT` (a term or a constant naming it): `importedSourceName`, one
  `importedContractDecl<i>` per contract of the unit in order, `importedContract` (the contract named
  C), `importedContracts`, `importedSourceUnit` (its contracts by name) and
  `importedContractAccepted`, the declarations the committed module holds.
-/

namespace Certify.Rec.Source

open Lean Meta Elab Command Term

/-- A refusal at step `source`. -/
def refusal (reason : String) : Final.Refusal := { step := "source", reason }

/-- The module file of a namespace: `A.B.C` ↦ `A/B/C.lean`. -/
def moduleFile (ns : Name) : String :=
  "/".intercalate (ns.components.map fun c => c.toString) ++ ".lean"

/-- Constants Lean generates beside a declaration (internal names, auxiliary recursors, matchers,
equation lemmas): not part of the AST's declarations. -/
def generated (env : Environment) (n : Name) : Bool :=
  n.isInternal || isAuxRecursor env n || isNoConfusion env n || Meta.isMatcherCore env n ||
  match n with
  | .str _ s => s == "eq_def" || s == "eq_unfold" ||
      (s.startsWith "eq_" && s.length > 3 && (s.toList.drop 3).all Char.isDigit)
  | _ => false

/-- The declarations under namespace NS, relative to it, in name order. -/
def declsUnder (env : Environment) (ns : Name) : Array Name :=
  let all := env.constants.fold (fun acc n _ =>
    if ns.isPrefixOf n && n != ns && !generated env n then acc.push (n.replacePrefix ns .anonymous)
    else acc) #[]
  all.qsort (fun a b => Name.cmp a b == .lt)

private def kindOf : ConstantInfo → String
  | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor" | .quotInfo _ => "quot"

/-- The committed module's `importedContractAccepted` as a function of its source unit: the front
end's module and `rec_source_ast` elaborate it from this text. -/
def acceptedOf (u : SolidCore.Solidity.SourceUnit) : Bool :=
  SolidCore.Solidity.TypeCheck.Result.isOk (SolidCore.Solidity.TypeCheck.TypecheckedInput.checkedSourceUnit u)

/-- The declarations the front end's AST module of the translation `t` declares in namespace `ns`,
each with its type and value: `Frontend.Reflect.constants` and `importedContractAccepted`
(`acceptedOf` of `ns.importedSourceUnit`). -/
def expectedDecls (env : Environment) (ns : Name) (t : Frontend.Translation) :
    Except String (List (Name × Expr × Expr)) := do
  let some v := (env.find? ``acceptedOf).bind (·.value?) | throw "acceptedOf is not a definition"
  return Frontend.Reflect.constants ns t ++
    [(ns ++ `importedContractAccepted, Lean.mkConst ``Bool, v.beta #[Lean.mkConst (ns ++ `importedSourceUnit)])]

/-- The first difference between the committed namespace and the declarations EXPECTED, or `none`
when it declares exactly those names (no other, none missing) and each is a definition without
universe parameters with the expected type and value. -/
def inventoryProblem (env : Environment) (committed : Name) (expected : List (Name × Expr × Expr)) :
    Option String := Id.run do
  let have_ := declsUnder env committed
  let want := (expected.map (·.1.replacePrefix committed .anonymous)).toArray.qsort
    (fun a b => Name.cmp a b == .lt)
  if want.isEmpty then return some "the front end's AST declares nothing"
  for s in want do
    unless have_.contains s do return some s!"{s} is not declared (the front end's AST declares {want.toList})"
  for s in have_ do
    unless want.contains s do return some s!"{s} is not in the front end's AST"
  for (n, ty, v) in expected do
    let s := n.replacePrefix committed .anonymous
    let some ci := env.find? n | return some s!"{s} is missing"
    unless kindOf ci == "def" do return some s!"{s}: kind differs"
    unless ci.levelParams.isEmpty do return some s!"{s}: universe parameters differ"
    unless ci.type == ty do return some s!"{s}: type differs"
    unless ci.value? == some v do return some s!"{s}: value differs"
  return none

/-- The refusal for a difference: the committed module is not the front end's AST of SOURCE. -/
def bindRefusal (committed : Name) (source detail : String) : Final.Refusal :=
  refusal s!"{moduleFile committed} is not the front end's AST of {source}: {detail}"

/-- The source name the committed AST records (its `importedSourceName`, a string literal), if any. -/
def recordedSource (env : Environment) (committed : Name) : Option String :=
  match (env.find? (committed ++ `importedSourceName)).bind (·.value?) with
  | some (.lit (.strVal s)) => some s
  | _ => none

/-- The front end's translation of the contract CONTRACT of a `solc_ast` document's AST, in namespace
NS, as `#certify source` translates a document without a closure. -/
def translateDoc (doc : Frontend.Closure.SolcAstDoc) (contract : String) (ns : Name) :
    Frontend.M Frontend.Translation := do
  let (src, ast) ← Frontend.solcAstOf doc
  Frontend.translate ast.compress.utf8ByteSize src ast contract ns.toString

/-- The request's one `solc_ast` document reference: refused when it names none or several. -/
def solcAstRef (req : Certify.Schema.CertifyRequest) : Except String Certify.Schema.DocumentRef :=
  match req.documents.filter (·.kind == "solc_ast") with
  | #[d] => .ok d
  | #[] => .error "the request names no solc_ast document"
  | _ => .error "the request names several solc_ast documents"

/-- The check, as a function of an environment holding the committed namespace, the request `req`,
its `solc_ast` document `doc` (read through the request: `ref` names it with the SHA-256 its bytes
have) and the bytes of the request's source (or why they could not be read): the bytes are the
ones the request names, the document is solc's AST of that source (its source's SHA-256 the
request's) by the pinned solc, the front end generates its AST of the request's contract from the
document (`expectedDecls`), the committed namespace declares exactly that AST
(`inventoryProblem`), and its recorded source name carries the source's SHA-256. -/
def bind (env : Environment) (committed : Name) (req : Certify.Schema.CertifyRequest)
    (ref : Certify.Schema.DocumentRef) (doc : Frontend.Closure.SolcAstDoc)
    (bytes : Except String ByteArray) (extra : List (String × Json) := []) :
    Except Final.Refusal Json := do
  let source := req.source.path
  let fail {α : Type} (d : String) : Except Final.Refusal α := throw (bindRefusal committed source d)
  unless ref.kind == "solc_ast" &&
      req.documents.any (fun d => d.kind == ref.kind && d.path == ref.path && d.sha256 == ref.sha256) do
    fail s!"{ref.path} is not a solc_ast document the request names"
  let bytes ← match bytes with
    | .ok b => pure b
    | .error e => fail s!"the source cannot be read: {e}"
  let sha := Certify.Sha256.hexDigest bytes
  unless sha == req.source.sha256 do
    fail s!"the request's source holds bytes with SHA-256 {sha}, not the {req.source.sha256} the request names"
  if doc.closure.isSome || req.sourceClosureSha256.isSome then
    fail "the run has a source closure; the recursion route binds one source"
  if let .error r := Frontend.Closure.checkPin doc then fail r.message
  unless doc.source.sha256 == req.source.sha256 do
    fail s!"the request's solc_ast document {ref.path} is solc's AST of a source with SHA-256 {doc.source.sha256}, not {req.source.sha256}, the request's source"
  let t ← match translateDoc doc req.contract committed with
    | .ok t => pure t
    | .error r => fail s!"the front end refuses the solc_ast document: {r.message}"
  if t.contracts.isEmpty then fail "the front end's AST has no contract"
  let expected ← match expectedDecls env committed t with
    | .ok e => pure e
    | .error e => fail e
  if let some d := inventoryProblem env committed expected then fail d
  let some recorded := recordedSource env committed | fail "the module records no source name"
  unless (recorded.splitOn "/").contains sha do
    fail s!"its recorded source {recorded} is not the source's SHA-256 {sha}"
  return Json.mkObj (([("ok", true), ("step", "source"), ("module", moduleFile committed),
    ("namespace", committed.toString), ("contract", req.contract), ("source", source),
    ("source_sha256", sha), ("solc", doc.solc.version),
    ("solc_ast", Json.mkObj [("path", ref.path), ("sha256", ref.sha256)]),
    ("decls", toJson ((declsUnder env committed).toList.map (·.toString)))] : List (String × Json)) ++
    extra)

/-- The bytes of a source file, or why they could not be read. -/
def readSource (path : System.FilePath) : IO (Except String ByteArray) := do
  try return .ok (← IO.FS.readBinFile path)
  catch e => return .error (toString e)

/-- `bind` for the request at `path`: the request read once (`readRequestOnce`), its one
`solc_ast` document read through it (`CertifyRequest.document?`: the SHA-256 it names, its version
and form, decoded once) and its source's bytes (relative to the request); the record adds the
request's path and the SHA-256 of the bytes read. A request or document that cannot be read is
refused at step `source`. -/
def bindRequest (env : Environment) (committed : Name) (path : System.FilePath) :
    IO (Except Final.Refusal Json) := do
  let refuse (source d : String) : IO (Except Final.Refusal Json) :=
    return .error (bindRefusal committed source d)
  let (req, dir, reqSha) ← match ← (Certify.Schema.readRequestOnce path).toBaseIO with
    | .ok r => pure r
    | .error e => return ← refuse path.toString s!"the request cannot be read: {e}"
  let ref ← match solcAstRef req with
    | .ok r => pure r
    | .error e => return ← refuse req.source.path e
  let doc ← match ← (req.document? Frontend.Closure.SolcAstDoc dir "solc_ast").toBaseIO with
    | .ok (some d) => pure d
    | .ok none => return ← refuse req.source.path "the request names no solc_ast document"
    | .error e => return ← refuse req.source.path s!"the request's solc_ast document: {e}"
  let bytes ← readSource (dir / req.source.path)
  return bind env committed req ref doc bytes [("request", path.toString), ("request_sha256", reqSha)]

/-- `rec_source_bind COMMITTED request "REQ"`: the committed AST namespace is the front end's AST
of the contract of the request REQ (read relative to the working directory), generated here from
the request's `solc_ast` document, over the bytes of its source (`bindRequest`), or the command
fails with the refusal. -/
syntax (name := recSourceBind) "rec_source_bind " ident &" request " str : command

@[command_elab recSourceBind] def elabRecSourceBind : CommandElab := fun stx => do
  match stx with
  | `(rec_source_bind $c:ident request $r:str) =>
    match ← bindRequest (← getEnv) c.getId r.getString with
    | .error r => throwError r.render
    | .ok j => logInfo j.compress
  | _ => throwUnsupportedSyntax

/-! ## Defining the AST namespace from the front end's value -/

private def solidity (s : Name) : Name := `SolidCore.Solidity ++ s

/-- The elements of a list literal, each to weak head normal form. -/
partial def listElems (e : Expr) : MetaM (Array Expr) := do
  let rec go (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
    let e ← whnf e
    if e.isAppOfArity `List.cons 3 then go e.appArg! (acc.push (← whnf e.appFn!.appArg!))
    else if e.isAppOfArity `List.nil 1 then pure acc
    else throwError (refusal s!"the front end's source unit is not a list literal: {e}").render
  go e #[]

/-- `rec_source_ast NS source_name "S" contract "C" := UNIT` defines the front end's AST of a source
in namespace NS from the front end's `SourceUnit` UNIT, as the committed AST module declares it. -/
syntax (name := recSourceAst) "rec_source_ast " ident &" source_name " str &" contract " str " := " term :
  command

@[command_elab recSourceAst] def elabRecSourceAst : CommandElab := fun stx => do
  match stx with
  | `(rec_source_ast $ns:ident source_name $sn:str contract $cn:str := $unit) =>
    let ns := ns.getId
    let n (s : String) : Name := ns ++ Name.mkSimple s
    let contractTy := Lean.mkConst (solidity `ContractDecl)
    let itemTy := Lean.mkConst (solidity `SourceItem)
    let unitTy := Lean.mkConst (solidity `SourceUnit)
    -- The front end's value, its contracts and items.
    let (decls, items) ← liftTermElabM do
      let e ← elabTermAndSynthesize unit (some unitTy)
      let e ← instantiateMVars e
      let e ← whnf e
      unless e.isAppOfArity (solidity `SourceUnit.mk) 1 do
        throwError (refusal s!"the front end's value is not a source unit: {e}").render
      let items ← listElems e.appArg!
      let mut decls : Array (String × Expr) := #[]
      let mut out : Array Expr := #[]
      for it in items do
        if it.isAppOfArity (solidity `SourceItem.contract) 1 then
          let d ← whnf it.appArg!
          let nm ← whnf (mkApp (mkConst (solidity `ContractDecl.name)) d)
          let .lit (.strVal name) := nm
            | throwError (refusal s!"the front end's contract has no literal name: {nm}").render
          out := out.push (mkApp (mkConst (solidity `SourceItem.contract))
            (mkConst (n s!"importedContractDecl{decls.size}")))
          decls := decls.push (name, d)
        else
          out := out.push it
      pure (decls, out)
    let some sel := decls.findIdx? (·.1 == cn.getString)
      | throwError (refusal s!"contract {repr cn.getString} not found in contract definition list").render
    -- importedSourceName
    elabCommand (← `(command| def $(mkIdent (n "importedSourceName")) : String := $sn))
    -- one declaration per contract: the front end's value
    let addDef (name : Name) (ty val : Expr) : CommandElabM Unit := liftTermElabM do
      let decl := Declaration.defnDecl {
        name, levelParams := [], type := ty, value := val
        hints := .regular (getMaxHeight (← getEnv) val + 1), safety := .safe }
      addDecl decl
      compileDecl decl
    for i in [0:decls.size] do
      addDef (n s!"importedContractDecl{i}") contractTy decls[i]!.2
    let declIdents := (List.range decls.size).toArray.map fun i =>
      mkCIdent (n s!"importedContractDecl{i}")
    let cty := mkCIdent (solidity `ContractDecl)
    elabCommand (← `(command| def $(mkIdent (n "importedContract")) : $cty :=
      $(mkCIdent (n s!"importedContractDecl{sel}"))))
    elabCommand (← `(command| def $(mkIdent (n "importedContracts")) : List $cty := [$declIdents,*]))
    let itemList ← liftTermElabM (Meta.mkListLit itemTy items.toList)
    addDef (n "importedSourceUnit") unitTy (mkApp (Lean.mkConst (solidity `SourceUnit.mk)) itemList)
    elabCommand (← `(command| def $(mkIdent (n "importedContractAccepted")) : Bool :=
      $(mkCIdent (solidity `TypeCheck.Result.isOk))
        ($(mkCIdent (solidity `TypeCheck.TypecheckedInput.checkedSourceUnit))
          $(mkCIdent (n "importedSourceUnit")))))
  | _ => throwUnsupportedSyntax

end Certify.Rec.Source
