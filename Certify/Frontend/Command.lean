import Certify.Frontend.Reflect
import SolidCore.Solidity.Checked
import Lean.Elab.Command

/-!
# `certify_source`

    certify_source Certified.foo.Src from "foo.ast.json" contract "Foo"

is a whole source module's body: it reads solc's AST (a `SourceUnit` node or `--standard-json`
output; the path is relative to the module's directory), translates it (`translate`) and adds
the constants the reference translator's module defines, in namespace `Certified.foo.Src`:
`importedSourceName`, `importedContractDecl<i>`, `importedContract`, `importedContracts`,
`importedSourceUnit` (their values built by `Reflect`) and `importedContractAccepted` (elaborated
from the same syntax as the reference module's). A refused source fails the module with the
refusal's JSON record. `omit ["C.f", …]` leaves those functions out (`--omit-function`).
-/

namespace Certify.Frontend

open Lean Elab Command

syntax (name := certifySource)
  "certify_source " ident " from " str &" contract " str (" omit " "[" str,* "]")? : command

/-- Add `name : type := value` as `def` adds it: a regular definition, compiled. -/
def addDefinition (name : Lean.Name) (type value : Lean.Expr) : CoreM Unit := do
  let decl := Declaration.defnDecl
    { name, levelParams := [], type, value, hints := .regular (getMaxHeight (← getEnv) value + 1),
      safety := .safe }
  addAndCompile decl

/-- The AST file's path: as given when absolute, else relative to the module's directory. -/
def astPath (file : String) : CommandElabM System.FilePath := do
  let p : System.FilePath := file
  if p.isAbsolute then return p
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  return dir / p

/-- Translate the AST text: the source name and translation, or the refusal. -/
def translateText (text : String) (contract ns : String) (omitted : List String := []) : M Translation := do
  let (src, ast) ← readAst text
  translate text.utf8ByteSize src ast contract ns omitted

/-- Add the source module's constants for `t` in namespace `ns`. -/
def addSource (ns : Lean.Name) (t : Translation) : CommandElabM Unit := do
  for (n, ty, v) in Reflect.constants ns t do
    liftCoreM (addDefinition n ty v)
  let acc := mkIdent (ns ++ `importedContractAccepted)
  let su := mkIdent (ns ++ `importedSourceUnit)
  elabCommand (← `(def $acc : Bool :=
    SolidCore.Solidity.TypeCheck.Result.isOk
      (SolidCore.Solidity.TypeCheck.TypecheckedInput.checkedSourceUnit $su)))

@[command_elab certifySource] def elabCertifySource : CommandElab := fun stx => do
  match stx with
  | `(certify_source $ns:ident from $file:str contract $c:str $[omit [$os,*]]?) =>
    let path ← astPath file.getString
    let text ← match ← (IO.FS.readFile path).toBaseIO with
      | .ok t => pure t
      | .error e => throwError (Refusal.toJson { kind := "input", message := s!"cannot read {path}: {e}" }).compress
    let omitted := (os.map (·.getElems.toList.map (·.getString))).getD []
    match translateText text c.getString ns.getId.toString omitted with
    | .error r => throwError r.toJson.compress
    | .ok t => addSource ns.getId t
  | _ => throwUnsupportedSyntax

end Certify.Frontend
