import Certify.Frontend
import Certify.Tests.Frontend.YulFragmentRef

/-! The reflector on `Stmt.yul`, against the reference translator's text elaborated.

`YulFragmentRef.lean` is the reference translator's module for `fixtures/yul_fragment.sol`, a
contract whose function runs an inline assembly block of the Yul fragment (`let`, `switch` with a
default, `for` with `break`, `if`, `sstore` of a state variable's slot, over a local, a return
variable and `total.slot`), written verbatim by

    cp Certify/Tests/Frontend/fixtures/yul_fragment.sol /tmp/yul_fragment.sol
    python3 scripts/solc_ast_to_lean_source.py /tmp/yul_fragment.sol --contract YulFragment \
      --solc <solc 0.8.35> --namespace SolidCore.Solidity.SolcAstImport.YulFragmentRef

The translation here is the module's own source unit (its contracts by index, its other items as
they are), so `Reflect.constants` of it must give, constant by constant, the type and value the
elaborator gave the text: `Expr` equality, as `certify source --module` checks a source module.
A mutant that drops the block's first Yul statement differs in the contract's constant alone.

The front end itself refuses this AST (`fixtures/yul_fragment.ast.json`, the same solc's): it does
not translate inline assembly of the Yul fragment, which the reference translator does. -/

namespace Certify.Tests.Frontend.ReflectYul

open Lean Elab Command SolidCore.Solidity SolidCore.Solidity.SolcAstImport

/-- The reference module's source unit as a translation. -/
def refTranslation : Certify.Frontend.Translation :=
  let cs := YulFragmentRef.importedContracts
  { sourceName := YulFragmentRef.importedSourceName
    contracts := cs.toArray
    selected := (cs.findIdx? (·.name == YulFragmentRef.importedContract.name)).getD 0
    items := YulFragmentRef.importedSourceUnit.items.map fun it =>
      match it with
      | .contract d => match cs.findIdx? (·.name == d.name) with
        | some i => .contract i
        | none => .item it
      | _ => .item it }

/-- A block's Yul statements without their first. -/
def dropFirstYul : Stmt → Stmt
  | .block ss => .block (ss.map fun s => match s with
    | .yul rs b => .yul rs b.tail
    | s => s)
  | s => s

/-- The translation with every function's block of Yul one statement shorter. -/
def mutant : Certify.Frontend.Translation :=
  { refTranslation with
    contracts := refTranslation.contracts.map fun d =>
      { d with items := d.items.map fun it => match it with
        | .function f => .function { f with body := f.body.map dropFirstYul }
        | it => it } }

/-- The reflected constants of `t` in the reference's namespace that differ from the module's (type
or value), and whether one holds `Stmt.yul`. -/
def compare (t : Certify.Frontend.Translation) : CommandElabM MessageData := do
  let env ← getEnv
  let cs := Certify.Frontend.Reflect.constants `SolidCore.Solidity.SolcAstImport.YulFragmentRef t
  let bad := cs.filterMap fun (n, ty, v) => match env.find? n with
    | some ci => if ci.type == ty && ci.value? == some v then none else some n
    | none => some n
  let yul := cs.any fun (_, _, v) => (v.find? (·.isConstOf ``Stmt.yul)).isSome
  return m!"constants: {cs.length}, differing: {bad}, Stmt.yul: {yul}"

/-- info: constants: 5, differing: [], Stmt.yul: true -/
#guard_msgs in
#eval show CommandElabM Unit from do logInfo (← compare refTranslation)

/-- info: constants: 5, differing: [SolidCore.Solidity.SolcAstImport.YulFragmentRef.importedContractDecl0], Stmt.yul: true -/
#guard_msgs in
#eval show CommandElabM Unit from do logInfo (← compare mutant)

-- The front end refuses the same contract's AST at its inline assembly block.
/-- info: true -/
#guard_msgs in
#eval show IO Unit from do
  let text ← IO.FS.readFile "Certify/Tests/Frontend/fixtures/yul_fragment.ast.json"
  IO.println (match Certify.Frontend.translateText text "YulFragment" "N" with
    | .error r => decide ((r.message.splitOn "nline assembly").length > 1)
    | .ok _ => false)

end Certify.Tests.Frontend.ReflectYul
