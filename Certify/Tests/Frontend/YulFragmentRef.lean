import SolidCore.Solidity.Checked
import SolidCore.Witness.Checked

namespace SolidCore
namespace Solidity
namespace SolcAstImport
namespace YulFragmentRef

def importedSourceName : String := "/tmp/yul_fragment.sol"

def importedContractDecl0 : ContractDecl :=
{ kind := ContractKind.contract
  name := "YulFragment"
  abstract := false
  bases := []
  items := [(ContractItem.stateVar
  { name := "total",
    ty := Ty.uint 256,
    visibility := some Visibility.public_,
    mutability := VarMutability.mutable,
    override? := none,
    init := none }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "run",
    visibility := some Visibility.public_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "a", ty := Ty.uint 256, location := none }],
    returns := [{ name := some "r", ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "x", ty := Ty.uint 256, location := none }] (some (Expr.ident "a")), Stmt.yul [(Expr.ident "x", false), (Expr.ident "r", false), (Expr.ident "total", true)] [(SolidCore.Solidity.Yul.Stmt.letVar "t" (some (SolidCore.Solidity.Yul.Expr.call SolidCore.Solidity.Yul.Op.add [(SolidCore.Solidity.Yul.Expr.ext 0), (SolidCore.Solidity.Yul.Expr.lit 1)]))), (SolidCore.Solidity.Yul.Stmt.switch (SolidCore.Solidity.Yul.Expr.var "t") [(0, [(SolidCore.Solidity.Yul.Stmt.assign (SolidCore.Solidity.Yul.Target.ext 1) (SolidCore.Solidity.Yul.Expr.lit 7))])] (some [(SolidCore.Solidity.Yul.Stmt.assign (SolidCore.Solidity.Yul.Target.ext 1) (SolidCore.Solidity.Yul.Expr.call SolidCore.Solidity.Yul.Op.mul [(SolidCore.Solidity.Yul.Expr.var "t"), (SolidCore.Solidity.Yul.Expr.lit 2)]))])), (SolidCore.Solidity.Yul.Stmt.forLoop [(SolidCore.Solidity.Yul.Stmt.letVar "i" (some (SolidCore.Solidity.Yul.Expr.lit 0)))] (SolidCore.Solidity.Yul.Expr.call SolidCore.Solidity.Yul.Op.lt [(SolidCore.Solidity.Yul.Expr.var "i"), (SolidCore.Solidity.Yul.Expr.lit 3)]) [(SolidCore.Solidity.Yul.Stmt.assign (SolidCore.Solidity.Yul.Target.var "i") (SolidCore.Solidity.Yul.Expr.call SolidCore.Solidity.Yul.Op.add [(SolidCore.Solidity.Yul.Expr.var "i"), (SolidCore.Solidity.Yul.Expr.lit 1)]))] [(SolidCore.Solidity.Yul.Stmt.ifStmt (SolidCore.Solidity.Yul.Expr.call SolidCore.Solidity.Yul.Op.eq [(SolidCore.Solidity.Yul.Expr.var "i"), (SolidCore.Solidity.Yul.Expr.lit 2)]) [SolidCore.Solidity.Yul.Stmt.brk])]), (SolidCore.Solidity.Yul.Stmt.expr (SolidCore.Solidity.Yul.Expr.call SolidCore.Solidity.Yul.Op.sstore [(SolidCore.Solidity.Yul.Expr.ext 2), (SolidCore.Solidity.Yul.Expr.ext 1)]))]]) })] }

def importedContract : ContractDecl :=
  importedContractDecl0

def importedContracts : List ContractDecl :=
  [importedContractDecl0]

def importedSourceUnit : SourceUnit :=
  { items := [SourceItem.pragma "solidity" "^0.8.0", SourceItem.contract importedContractDecl0] }

def importedContractAccepted : Bool :=
  TypeCheck.Result.isOk (TypeCheck.TypecheckedInput.checkedSourceUnit importedSourceUnit)

end YulFragmentRef
end SolcAstImport
end Solidity
end SolidCore
