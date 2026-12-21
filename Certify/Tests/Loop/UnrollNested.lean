import SolidCore.Solidity.Checked
import Certify.Loop.UnrollCmd

/-! Fixture: the loop classification of a corpus contract (the source AST as the front end
renders it), checked by the kernel through unroll_route. -/

open SolidCore.Solidity

namespace Certify.Tests.Loop.UnrollNested


def importedContractDecl0 : ContractDecl :=
{ kind := ContractKind.contract
  name := "Grid"
  abstract := false
  bases := []
  items := [(ContractItem.stateVar
  { name := "total",
    ty := Ty.uint 256,
    visibility := some Visibility.internal_,
    mutability := VarMutability.mutable,
    override? := none,
    init := none }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "run",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "s", ty := Ty.uint 256, location := none }] (some (Expr.ident "total")), Stmt.forLoop (some (Stmt.varDecl [{ name := some "i", ty := Ty.uint 256, location := none }] (some (Expr.literal (Literal.number "0"))))) (some (Expr.binary BinaryOp.lt (Expr.ident "i") (Expr.literal (Literal.number "3")))) (some (Expr.unary UnaryOp.postIncrement (Expr.ident "i"))) (Stmt.block [Stmt.forLoop (some (Stmt.varDecl [{ name := some "j", ty := Ty.uint 256, location := none }] (some (Expr.literal (Literal.number "0"))))) (some (Expr.binary BinaryOp.lt (Expr.ident "j") (Expr.literal (Literal.number "3")))) (some (Expr.unary UnaryOp.postIncrement (Expr.ident "j"))) (Stmt.block [Stmt.expr (Expr.assign (Expr.ident "s") AssignOp.addAssign (Expr.binary BinaryOp.mul (Expr.ident "i") (Expr.ident "j")))])]), Stmt.expr (Expr.assign (Expr.ident "total") AssignOp.assign (Expr.ident "s"))]) })] }

def importedContract : ContractDecl :=
  importedContractDecl0

def importedContracts : List ContractDecl :=
  [importedContractDecl0]

def importedSourceUnit : SourceUnit :=
  { items := [SourceItem.pragma "solidity" "^0.8.0", SourceItem.contract importedContractDecl0] }

def importedContractAccepted : Bool :=
  TypeCheck.Result.isOk (TypeCheck.TypecheckedInput.checkedSourceUnit importedSourceUnit)

unroll_route Certify.Tests.Loop.UnrollNested.importedSourceUnit "Grid"

/-- The classification solar's loop_unroll.py gives the same contract. -/
example : unrollRoute = [{ holder := "run", index := 0, kind := "for", iterations := some 3 },
    { holder := "run", index := 1, kind := "for", iterations := some 3 }] := rfl

end Certify.Tests.Loop.UnrollNested
