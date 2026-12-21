import SolidCore.Solidity.Checked
import Certify.Loop.UnrollCmd

/-! Fixture: the loop classification of a corpus contract (the source AST as the front end
renders it), checked by the kernel through unroll_route. -/

open SolidCore.Solidity

namespace Certify.Tests.Loop.UnrollHorn


def importedContractDecl0 : ContractDecl :=
{ kind := ContractKind.contract
  name := "Horn"
  abstract := false
  bases := []
  items := [(ContractItem.function
  { kind := FunctionKind.function,
    name := some "ok_transfer",
    visibility := some Visibility.public_,
    mutability := StateMutability.pure,
    params := [{ name := some "n", ty := Ty.uint 256, location := none }],
    returns := [{ name := none, ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "a", ty := Ty.uint 256, location := none }] (some (Expr.ident "n")), Stmt.varDecl [{ name := some "b", ty := Ty.uint 256, location := none }] (some (Expr.literal (Literal.number "0"))), Stmt.whileLoop (Expr.binary BinaryOp.gt (Expr.ident "a") (Expr.literal (Literal.number "0"))) (Stmt.block [Stmt.expr (Expr.unary UnaryOp.postDecrement (Expr.ident "a")), Stmt.expr (Expr.unary UnaryOp.postIncrement (Expr.ident "b"))]), Stmt.returnValues (some (Expr.ident "b"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "bad_transfer",
    visibility := some Visibility.public_,
    mutability := StateMutability.pure,
    params := [{ name := some "n", ty := Ty.uint 256, location := none }],
    returns := [{ name := none, ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "a", ty := Ty.uint 256, location := none }] (some (Expr.ident "n")), Stmt.varDecl [{ name := some "b", ty := Ty.uint 256, location := none }] (some (Expr.literal (Literal.number "0"))), Stmt.whileLoop (Expr.binary BinaryOp.gt (Expr.ident "a") (Expr.literal (Literal.number "0"))) (Stmt.block [Stmt.expr (Expr.unary UnaryOp.postDecrement (Expr.ident "a")), Stmt.expr (Expr.unary UnaryOp.postIncrement (Expr.ident "b"))]), Stmt.returnValues (some (Expr.ident "b"))]) })] }

def importedContract : ContractDecl :=
  importedContractDecl0

def importedContracts : List ContractDecl :=
  [importedContractDecl0]

def importedSourceUnit : SourceUnit :=
  { items := [SourceItem.pragma "solidity" "^0.8.20", SourceItem.contract importedContractDecl0] }

def importedContractAccepted : Bool :=
  TypeCheck.Result.isOk (TypeCheck.TypecheckedInput.checkedSourceUnit importedSourceUnit)

unroll_route Certify.Tests.Loop.UnrollHorn.importedSourceUnit "Horn"

/-- The classification solar's loop_unroll.py gives the same contract. -/
example : unrollRoute = [{ holder := "ok_transfer", index := 0, kind := "while", iterations := none },
    { holder := "bad_transfer", index := 0, kind := "while", iterations := none }] := rfl

end Certify.Tests.Loop.UnrollHorn
