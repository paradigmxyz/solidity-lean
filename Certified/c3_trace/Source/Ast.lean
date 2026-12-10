-- Generated from Certified/c3_trace/pipeline/c3_trace.sol with solc 0.8.35 by scripts/solc_ast_to_lean_source.py (--contract StrategyVault --body-only), the way scripts/refinement/gen.sh writes Source/NAME.lean. Do not edit.

import SolidCore.Solidity.Checked

open SolidCore.Solidity

namespace SolarTV
namespace Export
namespace c3_trace
namespace StrategyVault
namespace SourceAst

def importedSourceName : String := "Certified/c3_trace/pipeline/c3_trace.sol"

def importedContractDecl0 : ContractDecl :=
{ kind := ContractKind.interface
  name := "IStrategy"
  abstract := false
  bases := []
  items := [(ContractItem.function
  { kind := FunctionKind.function,
    name := some "harvest",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [],
    returns := [{ name := some "profit", ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := none }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "withdraw",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "amount", ty := Ty.uint 256, location := none }],
    returns := [{ name := some "loss", ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := none })] }

def importedContractDecl1 : ContractDecl :=
{ kind := ContractKind.contract
  name := "StrategyVault"
  abstract := false
  bases := []
  items := [(ContractItem.stateVar
  { name := "strategy",
    ty := Ty.user ({ segments := ["IStrategy"] }),
    visibility := some Visibility.public_,
    mutability := VarMutability.mutable,
    override? := none,
    init := none }), (ContractItem.stateVar
  { name := "totalLoss",
    ty := Ty.uint 256,
    visibility := some Visibility.public_,
    mutability := VarMutability.mutable,
    override? := none,
    init := none }), (ContractItem.stateVar
  { name := "lastProfit",
    ty := Ty.uint 256,
    visibility := some Visibility.public_,
    mutability := VarMutability.mutable,
    override? := none,
    init := none }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "setStrategy",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "s", ty := Ty.user ({ segments := ["IStrategy"] }), location := none }],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.assign (Expr.ident "strategy") AssignOp.assign (Expr.ident "s"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "withdrawFromStrategy",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "amount", ty := Ty.uint 256, location := none }],
    returns := [{ name := some "loss", ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.assign (Expr.ident "loss") AssignOp.assign (Expr.call (Expr.member (Expr.ident "strategy") "withdraw") [Arg.positional (Expr.ident "amount")])), Stmt.expr (Expr.assign (Expr.ident "totalLoss") AssignOp.addAssign (Expr.ident "loss"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "harvestAndWithdraw",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [],
    returns := [{ name := some "profit", ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.assign (Expr.ident "profit") AssignOp.assign (Expr.call (Expr.member (Expr.ident "strategy") "harvest") [])), Stmt.expr (Expr.assign (Expr.ident "lastProfit") AssignOp.assign (Expr.ident "profit")), Stmt.expr (Expr.assign (Expr.ident "totalLoss") AssignOp.addAssign (Expr.call (Expr.member (Expr.ident "strategy") "withdraw") [Arg.positional (Expr.ident "profit")]))]) })] }

def importedContract : ContractDecl :=
  importedContractDecl1

def importedContracts : List ContractDecl :=
  [importedContractDecl0, importedContractDecl1]

def importedSourceUnit : SourceUnit :=
  { items := [SourceItem.pragma "solidity" "^0.8.0", SourceItem.contract importedContractDecl0, SourceItem.contract importedContractDecl1] }

def importedContractAccepted : Bool :=
  TypeCheck.Result.isOk (TypeCheck.TypecheckedInput.checkedSourceUnit importedSourceUnit)

end SourceAst
end StrategyVault
end c3_trace
end Export
end SolarTV
