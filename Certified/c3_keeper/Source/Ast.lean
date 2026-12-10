-- Generated from Certified/c3_keeper/pipeline/c3_keeper.sol with solc 0.8.35 by scripts/solc_ast_to_lean_source.py (--contract Harvester --body-only), the way scripts/refinement/gen.sh writes Source/NAME.lean. Do not edit.

import SolidCore.Solidity.Checked

open SolidCore.Solidity

namespace SolarTV
namespace Export
namespace c3_keeper
namespace Harvester
namespace SourceAst

def importedSourceName : String := "Certified/c3_keeper/pipeline/c3_keeper.sol"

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
    name := some "tend",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [],
    returns := [{ name := some "invested", ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := none })] }

def importedContractDecl1 : ContractDecl :=
{ kind := ContractKind.contract
  name := "Harvester"
  abstract := false
  bases := []
  items := [(ContractItem.stateVar
  { name := "STRATEGY",
    ty := Ty.user ({ segments := ["IStrategy"] }),
    visibility := some Visibility.public_,
    mutability := VarMutability.constant,
    override? := none,
    init := some (Expr.call (Expr.typeName (Ty.user ({ segments := ["IStrategy"] }))) [Arg.positional (Expr.literal (Literal.address 334612527377952815220395571937444266832329338736))]) }), (ContractItem.stateVar
  { name := "lastProfit",
    ty := Ty.uint 256,
    visibility := some Visibility.public_,
    mutability := VarMutability.mutable,
    override? := none,
    init := none }), (ContractItem.stateVar
  { name := "totalProfit",
    ty := Ty.uint 256,
    visibility := some Visibility.public_,
    mutability := VarMutability.mutable,
    override? := none,
    init := none }), (ContractItem.stateVar
  { name := "totalInvested",
    ty := Ty.uint 256,
    visibility := some Visibility.public_,
    mutability := VarMutability.mutable,
    override? := none,
    init := none }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "harvestStrategy",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "p", ty := Ty.uint 256, location := none }] (some (Expr.call (Expr.member (Expr.ident "STRATEGY") "harvest") [])), Stmt.expr (Expr.assign (Expr.ident "lastProfit") AssignOp.assign (Expr.ident "p")), Stmt.expr (Expr.assign (Expr.ident "totalProfit") AssignOp.addAssign (Expr.ident "p"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "tendStrategy",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [],
    returns := [{ name := some "invested", ty := Ty.uint 256, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.expr (Expr.assign (Expr.ident "invested") AssignOp.assign (Expr.call (Expr.member (Expr.ident "STRATEGY") "tend") [])), Stmt.expr (Expr.assign (Expr.ident "totalInvested") AssignOp.addAssign (Expr.ident "invested"))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "harvestAndTend",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [],
    returns := [],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.varDecl [{ name := some "p", ty := Ty.uint 256, location := none }] none, Stmt.varDecl [{ name := some "i", ty := Ty.uint 256, location := none }] none, Stmt.expr (Expr.assign (Expr.ident "p") AssignOp.assign (Expr.call (Expr.member (Expr.ident "STRATEGY") "harvest") [])), Stmt.expr (Expr.assign (Expr.ident "i") AssignOp.assign (Expr.call (Expr.member (Expr.ident "STRATEGY") "tend") [])), Stmt.expr (Expr.assign (Expr.ident "lastProfit") AssignOp.assign (Expr.ident "p")), Stmt.expr (Expr.assign (Expr.ident "totalProfit") AssignOp.addAssign (Expr.ident "p")), Stmt.expr (Expr.assign (Expr.ident "totalInvested") AssignOp.addAssign (Expr.ident "i"))]) })] }

def importedContract : ContractDecl :=
  importedContractDecl1

def importedContracts : List ContractDecl :=
  [importedContractDecl0, importedContractDecl1]

def importedSourceUnit : SourceUnit :=
  { items := [SourceItem.pragma "solidity" "^0.8.0", SourceItem.contract importedContractDecl0, SourceItem.contract importedContractDecl1] }

def importedContractAccepted : Bool :=
  TypeCheck.Result.isOk (TypeCheck.TypecheckedInput.checkedSourceUnit importedSourceUnit)

end SourceAst
end Harvester
end c3_keeper
end Export
end SolarTV
