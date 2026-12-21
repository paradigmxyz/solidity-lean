import SolidCore.Solidity.Checked
import SolidCore.Refinement.KernelRfl
import SolidCore.Refinement.Abi

/-! # A Lean-built token: a flat mapping and a mapping of mappings

The fixture of the footprint route's controls (Certify/Tests/Footprint.lean), written in Lean as
SolidCore's source AST, nothing generated from a compiler:

    contract Tok {
      mapping(address => uint256) balanceOf;                        // slot 0
      mapping(address => mapping(address => uint256)) allowance;    // slot 1
      function transfer(address to, uint256 value) external returns (bool) {
        balanceOf[to] = value; balanceOf[msg.sender] = 0; return true; }
      function approve(address spender, uint256 value) external returns (bool) {
        allowance[msg.sender][spender] = value; return true; }
      function ping() external returns (bool) { return true; } }

`transfer` writes two entries of one mapping, keyed by the caller and an argument; `approve` one
entry of a mapping of mappings; `ping` reads no mapping. Each selector is checked once by the kernel's Keccak-256
(`selector_eq`), as the committed contracts' Lowering modules do. -/

namespace Certify.Tests.Footprint.Tok

open SolidCore.Solidity

/-- The contract. -/
def decl : ContractDecl :=
{ kind := ContractKind.contract
  name := "Tok"
  abstract := false
  bases := []
  items := [(ContractItem.stateVar
  { name := "balanceOf",
    ty := Ty.mapping (Ty.address false) (Ty.uint 256),
    visibility := some Visibility.internal_,
    mutability := VarMutability.mutable,
    override? := none,
    init := none }), (ContractItem.stateVar
  { name := "allowance",
    ty := Ty.mapping (Ty.address false) (Ty.mapping (Ty.address false) (Ty.uint 256)),
    visibility := some Visibility.internal_,
    mutability := VarMutability.mutable,
    override? := none,
    init := none }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "transfer",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "to", ty := Ty.address false, location := none }, { name := some "value", ty := Ty.uint 256, location := none }],
    returns := [{ name := none, ty := Ty.bool, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [
      Stmt.expr (Expr.assign (Expr.index (Expr.ident "balanceOf") (Expr.ident "to")) AssignOp.assign (Expr.ident "value")),
      Stmt.expr (Expr.assign (Expr.index (Expr.ident "balanceOf") (Expr.member (Expr.ident "msg") "sender")) AssignOp.assign (Expr.literal (Literal.number "0"))),
      Stmt.returnValues (some (Expr.literal (Literal.bool true)))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "approve",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [{ name := some "spender", ty := Ty.address false, location := none }, { name := some "value", ty := Ty.uint 256, location := none }],
    returns := [{ name := none, ty := Ty.bool, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [
      Stmt.expr (Expr.assign (Expr.index (Expr.index (Expr.ident "allowance") (Expr.member (Expr.ident "msg") "sender")) (Expr.ident "spender")) AssignOp.assign (Expr.ident "value")),
      Stmt.returnValues (some (Expr.literal (Literal.bool true)))]) }), (ContractItem.function
  { kind := FunctionKind.function,
    name := some "ping",
    visibility := some Visibility.external_,
    mutability := StateMutability.nonpayable,
    params := [],
    returns := [{ name := none, ty := Ty.bool, location := none }],
    virtual := false,
    override? := none,
    modifiers := [],
    body := some (Stmt.block [Stmt.returnValues (some (Expr.literal (Literal.bool true)))]) })] }

/-- The source unit. -/
def importedSourceUnit : SourceUnit := { items := [SourceItem.contract decl] }

/-- The interpreter fuel of SolidCore's runs. -/
def fuel : Nat := 4096

/-- SolidCore's checked `Tok`. -/
def contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract :=
  TypeCheck.CheckedInput.contract importedSourceUnit "Tok"

/-- The selector of `transfer(address,uint256)`. -/
abbrev transferSel : Nat := 0xa9059cbb
/-- The selector of `approve(address,uint256)`. -/
abbrev approveSel : Nat := 0x095ea7b3

/-- The selector of `transfer(address,uint256)`, by Keccak-256 of its signature. -/
def selTransfer : SolidCore.Solidity.Shared.Word :=
  SolidCore.Solidity.Source.ABI.selectorFromSignature "transfer(address,uint256)"

kernel_rfl selTransfer_eq selTransfer transferSel

/-- The selector of `approve(address,uint256)`, by Keccak-256 of its signature. -/
def selApprove : SolidCore.Solidity.Shared.Word :=
  SolidCore.Solidity.Source.ABI.selectorFromSignature "approve(address,uint256)"

kernel_rfl selApprove_eq selApprove approveSel

/-- The selector of `ping()`. -/
abbrev pingSel : Nat := 0x5c36b186

/-- The selector of `ping()`, by Keccak-256 of its signature. -/
def selPing : SolidCore.Solidity.Shared.Word :=
  SolidCore.Solidity.Source.ABI.selectorFromSignature "ping()"

kernel_rfl selPing_eq selPing pingSel

/-- `ABI.selectorFromSignature`, with `Tok`'s signatures by table. -/
def selectorTable (s : String) : SolidCore.Solidity.Shared.Word :=
  if s = "transfer(address,uint256)" then transferSel
  else if s = "approve(address,uint256)" then approveSel
  else if s = "ping()" then pingSel
  else SolidCore.Solidity.Source.ABI.selectorFromSignature s

theorem selector_eq : SolidCore.Solidity.Source.ABI.selectorFromSignature = selectorTable := by
  funext s
  unfold selectorTable
  split
  · next h => subst h; exact selTransfer_eq
  · split
    · next h => subst h; exact selApprove_eq
    · split
      · next h => subst h; exact selPing_eq
      · rfl

/-- Whether `Tok` type checks. -/
def ok? : Bool :=
  match contract? with
  | .ok _ => true
  | .error _ => false

kernel_rfl ok_eq ok? true using selector_eq

/-- `Tok` type checks, by the kernel's evaluation of the checker. -/
theorem contract_ok : ∃ c, contract? = .ok c := by
  have h := ok_eq
  unfold ok? at h
  split at h
  · next c hc => exact ⟨c, hc⟩
  · cases h

/-! ## What a run's Lowering module states, for the statement's controls -/

def fnT : SolidCore.Refinement.Abi.Fn := ⟨transferSel, List.replicate 2 (.uint 256)⟩
def fnA : SolidCore.Refinement.Abi.Fn := ⟨approveSel, List.replicate 2 (.uint 256)⟩
def fnP : SolidCore.Refinement.Abi.Fn := ⟨pingSel, []⟩

/-- The stage's functions. -/
def fns : List SolidCore.Refinement.Abi.Fn := [fnT, fnA, fnP]

/-- The storage the constructor leaves. -/
def storageLit : List (Nat × Nat) := []

end Certify.Tests.Footprint.Tok
