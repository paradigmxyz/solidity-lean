import SolidCore.Refinement.Generic.TraceStage
import SolidCore.Refinement.KernelRfl
import Certified.c3_trace.Source.Ast

/-!
# StrategyVault: SolidCore's checked contract

`contract?` is SolidCore's type checker on the source AST solc 0.8.35 gives of
Certified/c3_trace/pipeline/c3_trace.sol (`Certified.c3_trace.Source.Ast`, written by
scripts/solc_ast_to_lean_source.py as scripts/refinement/gen.sh writes Source/NAME.lean).

* `shape_eq`: `StrategyVault` type checks, its core is `coreLit` (the type checker's output,
  printed) and its constructor leaves no storage and no logs, by the kernel's conversion check on
  the copy of `shape?` that reads the eight selectors the type checker hashes from `selectorTable`;
* each selector is checked alone by Keccak-256 (`selStrategy_eq` and the rest);
* `deployed_of`: the checked contract has the core `coreLit` and is deployed at the empty storage.

No sorry, native_decide or bv_decide.
-/

namespace SolarTV.Export.c3_trace.StrategyVault.SourceCheck

open SolidCore.Refinement SolidCore.Solidity SolidCore.Solidity.Source

/-- The interpreter fuel of SolidCore's runs (and of the erasure). -/
def fuel : Nat := 4096

/-- SolidCore's checked `StrategyVault`. -/
def contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract :=
  TypeCheck.CheckedInput.contract SolarTV.Export.c3_trace.StrategyVault.SourceAst.importedSourceUnit
    "StrategyVault"

/-! ## The selectors

The type checker computes each external function's selector, the contract's and the interface's,
by Keccak-256, which costs the kernel about 400 MB a hash: each is checked once, alone, and the
check of the shape below reads them from `selectorTable`. -/

/-- The selector of `strategy()`, by Keccak-256 of its signature. -/
def selStrategy : SolidCore.Solidity.Shared.Word := SolidCore.Solidity.Source.ABI.selectorFromSignature "strategy()"

kernel_rfl selStrategy_eq selStrategy 0xa8c62e76

/-- The selector of `totalLoss()`, by Keccak-256 of its signature. -/
def selTotalLoss : SolidCore.Solidity.Shared.Word := SolidCore.Solidity.Source.ABI.selectorFromSignature "totalLoss()"

kernel_rfl selTotalLoss_eq selTotalLoss 0x0d457ee1

/-- The selector of `lastProfit()`, by Keccak-256 of its signature. -/
def selLastProfit : SolidCore.Solidity.Shared.Word := SolidCore.Solidity.Source.ABI.selectorFromSignature "lastProfit()"

kernel_rfl selLastProfit_eq selLastProfit 0xd9f4ecbb

/-- The selector of `setStrategy(address)`, by Keccak-256 of its signature. -/
def selSetStrategy : SolidCore.Solidity.Shared.Word := SolidCore.Solidity.Source.ABI.selectorFromSignature "setStrategy(address)"

kernel_rfl selSetStrategy_eq selSetStrategy 0x33a100ca

/-- The selector of `withdrawFromStrategy(uint256)`, by Keccak-256 of its signature. -/
def selWithdrawFromStrategy : SolidCore.Solidity.Shared.Word := SolidCore.Solidity.Source.ABI.selectorFromSignature "withdrawFromStrategy(uint256)"

kernel_rfl selWithdrawFromStrategy_eq selWithdrawFromStrategy 0x48b19335

/-- The selector of `harvestAndWithdraw()`, by Keccak-256 of its signature. -/
def selHarvestAndWithdraw : SolidCore.Solidity.Shared.Word := SolidCore.Solidity.Source.ABI.selectorFromSignature "harvestAndWithdraw()"

kernel_rfl selHarvestAndWithdraw_eq selHarvestAndWithdraw 0xa261541f

/-- The selector of `harvest()`, by Keccak-256 of its signature. -/
def selHarvest : SolidCore.Solidity.Shared.Word := SolidCore.Solidity.Source.ABI.selectorFromSignature "harvest()"

kernel_rfl selHarvest_eq selHarvest 0x4641257d

/-- The selector of `withdraw(uint256)`, by Keccak-256 of its signature. -/
def selWithdraw : SolidCore.Solidity.Shared.Word := SolidCore.Solidity.Source.ABI.selectorFromSignature "withdraw(uint256)"

kernel_rfl selWithdraw_eq selWithdraw 0x2e1a7d4d

/-- `ABI.selectorFromSignature`, with `StrategyVault`'s and `IStrategy`'s signatures by table. -/
def selectorTable (s : String) : SolidCore.Solidity.Shared.Word :=
  if s = "strategy()" then 0xa8c62e76
  else if s = "totalLoss()" then 0x0d457ee1
  else if s = "lastProfit()" then 0xd9f4ecbb
  else if s = "setStrategy(address)" then 0x33a100ca
  else if s = "withdrawFromStrategy(uint256)" then 0x48b19335
  else if s = "harvestAndWithdraw()" then 0xa261541f
  else if s = "harvest()" then 0x4641257d
  else if s = "withdraw(uint256)" then 0x2e1a7d4d
  else SolidCore.Solidity.Source.ABI.selectorFromSignature s

theorem selector_eq : SolidCore.Solidity.Source.ABI.selectorFromSignature = selectorTable := by
  funext s
  unfold selectorTable
  split
  · next h => subst h; exact selStrategy_eq
  split
  · next h => subst h; exact selTotalLoss_eq
  split
  · next h => subst h; exact selLastProfit_eq
  split
  · next h => subst h; exact selSetStrategy_eq
  split
  · next h => subst h; exact selWithdrawFromStrategy_eq
  split
  · next h => subst h; exact selHarvestAndWithdraw_eq
  split
  · next h => subst h; exact selHarvest_eq
  split
  · next h => subst h; exact selWithdraw_eq
  rfl

/-! ## The checked core -/

/-- SolidCore's core contract of `StrategyVault`, as the type checker leaves it. -/
def coreLit : Contract :=
  { storageFields := [{ name := "strategy",
                        slot := 0,
                        ty? := some (SolidCore.Solidity.Source.Ty.address),
                        layout? := some (SolidCore.Solidity.Source.StorageLayout.scalar
                                     (SolidCore.Solidity.Source.Ty.address)),
                        transient := false,
                        packedOffset := 0,
                        packedBytes := 20,
                        packedSigned := false },
                      { name := "totalLoss",
                        slot := 1,
                        ty? := some (SolidCore.Solidity.Source.Ty.uint256),
                        layout? := some (SolidCore.Solidity.Source.StorageLayout.scalar
                                     (SolidCore.Solidity.Source.Ty.uint256)),
                        transient := false,
                        packedOffset := 0,
                        packedBytes := 32,
                        packedSigned := false },
                      { name := "lastProfit",
                        slot := 2,
                        ty? := some (SolidCore.Solidity.Source.Ty.uint256),
                        layout? := some (SolidCore.Solidity.Source.StorageLayout.scalar
                                     (SolidCore.Solidity.Source.Ty.uint256)),
                        transient := false,
                        packedOffset := 0,
                        packedBytes := 32,
                        packedSigned := false }],
    immutableFields := [],
    eventDecls := [],
    errorDecls := [],
    functions := [{ name := "strategy",
                    selector? := some 2831560310,
                    payable := false,
                    params := [],
                    paramAbiCleanups := [],
                    returns := [{ name := "_value0", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                    body := SolidCore.Solidity.Source.Stmt.returnValues
                              [SolidCore.Solidity.Source.Expr.storageRead
                                 (SolidCore.Solidity.Source.StorageReadMode.header)
                                 "strategy"
                                 []],
                    dispatchId? := none },
                  { name := "totalLoss",
                    selector? := some 222658273,
                    payable := false,
                    params := [],
                    paramAbiCleanups := [],
                    returns := [{ name := "_value0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                    body := SolidCore.Solidity.Source.Stmt.returnValues
                              [SolidCore.Solidity.Source.Expr.storageRead
                                 (SolidCore.Solidity.Source.StorageReadMode.header)
                                 "totalLoss"
                                 []],
                    dispatchId? := none },
                  { name := "lastProfit",
                    selector? := some 3656707259,
                    payable := false,
                    params := [],
                    paramAbiCleanups := [],
                    returns := [{ name := "_value0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                    body := SolidCore.Solidity.Source.Stmt.returnValues
                              [SolidCore.Solidity.Source.Expr.storageRead
                                 (SolidCore.Solidity.Source.StorageReadMode.header)
                                 "lastProfit"
                                 []],
                    dispatchId? := none },
                  { name := "setStrategy",
                    selector? := some 866189514,
                    payable := false,
                    params := [{ name := "s", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                    paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none],
                    returns := [],
                    body := SolidCore.Solidity.Source.Stmt.block
                              [SolidCore.Solidity.Source.Stmt.skip,
                               SolidCore.Solidity.Source.Stmt.block
                                 [SolidCore.Solidity.Source.Stmt.assign
                                    (SolidCore.Solidity.Source.LValue.storage "strategy")
                                    (SolidCore.Solidity.Source.Expr.var "s")]],
                    dispatchId? := none },
                  { name := "withdrawFromStrategy",
                    selector? := some 1219597109,
                    payable := false,
                    params := [{ name := "amount", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                    paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                    returns := [{ name := "loss", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                    body := SolidCore.Solidity.Source.Stmt.block
                              [SolidCore.Solidity.Source.Stmt.assign
                                 (SolidCore.Solidity.Source.LValue.var "amount")
                                 (SolidCore.Solidity.Source.Expr.castOp
                                   (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                   256
                                   (SolidCore.Solidity.Source.Expr.var "amount")),
                               SolidCore.Solidity.Source.Stmt.skip,
                               SolidCore.Solidity.Source.Stmt.block
                                 [SolidCore.Solidity.Source.Stmt.varDecl
                                    (SolidCore.Solidity.Source.Ty.uint256)
                                    "_sol_hoist_0"
                                    none,
                                  SolidCore.Solidity.Source.Stmt.tryExternalCall
                                    (SolidCore.Solidity.Shared.Call.ExternalCallKind.call)
                                    (SolidCore.Solidity.Source.Expr.storageRead
                                      (SolidCore.Solidity.Source.StorageReadMode.ref)
                                      "strategy"
                                      [])
                                    (SolidCore.Solidity.Source.Expr.encode
                                      (SolidCore.Solidity.Source.EncodeKind.withSelector)
                                      (some (SolidCore.Solidity.Source.Expr.word 773487949))
                                      []
                                      [SolidCore.Solidity.Source.Ty.uint256]
                                      [SolidCore.Solidity.Source.Expr.castOp
                                         (SolidCore.Solidity.Source.CastKind.uintCast)
                                         256
                                         (SolidCore.Solidity.Source.Expr.var "amount")])
                                    (SolidCore.Solidity.Source.Expr.word 0)
                                    none
                                    false
                                    false
                                    [{ name := "__ext0",
                                       ty := SolidCore.Solidity.Source.Ty.uint256,
                                       isStorageRef := false }]
                                    [SolidCore.Solidity.Source.AbiCleanup.uint 256]
                                    (SolidCore.Solidity.Source.Stmt.assign
                                      (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                      (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        256
                                        (SolidCore.Solidity.Source.Expr.var "__ext0")))
                                    [],
                                  SolidCore.Solidity.Source.Stmt.assign
                                    (SolidCore.Solidity.Source.LValue.var "loss")
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                  SolidCore.Solidity.Source.Stmt.exprStmt
                                    (SolidCore.Solidity.Source.Expr.assignment
                                      (some (SolidCore.Solidity.Source.BinaryOp.add))
                                      (some (SolidCore.Solidity.Source.ValueCleanup.uint 256))
                                      (SolidCore.Solidity.Source.Expr.storageRead
                                        (SolidCore.Solidity.Source.StorageReadMode.header)
                                        "totalLoss"
                                        [])
                                      (SolidCore.Solidity.Source.Expr.var "loss"))]],
                    dispatchId? := none },
                  { name := "harvestAndWithdraw",
                    selector? := some 2724287519,
                    payable := false,
                    params := [],
                    paramAbiCleanups := [],
                    returns := [{ name := "profit", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                    body := SolidCore.Solidity.Source.Stmt.block
                              [SolidCore.Solidity.Source.Stmt.skip,
                               SolidCore.Solidity.Source.Stmt.block
                                 [SolidCore.Solidity.Source.Stmt.varDecl
                                    (SolidCore.Solidity.Source.Ty.uint256)
                                    "_sol_hoist_0"
                                    none,
                                  SolidCore.Solidity.Source.Stmt.tryExternalCall
                                    (SolidCore.Solidity.Shared.Call.ExternalCallKind.call)
                                    (SolidCore.Solidity.Source.Expr.storageRead
                                      (SolidCore.Solidity.Source.StorageReadMode.ref)
                                      "strategy"
                                      [])
                                    (SolidCore.Solidity.Source.Expr.encode
                                      (SolidCore.Solidity.Source.EncodeKind.withSelector)
                                      (some (SolidCore.Solidity.Source.Expr.word 1178674557))
                                      []
                                      []
                                      [])
                                    (SolidCore.Solidity.Source.Expr.word 0)
                                    none
                                    false
                                    false
                                    [{ name := "__ext0",
                                       ty := SolidCore.Solidity.Source.Ty.uint256,
                                       isStorageRef := false }]
                                    [SolidCore.Solidity.Source.AbiCleanup.uint 256]
                                    (SolidCore.Solidity.Source.Stmt.assign
                                      (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                      (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        256
                                        (SolidCore.Solidity.Source.Expr.var "__ext0")))
                                    [],
                                  SolidCore.Solidity.Source.Stmt.assign
                                    (SolidCore.Solidity.Source.LValue.var "profit")
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                  SolidCore.Solidity.Source.Stmt.assign
                                    (SolidCore.Solidity.Source.LValue.storage "lastProfit")
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "profit")),
                                  SolidCore.Solidity.Source.Stmt.varDecl
                                    (SolidCore.Solidity.Source.Ty.uint256)
                                    "_sol_hoist_0"
                                    none,
                                  SolidCore.Solidity.Source.Stmt.tryExternalCall
                                    (SolidCore.Solidity.Shared.Call.ExternalCallKind.call)
                                    (SolidCore.Solidity.Source.Expr.storageRead
                                      (SolidCore.Solidity.Source.StorageReadMode.ref)
                                      "strategy"
                                      [])
                                    (SolidCore.Solidity.Source.Expr.encode
                                      (SolidCore.Solidity.Source.EncodeKind.withSelector)
                                      (some (SolidCore.Solidity.Source.Expr.word 773487949))
                                      []
                                      [SolidCore.Solidity.Source.Ty.uint256]
                                      [SolidCore.Solidity.Source.Expr.castOp
                                         (SolidCore.Solidity.Source.CastKind.uintCast)
                                         256
                                         (SolidCore.Solidity.Source.Expr.var "profit")])
                                    (SolidCore.Solidity.Source.Expr.word 0)
                                    none
                                    false
                                    false
                                    [{ name := "__ext0",
                                       ty := SolidCore.Solidity.Source.Ty.uint256,
                                       isStorageRef := false }]
                                    [SolidCore.Solidity.Source.AbiCleanup.uint 256]
                                    (SolidCore.Solidity.Source.Stmt.assign
                                      (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                      (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        256
                                        (SolidCore.Solidity.Source.Expr.var "__ext0")))
                                    [],
                                  SolidCore.Solidity.Source.Stmt.exprStmt
                                    (SolidCore.Solidity.Source.Expr.assignment
                                      (some (SolidCore.Solidity.Source.BinaryOp.add))
                                      (some (SolidCore.Solidity.Source.ValueCleanup.uint 256))
                                      (SolidCore.Solidity.Source.Expr.storageRead
                                        (SolidCore.Solidity.Source.StorageReadMode.header)
                                        "totalLoss"
                                        [])
                                      (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0"))]],
                    dispatchId? := none },
                  { name := "__internal_setStrategy(address)#[SolidCore.Solidity.Ty.user { segments := [\"IStrategy\"] }]",
                    selector? := none,
                    payable := false,
                    params := [{ name := "s", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                    paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none],
                    returns := [],
                    body := SolidCore.Solidity.Source.Stmt.block
                              [SolidCore.Solidity.Source.Stmt.skip,
                               SolidCore.Solidity.Source.Stmt.block
                                 [SolidCore.Solidity.Source.Stmt.assign
                                    (SolidCore.Solidity.Source.LValue.storage "strategy")
                                    (SolidCore.Solidity.Source.Expr.var "s")]],
                    dispatchId? := none },
                  { name := "__internal_withdrawFromStrategy(uint256)#[SolidCore.Solidity.Ty.uint 256]",
                    selector? := none,
                    payable := false,
                    params := [{ name := "amount", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                    paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                    returns := [{ name := "loss", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                    body := SolidCore.Solidity.Source.Stmt.block
                              [SolidCore.Solidity.Source.Stmt.assign
                                 (SolidCore.Solidity.Source.LValue.var "amount")
                                 (SolidCore.Solidity.Source.Expr.castOp
                                   (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                   256
                                   (SolidCore.Solidity.Source.Expr.var "amount")),
                               SolidCore.Solidity.Source.Stmt.skip,
                               SolidCore.Solidity.Source.Stmt.block
                                 [SolidCore.Solidity.Source.Stmt.varDecl
                                    (SolidCore.Solidity.Source.Ty.uint256)
                                    "_sol_hoist_0"
                                    none,
                                  SolidCore.Solidity.Source.Stmt.tryExternalCall
                                    (SolidCore.Solidity.Shared.Call.ExternalCallKind.call)
                                    (SolidCore.Solidity.Source.Expr.storageRead
                                      (SolidCore.Solidity.Source.StorageReadMode.ref)
                                      "strategy"
                                      [])
                                    (SolidCore.Solidity.Source.Expr.encode
                                      (SolidCore.Solidity.Source.EncodeKind.withSelector)
                                      (some (SolidCore.Solidity.Source.Expr.word 773487949))
                                      []
                                      [SolidCore.Solidity.Source.Ty.uint256]
                                      [SolidCore.Solidity.Source.Expr.castOp
                                         (SolidCore.Solidity.Source.CastKind.uintCast)
                                         256
                                         (SolidCore.Solidity.Source.Expr.var "amount")])
                                    (SolidCore.Solidity.Source.Expr.word 0)
                                    none
                                    false
                                    false
                                    [{ name := "__ext0",
                                       ty := SolidCore.Solidity.Source.Ty.uint256,
                                       isStorageRef := false }]
                                    [SolidCore.Solidity.Source.AbiCleanup.uint 256]
                                    (SolidCore.Solidity.Source.Stmt.assign
                                      (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                      (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        256
                                        (SolidCore.Solidity.Source.Expr.var "__ext0")))
                                    [],
                                  SolidCore.Solidity.Source.Stmt.assign
                                    (SolidCore.Solidity.Source.LValue.var "loss")
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                  SolidCore.Solidity.Source.Stmt.exprStmt
                                    (SolidCore.Solidity.Source.Expr.assignment
                                      (some (SolidCore.Solidity.Source.BinaryOp.add))
                                      (some (SolidCore.Solidity.Source.ValueCleanup.uint 256))
                                      (SolidCore.Solidity.Source.Expr.storageRead
                                        (SolidCore.Solidity.Source.StorageReadMode.header)
                                        "totalLoss"
                                        [])
                                      (SolidCore.Solidity.Source.Expr.var "loss"))]],
                    dispatchId? := none },
                  { name := "__internal_harvestAndWithdraw()#[]",
                    selector? := none,
                    payable := false,
                    params := [],
                    paramAbiCleanups := [],
                    returns := [{ name := "profit", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                    body := SolidCore.Solidity.Source.Stmt.block
                              [SolidCore.Solidity.Source.Stmt.skip,
                               SolidCore.Solidity.Source.Stmt.block
                                 [SolidCore.Solidity.Source.Stmt.varDecl
                                    (SolidCore.Solidity.Source.Ty.uint256)
                                    "_sol_hoist_0"
                                    none,
                                  SolidCore.Solidity.Source.Stmt.tryExternalCall
                                    (SolidCore.Solidity.Shared.Call.ExternalCallKind.call)
                                    (SolidCore.Solidity.Source.Expr.storageRead
                                      (SolidCore.Solidity.Source.StorageReadMode.ref)
                                      "strategy"
                                      [])
                                    (SolidCore.Solidity.Source.Expr.encode
                                      (SolidCore.Solidity.Source.EncodeKind.withSelector)
                                      (some (SolidCore.Solidity.Source.Expr.word 1178674557))
                                      []
                                      []
                                      [])
                                    (SolidCore.Solidity.Source.Expr.word 0)
                                    none
                                    false
                                    false
                                    [{ name := "__ext0",
                                       ty := SolidCore.Solidity.Source.Ty.uint256,
                                       isStorageRef := false }]
                                    [SolidCore.Solidity.Source.AbiCleanup.uint 256]
                                    (SolidCore.Solidity.Source.Stmt.assign
                                      (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                      (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        256
                                        (SolidCore.Solidity.Source.Expr.var "__ext0")))
                                    [],
                                  SolidCore.Solidity.Source.Stmt.assign
                                    (SolidCore.Solidity.Source.LValue.var "profit")
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                  SolidCore.Solidity.Source.Stmt.assign
                                    (SolidCore.Solidity.Source.LValue.storage "lastProfit")
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "profit")),
                                  SolidCore.Solidity.Source.Stmt.varDecl
                                    (SolidCore.Solidity.Source.Ty.uint256)
                                    "_sol_hoist_0"
                                    none,
                                  SolidCore.Solidity.Source.Stmt.tryExternalCall
                                    (SolidCore.Solidity.Shared.Call.ExternalCallKind.call)
                                    (SolidCore.Solidity.Source.Expr.storageRead
                                      (SolidCore.Solidity.Source.StorageReadMode.ref)
                                      "strategy"
                                      [])
                                    (SolidCore.Solidity.Source.Expr.encode
                                      (SolidCore.Solidity.Source.EncodeKind.withSelector)
                                      (some (SolidCore.Solidity.Source.Expr.word 773487949))
                                      []
                                      [SolidCore.Solidity.Source.Ty.uint256]
                                      [SolidCore.Solidity.Source.Expr.castOp
                                         (SolidCore.Solidity.Source.CastKind.uintCast)
                                         256
                                         (SolidCore.Solidity.Source.Expr.var "profit")])
                                    (SolidCore.Solidity.Source.Expr.word 0)
                                    none
                                    false
                                    false
                                    [{ name := "__ext0",
                                       ty := SolidCore.Solidity.Source.Ty.uint256,
                                       isStorageRef := false }]
                                    [SolidCore.Solidity.Source.AbiCleanup.uint 256]
                                    (SolidCore.Solidity.Source.Stmt.assign
                                      (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                      (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        256
                                        (SolidCore.Solidity.Source.Expr.var "__ext0")))
                                    [],
                                  SolidCore.Solidity.Source.Stmt.exprStmt
                                    (SolidCore.Solidity.Source.Expr.assignment
                                      (some (SolidCore.Solidity.Source.BinaryOp.add))
                                      (some (SolidCore.Solidity.Source.ValueCleanup.uint 256))
                                      (SolidCore.Solidity.Source.Expr.storageRead
                                        (SolidCore.Solidity.Source.StorageReadMode.header)
                                        "totalLoss"
                                        [])
                                      (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0"))]],
                    dispatchId? := none }] }

/-- SolidCore's checked core of `StrategyVault`, and whether its constructor leaves no storage and no
logs, when `StrategyVault` type checks. -/
def shape? : Option (Contract × Bool) :=
  match contract? with
  | .ok c => some (c.core, Wide.deployedAt fuel c [])
  | .error _ => none

-- `shape_eq : shape? = some (coreLit, true)`: `StrategyVault` type checks, its core is `coreLit` and
-- its constructor leaves no storage, by the kernel's conversion check on the copy of `shape?` that
-- reads the selectors from their table.
kernel_rfl shape_eq shape? (some (coreLit, true)) using selector_eq

/-- `StrategyVault` type checks. -/
theorem contract_ok : ∃ c, contract? = .ok c := by
  have h := shape_eq
  unfold shape? at h
  split at h
  · next c hc => exact ⟨c, hc⟩
  · simp at h

/-- The checked contract has the core `coreLit`, and its constructor leaves no storage and no logs. -/
theorem deployed_of {c : TypeCheck.CheckedContract} (hc : contract? = .ok c) :
    c.core = coreLit ∧ ∃ d, Wide.DeployedAt fuel c d [] := by
  have h := shape_eq
  unfold shape? at h
  rw [hc] at h
  obtain ⟨hk, hd⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨hk, Wide.deployedAt_of hd⟩

/-- info: 'SolarTV.Export.c3_trace.StrategyVault.SourceCheck.selector_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selector_eq

/-- info: 'SolarTV.Export.c3_trace.StrategyVault.SourceCheck.shape_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shape_eq

/-- info: 'SolarTV.Export.c3_trace.StrategyVault.SourceCheck.deployed_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deployed_of

end SolarTV.Export.c3_trace.StrategyVault.SourceCheck
