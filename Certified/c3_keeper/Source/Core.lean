import SolidCore.Refinement.Generic.TraceStage
import SolidCore.Refinement.KernelRfl
import Certified.c3_keeper.Source.Ast

/-!
# Harvester: SolidCore's checked contract

`contract?` is SolidCore's type checker on the source AST solc 0.8.35 gives of
Certified/c3_keeper/pipeline/c3_keeper.sol (`Certified.c3_keeper.Source.Ast`, written by
scripts/solc_ast_to_lean_source.py through pipeline/gen_ast.sh, as scripts/refinement/gen.sh writes
Source/NAME.lean).

* `shape_eq`: `Harvester` type checks, its core is `coreLit` (the type checker's output, printed by
  pipeline/Probe.lean) and its constructor leaves no storage and no logs, by the kernel's conversion
  check on the copy of `shape?` that reads the nine selectors the type checker hashes from
  `selectorTable`;
* each selector is checked alone by Keccak-256 (`selSTRATEGY_eq` and the rest);
* `deployed_of`: the checked contract has the core `coreLit` and is deployed at the empty storage.

No sorry, native_decide or bv_decide.
-/

namespace SolarTV.Export.c3_keeper.Harvester.SourceCheck

open SolidCore.Refinement SolidCore.Solidity SolidCore.Solidity.Source

/-- The interpreter fuel of SolidCore's runs (and of the erasure). -/
def fuel : Nat := 4096

/-- SolidCore's checked `Harvester`. -/
def contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract :=
  TypeCheck.CheckedInput.contract SolarTV.Export.c3_keeper.Harvester.SourceAst.importedSourceUnit
    "Harvester"

/-! ## The selectors

The type checker computes each external function's selector, the contract's and the interface's,
by Keccak-256, which costs the kernel about 400 MB a hash: each is checked once, alone, and the
check of the shape below reads them from `selectorTable`. -/

/-- The selector of `STRATEGY()`, by Keccak-256 of its signature. -/
def selSTRATEGY : SolidCore.Solidity.Shared.Word := SolidCore.Solidity.Source.ABI.selectorFromSignature "STRATEGY()"

kernel_rfl selSTRATEGY_eq selSTRATEGY 0x185025ef

/-- The selector of `lastProfit()`, by Keccak-256 of its signature. -/
def selLastProfit : SolidCore.Solidity.Shared.Word := SolidCore.Solidity.Source.ABI.selectorFromSignature "lastProfit()"

kernel_rfl selLastProfit_eq selLastProfit 0xd9f4ecbb

/-- The selector of `totalProfit()`, by Keccak-256 of its signature. -/
def selTotalProfit : SolidCore.Solidity.Shared.Word := SolidCore.Solidity.Source.ABI.selectorFromSignature "totalProfit()"

kernel_rfl selTotalProfit_eq selTotalProfit 0x86001519

/-- The selector of `totalInvested()`, by Keccak-256 of its signature. -/
def selTotalInvested : SolidCore.Solidity.Shared.Word := SolidCore.Solidity.Source.ABI.selectorFromSignature "totalInvested()"

kernel_rfl selTotalInvested_eq selTotalInvested 0x5216aeec

/-- The selector of `harvestStrategy()`, by Keccak-256 of its signature. -/
def selHarvestStrategy : SolidCore.Solidity.Shared.Word := SolidCore.Solidity.Source.ABI.selectorFromSignature "harvestStrategy()"

kernel_rfl selHarvestStrategy_eq selHarvestStrategy 0xf9b89542

/-- The selector of `tendStrategy()`, by Keccak-256 of its signature. -/
def selTendStrategy : SolidCore.Solidity.Shared.Word := SolidCore.Solidity.Source.ABI.selectorFromSignature "tendStrategy()"

kernel_rfl selTendStrategy_eq selTendStrategy 0x2b456ce4

/-- The selector of `harvestAndTend()`, by Keccak-256 of its signature. -/
def selHarvestAndTend : SolidCore.Solidity.Shared.Word := SolidCore.Solidity.Source.ABI.selectorFromSignature "harvestAndTend()"

kernel_rfl selHarvestAndTend_eq selHarvestAndTend 0x65c4f9c4

/-- The selector of `harvest()`, by Keccak-256 of its signature. -/
def selHarvest : SolidCore.Solidity.Shared.Word := SolidCore.Solidity.Source.ABI.selectorFromSignature "harvest()"

kernel_rfl selHarvest_eq selHarvest 0x4641257d

/-- The selector of `tend()`, by Keccak-256 of its signature. -/
def selTend : SolidCore.Solidity.Shared.Word := SolidCore.Solidity.Source.ABI.selectorFromSignature "tend()"

kernel_rfl selTend_eq selTend 0x440368a3

/-- `ABI.selectorFromSignature`, with `Harvester`'s and `IStrategy`'s signatures by table. -/
def selectorTable (s : String) : SolidCore.Solidity.Shared.Word :=
  if s = "STRATEGY()" then 0x185025ef
  else if s = "lastProfit()" then 0xd9f4ecbb
  else if s = "totalProfit()" then 0x86001519
  else if s = "totalInvested()" then 0x5216aeec
  else if s = "harvestStrategy()" then 0xf9b89542
  else if s = "tendStrategy()" then 0x2b456ce4
  else if s = "harvestAndTend()" then 0x65c4f9c4
  else if s = "harvest()" then 0x4641257d
  else if s = "tend()" then 0x440368a3
  else SolidCore.Solidity.Source.ABI.selectorFromSignature s

theorem selector_eq : SolidCore.Solidity.Source.ABI.selectorFromSignature = selectorTable := by
  funext s
  unfold selectorTable
  split
  · next h => subst h; exact selSTRATEGY_eq
  split
  · next h => subst h; exact selLastProfit_eq
  split
  · next h => subst h; exact selTotalProfit_eq
  split
  · next h => subst h; exact selTotalInvested_eq
  split
  · next h => subst h; exact selHarvestStrategy_eq
  split
  · next h => subst h; exact selTendStrategy_eq
  split
  · next h => subst h; exact selHarvestAndTend_eq
  split
  · next h => subst h; exact selHarvest_eq
  split
  · next h => subst h; exact selTend_eq
  rfl

/-! ## The checked core -/

/-- SolidCore's core contract of `Harvester`, as the type checker leaves it. -/
def coreLit : Contract :=
  { storageFields := [{ name := "lastProfit",
                        slot := 0,
                        ty? := some (SolidCore.Solidity.Source.Ty.uint256),
                        layout? := some (SolidCore.Solidity.Source.StorageLayout.scalar
                                     (SolidCore.Solidity.Source.Ty.uint256)),
                        transient := false,
                        packedOffset := 0,
                        packedBytes := 32,
                        packedSigned := false },
                      { name := "totalProfit",
                        slot := 1,
                        ty? := some (SolidCore.Solidity.Source.Ty.uint256),
                        layout? := some (SolidCore.Solidity.Source.StorageLayout.scalar
                                     (SolidCore.Solidity.Source.Ty.uint256)),
                        transient := false,
                        packedOffset := 0,
                        packedBytes := 32,
                        packedSigned := false },
                      { name := "totalInvested",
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
    functions := [{ name := "STRATEGY",
                    selector? := some 407905775,
                    payable := false,
                    params := [],
                    paramAbiCleanups := [],
                    returns := [{ name := "_value",
                                  ty := SolidCore.Solidity.Source.Ty.address,
                                  isStorageRef := false }],
                    body := SolidCore.Solidity.Source.Stmt.returnValues
                              [SolidCore.Solidity.Source.Expr.word
                                 334612527377952815220395571937444266832329338736],
                    dispatchId? := none },
                  { name := "lastProfit",
                    selector? := some 3656707259,
                    payable := false,
                    params := [],
                    paramAbiCleanups := [],
                    returns := [{ name := "_value0",
                                  ty := SolidCore.Solidity.Source.Ty.uint256,
                                  isStorageRef := false }],
                    body := SolidCore.Solidity.Source.Stmt.returnValues
                              [SolidCore.Solidity.Source.Expr.storageRead
                                 (SolidCore.Solidity.Source.StorageReadMode.header)
                                 "lastProfit"
                                 []],
                    dispatchId? := none },
                  { name := "totalProfit",
                    selector? := some 2248152345,
                    payable := false,
                    params := [],
                    paramAbiCleanups := [],
                    returns := [{ name := "_value0",
                                  ty := SolidCore.Solidity.Source.Ty.uint256,
                                  isStorageRef := false }],
                    body := SolidCore.Solidity.Source.Stmt.returnValues
                              [SolidCore.Solidity.Source.Expr.storageRead
                                 (SolidCore.Solidity.Source.StorageReadMode.header)
                                 "totalProfit"
                                 []],
                    dispatchId? := none },
                  { name := "totalInvested",
                    selector? := some 1377218284,
                    payable := false,
                    params := [],
                    paramAbiCleanups := [],
                    returns := [{ name := "_value0",
                                  ty := SolidCore.Solidity.Source.Ty.uint256,
                                  isStorageRef := false }],
                    body := SolidCore.Solidity.Source.Stmt.returnValues
                              [SolidCore.Solidity.Source.Expr.storageRead
                                 (SolidCore.Solidity.Source.StorageReadMode.header)
                                 "totalInvested"
                                 []],
                    dispatchId? := none },
                  { name := "harvestStrategy",
                    selector? := some 4189623618,
                    payable := false,
                    params := [],
                    paramAbiCleanups := [],
                    returns := [],
                    body := SolidCore.Solidity.Source.Stmt.block
                              [SolidCore.Solidity.Source.Stmt.block
                                 [SolidCore.Solidity.Source.Stmt.varDecl
                                    (SolidCore.Solidity.Source.Ty.uint256)
                                    "_sol_hoist_0"
                                    none,
                                  SolidCore.Solidity.Source.Stmt.tryExternalCall
                                    (SolidCore.Solidity.Shared.Call.ExternalCallKind.call)
                                    (SolidCore.Solidity.Source.Expr.word
                                      334612527377952815220395571937444266832329338736)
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
                                  SolidCore.Solidity.Source.Stmt.varDecl
                                    (SolidCore.Solidity.Source.Ty.uint256)
                                    "p"
                                    (some (SolidCore.Solidity.Source.Expr.castOp
                                       (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                       256
                                       (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0"))),
                                  SolidCore.Solidity.Source.Stmt.assign
                                    (SolidCore.Solidity.Source.LValue.storage "lastProfit")
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "p")),
                                  SolidCore.Solidity.Source.Stmt.exprStmt
                                    (SolidCore.Solidity.Source.Expr.assignment
                                      (some (SolidCore.Solidity.Source.BinaryOp.add))
                                      (some (SolidCore.Solidity.Source.ValueCleanup.uint 256))
                                      (SolidCore.Solidity.Source.Expr.storageRead
                                        (SolidCore.Solidity.Source.StorageReadMode.header)
                                        "totalProfit"
                                        [])
                                      (SolidCore.Solidity.Source.Expr.var "p"))]],
                    dispatchId? := none },
                  { name := "tendStrategy",
                    selector? := some 725970148,
                    payable := false,
                    params := [],
                    paramAbiCleanups := [],
                    returns := [{ name := "invested",
                                  ty := SolidCore.Solidity.Source.Ty.uint256,
                                  isStorageRef := false }],
                    body := SolidCore.Solidity.Source.Stmt.block
                              [SolidCore.Solidity.Source.Stmt.skip,
                               SolidCore.Solidity.Source.Stmt.block
                                 [SolidCore.Solidity.Source.Stmt.varDecl
                                    (SolidCore.Solidity.Source.Ty.uint256)
                                    "_sol_hoist_0"
                                    none,
                                  SolidCore.Solidity.Source.Stmt.tryExternalCall
                                    (SolidCore.Solidity.Shared.Call.ExternalCallKind.call)
                                    (SolidCore.Solidity.Source.Expr.word
                                      334612527377952815220395571937444266832329338736)
                                    (SolidCore.Solidity.Source.Expr.encode
                                      (SolidCore.Solidity.Source.EncodeKind.withSelector)
                                      (some (SolidCore.Solidity.Source.Expr.word 1141074083))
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
                                    (SolidCore.Solidity.Source.LValue.var "invested")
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
                                        "totalInvested"
                                        [])
                                      (SolidCore.Solidity.Source.Expr.var "invested"))]],
                    dispatchId? := none },
                  { name := "harvestAndTend",
                    selector? := some 1707407812,
                    payable := false,
                    params := [],
                    paramAbiCleanups := [],
                    returns := [],
                    body := SolidCore.Solidity.Source.Stmt.block
                              [SolidCore.Solidity.Source.Stmt.block
                                 [SolidCore.Solidity.Source.Stmt.varDecl
                                    (SolidCore.Solidity.Source.Ty.uint256)
                                    "p"
                                    none,
                                  SolidCore.Solidity.Source.Stmt.varDecl
                                    (SolidCore.Solidity.Source.Ty.uint256)
                                    "i"
                                    none,
                                  SolidCore.Solidity.Source.Stmt.varDecl
                                    (SolidCore.Solidity.Source.Ty.uint256)
                                    "_sol_hoist_0"
                                    none,
                                  SolidCore.Solidity.Source.Stmt.tryExternalCall
                                    (SolidCore.Solidity.Shared.Call.ExternalCallKind.call)
                                    (SolidCore.Solidity.Source.Expr.word
                                      334612527377952815220395571937444266832329338736)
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
                                    (SolidCore.Solidity.Source.LValue.var "p")
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                  SolidCore.Solidity.Source.Stmt.varDecl
                                    (SolidCore.Solidity.Source.Ty.uint256)
                                    "_sol_hoist_0"
                                    none,
                                  SolidCore.Solidity.Source.Stmt.tryExternalCall
                                    (SolidCore.Solidity.Shared.Call.ExternalCallKind.call)
                                    (SolidCore.Solidity.Source.Expr.word
                                      334612527377952815220395571937444266832329338736)
                                    (SolidCore.Solidity.Source.Expr.encode
                                      (SolidCore.Solidity.Source.EncodeKind.withSelector)
                                      (some (SolidCore.Solidity.Source.Expr.word 1141074083))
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
                                    (SolidCore.Solidity.Source.LValue.var "i")
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                  SolidCore.Solidity.Source.Stmt.assign
                                    (SolidCore.Solidity.Source.LValue.storage "lastProfit")
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "p")),
                                  SolidCore.Solidity.Source.Stmt.exprStmt
                                    (SolidCore.Solidity.Source.Expr.assignment
                                      (some (SolidCore.Solidity.Source.BinaryOp.add))
                                      (some (SolidCore.Solidity.Source.ValueCleanup.uint 256))
                                      (SolidCore.Solidity.Source.Expr.storageRead
                                        (SolidCore.Solidity.Source.StorageReadMode.header)
                                        "totalProfit"
                                        [])
                                      (SolidCore.Solidity.Source.Expr.var "p")),
                                  SolidCore.Solidity.Source.Stmt.exprStmt
                                    (SolidCore.Solidity.Source.Expr.assignment
                                      (some (SolidCore.Solidity.Source.BinaryOp.add))
                                      (some (SolidCore.Solidity.Source.ValueCleanup.uint 256))
                                      (SolidCore.Solidity.Source.Expr.storageRead
                                        (SolidCore.Solidity.Source.StorageReadMode.header)
                                        "totalInvested"
                                        [])
                                      (SolidCore.Solidity.Source.Expr.var "i"))]],
                    dispatchId? := none },
                  { name := "__internal_harvestStrategy()#[]",
                    selector? := none,
                    payable := false,
                    params := [],
                    paramAbiCleanups := [],
                    returns := [],
                    body := SolidCore.Solidity.Source.Stmt.block
                              [SolidCore.Solidity.Source.Stmt.block
                                 [SolidCore.Solidity.Source.Stmt.varDecl
                                    (SolidCore.Solidity.Source.Ty.uint256)
                                    "_sol_hoist_0"
                                    none,
                                  SolidCore.Solidity.Source.Stmt.tryExternalCall
                                    (SolidCore.Solidity.Shared.Call.ExternalCallKind.call)
                                    (SolidCore.Solidity.Source.Expr.word
                                      334612527377952815220395571937444266832329338736)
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
                                  SolidCore.Solidity.Source.Stmt.varDecl
                                    (SolidCore.Solidity.Source.Ty.uint256)
                                    "p"
                                    (some (SolidCore.Solidity.Source.Expr.castOp
                                       (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                       256
                                       (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0"))),
                                  SolidCore.Solidity.Source.Stmt.assign
                                    (SolidCore.Solidity.Source.LValue.storage "lastProfit")
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "p")),
                                  SolidCore.Solidity.Source.Stmt.exprStmt
                                    (SolidCore.Solidity.Source.Expr.assignment
                                      (some (SolidCore.Solidity.Source.BinaryOp.add))
                                      (some (SolidCore.Solidity.Source.ValueCleanup.uint 256))
                                      (SolidCore.Solidity.Source.Expr.storageRead
                                        (SolidCore.Solidity.Source.StorageReadMode.header)
                                        "totalProfit"
                                        [])
                                      (SolidCore.Solidity.Source.Expr.var "p"))]],
                    dispatchId? := none },
                  { name := "__internal_tendStrategy()#[]",
                    selector? := none,
                    payable := false,
                    params := [],
                    paramAbiCleanups := [],
                    returns := [{ name := "invested",
                                  ty := SolidCore.Solidity.Source.Ty.uint256,
                                  isStorageRef := false }],
                    body := SolidCore.Solidity.Source.Stmt.block
                              [SolidCore.Solidity.Source.Stmt.skip,
                               SolidCore.Solidity.Source.Stmt.block
                                 [SolidCore.Solidity.Source.Stmt.varDecl
                                    (SolidCore.Solidity.Source.Ty.uint256)
                                    "_sol_hoist_0"
                                    none,
                                  SolidCore.Solidity.Source.Stmt.tryExternalCall
                                    (SolidCore.Solidity.Shared.Call.ExternalCallKind.call)
                                    (SolidCore.Solidity.Source.Expr.word
                                      334612527377952815220395571937444266832329338736)
                                    (SolidCore.Solidity.Source.Expr.encode
                                      (SolidCore.Solidity.Source.EncodeKind.withSelector)
                                      (some (SolidCore.Solidity.Source.Expr.word 1141074083))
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
                                    (SolidCore.Solidity.Source.LValue.var "invested")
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
                                        "totalInvested"
                                        [])
                                      (SolidCore.Solidity.Source.Expr.var "invested"))]],
                    dispatchId? := none },
                  { name := "__internal_harvestAndTend()#[]",
                    selector? := none,
                    payable := false,
                    params := [],
                    paramAbiCleanups := [],
                    returns := [],
                    body := SolidCore.Solidity.Source.Stmt.block
                              [SolidCore.Solidity.Source.Stmt.block
                                 [SolidCore.Solidity.Source.Stmt.varDecl
                                    (SolidCore.Solidity.Source.Ty.uint256)
                                    "p"
                                    none,
                                  SolidCore.Solidity.Source.Stmt.varDecl
                                    (SolidCore.Solidity.Source.Ty.uint256)
                                    "i"
                                    none,
                                  SolidCore.Solidity.Source.Stmt.varDecl
                                    (SolidCore.Solidity.Source.Ty.uint256)
                                    "_sol_hoist_0"
                                    none,
                                  SolidCore.Solidity.Source.Stmt.tryExternalCall
                                    (SolidCore.Solidity.Shared.Call.ExternalCallKind.call)
                                    (SolidCore.Solidity.Source.Expr.word
                                      334612527377952815220395571937444266832329338736)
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
                                    (SolidCore.Solidity.Source.LValue.var "p")
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                  SolidCore.Solidity.Source.Stmt.varDecl
                                    (SolidCore.Solidity.Source.Ty.uint256)
                                    "_sol_hoist_0"
                                    none,
                                  SolidCore.Solidity.Source.Stmt.tryExternalCall
                                    (SolidCore.Solidity.Shared.Call.ExternalCallKind.call)
                                    (SolidCore.Solidity.Source.Expr.word
                                      334612527377952815220395571937444266832329338736)
                                    (SolidCore.Solidity.Source.Expr.encode
                                      (SolidCore.Solidity.Source.EncodeKind.withSelector)
                                      (some (SolidCore.Solidity.Source.Expr.word 1141074083))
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
                                    (SolidCore.Solidity.Source.LValue.var "i")
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                  SolidCore.Solidity.Source.Stmt.assign
                                    (SolidCore.Solidity.Source.LValue.storage "lastProfit")
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "p")),
                                  SolidCore.Solidity.Source.Stmt.exprStmt
                                    (SolidCore.Solidity.Source.Expr.assignment
                                      (some (SolidCore.Solidity.Source.BinaryOp.add))
                                      (some (SolidCore.Solidity.Source.ValueCleanup.uint 256))
                                      (SolidCore.Solidity.Source.Expr.storageRead
                                        (SolidCore.Solidity.Source.StorageReadMode.header)
                                        "totalProfit"
                                        [])
                                      (SolidCore.Solidity.Source.Expr.var "p")),
                                  SolidCore.Solidity.Source.Stmt.exprStmt
                                    (SolidCore.Solidity.Source.Expr.assignment
                                      (some (SolidCore.Solidity.Source.BinaryOp.add))
                                      (some (SolidCore.Solidity.Source.ValueCleanup.uint 256))
                                      (SolidCore.Solidity.Source.Expr.storageRead
                                        (SolidCore.Solidity.Source.StorageReadMode.header)
                                        "totalInvested"
                                        [])
                                      (SolidCore.Solidity.Source.Expr.var "i"))]],
                    dispatchId? := none }] }

/-- SolidCore's checked core of `Harvester`, and whether its constructor leaves no storage and no
logs, when `Harvester` type checks. -/
def shape? : Option (Contract × Bool) :=
  match contract? with
  | .ok c => some (c.core, Wide.deployedAt fuel c [])
  | .error _ => none

-- `shape_eq : shape? = some (coreLit, true)`: `Harvester` type checks, its core is `coreLit` and
-- its constructor leaves no storage, by the kernel's conversion check on the copy of `shape?` that
-- reads the selectors from their table.
kernel_rfl shape_eq shape? (some (coreLit, true)) using selector_eq

/-- `Harvester` type checks. -/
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

/-- info: 'SolarTV.Export.c3_keeper.Harvester.SourceCheck.selector_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selector_eq

/-- info: 'SolarTV.Export.c3_keeper.Harvester.SourceCheck.shape_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shape_eq

/-- info: 'SolarTV.Export.c3_keeper.Harvester.SourceCheck.deployed_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deployed_of

end SolarTV.Export.c3_keeper.Harvester.SourceCheck
