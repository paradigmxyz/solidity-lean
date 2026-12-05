import SolidCore.Refinement.Generic.TraceCreate

/-!
# The Factory fixture's bytes

An end-to-end creation fixture: `Factory.make(bytes32 salt)` returns
`address(new Child{salt: salt}())`, compiled by solar at 6cd28f94e.

The fixtures' source (the second one, `Factory2.sol`, takes a `uint256` salt):

    // SPDX-License-Identifier: MIT
    pragma solidity ^0.8.0;
    contract Child {
        function seven() external pure returns (uint256) { return 7; }
    }
    contract Factory {
        function make(bytes32 salt) external returns (address) {
            return address(new Child{salt: salt}());
        }
    }

In `Factory2.sol`, `make` is `function make(uint256 s) external returns (address) { return
address(new Child{salt: bytes32(s)}()); }`; `Child` is the same.

* `childInit`: Child's creation bytecode, the init code `make`'s CREATE2 sends.
* `factoryRuntime`: Factory's runtime bytecode. Its program is the first 70 bytes; the rest is
  Child's init code, carried as data that CODECOPY reads (`factoryRuntime_data`).

Source side: make's core body is `returnValues [contractCreate "Child" (encode plain none [] [] [])
(word 0) (some (var "salt")) true]`, the shape `TraceCreate.eval_createStmt` covers (checked by
evaluating the importer's output on the fixture).
-/

namespace SolidCore.Refinement.Solar.AssembleTraceCreateFactory

/-- Child's creation bytecode (48 bytes). -/
def childInit : List Nat := [0x34, 0x60, 0x0d, 0x57, 0x60, 0x1f, 0x80, 0x60, 0x11, 0x5f, 0x39, 0x5f, 0xf3, 0x5b, 0x5f, 0x5f, 0xfd, 0x34, 0x60, 0x1b, 0x57, 0x5f, 0x35, 0x60, 0xe0, 0x1c, 0x80, 0x63, 0x78, 0x71, 0x0d, 0x37, 0x03, 0x60, 0x1b, 0x57, 0x60, 0x07, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3, 0x5b, 0x5f, 0x5f, 0xfd]

/-- Factory's runtime bytecode (118 bytes). -/
def factoryRuntime : List Nat := [0x34, 0x60, 0x3a, 0x57, 0x5f, 0x35, 0x60, 0xe0, 0x1c, 0x80, 0x63, 0xaf, 0xdc, 0xd8, 0x52, 0x03, 0x60, 0x3a, 0x57, 0x60, 0x80, 0x60, 0x40, 0x52, 0x60, 0x24, 0x36, 0x10, 0x60, 0x3a, 0x57, 0x60, 0x80, 0x60, 0x30, 0x60, 0x46, 0x82, 0x39, 0x60, 0x04, 0x35, 0x60, 0x30, 0x82, 0x5f, 0xf5, 0x80, 0x15, 0x60, 0x3e, 0x57, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3, 0x5b, 0x5f, 0x5f, 0xfd, 0x5b, 0x3d, 0x5f, 0x5f, 0x3e, 0x3d, 0x5f, 0xfd, 0x34, 0x60, 0x0d, 0x57, 0x60, 0x1f, 0x80, 0x60, 0x11, 0x5f, 0x39, 0x5f, 0xf3, 0x5b, 0x5f, 0x5f, 0xfd, 0x34, 0x60, 0x1b, 0x57, 0x5f, 0x35, 0x60, 0xe0, 0x1c, 0x80, 0x63, 0x78, 0x71, 0x0d, 0x37, 0x03, 0x60, 0x1b, 0x57, 0x60, 0x07, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3, 0x5b, 0x5f, 0x5f, 0xfd]

/-- The end of Factory's program: the walk's end E for the bytes edge. -/
def programEnd : Nat := 70

theorem childInit_length : childInit.length = 48 := by decide

theorem factoryRuntime_length : factoryRuntime.length = 118 := by decide

/-- **Factory carries Child's init code as data** after its program. -/
theorem factoryRuntime_data : factoryRuntime.drop programEnd = childInit := by decide

/-- Every byte is a byte. -/
theorem childInit_bytes : ∀ x ∈ childInit, x < 256 := by decide

/-! ## make's return statement under a strategy -/

open SolidCore.Solidity.Source SolidCore.Refinement EvmCompiler.Simulation in
/-- make's return statement in core, as type checking lowers the importer's source: `return address(new Child{salt: salt}())`, with the conversion to
`address` dropped. -/
def makeReturn : SolidCore.Solidity.Source.Stmt :=
  .returnValues [.contractCreate "Child" (.encode .plain none [] [] []) (.word 0) (some (.var "salt")) true]

open SolidCore.Solidity.Source in
/-- The literal value 0 evaluates to the word 0, changing nothing. -/
theorem eval_word_zero (ctx : Context) (rt : Runtime) :
    ∀ m, Expr.orderFuel (.word 0) < m → Expr.evalFuel m ctx rt (.word 0) = .done (.ok (.word 0, rt)) := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp [Expr.orderFuel] at hm; omega⟩
  rw [Expr.evalFuel]
  rfl

open SolidCore.Solidity.Source SolidCore.Refinement SolidCore.Refinement.TraceCreate EvmCompiler.Simulation in
/-- **make under a strategy.** With the local `salt` holding the `bytes32` word `salt`, make's return
statement sends one CREATE2 of Child with value 0 and that salt from the sent world, answered by the
strategy, and ends as `createResult` of the answer: the created address when nonzero, else a revert
(`foldAns_createResult_noChild`, `_failed`, `_succeeded`). -/
theorem make_folds (σ : Trace.Strategy) (h : List Interaction.Exchange) (f : Nat)
    (tbl : FunctionTable) (ctx : Context) (rt : Runtime) {salt : Word} (hsl : salt < wordSize)
    (hsalt : ∀ m, Expr.orderFuel (.var "salt") < m →
      Expr.evalFuel m ctx rt (.var "salt") = .done (.ok (.fixedBytes 32 salt, rt))) :
    foldAns (Trace.ansOf σ) h (Stmt.eval (f + 1) tbl ctx rt makeReturn) =
      foldAns (Trace.ansOf σ)
        (h ++ [⟨.external (snapshotWorld ctx rt.state)
            (.create (buildCreateRequest ctx "Child" [] 0 (some salt))),
          (σ (Trace.histOf h) (Trace.TReq.ofCreate (buildCreateRequest ctx "Child" [] 0 (some salt)))
            (snapshotWorld ctx rt.state)).toCreateResponse (snapshotWorld ctx rt.state)⟩])
        (createResult ctx rt "Child" 0 (some salt)
          ((σ (Trace.histOf h) (Trace.TReq.ofCreate (buildCreateRequest ctx "Child" [] 0 (some salt)))
            (snapshotWorld ctx rt.state)).toCreateResponse (snapshotWorld ctx rt.state))) :=
  foldAns_createStmt σ h f tbl ctx rt "Child" (.word 0) (some (.var "salt")) true
    (by decide) (eval_word_zero ctx rt) ⟨hsl, hsalt⟩

open SolidCore.Refinement.TraceCreate in
/-- make's body as type checking lowers the fixture (checked by evaluating the
importer's output, not by the kernel; see `AssembleTraceCreateSource` for the kernel-checked form) is the stopgap's one shape. -/
theorem make_shape :
    createFnShape? (.block [.skip, .skip, .block [makeReturn]]) = some ("Child", "salt", true) := rfl

/-! ## The fixture with a word salt (`Factory2.sol`)

`make(uint256 s)` returns `address(new Child{salt: bytes32(s)}())`, so that the word-parameter
call lemmas apply. Child's init code is unchanged; Factory's runtime differs from the
first fixture's only in the selector (bytes 11 to 14: 0x5165 17ab). -/

/-- Factory's runtime bytecode for the word-salt fixture (118 bytes, solar 6cd28f94e). -/
def factoryRuntime2 : List Nat := [0x34, 0x60, 0x3a, 0x57, 0x5f, 0x35, 0x60, 0xe0, 0x1c, 0x80, 0x63, 0x51, 0x65, 0x17, 0xab, 0x03, 0x60, 0x3a, 0x57, 0x60, 0x80, 0x60, 0x40, 0x52, 0x60, 0x24, 0x36, 0x10, 0x60, 0x3a, 0x57, 0x60, 0x80, 0x60, 0x30, 0x60, 0x46, 0x82, 0x39, 0x60, 0x04, 0x35, 0x60, 0x30, 0x82, 0x5f, 0xf5, 0x80, 0x15, 0x60, 0x3e, 0x57, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3, 0x5b, 0x5f, 0x5f, 0xfd, 0x5b, 0x3d, 0x5f, 0x5f, 0x3e, 0x3d, 0x5f, 0xfd, 0x34, 0x60, 0x0d, 0x57, 0x60, 0x1f, 0x80, 0x60, 0x11, 0x5f, 0x39, 0x5f, 0xf3, 0x5b, 0x5f, 0x5f, 0xfd, 0x34, 0x60, 0x1b, 0x57, 0x5f, 0x35, 0x60, 0xe0, 0x1c, 0x80, 0x63, 0x78, 0x71, 0x0d, 0x37, 0x03, 0x60, 0x1b, 0x57, 0x60, 0x07, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3, 0x5b, 0x5f, 0x5f, 0xfd]

theorem factoryRuntime2_length : factoryRuntime2.length = 118 := by decide

/-- It carries Child's init code as data from byte 70, as the first fixture does. -/
theorem factoryRuntime2_data : factoryRuntime2.drop programEnd = childInit := by decide

open SolidCore.Refinement.TraceCreate in
/-- make's body as type checking lowers the word-salt fixture (checked by evaluation;
`AssembleTraceCreateSource.make_fn` is the kernel-checked form) is the stopgap's second shape. -/
theorem make2_shape :
    createFnShape2? (createFnBody2 "Child" "s" true) = some ("Child", "s", true) := by
  simp [createFnShape2?, createFnBody2]

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateFactory.factoryRuntime_data' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms factoryRuntime_data

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateFactory.make_folds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms make_folds

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateFactory.make_shape' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms make_shape

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateFactory.factoryRuntime2_data' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms factoryRuntime2_data

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCreateFactory.make2_shape' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms make2_shape

end SolidCore.Refinement.Solar.AssembleTraceCreateFactory
