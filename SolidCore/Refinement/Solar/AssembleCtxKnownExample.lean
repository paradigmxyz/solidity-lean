import SolidCore.Refinement.Solar.AssembleCtxKnown

/-!
# The checker with contexts and known constants: an accepted twin, refusing controls and mutants

`prog` is the final EVM IR solar exports (-Ogas, osaka) for a contract whose internal function (block
3: two words hashed into a mapping slot, the slot's byte read and replaced) is called twice: from
block 2, and from block 4 with a word of the first call's result still under the frame. `checkK`
sends the callee's dynamic return to both return labels, so the second return also reaches the first
call's return site one word higher, and that site calls the function again: no static `maxs` bound
the cycle (solar's `asm_cert.infer` reports the cycle bb3 -> bb4 -> bb3). `cx` and `kn` are
`asm_ctxl.infer_ctx_known`'s certificate (untrusted data): the callee has one context per call site,
each knowing its return label as the label its caller pushed.

* `check_ok`: `checkXK` accepts the exact bytecode (the accepted twin).
* `progC` returns to its label plus zero (a computed return target) and `progL` to a word loaded from
  memory: `checkXK` refuses every context of their callee (`computed_refused`, `loaded_refused`, from
  `exits` alone), and so their exact bytecode with the twin's contexts (`computed_fails`,
  `loaded_fails`). solar's inference refuses both with its named reason.
* `joined_fails`: the certificate an inference that joins the two call sites' labels would give (one
  context of the callee, returning to both labels) is refused.
* `checkXJ`, a mutant checker whose dynamic jumps go to every label of the layout as well as the ones
  the word may name, rejects the accepted twin (`mutant_caught`): the twin bites on a checker that
  joins labels.
* `forward_of_checkXK_nonvacuous` and `stage_of_checkXK_gas_nonvacuous` instantiate every hypothesis of
  the headline theorems with concrete values: this program, its bytecode and certificate, an oracle
  with EthLib's caller and hash, a call with value (which reverts in two blocks) and the gas bound.
-/

namespace SolidCore.Refinement.Solar.AssembleCtxKnownExample

open SolidCore.Refinement.Solar SolidCore.Refinement.Solar.AssembleLoop
open SolidCore.Refinement.Solar.AssembleCtx SolidCore.Refinement.Solar.AssembleCtxKnown
open SolidCore.Refinement.Final
open SolidCore.Refinement.Solar.Assemble SolarTV.Assembly

def prog : Assemble.Program :=
  { blocks := [
    -- bb0
    [.effect .callvalue 0,
     .jumpi 1,
     .op (.stack (.push 0)),
     .effect .calldataload 1,
     .op (.stack (.push 224)),
     .op (.stack .shr),
     .op (.stack (.dup 0)),
     .op (.stack (.push 0x3cef7098)),
     .op (.stack .eq),
     .jumpi 2,
     .op (.stack (.dup 0)),
     .op (.stack (.push 0xf72d0b3b)),
     .op (.stack .eq),
     .jumpi 6,
     .jump 1],
    -- bb4
    [.op (.stack (.push 0)),
     .op (.stack (.push 0)),
     .revert],
    -- bb5
    [.op (.stack (.push 100)),
     .op (.stack .calldatasize),
     .op (.stack .lt),
     .op (.stack (.push 255)),
     .op (.stack (.push 4)),
     .effect .calldataload 1,
     .op (.stack .gt),
     .op (.stack .or),
     .op (.stack (.push 255)),
     .op (.stack (.push 36)),
     .effect .calldataload 1,
     .op (.stack .gt),
     .op (.stack .or),
     .op (.stack (.push 255)),
     .op (.stack (.push 68)),
     .effect .calldataload 1,
     .op (.stack .gt),
     .op (.stack .or),
     .jumpi 1,
     .op (.stack (.push 4)),
     .effect .calldataload 1,
     .op (.stack (.push 36)),
     .effect .calldataload 1,
     .op (.stack (.dup 1)),
     .op (.stack (.push 0)),
     .pushLabel 4,
     .jump 3],
    -- bb13
    [.op (.stack (.swap 1)),
     .op (.stack (.push 0)),
     .op .store,
     .op (.stack (.push 32)),
     .op .store,
     .op (.stack (.push 64)),
     .op (.stack (.push 0)),
     .effect .keccak256 2,
     .op (.stack (.dup 0)),
     .effect .sload 1,
     .op (.stack (.push 255)),
     .op (.stack .and),
     .op (.stack (.swap 2)),
     .op (.stack (.swap 0)),
     .effect .sstore 2,
     .jumpDyn],
    -- bb7
    [.op (.stack (.push 68)),
     .effect .calldataload 1,
     .op (.stack (.dup 2)),
     .op (.stack (.push 1)),
     .pushLabel 5,
     .jump 3],
    -- bb8
    [.op (.stack (.swap 0)),
     .op (.stack (.push 0)),
     .op .store,
     .op (.stack (.push 32)),
     .op .store,
     .op (.stack (.push 64)),
     .op (.stack (.push 0)),
     .ret],
    -- bb10
    [.op (.stack (.push 36)),
     .op (.stack .calldatasize),
     .op (.stack .lt),
     .op (.stack (.push 255)),
     .op (.stack (.push 4)),
     .effect .calldataload 1,
     .op (.stack .gt),
     .op (.stack .or),
     .jumpi 1,
     .op (.stack (.push 4)),
     .effect .calldataload 1,
     .op (.stack (.push 0)),
     .op .store,
     .op (.stack (.push 0)),
     .op (.stack (.push 32)),
     .op .store,
     .op (.stack (.push 64)),
     .op (.stack (.push 0)),
     .effect .keccak256 2,
     .effect .sload 1,
     .op (.stack (.push 255)),
     .op (.stack .and),
     .op (.stack (.push 1)),
     .op (.stack (.push 32)),
     .op .store,
     .op (.stack (.push 64)),
     .op (.stack (.push 0)),
     .effect .keccak256 2,
     .effect .sload 1,
     .op (.stack (.push 255)),
     .op (.stack .and),
     .op (.stack (.swap 0)),
     .op (.stack (.push 0)),
     .op .store,
     .op (.stack (.push 32)),
     .op .store,
     .op (.stack (.push 64)),
     .op (.stack (.push 0)),
     .ret]] }

def code : ByteArray :=
  ⟨#[0x34, 0x60, 0x1d, 0x57, 0x5f, 0x35, 0x60, 0xe0, 0x1c, 0x80, 0x63, 0x3c, 0xef, 0x70, 0x98, 0x14,
    0x60, 0x21, 0x57, 0x80, 0x63, 0xf7, 0x2d, 0x0b, 0x3b, 0x14, 0x60, 0x73, 0x57, 0x5b, 0x5f, 0x5f,
    0xfd, 0x5b, 0x60, 0x64, 0x36, 0x10, 0x60, 0xff, 0x60, 0x04, 0x35, 0x11, 0x17, 0x60, 0xff, 0x60,
    0x24, 0x35, 0x11, 0x17, 0x60, 0xff, 0x60, 0x44, 0x35, 0x11, 0x17, 0x60, 0x1d, 0x57, 0x60, 0x04,
    0x35, 0x60, 0x24, 0x35, 0x81, 0x5f, 0x60, 0x5c, 0x5b, 0x91, 0x5f, 0x52, 0x60, 0x20, 0x52, 0x60,
    0x40, 0x5f, 0x20, 0x80, 0x54, 0x60, 0xff, 0x16, 0x92, 0x90, 0x55, 0x56, 0x5b, 0x60, 0x44, 0x35,
    0x82, 0x60, 0x01, 0x60, 0x68, 0x60, 0x48, 0x56, 0x5b, 0x90, 0x5f, 0x52, 0x60, 0x20, 0x52, 0x60,
    0x40, 0x5f, 0xf3, 0x5b, 0x60, 0x24, 0x36, 0x10, 0x60, 0xff, 0x60, 0x04, 0x35, 0x11, 0x17, 0x60,
    0x1d, 0x57, 0x60, 0x04, 0x35, 0x5f, 0x52, 0x5f, 0x60, 0x20, 0x52, 0x60, 0x40, 0x5f, 0x20, 0x54,
    0x60, 0xff, 0x16, 0x60, 0x01, 0x60, 0x20, 0x52, 0x60, 0x40, 0x5f, 0x20, 0x54, 0x60, 0xff, 0x16,
    0x90, 0x5f, 0x52, 0x60, 0x20, 0x52, 0x60, 0x40, 0x5f, 0xf3]⟩

def cx : CtxCert :=
  { base :=
    { offsets := [0x0, 0x1d, 0x21, 0x48, 0x5c, 0x68, 0x73],
      needs := [], top := 64, turned := [],
      costs := [19, 4, 30, 17, 8, 9, 41],
      rets := [4, 5], env := true, reads := false, calls := false },
    ctxs := [
    [{ need := 0, max := 0, types := [], labs := [], succ := [(1, 0), (2, 0), (6, 0)], rets := [] }],
    [{ need := 0, max := 1, types := [], labs := [], succ := [], rets := [] }],
    [{ need := 1, max := 1, types := [some false], labs := [], succ := [(1, 0), (3, 0)], rets := [4] }],
    [{ need := 6, max := 6, types := [some true, some false, some false, some false, some false, some false], labs := [some [4]], succ := [(4, 0)], rets := [4] },
       { need := 7, max := 7, types := [some true, some false, some false, some false, some false, some false, some false], labs := [some [5]], succ := [(5, 0)], rets := [5] }],
    [{ need := 3, max := 3, types := [some false, some false, some false], labs := [], succ := [(3, 1)], rets := [5] }],
    [{ need := 4, max := 4, types := [some false, some false, some false, some false], labs := [], succ := [], rets := [] }],
    [{ need := 1, max := 1, types := [some false], labs := [], succ := [(1, 0)], rets := [] }]] }

def kn : List Known := [[], [], [], [], [], [], []]

/-- The accepted twin. -/
theorem check_ok : checkXK prog code cx kn = true := by decide +kernel

/-! ## A computed return target and a loaded one -/

/-- The callee returns to its return label plus zero. -/
def progC : Assemble.Program :=
  { blocks := [
    -- bb0
    [.effect .callvalue 0,
     .jumpi 1,
     .op (.stack (.push 0)),
     .effect .calldataload 1,
     .op (.stack (.push 224)),
     .op (.stack .shr),
     .op (.stack (.dup 0)),
     .op (.stack (.push 0x3cef7098)),
     .op (.stack .eq),
     .jumpi 2,
     .op (.stack (.dup 0)),
     .op (.stack (.push 0xf72d0b3b)),
     .op (.stack .eq),
     .jumpi 6,
     .jump 1],
    -- bb4
    [.op (.stack (.push 0)),
     .op (.stack (.push 0)),
     .revert],
    -- bb5
    [.op (.stack (.push 100)),
     .op (.stack .calldatasize),
     .op (.stack .lt),
     .op (.stack (.push 255)),
     .op (.stack (.push 4)),
     .effect .calldataload 1,
     .op (.stack .gt),
     .op (.stack .or),
     .op (.stack (.push 255)),
     .op (.stack (.push 36)),
     .effect .calldataload 1,
     .op (.stack .gt),
     .op (.stack .or),
     .op (.stack (.push 255)),
     .op (.stack (.push 68)),
     .effect .calldataload 1,
     .op (.stack .gt),
     .op (.stack .or),
     .jumpi 1,
     .op (.stack (.push 4)),
     .effect .calldataload 1,
     .op (.stack (.push 36)),
     .effect .calldataload 1,
     .op (.stack (.dup 1)),
     .op (.stack (.push 0)),
     .pushLabel 4,
     .jump 3],
    -- bb13
    [.op (.stack (.swap 1)),
     .op (.stack (.push 0)),
     .op .store,
     .op (.stack (.push 32)),
     .op .store,
     .op (.stack (.push 64)),
     .op (.stack (.push 0)),
     .effect .keccak256 2,
     .op (.stack (.dup 0)),
     .effect .sload 1,
     .op (.stack (.push 255)),
     .op (.stack .and),
     .op (.stack (.swap 2)),
     .op (.stack (.swap 0)),
     .effect .sstore 2,
     .op (.stack (.push 0)),
     .op (.stack .add),
     .jumpDyn],
    -- bb7
    [.op (.stack (.push 68)),
     .effect .calldataload 1,
     .op (.stack (.dup 2)),
     .op (.stack (.push 1)),
     .pushLabel 5,
     .jump 3],
    -- bb8
    [.op (.stack (.swap 0)),
     .op (.stack (.push 0)),
     .op .store,
     .op (.stack (.push 32)),
     .op .store,
     .op (.stack (.push 64)),
     .op (.stack (.push 0)),
     .ret],
    -- bb10
    [.op (.stack (.push 36)),
     .op (.stack .calldatasize),
     .op (.stack .lt),
     .op (.stack (.push 255)),
     .op (.stack (.push 4)),
     .effect .calldataload 1,
     .op (.stack .gt),
     .op (.stack .or),
     .jumpi 1,
     .op (.stack (.push 4)),
     .effect .calldataload 1,
     .op (.stack (.push 0)),
     .op .store,
     .op (.stack (.push 0)),
     .op (.stack (.push 32)),
     .op .store,
     .op (.stack (.push 64)),
     .op (.stack (.push 0)),
     .effect .keccak256 2,
     .effect .sload 1,
     .op (.stack (.push 255)),
     .op (.stack .and),
     .op (.stack (.push 1)),
     .op (.stack (.push 32)),
     .op .store,
     .op (.stack (.push 64)),
     .op (.stack (.push 0)),
     .effect .keccak256 2,
     .effect .sload 1,
     .op (.stack (.push 255)),
     .op (.stack .and),
     .op (.stack (.swap 0)),
     .op (.stack (.push 0)),
     .op .store,
     .op (.stack (.push 32)),
     .op .store,
     .op (.stack (.push 64)),
     .op (.stack (.push 0)),
     .ret]] }

/-- The callee returns to the word at memory offset 0. -/
def progL : Assemble.Program :=
  { blocks := [
    -- bb0
    [.effect .callvalue 0,
     .jumpi 1,
     .op (.stack (.push 0)),
     .effect .calldataload 1,
     .op (.stack (.push 224)),
     .op (.stack .shr),
     .op (.stack (.dup 0)),
     .op (.stack (.push 0x3cef7098)),
     .op (.stack .eq),
     .jumpi 2,
     .op (.stack (.dup 0)),
     .op (.stack (.push 0xf72d0b3b)),
     .op (.stack .eq),
     .jumpi 6,
     .jump 1],
    -- bb4
    [.op (.stack (.push 0)),
     .op (.stack (.push 0)),
     .revert],
    -- bb5
    [.op (.stack (.push 100)),
     .op (.stack .calldatasize),
     .op (.stack .lt),
     .op (.stack (.push 255)),
     .op (.stack (.push 4)),
     .effect .calldataload 1,
     .op (.stack .gt),
     .op (.stack .or),
     .op (.stack (.push 255)),
     .op (.stack (.push 36)),
     .effect .calldataload 1,
     .op (.stack .gt),
     .op (.stack .or),
     .op (.stack (.push 255)),
     .op (.stack (.push 68)),
     .effect .calldataload 1,
     .op (.stack .gt),
     .op (.stack .or),
     .jumpi 1,
     .op (.stack (.push 4)),
     .effect .calldataload 1,
     .op (.stack (.push 36)),
     .effect .calldataload 1,
     .op (.stack (.dup 1)),
     .op (.stack (.push 0)),
     .pushLabel 4,
     .jump 3],
    -- bb13
    [.op (.stack (.swap 1)),
     .op (.stack (.push 0)),
     .op .store,
     .op (.stack (.push 32)),
     .op .store,
     .op (.stack (.push 64)),
     .op (.stack (.push 0)),
     .effect .keccak256 2,
     .op (.stack (.dup 0)),
     .effect .sload 1,
     .op (.stack (.push 255)),
     .op (.stack .and),
     .op (.stack (.swap 2)),
     .op (.stack (.swap 0)),
     .effect .sstore 2,
     .op (.stack .pop),
     .op (.stack (.push 0)),
     .op .load,
     .jumpDyn],
    -- bb7
    [.op (.stack (.push 68)),
     .effect .calldataload 1,
     .op (.stack (.dup 2)),
     .op (.stack (.push 1)),
     .pushLabel 5,
     .jump 3],
    -- bb8
    [.op (.stack (.swap 0)),
     .op (.stack (.push 0)),
     .op .store,
     .op (.stack (.push 32)),
     .op .store,
     .op (.stack (.push 64)),
     .op (.stack (.push 0)),
     .ret],
    -- bb10
    [.op (.stack (.push 36)),
     .op (.stack .calldatasize),
     .op (.stack .lt),
     .op (.stack (.push 255)),
     .op (.stack (.push 4)),
     .effect .calldataload 1,
     .op (.stack .gt),
     .op (.stack .or),
     .jumpi 1,
     .op (.stack (.push 4)),
     .effect .calldataload 1,
     .op (.stack (.push 0)),
     .op .store,
     .op (.stack (.push 0)),
     .op (.stack (.push 32)),
     .op .store,
     .op (.stack (.push 64)),
     .op (.stack (.push 0)),
     .effect .keccak256 2,
     .effect .sload 1,
     .op (.stack (.push 255)),
     .op (.stack .and),
     .op (.stack (.push 1)),
     .op (.stack (.push 32)),
     .op .store,
     .op (.stack (.push 64)),
     .op (.stack (.push 0)),
     .effect .keccak256 2,
     .effect .sload 1,
     .op (.stack (.push 255)),
     .op (.stack .and),
     .op (.stack (.swap 0)),
     .op (.stack (.push 0)),
     .op .store,
     .op (.stack (.push 32)),
     .op .store,
     .op (.stack (.push 64)),
     .op (.stack (.push 0)),
     .ret]] }

/-- `progC`'s bytecode: PUSH0 ADD before the callee's JUMP, the later offsets moved by two. -/
def codeC : ByteArray :=
  ⟨#[0x34, 0x60, 0x1d, 0x57, 0x5f, 0x35, 0x60, 0xe0, 0x1c, 0x80, 0x63, 0x3c, 0xef, 0x70, 0x98, 0x14,
    0x60, 0x21, 0x57, 0x80, 0x63, 0xf7, 0x2d, 0x0b, 0x3b, 0x14, 0x60, 0x75, 0x57, 0x5b, 0x5f, 0x5f,
    0xfd, 0x5b, 0x60, 0x64, 0x36, 0x10, 0x60, 0xff, 0x60, 0x04, 0x35, 0x11, 0x17, 0x60, 0xff, 0x60,
    0x24, 0x35, 0x11, 0x17, 0x60, 0xff, 0x60, 0x44, 0x35, 0x11, 0x17, 0x60, 0x1d, 0x57, 0x60, 0x04,
    0x35, 0x60, 0x24, 0x35, 0x81, 0x5f, 0x60, 0x5e, 0x5b, 0x91, 0x5f, 0x52, 0x60, 0x20, 0x52, 0x60,
    0x40, 0x5f, 0x20, 0x80, 0x54, 0x60, 0xff, 0x16, 0x92, 0x90, 0x55, 0x5f, 0x01, 0x56, 0x5b, 0x60,
    0x44, 0x35, 0x82, 0x60, 0x01, 0x60, 0x6a, 0x60, 0x48, 0x56, 0x5b, 0x90, 0x5f, 0x52, 0x60, 0x20,
    0x52, 0x60, 0x40, 0x5f, 0xf3, 0x5b, 0x60, 0x24, 0x36, 0x10, 0x60, 0xff, 0x60, 0x04, 0x35, 0x11,
    0x17, 0x60, 0x1d, 0x57, 0x60, 0x04, 0x35, 0x5f, 0x52, 0x5f, 0x60, 0x20, 0x52, 0x60, 0x40, 0x5f,
    0x20, 0x54, 0x60, 0xff, 0x16, 0x60, 0x01, 0x60, 0x20, 0x52, 0x60, 0x40, 0x5f, 0x20, 0x54, 0x60,
    0xff, 0x16, 0x90, 0x5f, 0x52, 0x60, 0x20, 0x52, 0x60, 0x40, 0x5f, 0xf3]⟩

/-- `progL`'s bytecode: POP PUSH0 MLOAD before the callee's JUMP, the later offsets moved by three. -/
def codeL : ByteArray :=
  ⟨#[0x34, 0x60, 0x1d, 0x57, 0x5f, 0x35, 0x60, 0xe0, 0x1c, 0x80, 0x63, 0x3c, 0xef, 0x70, 0x98, 0x14,
    0x60, 0x21, 0x57, 0x80, 0x63, 0xf7, 0x2d, 0x0b, 0x3b, 0x14, 0x60, 0x76, 0x57, 0x5b, 0x5f, 0x5f,
    0xfd, 0x5b, 0x60, 0x64, 0x36, 0x10, 0x60, 0xff, 0x60, 0x04, 0x35, 0x11, 0x17, 0x60, 0xff, 0x60,
    0x24, 0x35, 0x11, 0x17, 0x60, 0xff, 0x60, 0x44, 0x35, 0x11, 0x17, 0x60, 0x1d, 0x57, 0x60, 0x04,
    0x35, 0x60, 0x24, 0x35, 0x81, 0x5f, 0x60, 0x5f, 0x5b, 0x91, 0x5f, 0x52, 0x60, 0x20, 0x52, 0x60,
    0x40, 0x5f, 0x20, 0x80, 0x54, 0x60, 0xff, 0x16, 0x92, 0x90, 0x55, 0x50, 0x5f, 0x51, 0x56, 0x5b,
    0x60, 0x44, 0x35, 0x82, 0x60, 0x01, 0x60, 0x6b, 0x60, 0x48, 0x56, 0x5b, 0x90, 0x5f, 0x52, 0x60,
    0x20, 0x52, 0x60, 0x40, 0x5f, 0xf3, 0x5b, 0x60, 0x24, 0x36, 0x10, 0x60, 0xff, 0x60, 0x04, 0x35,
    0x11, 0x17, 0x60, 0x1d, 0x57, 0x60, 0x04, 0x35, 0x5f, 0x52, 0x5f, 0x60, 0x20, 0x52, 0x60, 0x40,
    0x5f, 0x20, 0x54, 0x60, 0xff, 0x16, 0x60, 0x01, 0x60, 0x20, 0x52, 0x60, 0x40, 0x5f, 0x20, 0x54,
    0x60, 0xff, 0x16, 0x90, 0x5f, 0x52, 0x60, 0x20, 0x52, 0x60, 0x40, 0x5f, 0xf3]⟩

/-- **A dynamic jump the checker cannot resolve to a pushed label is refused**, in every context. -/
theorem ctxOkK_of_exits_none {p : Assemble.Program} {cx : CtxCert} {kn : List Known} {b j : Nat}
    {instrs : List Assemble.Instr} (h : exits b (cx.at b j).labs instrs = none) :
    ctxOkK p cx kn b j instrs = false := by
  simp [ctxOkK, h, exitsOk]

theorem exits_computed (L : List Lab) : exits 3 L (progC.blocks[3]'(by decide)) = none := by
  simp [progC, exits, Assemble.stackNeed, pushesE, labAt]

theorem exits_loaded (L : List Lab) : exits 3 L (progL.blocks[3]'(by decide)) = none := by
  simp [progL, exits, Assemble.stackNeed, pushesE, labAt]

/-- Every context of `progC`'s callee is refused, whatever the certificate. -/
theorem computed_refused (cx : CtxCert) (kn : List Known) (j : Nat) :
    ctxOkK progC cx kn 3 j (progC.blocks[3]'(by decide)) = false :=
  ctxOkK_of_exits_none (exits_computed _)

/-- Every context of `progL`'s callee is refused, whatever the certificate. -/
theorem loaded_refused (cx : CtxCert) (kn : List Known) (j : Nat) :
    ctxOkK progL cx kn 3 j (progL.blocks[3]'(by decide)) = false :=
  ctxOkK_of_exits_none (exits_loaded _)

def cxC : CtxCert :=
  { base :=
    { offsets := [0x0, 0x1d, 0x21, 0x48, 0x5e, 0x6a, 0x75],
      needs := [], top := 64, turned := [],
      costs := [19, 4, 30, 17, 8, 9, 41],
      rets := [4, 5], env := true, reads := false, calls := false },
    ctxs := [
    [{ need := 0, max := 0, types := [], labs := [], succ := [(1, 0), (2, 0), (6, 0)], rets := [] }],
    [{ need := 0, max := 1, types := [], labs := [], succ := [], rets := [] }],
    [{ need := 1, max := 1, types := [some false], labs := [], succ := [(1, 0), (3, 0)], rets := [4] }],
    [{ need := 6, max := 6, types := [some true, some false, some false, some false, some false, some false], labs := [some [4]], succ := [(4, 0)], rets := [4] },
       { need := 7, max := 7, types := [some true, some false, some false, some false, some false, some false, some false], labs := [some [5]], succ := [(5, 0)], rets := [5] }],
    [{ need := 3, max := 3, types := [some false, some false, some false], labs := [], succ := [(3, 1)], rets := [5] }],
    [{ need := 4, max := 4, types := [some false, some false, some false, some false], labs := [], succ := [], rets := [] }],
    [{ need := 1, max := 1, types := [some false], labs := [], succ := [(1, 0)], rets := [] }]] }

def cxL : CtxCert :=
  { base :=
    { offsets := [0x0, 0x1d, 0x21, 0x48, 0x5f, 0x6b, 0x76],
      needs := [], top := 64, turned := [],
      costs := [19, 4, 30, 17, 8, 9, 41],
      rets := [4, 5], env := true, reads := false, calls := false },
    ctxs := [
    [{ need := 0, max := 0, types := [], labs := [], succ := [(1, 0), (2, 0), (6, 0)], rets := [] }],
    [{ need := 0, max := 1, types := [], labs := [], succ := [], rets := [] }],
    [{ need := 1, max := 1, types := [some false], labs := [], succ := [(1, 0), (3, 0)], rets := [4] }],
    [{ need := 6, max := 6, types := [some true, some false, some false, some false, some false, some false], labs := [some [4]], succ := [(4, 0)], rets := [4] },
       { need := 7, max := 7, types := [some true, some false, some false, some false, some false, some false, some false], labs := [some [5]], succ := [(5, 0)], rets := [5] }],
    [{ need := 3, max := 3, types := [some false, some false, some false], labs := [], succ := [(3, 1)], rets := [5] }],
    [{ need := 4, max := 4, types := [some false, some false, some false, some false], labs := [], succ := [], rets := [] }],
    [{ need := 1, max := 1, types := [some false], labs := [], succ := [(1, 0)], rets := [] }]] }

theorem computed_fails : checkXK progC codeC cxC kn = false := by decide +kernel

theorem loaded_fails : checkXK progL codeL cxL kn = false := by decide +kernel

/-! ## Joined labels -/

/-- The callee's two contexts joined: one context entered at six or seven words whose return label
may be either call site's. -/
def calleeJoined : List Ctx :=
  [{ need := 6, max := 7, types := [some true, some false, some false, some false, some false, some false],
     labs := [some [4, 5]], succ := [(4, 0), (5, 0)], rets := [4, 5] }]

/-- The second call site, entering the joined context. -/
def secondJoined : List Ctx :=
  [{ need := 3, max := 3, types := [some false, some false, some false], labs := [], succ := [(3, 0)],
     rets := [5] }]

def cxJoined : CtxCert := { cx with ctxs := (cx.ctxs.set 3 calleeJoined).set 4 secondJoined }

theorem joined_fails : checkXK prog code cxJoined kn = false := by decide +kernel

/-- Whether a block ends in a dynamic jump. -/
def endsDyn : List Assemble.Instr → Bool
  | [] => false
  | [.jumpDyn] => true
  | _ :: rest => endsDyn rest

/-- The mutant's exits: a dynamic jump also goes to every label of the layout (`cx.base.rets`), as
a checker that joins return labels sends it. -/
def exitsJoin (R : List Nat) (b : Nat) (L : List Lab) (instrs : List Assemble.Instr) :
    Option (List (Nat × List Lab)) :=
  (exits b L instrs).map fun E => if endsDyn instrs then E ++ R.map fun t => (t, L.tail) else E

/-- The mutant checker: `checkXK` with `exitsJoin`. -/
def checkXJ (p : Assemble.Program) (code : ByteArray) (cx : CtxCert) (kn : List Known) : Bool :=
  (walk (bytesOf code) cx.base.offset 0 (lower p cx.base)).isSome && labelsValid p cx.base code &&
    decide (cx.base.top % 32 = 0) && decide (cx.base.top ≤ 2 ^ 32) && decide (code.size < 2 ^ 32) &&
    decide (0 < cx.count 0) && decide ((cx.at 0 0).need = 0) && KLe [] (entryK kn 0) &&
    (List.range p.blocks.length).all fun b => (List.range (cx.count b)).all fun j =>
      blockCtxOkK p (certAt cx (p.blocks.length + 1) b j) (maxsAt cx (p.blocks.length + 1) b j) kn b
          (p.blocks.getD b []) &&
        exitsOk p.blocks.length cx b j (exitsJoin cx.base.rets b (cx.at b j).labs (p.blocks.getD b [])) &&
        labsCover (cx.at b j).types (cx.at b j).labs (cx.at b j).rets

/-- The mutant rejects the accepted twin: the controls catch a checker that joins labels. -/
theorem mutant_caught : checkXJ prog code cx kn = false := by decide +kernel

/-! ## Non-vacuity of the headline theorems -/

/-- An oracle with EthLib's caller and hash. -/
def oracle : SolarTV.Machine.Oracle :=
  Assemble.ethOracle
    { env := fun _ _ _ => 0, result := fun _ => 0, storageAfter := fun _ _ => 0,
      transientAfter := fun _ _ => 0, keccak := fun _ => 0, caller := 0 }

/-- A call with value: the dispatcher reverts it in two blocks. -/
def call : SolarTV.Call := { calldata := ByteArray.empty, callvalue := 1, storage := [] }

theorem ends : (SolarTV.Machine.iterate (SolarTV.EVM.Program.block oracle call prog) 2
    (0, [], SolarTV.Machine.State.initial call)).isSome = true := by decide +kernel

def result : SolarTV.Machine.Halt × SolarTV.Machine.State :=
  (SolarTV.Machine.iterate (SolarTV.EVM.Program.block oracle call prog) 2
    (0, [], SolarTV.Machine.State.initial call)).get ends

theorem hit : SolarTV.Machine.iterate (SolarTV.EVM.Program.block oracle call prog) 2
    (0, [], SolarTV.Machine.State.initial call) = some result :=
  (Option.some_get ends).symm

theorem run_two : SolarTV.EVM.Program.layer.run oracle prog call 2 = some result := hit

theorem reads_off : ¬ (cx.base.reads = true) := by decide

/-- `forward_of_checkXK` with every hypothesis instantiated. -/
theorem forward_of_checkXK_nonvacuous :
    Final.Target.runWith (gasBoundL cx.base 2) code call =
      some (SolarTV.Machine.observe call result.2 result.1) :=
  forward_of_checkXK check_ok oracle (fun _ => Assemble.ethOracle_ok _) (fun h => absurd h reads_off)
    call 2 result hit (Nat.le_refl _)

/-- `stage_of_checkXK_gas` with every hypothesis instantiated. -/
theorem stage_of_checkXK_gas_nonvacuous :
    Final.Target.runWith (gasBoundL cx.base 2) code call =
      some (SolarTV.Machine.observe call result.2 result.1) :=
  stage_of_checkXK_gas check_ok oracle (fun _ => Assemble.ethOracle_ok _) (fun h => absurd h reads_off)
    call 2 ⟨result, hit⟩ (Nat.le_refl _) _ (by
      change (SolarTV.EVM.Program.layer.result oracle prog call).map _ = _
      rw [SolarTV.EVM.Program.layer.result_of_ends ⟨2, run_two⟩]
      rfl)

/-- `ctxOkK_of_exits_none` with every hypothesis instantiated. -/
theorem ctxOkK_of_exits_none_nonvacuous :
    ctxOkK progC cxC kn 3 0 (progC.blocks[3]'(by decide)) = false :=
  ctxOkK_of_exits_none (exits_computed _)

/-- info: 'SolidCore.Refinement.Solar.AssembleCtxKnownExample.forward_of_checkXK_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forward_of_checkXK_nonvacuous

/-- info: 'SolidCore.Refinement.Solar.AssembleCtxKnownExample.stage_of_checkXK_gas_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stage_of_checkXK_gas_nonvacuous

end SolidCore.Refinement.Solar.AssembleCtxKnownExample
