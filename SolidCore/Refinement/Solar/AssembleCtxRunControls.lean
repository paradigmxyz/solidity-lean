import SolidCore.Refinement.Solar.AssembleCtxExample
import SolidCore.Refinement.Solar.AssembleCtxGas

/-!
# The checker with contexts on the execution route: refusing controls, mutants, non-vacuity

`AssembleCtxExample.prog` calls its internal function (block 3) from two stack heights and returns
with a dynamic jump to the label its caller pushed; `checkX` accepts it with one context per call
site (`twin_ok`). Here are its twins and the controls the execution route (`runContexts`) rests on.

* `progC` returns to its label plus zero (a computed return target) and `progL` to its label
  stored to memory and loaded back. `exits` cannot name either word, so every context of their
  callee is refused whatever the certificate (`computed_refused`, `loaded_refused`), and so is
  every certificate of the whole program on every bytecode (`computed_never`, `loaded_never`),
  the exact bytecode with the twin's contexts included (`computed_fails`, `loaded_fails`). The
  typing of the label word refuses them too (a sum and a loaded word are data).
* `checkXF`, a mutant checker that reads a label through `+ 0` and through a memory round trip
  (it checks each block with those instructions folded away), accepts both twins
  (`computed_folded`, `loaded_folded`): the refusals above are what tells the two checkers apart,
  and the twins' layouts and contexts are otherwise right.
* `joined_fails`: the certificate an inference that joins the two call sites would give (one
  context of the callee, returning to both labels) is refused.
* `checkXJ`, a mutant checker whose dynamic jumps also go to every label of the layout, rejects the
  accepted twin (`mutant_caught`): the twin bites on a checker that joins labels.
* `withinRun_of_checkX_nonvacuous` instantiates `withinRun_of_checkX` on a concrete call whose run
  of the exact bytecode ends (by `AssembleCtxGas.forward_of_checkXL`, at a gas below `2 ^ 256`)
  with a success, and reads the program's run off it: the per-run theorem's premise that the
  bytecode's run ends is met, so it is not vacuous.

The gates fail when they test nothing: `hasJumpDyn` and `twoCtxs` are false on a program without a
dynamic jump and on the joined certificate.
-/

namespace SolidCore.Refinement.Solar.AssembleCtxRunControls

open SolidCore.Refinement SolidCore.Refinement.Solar SolidCore.Refinement.Solar.AssembleLoop
open SolidCore.Refinement.Solar.Assemble SolidCore.Refinement.Solar.AssembleCut
open SolidCore.Refinement.Solar.AssembleCtx SolarTV.Assembly

/-! ## The accepted twin -/

/-- `AssembleCtxExample.prog`, accepted on its bytecode with one context per call site. -/
theorem twin_ok : checkX AssembleCtxExample.prog AssembleCtxExample.code AssembleCtxExample.cx = true :=
  AssembleCtxExample.check_ok

/-! ## A computed return target and a loaded one -/

/-- The callee returns to its return label plus zero. -/
def progC : Assemble.Program :=
  { blocks := [
      [.op (.stack (.push 5)), .pushLabel 1, .op (.stack (.push 7)), .jump 3],
      [.pushLabel 2, .op (.stack (.push 8)), .jump 3],
      [.op (.stack .add), .op (.stack .add), .op (.stack (.push 0)), .op .store,
        .op (.stack (.push 32)), .op (.stack (.push 0)), .ret],
      [.op (.stack (.push 1)), .op (.stack .add), .op (.stack (.swap 0)),
        .op (.stack (.push 0)), .op (.stack .add), .jumpDyn]] }

/-- The callee stores its return label at offset zero and returns to the word it loads back. -/
def progL : Assemble.Program :=
  { blocks := [
      [.op (.stack (.push 5)), .pushLabel 1, .op (.stack (.push 7)), .jump 3],
      [.pushLabel 2, .op (.stack (.push 8)), .jump 3],
      [.op (.stack .add), .op (.stack .add), .op (.stack (.push 0)), .op .store,
        .op (.stack (.push 32)), .op (.stack (.push 0)), .ret],
      [.op (.stack (.push 1)), .op (.stack .add), .op (.stack (.swap 0)),
        .op (.stack (.push 0)), .op .store, .op (.stack (.push 0)), .op .load, .jumpDyn]] }

/-- `progC`'s bytecode: PUSH0 ADD before the callee's JUMP. -/
def codeC : ByteArray :=
  ⟨#[0x60, 0x05, 0x60, 0x09, 0x60, 0x07, 0x60, 0x1a, 0x56, 0x5b, 0x60, 0x11, 0x60, 0x08, 0x60,
    0x1a, 0x56, 0x5b, 0x01, 0x01, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3, 0x5b, 0x60, 0x01, 0x01, 0x90,
    0x5f, 0x01, 0x56]⟩

/-- `progL`'s bytecode: PUSH0 MSTORE PUSH0 MLOAD before the callee's JUMP. -/
def codeL : ByteArray :=
  ⟨#[0x60, 0x05, 0x60, 0x09, 0x60, 0x07, 0x60, 0x1a, 0x56, 0x5b, 0x60, 0x11, 0x60, 0x08, 0x60,
    0x1a, 0x56, 0x5b, 0x01, 0x01, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3, 0x5b, 0x60, 0x01, 0x01, 0x90,
    0x5f, 0x52, 0x5f, 0x51, 0x56]⟩

/-- The twin's contexts, with the callee's budget grown by the two items it adds. -/
def cxC : CtxCert :=
  { AssembleCtxExample.cx with base := { AssembleCtxExample.base with costs := [5, 5, 7, 7] } }

/-- The twin's contexts, with the callee's budget grown by the four items it adds. -/
def cxL : CtxCert :=
  { AssembleCtxExample.cx with base := { AssembleCtxExample.base with costs := [5, 5, 7, 9] } }

/-- **A block whose exits the checker cannot read is refused**, in every context. -/
theorem ctxOk_of_exits_none {p : Assemble.Program} {cx : CtxCert} {b j : Nat}
    {instrs : List Assemble.Instr} (h : exits b (cx.at b j).labs instrs = none) :
    ctxOk p cx b j instrs = false := by
  simp [ctxOk, h, exitsOk]

theorem exits_computed (L : List Lab) :
    exits 3 L (progC.blocks[3]'(by decide)) = none := by
  simp [progC, exits, Assemble.stackNeed, labAt]

theorem exits_loaded (L : List Lab) :
    exits 3 L (progL.blocks[3]'(by decide)) = none := by
  simp [progL, exits, Assemble.stackNeed, labAt]

/-- Every context of `progC`'s callee is refused, whatever the certificate. -/
theorem computed_refused (cx : CtxCert) (j : Nat) :
    ctxOk progC cx 3 j (progC.blocks[3]'(by decide)) = false :=
  ctxOk_of_exits_none (exits_computed _)

/-- Every context of `progL`'s callee is refused, whatever the certificate. -/
theorem loaded_refused (cx : CtxCert) (j : Nat) :
    ctxOk progL cx 3 j (progL.blocks[3]'(by decide)) = false :=
  ctxOk_of_exits_none (exits_loaded _)

/-- A program whose entry block jumps to block 3, whose every context is refused, is refused on
every bytecode and every certificate: the entry's context must enter one of block 3's. -/
theorem never_of_refused {p : Assemble.Program} (h0 : 0 < p.blocks.length) (h3 : 3 < p.blocks.length)
    (hentry : ∀ L, ∃ E, exits 0 L (p.blocks[0]'h0) = some E ∧ ∃ L', (3, L') ∈ E)
    (hrefused : ∀ cx j, ctxOk p cx 3 j (p.blocks[3]'h3) = false) (code : ByteArray) (cx : CtxCert) :
    checkX p code cx = false := by
  cases hc : checkX p code cx with
  | false => rfl
  | true =>
    obtain ⟨G, -, hc0, -⟩ := globX_of_checkX hc
    have hb0 := G.block 0 h0 0 hc0
    simp only [ctxOk, Bool.and_eq_true] at hb0
    obtain ⟨E, hE, L', hm⟩ := hentry (cx.at 0 0).labs
    have hx := hb0.1.2
    rw [hE] at hx
    obtain ⟨j', -, hj', -⟩ := exitsOk_mem hx hm h3
    have hb3 := G.block 3 h3 j' hj'
    rw [hrefused] at hb3
    exact absurd hb3 (by decide)

/-- `progC` is refused on every bytecode and every certificate. -/
theorem computed_never (code : ByteArray) (cx : CtxCert) : checkX progC code cx = false :=
  never_of_refused (by decide) (by decide)
    (fun _ => ⟨_, rfl, _, List.mem_singleton_self _⟩) computed_refused code cx

/-- `progL` is refused on every bytecode and every certificate. -/
theorem loaded_never (code : ByteArray) (cx : CtxCert) : checkX progL code cx = false :=
  never_of_refused (by decide) (by decide)
    (fun _ => ⟨_, rfl, _, List.mem_singleton_self _⟩) loaded_refused code cx

/-- The computed twin's exact bytecode with the twin's contexts. -/
theorem computed_fails : checkX progC codeC cxC = false := by decide +kernel

/-- The loaded twin's exact bytecode with the twin's contexts. -/
theorem loaded_fails : checkX progL codeL cxL = false := by decide +kernel

/-! ## A mutant that reads labels through arithmetic and memory -/

def isPush0 : Assemble.Instr → Bool
  | .op (.stack (.push v)) => v == 0
  | _ => false

def isAdd : Assemble.Instr → Bool
  | .op (.stack .add) => true
  | _ => false

def isStore : Assemble.Instr → Bool
  | .op .store => true
  | _ => false

def isLoad : Assemble.Instr → Bool
  | .op .load => true
  | _ => false

/-- A block as the mutant reads it: `PUSH0 ADD` or `PUSH0 MSTORE PUSH0 MLOAD` right before its
dynamic jump folded away, as if the word they leave were the label they started from. -/
def foldB (is : List Assemble.Instr) : List Assemble.Instr :=
  match is.reverse with
  | .jumpDyn :: a :: b :: rest =>
    if isAdd a && isPush0 b then rest.reverse ++ [.jumpDyn] else
      match rest with
      | s :: p0 :: rest' =>
        if isLoad a && isPush0 b && isStore s && isPush0 p0 then rest'.reverse ++ [.jumpDyn] else is
      | _ => is
  | _ => is

/-- The program as the mutant reads it. -/
def fold (p : Assemble.Program) : Assemble.Program := ⟨p.blocks.map foldB⟩

/-- The mutant checker: `checkX` on the exact layout, with each block checked as `foldB` reads it. -/
def checkXF (p : Assemble.Program) (code : ByteArray) (cx : CtxCert) : Bool :=
  (walk (bytesOf code) cx.base.offset 0 (lower p cx.base)).isSome && labelsValid p cx.base code &&
    decide (cx.base.top % 32 = 0) && decide (cx.base.top ≤ 2 ^ 200) && decide (code.size < 2 ^ 32) &&
    !cx.base.calls && decide (0 < cx.count 0) && decide ((cx.at 0 0).need = 0) &&
    blocksX (fold p) cx 0 (fold p).blocks

/-- The mutant accepts the computed twin: `computed_fails` fails without the refusal. -/
theorem computed_folded : checkXF progC codeC cxC = true := by decide +kernel

/-- The mutant accepts the loaded twin: `loaded_fails` fails without the refusal. -/
theorem loaded_folded : checkXF progL codeL cxL = true := by decide +kernel

/-! ## Joined labels -/

/-- The callee's two contexts joined: one context entered at three or four words whose return
label may be either call site's. -/
def calleeJoined : Ctx :=
  { need := 3, max := 4, types := [some false, some true, some false], labs := [none, some [1, 2]],
    succ := [(1, 0), (2, 0)], rets := [1, 2] }

/-- The second call site, entering the joined context. -/
def secondJoined : Ctx :=
  { need := 2, max := 2, types := [some false, some false], labs := [], succ := [(3, 0)], rets := [2] }

def cxJoined : CtxCert :=
  { AssembleCtxExample.cx with
    ctxs := (AssembleCtxExample.cx.ctxs.set 3 [calleeJoined]).set 1 [secondJoined] }

theorem joined_fails : checkX AssembleCtxExample.prog AssembleCtxExample.code cxJoined = false := by
  decide +kernel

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

/-- The mutant checker: `checkX` with `exitsJoin`. -/
def checkXJ (p : Assemble.Program) (code : ByteArray) (cx : CtxCert) : Bool :=
  (walk (bytesOf code) cx.base.offset 0 (lower p cx.base)).isSome && labelsValid p cx.base code &&
    decide (cx.base.top % 32 = 0) && decide (cx.base.top ≤ 2 ^ 200) && decide (code.size < 2 ^ 32) &&
    !cx.base.calls && decide (0 < cx.count 0) && decide ((cx.at 0 0).need = 0) &&
    (List.range p.blocks.length).all fun b => (List.range (cx.count b)).all fun j =>
      blockCtxOk p (certAt cx (p.blocks.length + 1) b j) (maxsAt cx (p.blocks.length + 1) b j) b
          (p.blocks.getD b []) &&
        exitsOk p.blocks.length cx b j (exitsJoin cx.base.rets b (cx.at b j).labs (p.blocks.getD b [])) &&
        labsCover (cx.at b j).types (cx.at b j).labs (cx.at b j).rets

/-- The mutant rejects the accepted twin: the controls catch a checker that joins labels. -/
theorem mutant_caught :
    checkXJ AssembleCtxExample.prog AssembleCtxExample.code AssembleCtxExample.cx = false := by
  decide +kernel

/-! ## The gates -/

/-- Whether a program has a dynamic jump. -/
def hasJumpDyn (p : Assemble.Program) : Bool :=
  p.blocks.any fun is => is.any fun i => match i with | .jumpDyn => true | _ => false

/-- Whether some block of a certificate has at least two contexts. -/
def twoCtxs (cx : CtxCert) : Bool := cx.ctxs.any fun row => 2 ≤ row.length

#guard hasJumpDyn AssembleCtxExample.prog
#guard hasJumpDyn progC && hasJumpDyn progL
#guard twoCtxs AssembleCtxExample.cx
-- The gates fail when there is nothing to test.
#guard !hasJumpDyn { blocks := [[.op (.stack (.push 0)), .op (.stack (.push 0)), .ret]] }
#guard !twoCtxs cxJoined

/-! ## Non-vacuity of the per-run theorem -/

/-- The certificate with a memory bound: `AssembleCtxGas.checkXL`'s, for the forward run. -/
def cxG : CtxCert :=
  { AssembleCtxExample.cx with base := { AssembleCtxExample.base with top := 32 } }

theorem gas_ok : AssembleCtxGas.checkXL [] AssembleCtxExample.prog AssembleCtxExample.code cxG = true := by
  decide +kernel

/-- A call without data or value: both calls of the function run, and the sum is returned. -/
def call : SolarTV.Call := { calldata := ByteArray.empty, callvalue := 0, storage := [] }

/-- An oracle with EthLib's caller and hash. -/
def oracle : SolarTV.Machine.Oracle := Assemble.ethOracle RunOracle.anyOracle

theorem ends : (SolarTV.Machine.iterate
    (SolarTV.EVM.Program.block oracle call (AssembleCtxGas.guard [] AssembleCtxExample.prog)) 8
    (0, [], SolarTV.Machine.State.initial call)).isSome = true := by decide +kernel

def result : SolarTV.Machine.Halt × SolarTV.Machine.State :=
  (SolarTV.Machine.iterate
    (SolarTV.EVM.Program.block oracle call (AssembleCtxGas.guard [] AssembleCtxExample.prog)) 8
    (0, [], SolarTV.Machine.State.initial call)).get ends

theorem hit : SolarTV.Machine.iterate
    (SolarTV.EVM.Program.block oracle call (AssembleCtxGas.guard [] AssembleCtxExample.prog)) 8
    (0, [], SolarTV.Machine.State.initial call) = some result :=
  (Option.some_get ends).symm

theorem gas_lt : gasBoundL cxG.base 8 < 2 ^ 256 := by decide +kernel

theorem reads_off : ¬ (cxG.base.reads = true) := by decide

/-- The exact bytecode's run of `call` ends, at a gas below `2 ^ 256`. -/
theorem runs : Final.Target.runWith (gasBoundL cxG.base 8) AssembleCtxExample.code call =
    some (SolarTV.Machine.observe call result.2 result.1) :=
  AssembleCtxGas.forward_of_checkXL gas_ok oracle (fun _ => Assemble.ethOracle_ok _)
    (fun h => absurd h reads_off) call 8 result hit (Nat.le_refl _)

theorem success : (SolarTV.Machine.observe call result.2 result.1).success = true := by
  decide +kernel

/-- **`withinRun_of_checkX` with every premise met**: at a gas below `2 ^ 256`, a call on which the
exact bytecode's run ends with a success, and the program's run the per-run theorem gives for it. -/
theorem withinRun_of_checkX_nonvacuous :
    ∃ gas obs, gas < 2 ^ 256 ∧ Final.Target.runWith gas AssembleCtxExample.code call = some obs ∧
      obs.success = true ∧ ∃ o, RunOracle.CertOk AssembleCtxExample.cx.base o ∧
        (SolarTV.evmirSem o).run AssembleCtxExample.prog call = some obs := by
  obtain ⟨o, ho, hw⟩ := withinRun_of_checkX AssembleCtxExample.check_ok (fun _ => True) _ gas_lt call trivial
  refine ⟨_, _, gas_lt, runs, success, o, ho, ?_⟩
  rcases hw call rfl _ runs with h | h
  · exact h
  · exact absurd success (by rw [h.1]; decide)

/-- info: 'SolidCore.Refinement.Solar.AssembleCtxRunControls.withinRun_of_checkX_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withinRun_of_checkX_nonvacuous

/-- info: 'SolidCore.Refinement.Solar.AssembleCtxRunControls.computed_never' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms computed_never

/-- info: 'SolidCore.Refinement.Solar.AssembleCtxRunControls.loaded_never' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loaded_never

/-- info: 'SolidCore.Refinement.Solar.AssembleCtxRunControls.mutant_caught' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mutant_caught

end SolidCore.Refinement.Solar.AssembleCtxRunControls
