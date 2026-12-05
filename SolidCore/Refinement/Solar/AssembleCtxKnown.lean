import SolidCore.Refinement.Solar.AssembleKnown
import SolidCore.Refinement.Solar.AssembleCtxGas

/-!
# EVM IR to bytecode with a gas bound, for internal functions called from several sites and
constants known across blocks

`AssembleLoop.checkK` gives each block one entry height range and one stack type, and checks a
dynamic jump against every label the certificate names (`c.rets`). An internal function with
several call sites then returns, in the check, to every call site's return label, at the height of
whichever call entered it highest: a return re-enters an earlier call's return site with a later
call's words still on the stack, and when that site calls the function again the heights gain words
on every round, so no static `maxs` bound them (solar's inference reports the cycle as a stack bound).

`checkXK` checks each block once per *context* (`AssembleCtx.Ctx`): its height range, its types,
and what each word is as a label (`AssembleCtxTrack.Lab`). A return label is known as the one label
its caller pushed, and `AssembleCtxTrack.exits` sends a dynamic jump only to the blocks that word may
name, in the one context each names (`exitsOk`): the return edge goes to that call site's own label
and context, so each call is checked with its own frame. In context `j`, block `b` is checked by
`AssembleLoop.blockOkK` under the certificate `AssembleCtx.certAt cx _ b j`, whose `rets` are the
labels the context knows and pushes, and whose entries are those of the contexts its successors
enter in; the constants each block is entered with (`kn`) are `checkK`'s, one list per block.

It fails closed: a dynamic jump whose word the context does not know as a pushed label (computed by
arithmetic, loaded from memory or storage, or merged with data), a JUMPI on a dynamic target, and a
successor without a context that the words there meet, all make `exitsOk` false, and the block is
refused.

`forward_of_checkXK`: when SolarTV's run of `p` ends within `n` blocks, from `gasBoundL cx.base n`
gas on EthLib runs the exact bytecode to exactly that result. The proof is `AssembleCtxGas`'s
`run_simXL` with `AssembleLoop.exec_simK` as the simulation of one block, and the constants known at
each entry carried beside the context.
-/

namespace SolidCore.Refinement.Solar.AssembleCtxKnown

open SolarTV SolarTV.Machine SolidCore.Refinement SolidCore.Refinement.Final
open SolidCore.Refinement.Solar.Assemble SolidCore.Refinement.Solar.AssembleLoop
open SolidCore.Refinement.Solar.AssembleCtx SolidCore.Refinement.Solar.AssembleCtxGas
open SolarTV.Assembly
open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic GasCosts
open SolidCore.Refinement.Evm.Wide

/-! ## The checker -/

/-- Block `b` under a certificate, as `AssembleLoop.blocksOkK` checks it. -/
def blockCtxOkK (p : Assemble.Program) (c : Cert) (mx : List Nat) (kn : List Known) (b : Nat)
    (instrs : List Assemble.Instr) : Bool :=
  decide (labelItems p c b ≤ budget c b) && decide (c.need b ≤ maxH mx b) &&
    decide (maxH mx b + budget c b ≤ 1000) &&
    blockOkK p c mx kn b (c.need b) (entryK kn b) (c.entry b) (budget c b - labelItems p c b) instrs

/-- Block `b` in context `j`: `checkK`'s check under the context's certificate, every block it
leaves to entered in a context that the words there meet, and every word its types call a label
one it knows as a label of its `rets`. -/
def ctxOkK (p : Assemble.Program) (cx : CtxCert) (kn : List Known) (b j : Nat)
    (instrs : List Assemble.Instr) : Bool :=
  blockCtxOkK p (certAt cx (p.blocks.length + 1) b j) (maxsAt cx (p.blocks.length + 1) b j) kn b instrs &&
    exitsOk p.blocks.length cx b j (exits b (cx.at b j).labs instrs) &&
    labsCover (cx.at b j).types (cx.at b j).labs (cx.at b j).rets

/-- Every block in each of its contexts. -/
def blocksXK (p : Assemble.Program) (cx : CtxCert) (kn : List Known) :
    Nat → List (List Assemble.Instr) → Bool
  | _, [] => true
  | b, instrs :: rest =>
    (List.range (cx.count b)).all (fun j => ctxOkK p cx kn b j instrs) && blocksXK p cx kn (b + 1) rest

/-- **The checker with contexts and constants known across blocks**: `checkK`'s layout and memory
bound, the first block's first context at height zero with no constants, and every block in each of
its contexts. -/
def checkXK (p : Assemble.Program) (code : ByteArray) (cx : CtxCert) (kn : List Known) : Bool :=
  (walk (bytesOf code) cx.base.offset 0 (lower p cx.base)).isSome && labelsValid p cx.base code &&
    decide (cx.base.top % 32 = 0) && decide (cx.base.top ≤ 2 ^ 32) && decide (code.size < 2 ^ 32) &&
    decide (0 < cx.count 0) && decide ((cx.at 0 0).need = 0) && KLe [] (entryK kn 0) &&
    blocksXK p cx kn 0 p.blocks

theorem blocksXK_get {p : Assemble.Program} {cx : CtxCert} {kn : List Known} :
    ∀ (l : List (List Assemble.Instr)) (b : Nat), blocksXK p cx kn b l = true →
      ∀ k (hk : k < l.length) j, j < cx.count (b + k) → ctxOkK p cx kn (b + k) j l[k] = true
  | [], _, _, _, hk, _, _ => absurd hk (by simp)
  | x :: l, b, h, 0, _, j, hj => by
    simp only [blocksXK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    simpa using h.1 j (by simpa using hj)
  | x :: l, b, h, k + 1, hk, j, hj => by
    simp only [blocksXK, Bool.and_eq_true] at h
    have := blocksXK_get l (b + 1) h.2 k (by simp at hk; omega) j
      (by rw [show b + 1 + k = b + (k + 1) by omega]; exact hj)
    rw [show b + (k + 1) = b + 1 + k by omega]
    simpa using this

/-- The facts of the checker. -/
structure GlobXK (p : Assemble.Program) (cx : CtxCert) (kn : List Known) (code : ByteArray) : Prop where
  glob : GlobLT p cx.base code
  block : ∀ b (hb : b < p.blocks.length) j, j < cx.count b → ctxOkK p cx kn b j p.blocks[b] = true

theorem globXK_of_checkXK {p : Assemble.Program} {code : ByteArray} {cx : CtxCert} {kn : List Known}
    (h : checkXK p code cx kn = true) :
    GlobXK p cx kn code ∧ Seg (bytesOf code) cx.base.offset 0 (lower p cx.base) code.size ∧
      0 < cx.count 0 ∧ (cx.at 0 0).need = 0 ∧ KLe [] (entryK kn 0) = true := by
  simp only [checkXK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hw, hlabels⟩, hmod⟩, htop⟩, hsize⟩, hcount⟩, hneed⟩, hk0⟩, hblocks⟩ := h
  obtain ⟨stream, hw⟩ := Option.isSome_iff_exists.1 hw
  have hseg : Seg (bytesOf code) cx.base.offset 0 (lower p cx.base) code.size := by
    have := seg_of_walk (walk_sound hw)
    rwa [length_bytesOf] at this
  refine ⟨⟨⟨hmod, htop, hsize, fun t ht htgt => ?_⟩, fun b hb j hj => ?_⟩, hseg, hcount, hneed, hk0⟩
  · have hv : isValidJumpDest (validJumpDestinations code) (cx.base.offset t) = true := by
      simp only [labelsValid, List.all_eq_true, List.mem_range] at hlabels
      have := hlabels t ht
      simpa [htgt] using this
    obtain ⟨pc', hs, hpc⟩ := seg_lowerFrom p cx.base t p.blocks 0 0 hseg ht
    simp only [Nat.zero_add] at hs hpc
    rw [← hpc htgt] at hs
    refine ⟨hv, ?_, hs⟩
    have hs' := hs
    rw [lowerFrom_drop p cx.base ht] at hs'
    simp only [lowerBlock, htgt, ite_true, List.cons_append] at hs'
    cases hs' with
    | cons d _ _ =>
      have := decode_lt d
      rwa [length_bytesOf] at this
  · have := blocksXK_get p.blocks 0 hblocks b hb j (by simpa using hj)
    simpa using this

/-! ## The forward simulation -/

theorem block_in {p : Assemble.Program} {o : Oracle} {call : Call} {b : Nat}
    (hb : b < p.blocks.length) (S : List Word) (s : State) :
    SolarTV.EVM.Program.block o call p (b, S, s) =
      some (SolarTV.EVM.Program.exec o call b p.blocks[b] S s) := by
  simp only [SolarTV.EVM.Program.block, List.getElem?_eq_getElem hb]

theorem block_end {p : Assemble.Program} {o : Oracle} {call : Call} (S : List Word) (s : State) :
    SolarTV.EVM.Program.block o call p (p.blocks.length, S, s) = some (.inl (.stop, s)) := by
  have h : p.blocks[p.blocks.length]? = none := List.getElem?_eq_none (by omega)
  simp only [SolarTV.EVM.Program.block, h, ite_true]

/-- The relation at a block entry, with gas for `R` more items: `AssembleCtxGas.EntL`'s, with the
constants the block is entered with known on the stack. -/
def EntK (p : Assemble.Program) (cx : CtxCert) (kn : List Known) (code : ByteArray) (call : Call)
    (R : Nat) (x : Nat × List Word × State) (pc : Nat) (T : List Word) (M : ByteArray) (g : Nat) :
    Prop :=
  ∃ (c : Cert) (mx : List Nat), Same c cx.base ∧ x.1 ≤ p.blocks.length ∧
    (x.1 < p.blocks.length → c.need x.1 ≤ x.2.1.length ∧ x.2.1.length ≤ maxH mx x.1) ∧
    SR c (c.entry x.1) x.2.1 T ∧ KR (entryK kn x.1) x.2.1 ∧
    EntryL c code call (lowerFrom p c x.1 (p.blocks.drop x.1)) R pc x.2.2 M g ∧
    (x.1 < p.blocks.length → ∃ j, j < cx.count x.1 ∧ c.need x.1 = (cx.at x.1 j).need ∧
      maxH mx x.1 = (cx.at x.1 j).max ∧ c.entry x.1 = (cx.at x.1 j).types ∧
      LabOk (cx.at x.1 j).labs x.2.1)

open SolarTV.EVM.Program in
/-- **EthLib runs the bytecode as SolarTV runs `p`**, from a block whose relation holds, with gas
for `fuel` blocks: to SolarTV's result when its run ends within them. -/
theorem run_simXK {p : Assemble.Program} {cx : CtxCert} {kn : List Known} {code : ByteArray}
    (G : GlobXK p cx kn code)
    {o : SolarTV.Machine.Oracle} {call : SolarTV.Call} {msg : Message .fusaka} {ss0 : Substate}
    (hdata : msg.data = call.calldata) (hvalue : msg.value = BitVec.ofNat 256 call.callvalue)
    (hstatic : msg.isStatic = false) (hself : msg.currentTarget = Target.address selfAddress)
    {a : Nat} (hcaller : msg.caller = Target.address a) (ho : cx.base.env = true → OracleOkAt a o)
    (hbenv : msg.blockEnv = Target.blockEnv) (htx : cx.base.reads = true → msg.txEnv = Target.txEnv)
    (he : cx.base.reads = true → EnvOk o) :
    ∀ (fuel b : Nat) (S T : List Word) (s : SolarTV.Machine.State) (pc : Nat) (M : ByteArray)
      (g : Nat) (st : State.TransactionState) (ss : Substate),
      EntK p cx kn code call (fuel * bmax cx.base) (b, S, s) pc T M g → Rel msg ss0 st ss s →
      ∀ r, SolarTV.Machine.iterate (block o call p) fuel (b, S, s) = some r →
        SpecG .fusaka (At code msg pc T M g st ss .empty) (PostL call msg.currentTarget ss0 r.2 r.1)
  | 0, b, S, T, s, pc, M, g, st, ss, _, _, r, hr => by simp [SolarTV.Machine.iterate] at hr
  | fuel + 1, b, S, T, s, pc, M, g, st, ss, hE, R, r, hr => by
    obtain ⟨c0, mx0, hsame0, hle, hneed0, hR0, hkr0, E0, hctx⟩ := hE
    dsimp only at hle hneed0 hR0 hkr0 E0 hctx
    by_cases hb : b < p.blocks.length
    · obtain ⟨j, hj, hn0, hm0, he0, hlab⟩ := hctx hb
      have hbn : b < p.blocks.length + 1 := by omega
      obtain ⟨c, hc⟩ : ∃ c, c = certAt cx (p.blocks.length + 1) b j := ⟨_, rfl⟩
      obtain ⟨mx, hmx⟩ : ∃ mx, mx = maxsAt cx (p.blocks.length + 1) b j := ⟨_, rfl⟩
      have hsame : Same c cx.base := hc ▸ certAt_same cx _ b j
      have hsame' : Same c0 c := ⟨hsame0.1.trans hsame.1.symm, hsame0.2.1.trans hsame.2.1.symm,
        hsame0.2.2.trans hsame.2.2.symm⟩
      have hcb : c.need b = (cx.at b j).need := by
        rw [hc, certAt_need hbn, pick_of_exit (exitCtx_self cx b j)]
      have hmb : maxH mx b = (cx.at b j).max := by
        rw [hmx, maxsAt_max hbn, pick_of_exit (exitCtx_self cx b j)]
      have heb : c.entry b = (cx.at b j).types := by
        rw [hc, certAt_entry hbn, pick_of_exit (exitCtx_self cx b j)]
      have hcr : c.rets = (cx.at b j).rets := by rw [hc]; rfl
      have hbc : bmax c = bmax cx.base := by rw [hc]; rfl
      have hck := G.block b hb j hj
      simp only [ctxOkK, Bool.and_eq_true] at hck
      obtain ⟨⟨hblk0, hexOk⟩, hcov⟩ := hck
      have hR : SR c (c.entry b) S T := by
        rw [heb, ← he0]
        exact SR_congr hsame' hR0 (by rw [he0, hcr]; exact labsCover_mem hcov hlab)
      have E : EntryL c code call (lowerFrom p c b (p.blocks.drop b)) ((fuel + 1) * bmax c) pc s M g := by
        rw [hbc]; exact entryL_congr hsame' E0
      have hn : c.need b ≤ S.length := by rw [hcb, ← hn0]; exact (hneed0 hb).1
      have hm : S.length ≤ maxH mx b := by rw [hmb, ← hm0]; exact (hneed0 hb).2
      have hGc : GlobLT p c code := globLT_congr ⟨hsame.1.symm, hsame.2.1.symm, hsame.2.2.symm⟩ G.glob
      rw [← hc, ← hmx] at hblk0
      simp only [blockCtxOkK, Bool.and_eq_true, decide_eq_true_eq] at hblk0
      obtain ⟨⟨⟨hL, hnm⟩, hstk⟩, hblock⟩ := hblk0
      have hbm := budget_le_bmax c b
      have hfm : (fuel + 1) * bmax c = fuel * bmax c + bmax c := Nat.succ_mul _ _
      obtain ⟨pc1, g1, hlabel, hg1, I1⟩ : ∃ pc1 g1, HoareG .fusaka (At code msg pc T M g st ss .empty)
          (At code msg pc1 T M g1 st ss .empty) ∧ g1 + (if isTarget p c b then 1 else 0) ≤ g ∧
          InvL c code call (lowerInstrs p c b p.blocks[b] ++
            lowerFrom p c (b + 1) (p.blocks.drop (b + 1))) (budget c b - labelItems p c b)
            (fuel * bmax c) pc1 S s M g1 := by
        have E' := E
        rw [lowerFrom_drop p c hb, lowerBlock, List.append_assoc] at E'
        have hG := E'.gas
        rw [hfm] at hG
        by_cases ht : isTarget p c b = true
        · have hl : labelItems p c b = 1 := by simp [labelItems, ht]
          rw [hl] at hL ⊢
          simp only [ht, ite_true, List.singleton_append] at E'
          obtain ⟨hlt, hcode, hseg⟩ := E'.seg.op rfl
          exact ⟨pc + 1, g - 1, Logic.jumpdestG hlt hcode (by omega), by simp only [ht, ite_true]; omega,
            ⟨hseg, by omega, by omega, E'.le_top, E'.mem⟩⟩
        · have hl : labelItems p c b = 0 := by simp [labelItems, ht]
          rw [hl, Nat.sub_zero]
          simp only [ht, Bool.false_eq_true, ite_false, List.nil_append] at E'
          exact ⟨pc, g, Triple.of_imp fun _ h => h, by simp only [ht, Bool.false_eq_true, ite_false]; omega,
            ⟨E'.seg, by omega, by omega, E'.le_top, E'.mem⟩⟩
      have hsim := exec_simK (o := o) (kn := kn) hGc hdata hvalue hstatic hself hcaller (by rw [hc]; exact ho)
        hbenv (by rw [hc]; exact htx) (by rw [hc]; exact he) b hb (fuel * bmax c)
        p.blocks[b] (c.need b) (entryK kn b) (c.entry b) S T _ s pc1 M g1 st ss hblock hn (by omega)
        hkr0 hR I1 R
      cases hexE : exits b (cx.at b j).labs p.blocks[b] with
      | none => rw [hexE] at hexOk; simp [exitsOk] at hexOk
      | some Ex =>
      rw [hexE] at hexOk
      simp only [SolarTV.Machine.iterate, block_in hb] at hr
      generalize hx : exec o call b p.blocks[b] S s = x at hsim hr
      rcases x with ⟨halt, s'⟩ | ⟨t, S', s'⟩
      · simp only [Option.some.injEq] at hr
        subst hr
        exact SpecG.seq hlabel hsim
      · obtain ⟨⟨htle, hneedt, hj⟩, pc', T', M', g', st', ss', hh, hR', hkr', E', R'⟩ := hsim
        obtain ⟨L', hmemE, hL'⟩ := exits_sound o call b p.blocks[b] _ S s Ex _ hlab hexE hx
        have IH := run_simXK G hdata hvalue hstatic hself hcaller ho hbenv htx he fuel t S' T' s' pc'
          M' g' st' ss' ⟨c, mx, hsame, htle, hneedt, hR', hkr', by rw [← hbc]; exact E', fun ht => ?_⟩ R' r hr
        · exact SpecG.seq (Triple.seq hlabel hh) IH
        · obtain ⟨j', hx', hj'c, hlabs⟩ := exitsOk_mem hexOk hmemE ht
          have htn : t < p.blocks.length + 1 := by omega
          have hpk := pick_of_exit hx'
          refine ⟨j', hj'c, ?_, ?_, ?_, hL'.le hlabs⟩
          · rw [hc, certAt_need htn, hpk]
          · rw [hmx, maxsAt_max htn, hpk]
          · rw [hc, certAt_entry htn, hpk]
    · obtain rfl : b = p.blocks.length := by omega
      simp only [SolarTV.Machine.iterate, block_end, Option.some.injEq] at hr
      subst hr
      have hseg := E0.seg
      rw [lowerFrom_nil p c0 (by omega)] at hseg
      have hpc := hseg.nil_end
      exact SpecG.consequence (stop_of_size_leG (by omega))
        (fun _ h => h) fun evm h => postL_stop R hself evm h

/-- **The forward assembly theorem for internal functions called from several sites, with constants
known across blocks.** When SolarTV's run of `p` ends within `n` blocks, from `gasBoundL cx.base n`
gas on EthLib runs the exact bytecode to exactly its result. -/
theorem forward_of_checkXK {p : Assemble.Program} {code : ByteArray} {cx : CtxCert} {kn : List Known}
    (hc : checkXK p code cx kn = true) (o : SolarTV.Machine.Oracle) (ho : cx.base.env = true → OracleOk o)
    (he : cx.base.reads = true → EnvOk o) (call : SolarTV.Call) (n : Nat)
    (r : SolarTV.Machine.Halt × SolarTV.Machine.State)
    (hit : SolarTV.Machine.iterate (SolarTV.EVM.Program.block o call p) n
      (0, [], SolarTV.Machine.State.initial call) = some r)
    {gas : Nat} (hg : gasBoundL cx.base n ≤ gas) :
    Final.Target.runWith gas code call = some (SolarTV.Machine.observe call r.2 r.1) := by
  obtain ⟨G, hseg, hcount, hneed0, hk0⟩ := globXK_of_checkXK hc
  have hm0 : memoryGasCost (ByteArray.empty).size = 0 := by decide
  refine Assemble.run_of_rel_with code call r.2 r.1 gas fun st R => ?_
  have h0n : 0 < p.blocks.length + 1 := by omega
  have hsame := certAt_same cx (p.blocks.length + 1) 0 0
  have hn0 : (certAt cx (p.blocks.length + 1) 0 0).need 0 = (cx.at 0 0).need := by
    rw [certAt_need h0n, pick_of_exit (exitCtx_self cx 0 0)]
  refine SpecG.toSpec (run_simXK G rfl (by simp [Final.Target.messageWith, Target.message]) rfl rfl rfl ho rfl (fun _ => rfl) he
    n 0 [] [] _ 0 .empty gas st Substate.empty
    ⟨certAt cx (p.blocks.length + 1) 0 0, maxsAt cx (p.blocks.length + 1) 0 0, hsame, Nat.zero_le _,
      fun _ => ⟨by simp [hn0, hneed0], by simp⟩, SR.nil _ _, KR.of_le (KR.nil _) hk0,
      ⟨?_, ?_, by simp, memRel_initial⟩,
      fun _ => ⟨0, hcount, hn0, by rw [maxsAt_max h0n, pick_of_exit (exitCtx_self cx 0 0)],
        by rw [certAt_entry h0n, pick_of_exit (exitCtx_self cx 0 0)], LabOk.empty _⟩⟩ R r hit)
  · rw [hsame.offset, lowerFrom_congr hsame.2.1, List.drop_zero]
    exact hseg
  · rw [hm0, hsame.2.2]
    unfold gasBoundL at hg
    exact Nat.le_trans (Nat.add_le_add_left (Nat.sub_le _ _) _) hg

/-- The forward stage at one gas, for the calls whose run ends within `n` blocks:
`AssembleLoop.stage_of_checkK_gas`'s statement for the checker with contexts. -/
theorem stage_of_checkXK_gas {p : Assemble.Program} {code : ByteArray} {cx : CtxCert} {kn : List Known}
    (hc : checkXK p code cx kn = true) (o : SolarTV.Machine.Oracle) (ho : cx.base.env = true → OracleOk o)
    (he : cx.base.reads = true → EnvOk o) (call : SolarTV.Call) (n : Nat)
    (ends : ∃ r, SolarTV.Machine.iterate (SolarTV.EVM.Program.block o call p) n
      (0, [], SolarTV.Machine.State.initial call) = some r)
    {gas : Nat} (hg : gasBoundL cx.base n ≤ gas) (obs : SolarTV.Observable)
    (hrun : (SolarTV.evmirSem o).run p call = some obs) :
    Final.Target.runWith gas code call = some obs := by
  obtain ⟨r, hit⟩ := ends
  have hres : (SolarTV.evmirSem o).run p call = some (SolarTV.Machine.observe call r.2 r.1) := by
    change (SolarTV.EVM.Program.layer.result o p call).map _ = _
    rw [SolarTV.EVM.Program.layer.result_of_ends ⟨n, hit⟩]
    rfl
  rw [hres] at hrun
  cases hrun
  exact forward_of_checkXK hc o ho he call n r hit hg

/-- info: 'SolidCore.Refinement.Solar.AssembleCtxKnown.forward_of_checkXK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forward_of_checkXK

/-- info: 'SolidCore.Refinement.Solar.AssembleCtxKnown.stage_of_checkXK_gas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stage_of_checkXK_gas

end SolidCore.Refinement.Solar.AssembleCtxKnown
