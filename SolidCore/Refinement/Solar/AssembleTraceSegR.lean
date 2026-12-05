import SolidCore.Refinement.Solar.AssembleCreateSegF
import SolidCore.Refinement.Solar.AssembleRevertCall
import SolidCore.Refinement.Solar.AssembleTraceCutQR
import SolidCore.Refinement.Solar.AssembleTraceSimE
import SolidCore.Refinement.Solar.AssembleTraceCutQN
import SolidCore.Refinement.Solar.AssembleTraceCutQV
import SolidCore.Refinement.Solar.AssembleTraceValue

/-!
# Code with CALLs, block by block, from a run that succeeds or reverts

`AssembleCreateSegF.segF` reads each block back from a run that succeeds, under the oracle of the run's
two tables, and rules REVERT out. `segTR` is the same reading for a run that ends with no error or with
REVERT (`AssembleRevertCut.OkR`), as `AssembleRevertCall.segSR` is for STATICCALL: every cut takes its R
form (`AssembleRevertCut`, `AssembleRevertCall`, `AssembleTraceCutQR`: the CALL, CREATE2 and CODECOPY cuts), and
REVERT shows the program's revert with its data (`revert_backR`, `revert_postSG`). Every other step is
`segF`'s. The walk of the lowered program ends at `E` rather than at `code.size`
(`AssembleTraceSimE.exec_simCE`), and the rest of the block carries `AssembleTraceSimE.HCl`, so a
block falls past the program's end only when `E = code.size`. The frame's state gives the contract a
nonzero nonce, and so does every frame the reader hands on (`AssembleTraceCutQN`: no step lowers a
nonce, and under a runner whose frames keep nonces neither does a CALL or a CREATE2), so the sites are
asked only at such frames (`AssembleTraceCutQN.SitesOkN`).
-/

namespace SolidCore.Refinement.Solar.AssembleTraceSegR

open SolarTV SolarTV.Machine SolidCore.Refinement SolidCore.Refinement.Final
open SolidCore.Refinement.Solar.Assemble SolidCore.Refinement.Solar.AssembleLoop
open SolidCore.Refinement.Solar.RunOracle SolidCore.Refinement.Solar.AssembleRun
open SolidCore.Refinement.Solar.AssembleRunLoop SolidCore.Refinement.Solar.AssembleCut
open SolidCore.Refinement.Solar.AssembleEffects
open SolidCore.Refinement.Solar.AssembleCreateSeg SolidCore.Refinement.Solar.AssembleCreateRun
open SolidCore.Refinement.Solar.AssembleCallValueSeg SolidCore.Refinement.Solar.AssembleCallValueZeroSeg
open SolidCore.Refinement.Solar.AssembleCreateSegOracle SolidCore.Refinement.Solar.AssembleCreateCut
open SolidCore.Refinement.Solar.AssembleCreateCutQ
open SolidCore.Refinement.Solar.AssembleCallValueEffect
open SolidCore.Refinement.Solar.AssembleCreateSegF
open SolidCore.Refinement.Solar.AssembleRevertCut SolidCore.Refinement.Solar.AssembleRevertCall
open SolidCore.Refinement.Solar.AssembleTraceCutQR SolidCore.Refinement.Solar.AssembleTraceSimE
open SolidCore.Refinement.Solar.AssembleTraceCutQN
open SolidCore.Refinement.Solar.AssembleTraceCutQV
open SolidCore.Refinement.Solar.AssembleTraceValue (patGo)
open SolarTV.Assembly
open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic GasCosts
open SolidCore.Refinement.Evm.Wide

/-- The item at a segment's start is an opcode the code holds there. -/
private theorem seg_op {code : ByteArray} {off : Nat → Nat} {pc e byte : Nat} {L rest tail : List Item}
    (hL : L = .op byte :: rest) (h : Seg (bytesOf code) off pc (L ++ tail) e) :
    ∃ hlt : pc < code.size, code[pc] = UInt8.ofNat byte ∧
      Seg (bytesOf code) off (pc + 1) (rest ++ tail) e := by
  subst hL
  obtain ⟨next, hd, hs⟩ := h.head
  simp only [Item.expected] at hd
  obtain ⟨hlt, hcode, rfl⟩ := op_item hd
  exact ⟨hlt, hcode, hs⟩

/-- Memory within the frame's budget, at a checker that allows any offset, is within the
certificate's bound. -/
private theorem size_le_top {m : Mem} {M : ByteArray} {G g top : Nat} (hm : MemRel m M)
    (hb : MemBudget G M g) (hG : G < 2 ^ 256) (htop : 2 ^ 140 ≤ top) : M.size ≤ top := by
  have hmod : M.size % 32 = 0 := by rw [hm.1]; omega
  have := size_le_of_cost (B := G) (by unfold MemBudget at hb; omega) hG hmod
  omega

/-- A storage function that a finite storage map reads back exactly. -/
def FinStore (f : Word → Word) : Prop :=
  ∃ S : EvmYul.Storage, ∀ slot : Nat, slot < 2 ^ 256 →
    (SolidCore.Solidity.Source.StorageMap.lookup? (SolidCore.Solidity.Source.storageToWordMap S) slot).getD 0 =
      (f (BitVec.ofNat 256 slot)).toNat

/-- **What the run's table holds, as the trace stage needs it**: every storage it holds is finite, it holds
a storage for each flag, and each of its outputs has fewer than 2 ^ 256 bytes. -/
def FinStores (T : RunTable) : Prop :=
  (∀ f ∈ T.stores, FinStore f) ∧ T.stores.length = T.oks.length ∧ ∀ o ∈ T.outs, o.size < 2 ^ 256

theorem FinStores.push {T : RunTable} (h : FinStores T) {f : Word → Word} (hf : FinStore f) (ok : Bool)
    (out : ByteArray) (hout : out.size < 2 ^ 256) : FinStores (pushCall T ok out f) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun g hg => ?_, by simp [pushCall, h2], fun o ho => ?_⟩
  · simp only [pushCall, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact h1 g hg
    · exact hf
  · simp only [pushCall, List.mem_append, List.mem_singleton] at ho
    rcases ho with ho | rfl
    · exact h3 o ho
    · exact hout

theorem FinStores.empty : FinStores ({} : RunTable) :=
  ⟨fun _ hf => absurd hf List.not_mem_nil, rfl, fun _ hf => absurd hf List.not_mem_nil⟩

theorem finStore_zero : FinStore (fun _ => 0) :=
  ⟨default, fun slot _ => by
    simp [SolidCore.Solidity.Source.storageToWordMap, SolidCore.Solidity.Source.StorageMap.lookup?]⟩

/-- What `segF` gives of the rest `is` of block `b` from the stack `S` and state `s`, under the
tables `T` and `A`, at the frame's gas `g`. -/
private def SegOutR (p : Assemble.Program) (c : Cert) (mx : List Nat) (code : ByteArray) (E : Nat) (call : Call)
    (msg : Message .fusaka) (ss0 : Substate) (b : Nat) {bound : Nat}
    (runChild : MessageRunner .fusaka Nat bound) (fin : Evm .fusaka Nat) (G0 : Nat)
    (is : List Assemble.Instr) (S : List Word) (s : State) (T : RunTable) (A : CreateTable)
    (g : Nat) : Prop :=
  ∃ T' A' r, T.Le T' ∧ A.Le A' ∧ FinStores T' ∧
    (∀ T'' A'', T'.Le T'' → A'.Le A'' →
      SolarTV.EVM.Program.exec (FO code T'' A'') call b is S s = r) ∧
    (∀ res, r = .inl res → PostL call msg.currentTarget ss0 res.2 res.1 fin) ∧
    (∀ y, r = .inr y → (y.1 ≤ p.blocks.length ∧
      (y.1 < p.blocks.length → c.need y.1 ≤ y.2.1.length ∧ y.2.1.length ≤ maxH mx y.1) ∧
      (y.1 = b + 1 ∨ isTarget p c y.1 = true)) ∧
      ∃ (after : Evm .fusaka Nat) (within' : GasMeter.gasHeld after.gas ≤ bound),
        EntCE p c mx code E msg ss0 y after ∧ TabF T' A' y.2.2.world ∧
        RdF code T' A' y.2.2.world after.returnData ∧ after.gas ≤ g ∧
        memoryGasCost after.memory.size + after.gas ≤ G0 ∧
        runFrame (step .fusaka) (step_decreases .fusaka) bound runChild after within' = .ok fin ∧
        1 ≤ (after.state.getAccount msg.currentTarget).nonce)

/-- A frame with the same state as one whose state gives an address a nonzero nonce gives it one. -/
private theorem nonce_at {code : ByteArray} {msg : Message .fusaka} {pc pc' : Nat} {T T' : List Word}
    {M M' : ByteArray} {g g' : Nat} {st : State.TransactionState} {ss ss' : Substate}
    {rd rd' : ByteArray} {e e' : Evm .fusaka Nat} {a : Address}
    (h1 : At code msg pc T M g st ss rd e) (h2 : At code msg pc' T' M' g' st ss' rd' e')
    (hn : 1 ≤ (e.state.getAccount a).nonce) : 1 ≤ (e'.state.getAccount a).nonce := by
  rw [At.state_eq h2, ← At.state_eq h1]
  exact hn

/-- A frame whose state gives an address at least the nonce of one with a nonzero nonce gives it
one. -/
private theorem nonce_at_le {code : ByteArray} {msg : Message .fusaka} {pc pc' : Nat}
    {T T' : List Word} {M M' : ByteArray} {g g' : Nat} {st st' : State.TransactionState}
    {ss ss' : Substate} {rd rd' : ByteArray} {e e' : Evm .fusaka Nat} {a : Address}
    (h1 : At code msg pc T M g st ss rd e) (h2 : At code msg pc' T' M' g' st' ss' rd' e')
    (hle : (st.getAccount a).nonce ≤ (st'.getAccount a).nonce)
    (hn : 1 ≤ (e.state.getAccount a).nonce) : 1 ≤ (e'.state.getAccount a).nonce := by
  rw [At.state_eq h2]
  rw [At.state_eq h1] at hn
  omega

/-- **A cut hands the block to the next segment**: the rest of the block runs as the cut's
instruction `is0` does from its stack and state under every extension of `T` and `A` (`hex`),
which runs as the segment after it from tables `T1 A1` that extend them (`he`), at no more
gas; so what that segment gives, the block gives. -/
private theorem segTR_step {p : Assemble.Program} {c : Cert} {mx : List Nat} {code : ByteArray} {E : Nat} {call : Call}
    {msg : Message .fusaka} {ss0 : Substate} {b bound : Nat}
    {runChild : MessageRunner .fusaka Nat bound} {fin : Evm .fusaka Nat} {G0 g g1 : Nat}
    {T T1 : RunTable} {A A1 : CreateTable} {is is0 is1 : List Assemble.Instr} {S S0 S1 : List Word}
    {s s0 s1 : State}
    (hex : ∀ T'' A'', T.Le T'' → A.Le A'' → SolarTV.EVM.Program.exec (FO code T'' A'') call b is S s =
      SolarTV.EVM.Program.exec (FO code T'' A'') call b is0 S0 s0)
    (h : SegOutR p c mx code E call msg ss0 b runChild fin G0 is1 S1 s1 T1 A1 g1) (hg : g1 ≤ g)
    (hT : T.Le T1) (hA : A.Le A1)
    (he : ∀ T'' A'', T1.Le T'' → A1.Le A'' →
      SolarTV.EVM.Program.exec (FO code T'' A'') call b is0 S0 s0 =
        SolarTV.EVM.Program.exec (FO code T'' A'') call b is1 S1 s1) :
    SegOutR p c mx code E call msg ss0 b runChild fin G0 is S s T A g := by
  obtain ⟨T', A', r, h1, h2, hfT, hr, hpost, hnext⟩ := h
  refine ⟨T', A', r, hT.trans h1, hA.trans h2, hfT, fun T'' A'' h3 h4 => ?_, hpost, fun y hy => ?_⟩
  · rw [hex T'' A'' ((hT.trans h1).trans h3) ((hA.trans h2).trans h4),
      he T'' A'' (h1.trans h3) (h2.trans h4)]
    exact hr T'' A'' h3 h4
  · obtain ⟨hy1, after, within', hE, hT', hrdy, hga, hbud, hra, hna⟩ := hnext y hy
    exact ⟨hy1, after, within', hE, hT', hrdy, by omega, hbud, hra, hna⟩

set_option maxRecDepth 8000 in
/-- **`AssembleCut.seg` with CALLs, CREATE2s and CODECOPYs**: the rest of a block from an instruction,
read back from a run that succeeds or reverts, under the oracle of the run's two tables, over the walk
of the program ending at `E` (`AssembleTraceSimE`), for a rest of the block that cannot fall past
`E` unless `E = code.size` (`HCl`). Every extension of the tables it ends with runs the rest of the
block to the same end. The run's runner keeps every nonce (`KeepsN`), and from a frame whose state
gives the contract a nonzero nonce every frame the reader ends at gives it one. -/
theorem segTR {p : Assemble.Program} {c : Cert} {mx : List Nat} {code : ByteArray} {E : Nat}
    (G : GlobTE p c code E) (hcr : c.creates = true) {call : Call} {msg : Message .fusaka}
    {ss0 : Substate}
    (hdata : msg.data = call.calldata) (hvalue : msg.value = BitVec.ofNat 256 call.callvalue)
    (hstatic : msg.isStatic = false) (hself : msg.currentTarget = Target.address selfAddress)
    (hcaller : msg.caller = Target.address callerAddress)
    (hbenv : msg.blockEnv = Target.blockEnv) (htx : msg.txEnv = Target.txEnv)
    {b : Nat} (hb : b < p.blocks.length) {bound : Nat} {runChild : MessageRunner .fusaka Nat bound}
    {fin : Evm .fusaka Nat} (hok : OkR fin) {G0 : Nat} (hG0 : G0 < 2 ^ 256)
    (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT)
    {P : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop} (meets : Meets P runChild)
    (hPn : KeepsN P) (hsites : SitesOkN code msg P bound runChild fin)
    (hfinst : ∀ (st : State.TransactionState) (a : Address), FinStore (storeOf st a)) :
    ∀ (n : Nat) (is : List Assemble.Instr) (h : Nat) (known : Known) (ty : List Ty) (k : Nat)
      (S Tw : List Word) (s : State) (pc : Nat) (M : ByteArray) (g : Nat)
      (st : State.TransactionState) (ss : Substate) (rd : ByteArray) (T : RunTable)
      (A : CreateTable) (evm : Evm .fusaka Nat) (within : GasMeter.gasHeld evm.gas ≤ bound),
      is.length < n → blockOkC p c mx b h known ty k is = true → h ≤ S.length →
      S.length + c.need b ≤ h + maxH mx b → KR known S → SR c ty S Tw →
      Seg (bytesOf code) c.offset pc
        (lowerInstrs p c b is ++ lowerFrom p c (b + 1) (p.blocks.drop (b + 1))) E →
      S.length + k ≤ 1000 → M.size ≤ c.top → MemRel s.memory M → Rel msg ss0 st ss s →
      At code msg pc Tw M g st ss rd evm → TabF T A s.world → RdF code T A s.world rd →
      MemBudget G0 M g →
      runFrame (step .fusaka) (step_decreases .fusaka) bound runChild evm within = .ok fin → FinStores T →
      HCl p c code E b is → 1 ≤ (evm.state.getAccount msg.currentTarget).nonce →
      ∃ T' A' r, T.Le T' ∧ A.Le A' ∧ FinStores T' ∧
        (∀ T'' A'', T'.Le T'' → A'.Le A'' →
          SolarTV.EVM.Program.exec (FO code T'' A'') call b is S s = r) ∧
        (∀ res, r = .inl res → PostL call msg.currentTarget ss0 res.2 res.1 fin) ∧
        (∀ y, r = .inr y → (y.1 ≤ p.blocks.length ∧
          (y.1 < p.blocks.length → c.need y.1 ≤ y.2.1.length ∧ y.2.1.length ≤ maxH mx y.1) ∧
          (y.1 = b + 1 ∨ isTarget p c y.1 = true)) ∧
          ∃ (after : Evm .fusaka Nat) (within' : GasMeter.gasHeld after.gas ≤ bound),
            EntCE p c mx code E msg ss0 y after ∧ TabF T' A' y.2.2.world ∧
            RdF code T' A' y.2.2.world after.returnData ∧ after.gas ≤ g ∧
            memoryGasCost after.memory.size + after.gas ≤ G0 ∧
            runFrame (step .fusaka) (step_decreases .fusaka) bound runChild after within' = .ok fin ∧
            1 ≤ (after.state.getAccount msg.currentTarget).nonce)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, is, h, known, ty, k, S, Tw, s, pc, M, g, st, ss, rd, T, A, evm, within, hn, hokC, hh, hu,
      hk, hR, hseg, hstk, htop, hmem, R, hat, hs0, hrd0, hB, hrun, hfin, hcl, hnon => by
    have hTg : T.gases.length = gasReads s.world := hs0.1
    have hge : evm.gas = g := hat.2.2.2.2.2.2.1
    -- The segment with gas to spare for it alone: `K` more than the frame holds.
    generalize hK : 22100 * k + memoryGasCost c.top = K
    have hp := hat.addGas K
    have I : InvE c code E call (lowerInstrs p c b is ++ lowerFrom p c (b + 1)
        (p.blocks.drop (b + 1))) k 0 pc S s M (g + K) :=
      ⟨hseg, hstk, by simp only [Nat.add_zero]; omega, htop, hmem⟩
    have hsim := exec_simCE (mx := mx) G (o := FO code T A) hdata hvalue hstatic hself hcaller
      (FO_ok c code T A).1 hbenv htx (FO_ok c code T A).2 b hb 0 (G0 + K) rd is hcl h known ty S Tw k s pc M
      (g + K) st ss hokC hh hu hk hR I R (by unfold MemBudget at *; omega)
    have hcnt := (execC_agree (Agree.refl (FO code T A) (gasReads s.world) (sent s.world)) call b is S s
      le_rfl le_rfl).2
    have hex : ∀ T'' A'', T.Le T'' → A.Le A'' → SolarTV.EVM.Program.exec (FO code T'' A'') call b is S s =
        match execC (FO code T A) call b is S s with
        | .done r => r
        | .cut i rest S' s' => SolarTV.EVM.Program.exec (FO code T'' A'') call b (i :: rest) S' s' :=
      fun T'' A'' hle hleA => exec_F hle hleA (by omega) (le_of_eq hs0.2.2.1.symm) (le_of_eq hs0.2.2.2.2.2.2.1.symm)
    generalize hr : execC (FO code T A) call b is S s = r at hsim hcnt hex
    cases r with
    | done r =>
      refine ⟨T, A, r, RunTable.Le.refl T, CreateTable.Le.refl A, hfin, fun T'' A'' hle hleA => hex T'' A'' hle hleA,
        fun res hres => ?_, fun y hy => ?_⟩
      · subst hres
        exact lowAt hsim hp within hrun hok
      · subst hy
        obtain ⟨t, S', s'⟩ := y
        obtain ⟨⟨htle, hneedt, hj, hlive⟩, pc', T', M', g', st', ss', hh', hR', E', R', hB'⟩ := hsim
        obtain ⟨e1, r1, he1⟩ := hh' _ hp
        obtain ⟨m, within', hz, hrm⟩ := reaches_lowAt r1 K evm rfl hat within hrun hok
        have hnm := nonce_of_reaches r1 hz hnon
        rw [hz] at he1
        obtain ⟨hatm, hmK⟩ := at_of_addGasR he1
        have hgm := reaches_gas_le r1
        rw [hz] at hgm
        simp only [gas_addGas] at hgm
        have hw1 := execC_world _ _ _ is S s s' (by rw [hr]; rfl)
        refine ⟨⟨htle, hneedt, hj⟩, m, within', ⟨T', pc', M', st', ss', rd, htle, hneedt, hlive, hR', E'.seg,
          E'.le_top, E'.mem, R', hatm⟩, ?_, ?_, by omega,
          by rw [hatm.2.2.2.2.2.1]; unfold MemBudget at hB'; omega, hrm, hnm⟩
        · dsimp only
          rw [hw1]
          exact hs0
        · dsimp only
          rw [hw1, show m.returnData = rd from hatm.2.2.2.2.2.2.2.2.2.2.2.2]
          exact hrd0
    | cut i rest S' s' =>
      obtain ⟨hci, h', known', ty', k', pc', T', M', g', st', ss', hh', hok2, hh2, hu2, hk2, hR',
        I', R', hB', hcl'⟩ := hsim
      -- The segment, moved back to the frame's gas.
      obtain ⟨e1, r1, he1⟩ := hh' _ hp
      obtain ⟨m, within1, hz, hrm⟩ := reaches_lowAt r1 K evm rfl hat within hrun hok
      have hnm := nonce_of_reaches r1 hz hnon
      rw [hz] at he1
      obtain ⟨hatm, hmK⟩ := at_of_addGasR he1
      have hgm := reaches_gas_le r1
      rw [hz] at hgm
      simp only [gas_addGas] at hgm
      have hL := hR'.length
      have hst := I'.stack
      have hc1 := hcnt.1 s' rfl
      have hw1 := execC_world _ _ _ is S s s' (by rw [hr]; rfl)
      have hs1 : TabF T A s'.world := by rw [hw1]; exact hs0
      have hrd1 : RdF code T A s'.world rd := by rw [hw1]; exact hrd0
      have hlen := hcnt.2 _ rest S' s' rfl
      have hmB : MemBudget G0 M' m.gas := by unfold MemBudget at *; omega
      have hci' : isGasI i = true ∨ isLoadI i = true ∨ isStoreI i = true ∨ isRetI i = true ∨
          isRevI i = true ∨ isKecI i = true ∨ isLogI i = true ∨ isCdcI i = true ∨ isScI i = true ∨
          isRdsI i = true ∨ isRdcI i = true ∨ isCallI i = true ∨ isC2I i = true ∨ isCcI i = true := by
        simpa [isCutI, isMemCutI, or_assoc] using hci
      rcases hci' with hgi | hli | hsi | hri | hvi | hki | hlgi | hcdi | hsci | hrdi | hrdci | hcalli |
        hc2i | hcci
      · obtain rfl := isGasI_eq hgi
        obtain ⟨hk1, hok3⟩ := blockOkC_gas hok2
        obtain ⟨hlt, hcode, hseg'⟩ := seg_op (lowerInstrs_gas _ _ _ _) I'.seg
        -- GAS at the frame's gas.
        obtain ⟨h2, m2, within2, hat2, hrun2⟩ :=
          gas_backR hatm hlt hcode (by unfold STACK_LIMIT; omega) within1 hrm hok
        let T1 : RunTable := { T with gases := T.gases ++ [m.gas - 2] }
        have hle1 : T.Le T1 := ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
          List.prefix_refl _, List.prefix_append _ _⟩
        have hv : ∀ T'', T1.Le T'' → T''.gases.getD (gasReads s'.world) 0 = m.gas - 2 := by
          intro T'' hle
          rw [getD_of_prefix hle.2.2.2.2 (by simp [T1]; omega)]
          simp [T1, List.getD_eq_getElem?_getD, hc1.1, ← hTg]
        refine segTR_step hex (segTR (G0 := G0) G hcr hdata hvalue hstatic hself hcaller hbenv
          htx hb hok hG0 hdepth meets hPn hsites hfinst n rest (h' + 1) [] (some false :: ty') (k' - 1)
          (BitVec.ofNat 256 (m.gas - 2) :: S') (BitVec.ofNat 256 (m.gas - 2) :: T')
          { s' with world := s'.world ++ [.read "gas"] } (pc' + 1) M' (m.gas - 2) st' ss' rd T1 A m2
          within2 (by omega) hok3 (by simp; omega) (by simp; omega)
          (KR.nil _) (SR.cons (τ := some false) rfl hR') hseg' (by simp; omega) I'.le_top
          I'.mem ⟨R'.storage, R'.account, logsRel_read _ R'.logs⟩ hat2
          (TabF.gas hs1 (m.gas - 2)) (RdF.append rfl rfl (RdF.mono hle1 (CreateTable.Le.refl A) hrd1))
          (by unfold MemBudget at *; omega) hrun2 (by first | exact hfin | exact hfin.push (hfinst _ _) _ _ (by rw [← (hall _ (RunTable.Le.refl _)).2.1]; exact BitVec.isLt _) | exact hfin.push finStore_zero _ _ (by simp)) (hcl'.rest rfl rfl rfl)
          (nonce_at hatm hat2 hnm))
          (by omega) hle1 (CreateTable.Le.refl A) fun T'' A'' hle hleA => ?_
        show SolarTV.EVM.Program.exec (FO code T'' A'') call b (.effect .gas 0 :: rest) S' s' = _
        rw [exec_gasF (hv T'' hle) (by omega)]

      · -- MLOAD at the frame's gas, at any offset.
        obtain rfl := isLoadI_eq hli
        obtain ⟨hk1, hh1, hdat, htop', hok3⟩ := blockOkC_load hok2
        obtain ⟨hlt, hcode, hseg'⟩ := seg_op (lowerInstrs_load _ _ _ _) I'.seg
        rcases S' with _ | ⟨x, S''⟩
        · simp at hh2; omega
        rcases T' with _ | ⟨x', Tr⟩
        · simp at hL
        obtain rfl := (SR.head hR' hdat).symm
        have hR'' := (SR.uncons.1 hR').2
        simp only [List.length_cons] at hL hst hh2 hu2
        obtain ⟨M2, g2, m2, within2, hmem2, hb2, hg2, hat2, hrun2⟩ :=
          mload_dynR I'.mem hmB (by omega) hatm hlt hcode within1 hrm hok
        refine segTR_step hex (segTR (G0 := G0) G hcr hdata hvalue hstatic hself
          hcaller hbenv htx hb hok hG0 hdepth meets hPn hsites hfinst n rest h' [] (some false :: ty'.drop 1) (k' - 1)
          (s'.memory.load x.toNat :: S'') (s'.memory.load x.toNat :: Tr)
          { s' with memory := s'.memory.expand x.toNat 32 } (pc' + 1) M2 g2 st' ss' rd T A m2
          within2 (by omega) hok3 (by simp; omega) (by simp; omega)
          (KR.nil _) (SR.cons (τ := some false) rfl (by simpa using hR'')) hseg'
          (by simp; omega) (size_le_top hmem2 hb2 hG0 htop') hmem2 ⟨R'.storage, R'.account, R'.logs⟩ hat2
          hs1 hrd1 hb2 hrun2 (by first | exact hfin | exact hfin.push (hfinst _ _) _ _ (by rw [← (hall _ (RunTable.Le.refl _)).2.1]; exact BitVec.isLt _) | exact hfin.push finStore_zero _ _ (by simp)) (hcl'.rest rfl rfl rfl)
          (nonce_at hatm hat2 hnm))
          (by omega) (RunTable.Le.refl T) (CreateTable.Le.refl A) fun T3 A3 hle hleA => ?_
        show SolarTV.EVM.Program.exec (FO code T3 A3) call b (.op .load :: rest) _ s' = _
        rw [exec_loadC (by omega)]
      · -- MSTORE at the frame's gas, at any offset.
        obtain rfl := isStoreI_eq hsi
        obtain ⟨hk1, hh1, hdat, htop', hok3⟩ := blockOkC_store hok2
        obtain ⟨hlt, hcode, hseg'⟩ := seg_op (lowerInstrs_store _ _ _ _) I'.seg
        rcases S' with _ | ⟨x, _ | ⟨y, S''⟩⟩
        · simp at hh2; omega
        · simp at hh2; omega
        rcases T' with _ | ⟨x', _ | ⟨y', Tr⟩⟩
        · simp at hL
        · simp at hL
        have htake := hR'.data hdat
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at htake
        obtain ⟨rfl, rfl, -⟩ := htake
        have hR'' : SR c (ty'.drop 2) S'' Tr := by simpa using SR.drop 2 hR'
        simp only [List.length_cons] at hL hst hh2 hu2
        obtain ⟨M2, g2, m2, within2, hmem2, hb2, hg2, hat2, hrun2⟩ :=
          mstore_dynR I'.mem hmB (by omega) hatm hlt hcode within1 hrm hok
        refine segTR_step hex (segTR (G0 := G0) G hcr hdata hvalue hstatic hself
          hcaller hbenv htx hb hok hG0 hdepth meets hPn hsites hfinst n rest (h' - 2) [] (ty'.drop 2) (k' - 1) S'' Tr
          { s' with memory := s'.memory.store x.toNat y } (pc' + 1) M2 g2 st' ss' rd T A m2
          within2 (by omega) hok3 (by omega) (by omega)
          (KR.nil _) hR'' hseg' (by omega) (size_le_top hmem2 hb2 hG0 htop') hmem2 ⟨R'.storage, R'.account, R'.logs⟩ hat2
          hs1 hrd1 hb2 hrun2 (by first | exact hfin | exact hfin.push (hfinst _ _) _ _ (by rw [← (hall _ (RunTable.Le.refl _)).2.1]; exact BitVec.isLt _) | exact hfin.push finStore_zero _ _ (by simp)) (hcl'.rest rfl rfl rfl)
          (nonce_at hatm hat2 hnm))
          (by omega) (RunTable.Le.refl T) (CreateTable.Le.refl A) fun T3 A3 hle hleA => ?_
        show SolarTV.EVM.Program.exec (FO code T3 A3) call b (.op .store :: rest) _ s' = _
        rw [exec_storeC (by omega)]

      · -- RETURN at the frame's gas, from any range.
        obtain rfl := isRetI_eq hri
        obtain ⟨hh1, hdat⟩ := blockOkC_ret hok2
        obtain ⟨hlt, hcode, -⟩ := seg_op (lowerInstrs_ret _ _ _ _) I'.seg
        rcases S' with _ | ⟨x, _ | ⟨y, S''⟩⟩
        · simp at hh2; omega
        · simp at hh2; omega
        rcases T' with _ | ⟨x', _ | ⟨y', Tr⟩⟩
        · simp at hL
        · simp at hL
        have htake := hR'.data hdat
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at htake
        obtain ⟨rfl, rfl, -⟩ := htake
        have hg := return_backR hatm hlt hcode within1 hrm hok
        refine ⟨T, A, .inl (SolarTV.EVM.Program.output s' (x :: y :: S'') false), RunTable.Le.refl T,
          CreateTable.Le.refl A, hfin, fun T3 A3 hle hleA => ?_, fun res hres => ?_, fun y hy => ?_⟩
        · rw [hex T3 A3 hle hleA]
          rfl
        · obtain rfl := Sum.inl.inj hres
          simp only [SolarTV.EVM.Program.output, Bool.false_eq_true, ↓reduceIte]
          exact lowAt (SpecG.consequence (return_postSG (ss := ss') hlt hcode (by omega) rfl
            (by rw [read_eq I'.mem]; rfl) rfl (R'.slot hself)) (fun _ h => h)
            (fun _ h => ⟨ss', h, R'.logs⟩)) (hatm.addGas 0) within1 hrm hok
        · cases hy
      · -- REVERT at the frame's gas, from any range: the program's revert, with its data.
        obtain rfl := isRevI_eq hvi
        obtain ⟨hh1, hdat⟩ := blockOkC_revert hok2
        obtain ⟨hlt, hcode, -⟩ := seg_op (lowerInstrs_revert _ _ _ _) I'.seg
        rcases S' with _ | ⟨x, _ | ⟨y, S''⟩⟩
        · simp at hh2; omega
        · simp at hh2; omega
        rcases T' with _ | ⟨x', _ | ⟨y', Tr⟩⟩
        · simp at hL
        · simp at hL
        have htake := hR'.data hdat
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at htake
        obtain ⟨rfl, rfl, -⟩ := htake
        have hg := revert_backR hatm hlt hcode within1 hrm hok
        refine ⟨T, A, .inl (SolarTV.EVM.Program.output s' (x :: y :: S'') true), RunTable.Le.refl T,
          CreateTable.Le.refl A, hfin, fun T3 A3 hle hleA => ?_, fun res hres => ?_, fun y hy => ?_⟩
        · rw [hex T3 A3 hle hleA]
          rfl
        · obtain rfl := Sum.inl.inj hres
          simp only [SolarTV.EVM.Program.output, ↓reduceIte]
          exact lowAt (SpecG.consequence (revert_postSG (ss := ss') (by decide) hlt hcode (by omega)
            rfl (by rw [read_eq I'.mem]; rfl) rfl) (fun _ h => h)
            (fun _ h => ⟨ss', h, R'.logs⟩)) (hatm.addGas 0) within1 hrm hok
        · cases hy

      · -- KECCAK256 at the frame's gas, of any range.
        obtain rfl := isKecI_eq hki
        obtain ⟨henv, hk1, hh1, hdat, htop', hok3⟩ := blockOkC_kec hok2
        obtain ⟨hlt, hcode, hseg'⟩ := seg_op (lowerInstrs_kec _ _ _ _) I'.seg
        rcases S' with _ | ⟨x, _ | ⟨y, S''⟩⟩
        · simp at hh2; omega
        · simp at hh2; omega
        rcases T' with _ | ⟨x', _ | ⟨y', Tr⟩⟩
        · simp at hL
        · simp at hL
        have htake := hR'.data hdat
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at htake
        obtain ⟨rfl, rfl, -⟩ := htake
        have hR'' : SR c (ty'.drop 2) S'' Tr := by simpa using SR.drop 2 hR'
        simp only [List.length_cons] at hL hst hh2 hu2
        obtain ⟨m2, within2, hmem2, hb2, hat2, hrun2⟩ :=
          keccak_dynR I'.mem hmB (by omega) hatm hlt hcode within1 hrm hok
        obtain ⟨-, hkec⟩ := (FO_ok c code T A).1 henv
        rw [byteArray_eq_of_map (read_eq I'.mem), ← hkec] at hat2
        refine segTR_step hex (segTR (G0 := G0) G hcr hdata hvalue hstatic hself
          hcaller hbenv htx hb hok hG0 hdepth meets hPn hsites hfinst n rest (h' - 1) [] (some false :: ty'.drop 2) (k' - 1)
          ((FO code T A).keccak ((s'.memory.expand x.toNat y.toNat).read x.toNat y.toNat) :: S'')
          ((FO code T A).keccak ((s'.memory.expand x.toNat y.toNat).read x.toNat y.toNat) :: Tr)
          { s' with memory := s'.memory.expand x.toNat y.toNat } (pc' + 1) _ _ st' ss' rd T A m2
          within2 (by omega) hok3 (by simp; omega) (by simp; omega)
          (KR.nil _) (SR.cons (τ := some false) rfl (by simpa using hR'')) hseg'
          (by simp; omega) (size_le_top hmem2 hb2 hG0 htop') hmem2 ⟨R'.storage, R'.account, R'.logs⟩ hat2
          hs1 hrd1 hb2 hrun2 (by first | exact hfin | exact hfin.push (hfinst _ _) _ _ (by rw [← (hall _ (RunTable.Le.refl _)).2.1]; exact BitVec.isLt _) | exact hfin.push finStore_zero _ _ (by simp)) (hcl'.rest rfl rfl rfl)
          (nonce_at hatm hat2 hnm))
          (by omega) (RunTable.Le.refl T) (CreateTable.Le.refl A) fun T3 A3 hle hleA => ?_
        show SolarTV.EVM.Program.exec (FO code T3 A3) call b (.effect .keccak256 2 :: rest) _ s' = _
        rw [exec_keccakC (by omega)]
        rfl

      · -- LOGn at the frame's gas, of any range.
        obtain ⟨nl, hn4, rfl⟩ := isLogI_eq hlgi
        obtain ⟨hk1, hnh, hdat, htop', hok3⟩ := blockOkC_log hn4 hok2
        obtain ⟨hlt, hcode, hseg'⟩ := seg_op (lowerInstrs_log _ _ _ hn4 _) I'.seg
        rcases S' with _ | ⟨x, _ | ⟨y, S1⟩⟩
        · simp at hh2; omega
        · simp at hh2; omega
        rcases T' with _ | ⟨x', _ | ⟨y', T1⟩⟩
        · simp at hL
        · simp at hL
        simp only [List.length_cons] at hL hst hh2 hu2
        obtain ⟨tops, S2, rfl, hlen⟩ : ∃ tops S2, S1 = tops ++ S2 ∧ tops.length = nl :=
          ⟨S1.take nl, S1.drop nl, (List.take_append_drop nl S1).symm, by simp; omega⟩
        obtain ⟨tops', T2, rfl, hlen'⟩ : ∃ tops' T2, T1 = tops' ++ T2 ∧ tops'.length = nl :=
          ⟨T1.take nl, T1.drop nl, (List.take_append_drop nl T1).symm, by simp; omega⟩
        subst hlen
        have htake := hR'.data hdat
        simp only [List.take_succ_cons, List.cons.injEq, List.take_left' hlen',
          List.take_left' rfl] at htake
        obtain ⟨rfl, rfl, rfl⟩ := htake
        have hR'' : SR c (ty'.drop (tops.length + 2)) S2 T2 := by
          simpa using SR.drop (tops.length + 2) hR'
        simp only [List.length_append] at hL hst hh2 hu2
        obtain ⟨m2, within2, hmem2, hb2, hat2, hrun2⟩ :=
          log_dynR (n := ⟨tops.length, by omega⟩) I'.mem hmB (by omega) hatm rfl hlt hcode
            (decode_log ⟨tops.length, by omega⟩) hstatic within1 hrm hok
        obtain ⟨L, hL1, hL2⟩ := R'.logs
        refine segTR_step hex (segTR (G0 := G0) (ss0 := ss0) G hcr hdata hvalue hstatic hself
          hcaller hbenv htx hb hok hG0 hdepth meets hPn hsites hfinst n rest (h' - (tops.length + 2)) [] (ty'.drop (tops.length + 2))
          (k' - 1) S2 T2
          ⟨s'.memory.expand x.toNat y.toNat, s'.storage, s'.transient,
            s'.world ++ [.log tops ((s'.memory.expand x.toNat y.toNat).read x.toNat y.toNat)]⟩
          (pc' + 1) _ _ st' { ss' with logs := ss'.logs.push ⟨msg.currentTarget,
            tops.map U256.toBeBytes, memoryReadBytes (memoryExtend M' (extendMemory M'.size
              [(x, y)]).expandBy) x.toNat y.toNat⟩ } rd T A m2 within2 (by omega) hok3 (by omega) (by omega)
          (KR.nil _) hR'' hseg' (by omega) (size_le_top hmem2 hb2 hG0 htop') hmem2
          ⟨R'.storage, R'.account, ⟨L ++ [⟨msg.currentTarget, tops.map U256.toBeBytes,
              memoryReadBytes (memoryExtend M' (extendMemory M'.size [(x, y)]).expandBy)
                x.toNat y.toNat⟩], by simp [Array.toList_push, hL1],
              filter_snoc_log ▸ forall₂_snoc hL2 ⟨rfl, rfl, read_eq I'.mem⟩⟩⟩ hat2
          (TabF.log hs1 _ _) (RdF.append rfl rfl hrd1) hb2 hrun2 (by first | exact hfin | exact hfin.push (hfinst _ _) _ _ (by rw [← (hall _ (RunTable.Le.refl _)).2.1]; exact BitVec.isLt _) | exact hfin.push finStore_zero _ _ (by simp)) (hcl'.rest rfl rfl rfl)
          (nonce_at hatm hat2 hnm))
          (by omega) (RunTable.Le.refl T) (CreateTable.Le.refl A) fun T3 A3 hle hleA => ?_
        show SolarTV.EVM.Program.exec (FO code T3 A3) call b
          (.effect (.log tops.length) (tops.length + 2) :: rest) _ s' = _
        rw [exec_logC (by omega)]

      · -- CALLDATACOPY at the frame's gas, of any range.
        obtain rfl := isCdcI_eq hcdi
        obtain ⟨hk1, hh1, hdat, htop', hok3⟩ := blockOkC_cdc hok2
        obtain ⟨hlt, hcode, hseg'⟩ := seg_op (lowerInstrs_cdc _ _ _ _) I'.seg
        rcases S' with _ | ⟨x, _ | ⟨y, _ | ⟨z, S''⟩⟩⟩
        · simp at hh2; omega
        · simp at hh2; omega
        · simp at hh2; omega
        rcases T' with _ | ⟨x', _ | ⟨y', _ | ⟨z', Tr⟩⟩⟩
        · simp at hL
        · simp at hL
        · simp at hL
        have htake := hR'.data hdat
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at htake
        obtain ⟨rfl, rfl, rfl, -⟩ := htake
        have hR'' : SR c (ty'.drop 3) S'' Tr := by simpa using SR.drop 3 hR'
        simp only [List.length_cons] at hL hst hh2 hu2
        obtain ⟨M2, g2, m2, within2, hmem2, hb2, hg2, hat2, hrun2⟩ :=
          cdc_dynR hdata I'.mem hmB (by omega) hatm hlt hcode within1 hrm hok
        refine segTR_step hex (segTR (G0 := G0) (ss0 := ss0) G hcr hdata hvalue
          hstatic hself hcaller hbenv htx hb hok hG0 hdepth meets hPn hsites hfinst n rest (h' - 3) [] (ty'.drop 3) (k' - 1) S'' Tr
          { s' with
            memory := s'.memory.write x.toNat z.toNat
              (fun i => SolarTV.Machine.calldataByte call (y.toNat + i)) } (pc' + 1) M2 g2 st' ss' rd T A m2
          within2 (by omega) hok3 (by omega) (by omega)
          (KR.nil _) hR'' hseg' (by omega) (size_le_top hmem2 hb2 hG0 htop') hmem2 ⟨R'.storage, R'.account, R'.logs⟩ hat2
          hs1 hrd1 hb2 hrun2 (by first | exact hfin | exact hfin.push (hfinst _ _) _ _ (by rw [← (hall _ (RunTable.Le.refl _)).2.1]; exact BitVec.isLt _) | exact hfin.push finStore_zero _ _ (by simp)) (hcl'.rest rfl rfl rfl)
          (nonce_at hatm hat2 hnm))
          (by omega) (RunTable.Le.refl T) (CreateTable.Le.refl A) fun T3 A3 hle hleA => ?_
        show SolarTV.EVM.Program.exec (FO code T3 A3) call b (.effect .calldatacopy 3 :: rest) _ s' = _
        rw [exec_cdcC (by omega)]
      · -- STATICCALL: the checker refuses it in a program that creates.
        exact absurd (blockOkC_noSc_creates hsci hok2) (by simp [hcr])
      · -- RETURNDATASIZE at the frame's gas: the size of the frame's return data, the tables'.
        obtain rfl := isRdsI_eq hrdi
        obtain ⟨-, hk1, hok3⟩ := blockOkC_rds hok2
        obtain ⟨hlt, hcode, hseg'⟩ := seg_op (AssembleCallSeg.lowerInstrs_rds _ _ _ _) I'.seg
        obtain ⟨h2, m2, within2, hat2, hrun2⟩ :=
          rds_backR hatm hlt hcode (by unfold STACK_LIMIT; omega) within1 hrm hok
        have hv : ∀ T3 A3, T.Le T3 → A.Le A3 →
            (FO code T3 A3).env "returndatasize" s'.world [] = BitVec.ofNat 256 rd.size := by
          intro T3 A3 hle hleA
          have h1 := (hrd1 T3 A3 hle hleA).1
          simp only [returndataSize] at h1
          have hlt' : rd.size < 2 ^ 256 := by rw [← h1]; exact BitVec.isLt _
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, h1, Nat.mod_eq_of_lt hlt']
        refine segTR_step hex (segTR (G0 := G0) G hcr hdata hvalue
          hstatic hself hcaller hbenv htx hb hok hG0 hdepth meets hPn hsites hfinst n rest (h' + 1) []
          (some false :: ty') (k' - 1) (BitVec.ofNat 256 rd.size :: S')
          (BitVec.ofNat 256 rd.size :: T') s' (pc' + 1) M' (m.gas - 2) st' ss' rd T A m2 within2
          (by omega) hok3 (by simp; omega) (by simp; omega) (KR.nil _)
          (SR.cons (τ := some false) rfl hR') hseg' (by simp; omega) I'.le_top I'.mem R' hat2 hs1
          hrd1 (by unfold MemBudget at *; omega) hrun2 (by first | exact hfin | exact hfin.push (hfinst _ _) _ _ (by rw [← (hall _ (RunTable.Le.refl _)).2.1]; exact BitVec.isLt _) | exact hfin.push finStore_zero _ _ (by simp)) (hcl'.rest rfl rfl rfl)
          (nonce_at hatm hat2 hnm))
          (by omega) (RunTable.Le.refl T) (CreateTable.Le.refl A) fun T3 A3 hle hleA => ?_
        show SolarTV.EVM.Program.exec (FO code T3 A3) call b (.effect .returndatasize 0 :: rest) S' s' = _
        rw [AssembleCallSeg.exec_rdsC (hv T3 A3 hle hleA) (by omega)]
      · -- RETURNDATACOPY at the frame's gas, of any range within the return data.
        obtain rfl := isRdcI_eq hrdci
        obtain ⟨-, hk1, hh1, hdat, htop', hok3⟩ := blockOkC_rdc hok2
        obtain ⟨hlt, hcode, hseg'⟩ := seg_op (AssembleCallSeg.lowerInstrs_rdc _ _ _ _) I'.seg
        rcases S' with _ | ⟨x, _ | ⟨y, _ | ⟨z, S''⟩⟩⟩
        · simp at hh2; omega
        · simp at hh2; omega
        · simp at hh2; omega
        rcases T' with _ | ⟨x', _ | ⟨y', _ | ⟨z', Tr⟩⟩⟩
        · simp at hL
        · simp at hL
        · simp at hL
        have htake := hR'.data hdat
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at htake
        obtain ⟨rfl, rfl, rfl, -⟩ := htake
        have hR'' : SR c (ty'.drop 3) S'' Tr := by simpa using SR.drop 3 hR'
        simp only [List.length_cons] at hL hst hh2 hu2
        obtain ⟨hfit, M2, g2, m2, within2, hmem2, hb2, hg2, hat2, hrun2⟩ :=
          rdc_dynR I'.mem hmB (by omega) (hrd1 T A (RunTable.Le.refl T)
            (CreateTable.Le.refl A)) hatm hlt hcode within1 hrm hok
        have hext : ∀ T3 A3, T.Le T3 → A.Le A3 → returndataByte (FO code T3 A3) s'.world =
            returndataByte (FO code T A) s'.world := by
          intro T3 A3 hle hleA
          funext i
          simp only [returndataByte]
          rw [createTable_agree (baseF code) hle hleA (le_of_eq hs1.1.symm) (le_of_eq hs1.2.2.1.symm)
            (le_of_eq hs1.2.2.2.2.2.2.1.symm)]
        refine segTR_step hex (segTR (G0 := G0) G hcr hdata hvalue
          hstatic hself hcaller hbenv htx hb hok hG0 hdepth meets hPn hsites hfinst n rest (h' - 3) [] (ty'.drop 3)
          (k' - 1) S'' Tr
          { s' with
            memory := s'.memory.write x.toNat z.toNat
              (fun i => returndataByte (FO code T A) s'.world (y.toNat + i)) } (pc' + 1) M2 g2 st' ss' rd
          T A m2 within2 (by omega) hok3 (by omega) (by omega)
          (KR.nil _) hR'' hseg' (by omega) (size_le_top hmem2 hb2 hG0 htop') hmem2 ⟨R'.storage, R'.account, R'.logs⟩ hat2
          hs1 hrd1 hb2 hrun2 (by first | exact hfin | exact hfin.push (hfinst _ _) _ _ (by rw [← (hall _ (RunTable.Le.refl _)).2.1]; exact BitVec.isLt _) | exact hfin.push finStore_zero _ _ (by simp)) (hcl'.rest rfl rfl rfl)
          (nonce_at hatm hat2 hnm))
          (by omega) (RunTable.Le.refl T) (CreateTable.Le.refl A) fun T3 A3 hle hleA => ?_
        show SolarTV.EVM.Program.exec (FO code T3 A3) call b (.effect .returndatacopy 3 :: rest) _ s' = _
        rw [AssembleCallSeg.exec_rdcC (by rw [(hrd1 T3 A3 hle hleA).1]; exact hfit)
          (by omega), hext T3 A3 hle hleA]
      · -- CALL at the frame's gas: the callee's flag, output and the storage after join the table.
        obtain rfl := isCallI_eq hcalli
        obtain ⟨-, -, hk1, hh1, hdat, htop', hok3⟩ := blockOkC_call hok2
        obtain ⟨hlt, hcode, hseg'⟩ := seg_op (lowerInstrs_call _ _ _ _) I'.seg
        rcases S' with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, S''⟩⟩⟩⟩⟩⟩⟩
        all_goals (first | (simp at hh2; omega) | skip)
        rcases T' with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, Tr⟩⟩⟩⟩⟩⟩⟩
        all_goals (first | (simp at hL; done) | skip)
        have htake := hR'.data hdat
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at htake
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := htake
        have hR'' : SR c (ty'.drop 7) S'' Tr := by simpa using SR.drop 7 hR'
        simp only [List.length_cons] at hL hst hh2 hu2
        obtain ⟨ok, out, s2, st2, ss2, M2, g2, m2, within2, hall, hw, hmem2, R2, hb2, hg2, hat2,
            hrun2, hnst⟩ : ∃ (ok : Bool) (out : ByteArray) (s2 : State) (st2 : State.TransactionState)
            (ss2 : Substate) (M2 : ByteArray) (g2 : Nat) (m2 : Evm .fusaka Nat)
            (within2 : GasMeter.gasHeld m2.gas ≤ bound),
            (∀ T'', (pushCall T ok out (storeOf st2 msg.currentTarget)).Le T'' →
              Effect.apply (tableOracle (baseF code) T'') call (.call .call)
                [x1, x2, x3, x4, x5, x6, x7] s' = some (some (if ok then 1 else 0), s2) ∧
                RdRel (tableOracle (baseF code) T'') s2.world out) ∧
            s2.world = callWorld s' x1 x2 x3 x4 x5 x6 x7 ∧ MemRel s2.memory M2 ∧
            Rel msg ss0 st2 ss2 s2 ∧ MemBudget G0 M2 g2 ∧ g2 ≤ m.gas ∧
            At code msg (pc' + 1) ((if ok then 1 else 0) :: Tr) M2 g2 st2 ss2 out m2 ∧
            runFrame (step .fusaka) (step_decreases .fusaka) bound runChild m2 within2 = .ok fin ∧
            (st'.getAccount msg.currentTarget).nonce ≤ (st2.getAccount msg.currentTarget).nonce := by
          have hnst' : 1 ≤ (st'.getAccount msg.currentTarget).nonce := by
            rw [← At.state_eq hatm]; exact hnm
          by_cases hv : x3 = 0
          · subst hv
            obtain ⟨ok, out, s2, st2, ss2, M2, g2, m2, within2, hall, hw, hmem2, R2, hb2, hg2, hat2,
              hrun2, hnst⟩ := call0_cutQN (baseF code) T I'.mem R' hmB (by omega) hatm hlt hcode hstatic
                hdepth meets hPn (hsites.call0 hatm hlt hcode hrm hnst') within1 hrm hok
                hs1.2.1 hs1.2.2.1 hs1.2.2.2.1 hs1.2.2.2.2.1
            exact ⟨ok, out, s2, st2, ss2, M2, g2, m2, within2, fun T'' hle => hall T'' hle, hw,
              hmem2, R2, hb2, hg2, hat2, hrun2, hnst⟩
          · obtain ⟨cc, hcc, hdel, hq⟩ := hsites.callV hatm hlt hcode hv hrm hnst'
            obtain ⟨ok, out, s2, st2, ss2, M2, g2, m2, within2, hall, hw, hmem2, R2, hb2, hg2, hat2,
              hrun2, hnst⟩ := callValue_cutQN (baseF code) T I'.mem R' hmB (by omega) hatm hlt hcode hv
                hstatic hcc hdel hdepth meets hPn hq
                within1 hrm hok hs1.2.1 hs1.2.2.1 hs1.2.2.2.1 hs1.2.2.2.2.1
            exact ⟨ok, out, s2, st2, ss2, M2, g2, m2, within2, fun T'' hle => hall T'' hle, hw,
              hmem2, R2, hb2, hg2, hat2, hrun2, hnst⟩
        have hle1 := le_pushCall T ok out (storeOf st2 msg.currentTarget)
        have hT1 : TabF (pushCall T ok out (storeOf st2 msg.currentTarget)) A s2.world := by
          rw [hw]
          exact TabF.call hs1 ok out _ .call [x1, x2, x3] _ _ _
        have hRd1 : RdF code (pushCall T ok out (storeOf st2 msg.currentTarget)) A s2.world out := by
          intro T'' A'' h1 _
          have hl : lastCreate s2.world = false := by
            rw [hw]
            simp [callWorld, lastCreate, List.filter_append, Event.sends]
          exact rdRel_FO_of_table hl (hall T'' h1).2
        refine segTR_step hex (segTR (G0 := G0) G hcr hdata hvalue
          hstatic hself hcaller hbenv htx hb hok hG0 hdepth meets hPn hsites hfinst n rest (h' - 6) []
          (some false :: ty'.drop 7) (k' - 1) ((if ok then 1 else 0) :: S'')
          ((if ok then 1 else 0) :: Tr) s2 (pc' + 1) M2 g2 st2 ss2 out _ A m2 within2 (by omega)
          hok3 (by simp; omega) (by simp; omega) (KR.nil _) (SR.cons (τ := some false) rfl hR'')
          hseg' (by simp; omega) (size_le_top hmem2 hb2 hG0 htop') hmem2 R2 hat2 hT1 hRd1 hb2 hrun2 (by first | exact hfin | exact hfin.push (hfinst _ _) _ _ (by rw [← (hall _ (RunTable.Le.refl _)).2.1]; exact BitVec.isLt _) | exact hfin.push finStore_zero _ _ (by simp)) (hcl'.rest rfl rfl rfl)
          (nonce_at_le hatm hat2 hnst hnm))
          (by omega) hle1 (CreateTable.Le.refl A) fun T3 A3 hle hleA => ?_
        show SolarTV.EVM.Program.exec (FO code T3 A3) call b
          (.effect (.call .call) 7 :: rest) _ s' = _
        have happ3 : Effect.apply (FO code T3 A3) call (.call .call) [x1, x2, x3, x4, x5, x6, x7] s' =
            some (some (if ok then 1 else 0), s2) := by
          rw [apply_call_createOracle]
          exact (hall T3 hle).1
        rw [exec_callC happ3 (by omega)]
      · -- CREATE2 at the frame's gas: its word, return data and the storage after join the
        -- creation table, and an entry at its message the run table.
        obtain rfl := isC2I_eq hc2i
        obtain ⟨-, -, hk1, hh1, hdat, htop', hok3⟩ := blockOkC_c2 hok2
        obtain ⟨hlt, hcode, hseg'⟩ := seg_op (lowerInstrs_c2 _ _ _ _) I'.seg
        rcases S' with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, S''⟩⟩⟩⟩
        all_goals (first | (simp at hh2; omega) | skip)
        rcases T' with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, Tr⟩⟩⟩⟩
        all_goals (first | (simp at hL; done) | skip)
        have htake := hR'.data hdat
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at htake
        obtain ⟨rfl, rfl, rfl, rfl, -⟩ := htake
        have hR'' : SR c (ty'.drop 4) S'' Tr := by simpa using SR.drop 4 hR'
        simp only [List.length_cons] at hL hst hh2 hu2
        have hle1 := le_pushCall T false .empty (fun _ => 0)
        obtain ⟨r0, out, st2, ss2, M2, g2, m2, within2, hall, hmem2, R2, hb2, hg2, hat2, hrun2, hnst⟩ :=
          create2_cutQN (tableOracle (baseF code) (pushCall T false .empty (fun _ => 0))) A I'.mem R'
            hmB hG0 hatm hlt hcode hstatic meets hPn (hsites.create2 hatm hlt hcode hrm)
            within1 hrm hok hs1.2.2.2.2.2.1 hs1.2.2.2.2.2.2.1 hs1.2.2.2.2.2.2.2
        have hleA1 := CreateTable.le_push A r0 out (storeOf st2 msg.currentTarget)
        have hT1 : TabF (pushCall T false .empty (fun _ => 0))
            (A.push r0 out (storeOf st2 msg.currentTarget))
            (postCreate (tableOracle (baseF code) (pushCall T false .empty (fun _ => 0))) s'
              (storeOf st2 msg.currentTarget) x1 x2 x3 x4).world :=
          TabF.create hs1 r0 out _ [x1, x4] _ _ _
        have hRd1 : RdF code (pushCall T false .empty (fun _ => 0))
            (A.push r0 out (storeOf st2 msg.currentTarget))
            (postCreate (tableOracle (baseF code) (pushCall T false .empty (fun _ => 0))) s'
              (storeOf st2 msg.currentTarget) x1 x2 x3 x4).world out := by
          intro T'' A'' _ h2
          have hl : lastCreate (createWorld s' x1 x2 x3 x4) = true := by
            simp [createWorld]
          exact rdRel_FO_of_create hl (hall A'' h2).2
        refine segTR_step hex (segTR (G0 := G0) G hcr hdata hvalue
          hstatic hself hcaller hbenv htx hb hok hG0 hdepth meets hPn hsites hfinst n rest (h' - 3) []
          (some false :: ty'.drop 4) (k' - 1) (r0 :: S'') (r0 :: Tr) _ (pc' + 1) M2 g2 st2 ss2 out _
          _ m2 within2 (by omega) hok3 (by simp; omega) (by simp; omega) (KR.nil _)
          (SR.cons (τ := some false) rfl hR'') hseg' (by simp; omega) (size_le_top hmem2 hb2 hG0 htop') hmem2 R2 hat2 hT1 hRd1 hb2 hrun2 (by first | exact hfin | exact hfin.push (hfinst _ _) _ _ (by rw [← (hall _ (RunTable.Le.refl _)).2.1]; exact BitVec.isLt _) | exact hfin.push finStore_zero _ _ (by simp)) (hcl'.rest rfl rfl rfl)
          (nonce_at_le hatm hat2 hnst hnm))
          (by omega) hle1 hleA1 fun T3 A3 hle hleA => ?_
        show SolarTV.EVM.Program.exec (FO code T3 A3) call b (.effect .create2 4 :: rest) _ s' = _
        have hlA := hleA.2.2.length_le
        simp only [CreateTable.push, List.length_append, List.length_singleton] at hlA
        have htr := hs1.2.2.2.2.1
        have hAst := hs1.2.2.2.2.2.2.2
        have hsent : sent s'.world < (pushCall T false .empty (fun _ => 0)).transients.length := by
          simp only [pushCall, List.length_append, List.length_singleton]
          omega
        have happ3 : Effect.apply (FO code T3 A3) call .create2 [x1, x2, x3, x4] s' =
            some (some r0, postCreate (tableOracle (baseF code) (pushCall T false .empty (fun _ => 0)))
              s' (storeOf st2 msg.currentTarget) x1 x2 x3 x4) := by
          rw [create2_table hle hsent (by omega)]
          exact (hall A3 hleA).1
        rw [exec_c2C happ3 (by omega)]
      · -- CODECOPY at the frame's gas, at the code offset the checker knows.
        obtain rfl := isCcI_eq hcci
        obtain ⟨-, -, ⟨x0, off0, t0, rfl, hoff⟩, hk1, hh1, hdat, htop', hok3⟩ := blockOkC_cc hok2
        obtain ⟨hlt, hcode, hseg'⟩ := seg_op (lowerInstrs_cc _ _ _ _) I'.seg
        rcases S' with _ | ⟨x, _ | ⟨y, _ | ⟨z, S''⟩⟩⟩
        all_goals (first | (simp at hh2; omega) | skip)
        rcases T' with _ | ⟨x', _ | ⟨y', _ | ⟨z', Tr⟩⟩⟩
        all_goals (first | (simp at hL; done) | skip)
        have hu : off0 = y := by simpa [kAt] using (hk2 1 off0 (by simp [kAt])).symm
        obtain rfl := hu
        have htake := hR'.data hdat
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at htake
        obtain ⟨rfl, rfl, rfl, -⟩ := htake
        have hR'' : SR c (ty'.drop 3) S'' Tr := by simpa using SR.drop 3 hR'
        simp only [List.length_cons] at hL hst hh2 hu2
        obtain ⟨M2, g2, m2, within2, -, hmem2, R2, hb2, hg2, hat2, hrun2⟩ :=
          codecopy_cutR (call := call) (FO_codeOk code T A) hoff I'.mem R' hmB hG0 hatm hlt hcode
            within1 hrm hok
        refine segTR_step hex (segTR (G0 := G0) G hcr hdata hvalue
          hstatic hself hcaller hbenv htx hb hok hG0 hdepth meets hPn hsites hfinst n rest (h' - 3) []
          (ty'.drop 3) (k' - 1) S'' Tr _ (pc' + 1) M2 g2 st'
          ss' rd T A m2 within2 (by omega) hok3 (by omega) (by omega) (KR.nil _) hR'' hseg'
          (by omega) (size_le_top hmem2 hb2 hG0 htop') hmem2 R2 hat2 hs1 hrd1 hb2 hrun2 (by first | exact hfin | exact hfin.push (hfinst _ _) _ _ (by rw [← (hall _ (RunTable.Le.refl _)).2.1]; exact BitVec.isLt _) | exact hfin.push finStore_zero _ _ (by simp)) (hcl'.rest rfl rfl rfl)
          (nonce_at hatm hat2 hnm))
          (by omega) (RunTable.Le.refl T) (CreateTable.Le.refl A) fun T3 A3 hle hleA => ?_
        show SolarTV.EVM.Program.exec (FO code T3 A3) call b (.effect .codecopy 3 :: rest) _ s' = _
        rw [exec_codecopy (by omega), codeCopied_FO code T T3 A A3]


set_option maxRecDepth 8000 in
/-- **`segTR` for a run that logs nothing and a program whose CALLs send no value**: the same reading,
with `SitesOkV` for `SitesOkN`. At a CALL the callee's logs come from the run's end
(`AssembleTraceCutQV.call0_cutQNV`: the last frame has logged nothing), and a CALL with value never
comes up: the program puts `PUSH 0` right before each CALL's address and GAS (`AssembleTraceValue.patGo`,
with the stack's `Inv` carried from item to item), so the value is `0`. -/
theorem segTV {p : Assemble.Program} {c : Cert} {mx : List Nat} {code : ByteArray} {E : Nat}
    (G : GlobTE p c code E) (hcr : c.creates = true) {call : Call} {msg : Message .fusaka}
    {ss0 : Substate}
    (hdata : msg.data = call.calldata) (hvalue : msg.value = BitVec.ofNat 256 call.callvalue)
    (hstatic : msg.isStatic = false) (hself : msg.currentTarget = Target.address selfAddress)
    (hcaller : msg.caller = Target.address callerAddress)
    (hbenv : msg.blockEnv = Target.blockEnv) (htx : msg.txEnv = Target.txEnv)
    {b : Nat} (hb : b < p.blocks.length) {bound : Nat} {runChild : MessageRunner .fusaka Nat bound}
    {fin : Evm .fusaka Nat} (hok : OkR fin) {G0 : Nat} (hG0 : G0 < 2 ^ 256)
    (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT)
    {P : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop} (meets : Meets P runChild)
    (hPn : KeepsN P) (hsites : SitesOkV code msg P bound runChild fin)
    (hfinL : fin.substate.logs.toList = [])
    (hfinst : ∀ (st : State.TransactionState) (a : Address), FinStore (storeOf st a)) :
    ∀ (n : Nat) (is : List Assemble.Instr) (h : Nat) (known : Known) (ty : List Ty) (k : Nat)
      (S Tw : List Word) (s : State) (pc : Nat) (M : ByteArray) (g : Nat)
      (st : State.TransactionState) (ss : Substate) (rd : ByteArray) (T : RunTable)
      (A : CreateTable) (evm : Evm .fusaka Nat) (within : GasMeter.gasHeld evm.gas ≤ bound)
      (a0 b0 c0 : Option Assemble.Instr),
      is.length < n → blockOkC p c mx b h known ty k is = true → h ≤ S.length →
      S.length + c.need b ≤ h + maxH mx b → KR known S → SR c ty S Tw →
      Seg (bytesOf code) c.offset pc
        (lowerInstrs p c b is ++ lowerFrom p c (b + 1) (p.blocks.drop (b + 1))) E →
      S.length + k ≤ 1000 → M.size ≤ c.top → MemRel s.memory M → Rel msg ss0 st ss s →
      At code msg pc Tw M g st ss rd evm → TabF T A s.world → RdF code T A s.world rd →
      MemBudget G0 M g →
      runFrame (step .fusaka) (step_decreases .fusaka) bound runChild evm within = .ok fin → FinStores T →
      HCl p c code E b is → 1 ≤ (evm.state.getAccount msg.currentTarget).nonce →
      patGo a0 b0 c0 is = true → AssembleTraceValue.Inv a0 b0 c0 S →
      ∃ T' A' r, T.Le T' ∧ A.Le A' ∧ FinStores T' ∧
        (∀ T'' A'', T'.Le T'' → A'.Le A'' →
          SolarTV.EVM.Program.exec (FO code T'' A'') call b is S s = r) ∧
        (∀ res, r = .inl res → PostL call msg.currentTarget ss0 res.2 res.1 fin) ∧
        (∀ y, r = .inr y → (y.1 ≤ p.blocks.length ∧
          (y.1 < p.blocks.length → c.need y.1 ≤ y.2.1.length ∧ y.2.1.length ≤ maxH mx y.1) ∧
          (y.1 = b + 1 ∨ isTarget p c y.1 = true)) ∧
          ∃ (after : Evm .fusaka Nat) (within' : GasMeter.gasHeld after.gas ≤ bound),
            EntCE p c mx code E msg ss0 y after ∧ TabF T' A' y.2.2.world ∧
            RdF code T' A' y.2.2.world after.returnData ∧ after.gas ≤ g ∧
            memoryGasCost after.memory.size + after.gas ≤ G0 ∧
            runFrame (step .fusaka) (step_decreases .fusaka) bound runChild after within' = .ok fin ∧
            1 ≤ (after.state.getAccount msg.currentTarget).nonce)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, is, h, known, ty, k, S, Tw, s, pc, M, g, st, ss, rd, T, A, evm, within, a0, b0, c0, hn, hokC, hh, hu,
      hk, hR, hseg, hstk, htop, hmem, R, hat, hs0, hrd0, hB, hrun, hfin, hcl, hnon, hpat, hinv => by
    have hTg : T.gases.length = gasReads s.world := hs0.1
    have hge : evm.gas = g := hat.2.2.2.2.2.2.1
    -- The segment with gas to spare for it alone: `K` more than the frame holds.
    generalize hK : 22100 * k + memoryGasCost c.top = K
    have hp := hat.addGas K
    have I : InvE c code E call (lowerInstrs p c b is ++ lowerFrom p c (b + 1)
        (p.blocks.drop (b + 1))) k 0 pc S s M (g + K) :=
      ⟨hseg, hstk, by simp only [Nat.add_zero]; omega, htop, hmem⟩
    have hsim := exec_simCE (mx := mx) G (o := FO code T A) hdata hvalue hstatic hself hcaller
      (FO_ok c code T A).1 hbenv htx (FO_ok c code T A).2 b hb 0 (G0 + K) rd is hcl h known ty S Tw k s pc M
      (g + K) st ss hokC hh hu hk hR I R (by unfold MemBudget at *; omega)
    have hcnt := (execC_agree (Agree.refl (FO code T A) (gasReads s.world) (sent s.world)) call b is S s
      le_rfl le_rfl).2
    have hex : ∀ T'' A'', T.Le T'' → A.Le A'' → SolarTV.EVM.Program.exec (FO code T'' A'') call b is S s =
        match execC (FO code T A) call b is S s with
        | .done r => r
        | .cut i rest S' s' => SolarTV.EVM.Program.exec (FO code T'' A'') call b (i :: rest) S' s' :=
      fun T'' A'' hle hleA => exec_F hle hleA (by omega) (le_of_eq hs0.2.2.1.symm) (le_of_eq hs0.2.2.2.2.2.2.1.symm)
    generalize hr : execC (FO code T A) call b is S s = r at hsim hcnt hex
    cases r with
    | done r =>
      refine ⟨T, A, r, RunTable.Le.refl T, CreateTable.Le.refl A, hfin, fun T'' A'' hle hleA => hex T'' A'' hle hleA,
        fun res hres => ?_, fun y hy => ?_⟩
      · subst hres
        exact lowAt hsim hp within hrun hok
      · subst hy
        obtain ⟨t, S', s'⟩ := y
        obtain ⟨⟨htle, hneedt, hj, hlive⟩, pc', T', M', g', st', ss', hh', hR', E', R', hB'⟩ := hsim
        obtain ⟨e1, r1, he1⟩ := hh' _ hp
        obtain ⟨m, within', hz, hrm⟩ := reaches_lowAt r1 K evm rfl hat within hrun hok
        have hnm := nonce_of_reaches r1 hz hnon
        rw [hz] at he1
        obtain ⟨hatm, hmK⟩ := at_of_addGasR he1
        have hgm := reaches_gas_le r1
        rw [hz] at hgm
        simp only [gas_addGas] at hgm
        have hw1 := execC_world _ _ _ is S s s' (by rw [hr]; rfl)
        refine ⟨⟨htle, hneedt, hj⟩, m, within', ⟨T', pc', M', st', ss', rd, htle, hneedt, hlive, hR', E'.seg,
          E'.le_top, E'.mem, R', hatm⟩, ?_, ?_, by omega,
          by rw [hatm.2.2.2.2.2.1]; unfold MemBudget at hB'; omega, hrm, hnm⟩
        · dsimp only
          rw [hw1]
          exact hs0
        · dsimp only
          rw [hw1, show m.returnData = rd from hatm.2.2.2.2.2.2.2.2.2.2.2.2]
          exact hrd0
    | cut i rest S' s' =>
      obtain ⟨a1, b1, c1, hinv1, hpat1⟩ := AssembleTraceValue.execC_pat is a0 b0 c0 S s hpat hinv hr
      have hpatR := AssembleTraceValue.patGo_rest hpat1
      obtain ⟨hci, h', known', ty', k', pc', T', M', g', st', ss', hh', hok2, hh2, hu2, hk2, hR',
        I', R', hB', hcl'⟩ := hsim
      -- The segment, moved back to the frame's gas.
      obtain ⟨e1, r1, he1⟩ := hh' _ hp
      obtain ⟨m, within1, hz, hrm⟩ := reaches_lowAt r1 K evm rfl hat within hrun hok
      have hnm := nonce_of_reaches r1 hz hnon
      rw [hz] at he1
      obtain ⟨hatm, hmK⟩ := at_of_addGasR he1
      have hgm := reaches_gas_le r1
      rw [hz] at hgm
      simp only [gas_addGas] at hgm
      have hL := hR'.length
      have hst := I'.stack
      have hc1 := hcnt.1 s' rfl
      have hw1 := execC_world _ _ _ is S s s' (by rw [hr]; rfl)
      have hs1 : TabF T A s'.world := by rw [hw1]; exact hs0
      have hrd1 : RdF code T A s'.world rd := by rw [hw1]; exact hrd0
      have hlen := hcnt.2 _ rest S' s' rfl
      have hmB : MemBudget G0 M' m.gas := by unfold MemBudget at *; omega
      have hci' : isGasI i = true ∨ isLoadI i = true ∨ isStoreI i = true ∨ isRetI i = true ∨
          isRevI i = true ∨ isKecI i = true ∨ isLogI i = true ∨ isCdcI i = true ∨ isScI i = true ∨
          isRdsI i = true ∨ isRdcI i = true ∨ isCallI i = true ∨ isC2I i = true ∨ isCcI i = true := by
        simpa [isCutI, isMemCutI, or_assoc] using hci
      rcases hci' with hgi | hli | hsi | hri | hvi | hki | hlgi | hcdi | hsci | hrdi | hrdci | hcalli |
        hc2i | hcci
      · obtain rfl := isGasI_eq hgi
        obtain ⟨hk1, hok3⟩ := blockOkC_gas hok2
        obtain ⟨hlt, hcode, hseg'⟩ := seg_op (lowerInstrs_gas _ _ _ _) I'.seg
        -- GAS at the frame's gas.
        obtain ⟨h2, m2, within2, hat2, hrun2⟩ :=
          gas_backR hatm hlt hcode (by unfold STACK_LIMIT; omega) within1 hrm hok
        let T1 : RunTable := { T with gases := T.gases ++ [m.gas - 2] }
        have hle1 : T.Le T1 := ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
          List.prefix_refl _, List.prefix_append _ _⟩
        have hv : ∀ T'', T1.Le T'' → T''.gases.getD (gasReads s'.world) 0 = m.gas - 2 := by
          intro T'' hle
          rw [getD_of_prefix hle.2.2.2.2 (by simp [T1]; omega)]
          simp [T1, List.getD_eq_getElem?_getD, hc1.1, ← hTg]
        refine segTR_step hex (segTV (G0 := G0) G hcr hdata hvalue hstatic hself hcaller hbenv
          htx hb hok hG0 hdepth meets hPn hsites hfinL hfinst n rest (h' + 1) [] (some false :: ty') (k' - 1)
          (BitVec.ofNat 256 (m.gas - 2) :: S') (BitVec.ofNat 256 (m.gas - 2) :: T')
          { s' with world := s'.world ++ [.read "gas"] } (pc' + 1) M' (m.gas - 2) st' ss' rd T1 A m2
          within2 b1 c1 (some _) (by omega) hok3 (by simp; omega) (by simp; omega)
          (KR.nil _) (SR.cons (τ := some false) rfl hR') hseg' (by simp; omega) I'.le_top
          I'.mem ⟨R'.storage, R'.account, logsRel_read _ R'.logs⟩ hat2
          (TabF.gas hs1 (m.gas - 2)) (RdF.append rfl rfl (RdF.mono hle1 (CreateTable.Le.refl A) hrd1))
          (by unfold MemBudget at *; omega) hrun2 (by first | exact hfin | exact hfin.push (hfinst _ _) _ _ (by rw [← (hall _ (RunTable.Le.refl _)).2.1]; exact BitVec.isLt _) | exact hfin.push finStore_zero _ _ (by simp)) (hcl'.rest rfl rfl rfl)
          (nonce_at hatm hat2 hnm) hpatR (AssembleTraceValue.inv_gas _ hinv1))
          (by omega) hle1 (CreateTable.Le.refl A) fun T'' A'' hle hleA => ?_
        show SolarTV.EVM.Program.exec (FO code T'' A'') call b (.effect .gas 0 :: rest) S' s' = _
        rw [exec_gasF (hv T'' hle) (by omega)]

      · -- MLOAD at the frame's gas, at any offset.
        obtain rfl := isLoadI_eq hli
        obtain ⟨hk1, hh1, hdat, htop', hok3⟩ := blockOkC_load hok2
        obtain ⟨hlt, hcode, hseg'⟩ := seg_op (lowerInstrs_load _ _ _ _) I'.seg
        rcases S' with _ | ⟨x, S''⟩
        · simp at hh2; omega
        rcases T' with _ | ⟨x', Tr⟩
        · simp at hL
        obtain rfl := (SR.head hR' hdat).symm
        have hR'' := (SR.uncons.1 hR').2
        simp only [List.length_cons] at hL hst hh2 hu2
        obtain ⟨M2, g2, m2, within2, hmem2, hb2, hg2, hat2, hrun2⟩ :=
          mload_dynR I'.mem hmB (by omega) hatm hlt hcode within1 hrm hok
        refine segTR_step hex (segTV (G0 := G0) G hcr hdata hvalue hstatic hself
          hcaller hbenv htx hb hok hG0 hdepth meets hPn hsites hfinL hfinst n rest h' [] (some false :: ty'.drop 1) (k' - 1)
          (s'.memory.load x.toNat :: S'') (s'.memory.load x.toNat :: Tr)
          { s' with memory := s'.memory.expand x.toNat 32 } (pc' + 1) M2 g2 st' ss' rd T A m2
          within2 b1 c1 (some _) (by omega) hok3 (by simp; omega) (by simp; omega)
          (KR.nil _) (SR.cons (τ := some false) rfl (by simpa using hR'')) hseg'
          (by simp; omega) (size_le_top hmem2 hb2 hG0 htop') hmem2 ⟨R'.storage, R'.account, R'.logs⟩ hat2
          hs1 hrd1 hb2 hrun2 (by first | exact hfin | exact hfin.push (hfinst _ _) _ _ (by rw [← (hall _ (RunTable.Le.refl _)).2.1]; exact BitVec.isLt _) | exact hfin.push finStore_zero _ _ (by simp)) (hcl'.rest rfl rfl rfl)
          (nonce_at hatm hat2 hnm) hpatR (AssembleTraceValue.inv_other rfl rfl _))
          (by omega) (RunTable.Le.refl T) (CreateTable.Le.refl A) fun T3 A3 hle hleA => ?_
        show SolarTV.EVM.Program.exec (FO code T3 A3) call b (.op .load :: rest) _ s' = _
        rw [exec_loadC (by omega)]
      · -- MSTORE at the frame's gas, at any offset.
        obtain rfl := isStoreI_eq hsi
        obtain ⟨hk1, hh1, hdat, htop', hok3⟩ := blockOkC_store hok2
        obtain ⟨hlt, hcode, hseg'⟩ := seg_op (lowerInstrs_store _ _ _ _) I'.seg
        rcases S' with _ | ⟨x, _ | ⟨y, S''⟩⟩
        · simp at hh2; omega
        · simp at hh2; omega
        rcases T' with _ | ⟨x', _ | ⟨y', Tr⟩⟩
        · simp at hL
        · simp at hL
        have htake := hR'.data hdat
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at htake
        obtain ⟨rfl, rfl, -⟩ := htake
        have hR'' : SR c (ty'.drop 2) S'' Tr := by simpa using SR.drop 2 hR'
        simp only [List.length_cons] at hL hst hh2 hu2
        obtain ⟨M2, g2, m2, within2, hmem2, hb2, hg2, hat2, hrun2⟩ :=
          mstore_dynR I'.mem hmB (by omega) hatm hlt hcode within1 hrm hok
        refine segTR_step hex (segTV (G0 := G0) G hcr hdata hvalue hstatic hself
          hcaller hbenv htx hb hok hG0 hdepth meets hPn hsites hfinL hfinst n rest (h' - 2) [] (ty'.drop 2) (k' - 1) S'' Tr
          { s' with memory := s'.memory.store x.toNat y } (pc' + 1) M2 g2 st' ss' rd T A m2
          within2 b1 c1 (some _) (by omega) hok3 (by omega) (by omega)
          (KR.nil _) hR'' hseg' (by omega) (size_le_top hmem2 hb2 hG0 htop') hmem2 ⟨R'.storage, R'.account, R'.logs⟩ hat2
          hs1 hrd1 hb2 hrun2 (by first | exact hfin | exact hfin.push (hfinst _ _) _ _ (by rw [← (hall _ (RunTable.Le.refl _)).2.1]; exact BitVec.isLt _) | exact hfin.push finStore_zero _ _ (by simp)) (hcl'.rest rfl rfl rfl)
          (nonce_at hatm hat2 hnm) hpatR (AssembleTraceValue.inv_other rfl rfl _))
          (by omega) (RunTable.Le.refl T) (CreateTable.Le.refl A) fun T3 A3 hle hleA => ?_
        show SolarTV.EVM.Program.exec (FO code T3 A3) call b (.op .store :: rest) _ s' = _
        rw [exec_storeC (by omega)]

      · -- RETURN at the frame's gas, from any range.
        obtain rfl := isRetI_eq hri
        obtain ⟨hh1, hdat⟩ := blockOkC_ret hok2
        obtain ⟨hlt, hcode, -⟩ := seg_op (lowerInstrs_ret _ _ _ _) I'.seg
        rcases S' with _ | ⟨x, _ | ⟨y, S''⟩⟩
        · simp at hh2; omega
        · simp at hh2; omega
        rcases T' with _ | ⟨x', _ | ⟨y', Tr⟩⟩
        · simp at hL
        · simp at hL
        have htake := hR'.data hdat
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at htake
        obtain ⟨rfl, rfl, -⟩ := htake
        have hg := return_backR hatm hlt hcode within1 hrm hok
        refine ⟨T, A, .inl (SolarTV.EVM.Program.output s' (x :: y :: S'') false), RunTable.Le.refl T,
          CreateTable.Le.refl A, hfin, fun T3 A3 hle hleA => ?_, fun res hres => ?_, fun y hy => ?_⟩
        · rw [hex T3 A3 hle hleA]
          rfl
        · obtain rfl := Sum.inl.inj hres
          simp only [SolarTV.EVM.Program.output, Bool.false_eq_true, ↓reduceIte]
          exact lowAt (SpecG.consequence (return_postSG (ss := ss') hlt hcode (by omega) rfl
            (by rw [read_eq I'.mem]; rfl) rfl (R'.slot hself)) (fun _ h => h)
            (fun _ h => ⟨ss', h, R'.logs⟩)) (hatm.addGas 0) within1 hrm hok
        · cases hy
      · -- REVERT at the frame's gas, from any range: the program's revert, with its data.
        obtain rfl := isRevI_eq hvi
        obtain ⟨hh1, hdat⟩ := blockOkC_revert hok2
        obtain ⟨hlt, hcode, -⟩ := seg_op (lowerInstrs_revert _ _ _ _) I'.seg
        rcases S' with _ | ⟨x, _ | ⟨y, S''⟩⟩
        · simp at hh2; omega
        · simp at hh2; omega
        rcases T' with _ | ⟨x', _ | ⟨y', Tr⟩⟩
        · simp at hL
        · simp at hL
        have htake := hR'.data hdat
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at htake
        obtain ⟨rfl, rfl, -⟩ := htake
        have hg := revert_backR hatm hlt hcode within1 hrm hok
        refine ⟨T, A, .inl (SolarTV.EVM.Program.output s' (x :: y :: S'') true), RunTable.Le.refl T,
          CreateTable.Le.refl A, hfin, fun T3 A3 hle hleA => ?_, fun res hres => ?_, fun y hy => ?_⟩
        · rw [hex T3 A3 hle hleA]
          rfl
        · obtain rfl := Sum.inl.inj hres
          simp only [SolarTV.EVM.Program.output, ↓reduceIte]
          exact lowAt (SpecG.consequence (revert_postSG (ss := ss') (by decide) hlt hcode (by omega)
            rfl (by rw [read_eq I'.mem]; rfl) rfl) (fun _ h => h)
            (fun _ h => ⟨ss', h, R'.logs⟩)) (hatm.addGas 0) within1 hrm hok
        · cases hy

      · -- KECCAK256 at the frame's gas, of any range.
        obtain rfl := isKecI_eq hki
        obtain ⟨henv, hk1, hh1, hdat, htop', hok3⟩ := blockOkC_kec hok2
        obtain ⟨hlt, hcode, hseg'⟩ := seg_op (lowerInstrs_kec _ _ _ _) I'.seg
        rcases S' with _ | ⟨x, _ | ⟨y, S''⟩⟩
        · simp at hh2; omega
        · simp at hh2; omega
        rcases T' with _ | ⟨x', _ | ⟨y', Tr⟩⟩
        · simp at hL
        · simp at hL
        have htake := hR'.data hdat
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at htake
        obtain ⟨rfl, rfl, -⟩ := htake
        have hR'' : SR c (ty'.drop 2) S'' Tr := by simpa using SR.drop 2 hR'
        simp only [List.length_cons] at hL hst hh2 hu2
        obtain ⟨m2, within2, hmem2, hb2, hat2, hrun2⟩ :=
          keccak_dynR I'.mem hmB (by omega) hatm hlt hcode within1 hrm hok
        obtain ⟨-, hkec⟩ := (FO_ok c code T A).1 henv
        rw [byteArray_eq_of_map (read_eq I'.mem), ← hkec] at hat2
        refine segTR_step hex (segTV (G0 := G0) G hcr hdata hvalue hstatic hself
          hcaller hbenv htx hb hok hG0 hdepth meets hPn hsites hfinL hfinst n rest (h' - 1) [] (some false :: ty'.drop 2) (k' - 1)
          ((FO code T A).keccak ((s'.memory.expand x.toNat y.toNat).read x.toNat y.toNat) :: S'')
          ((FO code T A).keccak ((s'.memory.expand x.toNat y.toNat).read x.toNat y.toNat) :: Tr)
          { s' with memory := s'.memory.expand x.toNat y.toNat } (pc' + 1) _ _ st' ss' rd T A m2
          within2 b1 c1 (some _) (by omega) hok3 (by simp; omega) (by simp; omega)
          (KR.nil _) (SR.cons (τ := some false) rfl (by simpa using hR'')) hseg'
          (by simp; omega) (size_le_top hmem2 hb2 hG0 htop') hmem2 ⟨R'.storage, R'.account, R'.logs⟩ hat2
          hs1 hrd1 hb2 hrun2 (by first | exact hfin | exact hfin.push (hfinst _ _) _ _ (by rw [← (hall _ (RunTable.Le.refl _)).2.1]; exact BitVec.isLt _) | exact hfin.push finStore_zero _ _ (by simp)) (hcl'.rest rfl rfl rfl)
          (nonce_at hatm hat2 hnm) hpatR (AssembleTraceValue.inv_other rfl rfl _))
          (by omega) (RunTable.Le.refl T) (CreateTable.Le.refl A) fun T3 A3 hle hleA => ?_
        show SolarTV.EVM.Program.exec (FO code T3 A3) call b (.effect .keccak256 2 :: rest) _ s' = _
        rw [exec_keccakC (by omega)]
        rfl

      · -- LOGn at the frame's gas, of any range.
        obtain ⟨nl, hn4, rfl⟩ := isLogI_eq hlgi
        obtain ⟨hk1, hnh, hdat, htop', hok3⟩ := blockOkC_log hn4 hok2
        obtain ⟨hlt, hcode, hseg'⟩ := seg_op (lowerInstrs_log _ _ _ hn4 _) I'.seg
        rcases S' with _ | ⟨x, _ | ⟨y, S1⟩⟩
        · simp at hh2; omega
        · simp at hh2; omega
        rcases T' with _ | ⟨x', _ | ⟨y', T1⟩⟩
        · simp at hL
        · simp at hL
        simp only [List.length_cons] at hL hst hh2 hu2
        obtain ⟨tops, S2, rfl, hlen⟩ : ∃ tops S2, S1 = tops ++ S2 ∧ tops.length = nl :=
          ⟨S1.take nl, S1.drop nl, (List.take_append_drop nl S1).symm, by simp; omega⟩
        obtain ⟨tops', T2, rfl, hlen'⟩ : ∃ tops' T2, T1 = tops' ++ T2 ∧ tops'.length = nl :=
          ⟨T1.take nl, T1.drop nl, (List.take_append_drop nl T1).symm, by simp; omega⟩
        subst hlen
        have htake := hR'.data hdat
        simp only [List.take_succ_cons, List.cons.injEq, List.take_left' hlen',
          List.take_left' rfl] at htake
        obtain ⟨rfl, rfl, rfl⟩ := htake
        have hR'' : SR c (ty'.drop (tops.length + 2)) S2 T2 := by
          simpa using SR.drop (tops.length + 2) hR'
        simp only [List.length_append] at hL hst hh2 hu2
        obtain ⟨m2, within2, hmem2, hb2, hat2, hrun2⟩ :=
          log_dynR (n := ⟨tops.length, by omega⟩) I'.mem hmB (by omega) hatm rfl hlt hcode
            (decode_log ⟨tops.length, by omega⟩) hstatic within1 hrm hok
        obtain ⟨L, hL1, hL2⟩ := R'.logs
        refine segTR_step hex (segTV (G0 := G0) (ss0 := ss0) G hcr hdata hvalue hstatic hself
          hcaller hbenv htx hb hok hG0 hdepth meets hPn hsites hfinL hfinst n rest (h' - (tops.length + 2)) [] (ty'.drop (tops.length + 2))
          (k' - 1) S2 T2
          ⟨s'.memory.expand x.toNat y.toNat, s'.storage, s'.transient,
            s'.world ++ [.log tops ((s'.memory.expand x.toNat y.toNat).read x.toNat y.toNat)]⟩
          (pc' + 1) _ _ st' { ss' with logs := ss'.logs.push ⟨msg.currentTarget,
            tops.map U256.toBeBytes, memoryReadBytes (memoryExtend M' (extendMemory M'.size
              [(x, y)]).expandBy) x.toNat y.toNat⟩ } rd T A m2 within2 b1 c1 (some _) (by omega) hok3 (by omega) (by omega)
          (KR.nil _) hR'' hseg' (by omega) (size_le_top hmem2 hb2 hG0 htop') hmem2
          ⟨R'.storage, R'.account, ⟨L ++ [⟨msg.currentTarget, tops.map U256.toBeBytes,
              memoryReadBytes (memoryExtend M' (extendMemory M'.size [(x, y)]).expandBy)
                x.toNat y.toNat⟩], by simp [Array.toList_push, hL1],
              filter_snoc_log ▸ forall₂_snoc hL2 ⟨rfl, rfl, read_eq I'.mem⟩⟩⟩ hat2
          (TabF.log hs1 _ _) (RdF.append rfl rfl hrd1) hb2 hrun2 (by first | exact hfin | exact hfin.push (hfinst _ _) _ _ (by rw [← (hall _ (RunTable.Le.refl _)).2.1]; exact BitVec.isLt _) | exact hfin.push finStore_zero _ _ (by simp)) (hcl'.rest rfl rfl rfl)
          (nonce_at hatm hat2 hnm) hpatR (AssembleTraceValue.inv_other rfl rfl _))
          (by omega) (RunTable.Le.refl T) (CreateTable.Le.refl A) fun T3 A3 hle hleA => ?_
        show SolarTV.EVM.Program.exec (FO code T3 A3) call b
          (.effect (.log tops.length) (tops.length + 2) :: rest) _ s' = _
        rw [exec_logC (by omega)]

      · -- CALLDATACOPY at the frame's gas, of any range.
        obtain rfl := isCdcI_eq hcdi
        obtain ⟨hk1, hh1, hdat, htop', hok3⟩ := blockOkC_cdc hok2
        obtain ⟨hlt, hcode, hseg'⟩ := seg_op (lowerInstrs_cdc _ _ _ _) I'.seg
        rcases S' with _ | ⟨x, _ | ⟨y, _ | ⟨z, S''⟩⟩⟩
        · simp at hh2; omega
        · simp at hh2; omega
        · simp at hh2; omega
        rcases T' with _ | ⟨x', _ | ⟨y', _ | ⟨z', Tr⟩⟩⟩
        · simp at hL
        · simp at hL
        · simp at hL
        have htake := hR'.data hdat
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at htake
        obtain ⟨rfl, rfl, rfl, -⟩ := htake
        have hR'' : SR c (ty'.drop 3) S'' Tr := by simpa using SR.drop 3 hR'
        simp only [List.length_cons] at hL hst hh2 hu2
        obtain ⟨M2, g2, m2, within2, hmem2, hb2, hg2, hat2, hrun2⟩ :=
          cdc_dynR hdata I'.mem hmB (by omega) hatm hlt hcode within1 hrm hok
        refine segTR_step hex (segTV (G0 := G0) (ss0 := ss0) G hcr hdata hvalue
          hstatic hself hcaller hbenv htx hb hok hG0 hdepth meets hPn hsites hfinL hfinst n rest (h' - 3) [] (ty'.drop 3) (k' - 1) S'' Tr
          { s' with
            memory := s'.memory.write x.toNat z.toNat
              (fun i => SolarTV.Machine.calldataByte call (y.toNat + i)) } (pc' + 1) M2 g2 st' ss' rd T A m2
          within2 b1 c1 (some _) (by omega) hok3 (by omega) (by omega)
          (KR.nil _) hR'' hseg' (by omega) (size_le_top hmem2 hb2 hG0 htop') hmem2 ⟨R'.storage, R'.account, R'.logs⟩ hat2
          hs1 hrd1 hb2 hrun2 (by first | exact hfin | exact hfin.push (hfinst _ _) _ _ (by rw [← (hall _ (RunTable.Le.refl _)).2.1]; exact BitVec.isLt _) | exact hfin.push finStore_zero _ _ (by simp)) (hcl'.rest rfl rfl rfl)
          (nonce_at hatm hat2 hnm) hpatR (AssembleTraceValue.inv_other rfl rfl _))
          (by omega) (RunTable.Le.refl T) (CreateTable.Le.refl A) fun T3 A3 hle hleA => ?_
        show SolarTV.EVM.Program.exec (FO code T3 A3) call b (.effect .calldatacopy 3 :: rest) _ s' = _
        rw [exec_cdcC (by omega)]
      · -- STATICCALL: the checker refuses it in a program that creates.
        exact absurd (blockOkC_noSc_creates hsci hok2) (by simp [hcr])
      · -- RETURNDATASIZE at the frame's gas: the size of the frame's return data, the tables'.
        obtain rfl := isRdsI_eq hrdi
        obtain ⟨-, hk1, hok3⟩ := blockOkC_rds hok2
        obtain ⟨hlt, hcode, hseg'⟩ := seg_op (AssembleCallSeg.lowerInstrs_rds _ _ _ _) I'.seg
        obtain ⟨h2, m2, within2, hat2, hrun2⟩ :=
          rds_backR hatm hlt hcode (by unfold STACK_LIMIT; omega) within1 hrm hok
        have hv : ∀ T3 A3, T.Le T3 → A.Le A3 →
            (FO code T3 A3).env "returndatasize" s'.world [] = BitVec.ofNat 256 rd.size := by
          intro T3 A3 hle hleA
          have h1 := (hrd1 T3 A3 hle hleA).1
          simp only [returndataSize] at h1
          have hlt' : rd.size < 2 ^ 256 := by rw [← h1]; exact BitVec.isLt _
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, h1, Nat.mod_eq_of_lt hlt']
        refine segTR_step hex (segTV (G0 := G0) G hcr hdata hvalue
          hstatic hself hcaller hbenv htx hb hok hG0 hdepth meets hPn hsites hfinL hfinst n rest (h' + 1) []
          (some false :: ty') (k' - 1) (BitVec.ofNat 256 rd.size :: S')
          (BitVec.ofNat 256 rd.size :: T') s' (pc' + 1) M' (m.gas - 2) st' ss' rd T A m2 within2 b1 c1 (some _)
          (by omega) hok3 (by simp; omega) (by simp; omega) (KR.nil _)
          (SR.cons (τ := some false) rfl hR') hseg' (by simp; omega) I'.le_top I'.mem R' hat2 hs1
          hrd1 (by unfold MemBudget at *; omega) hrun2 (by first | exact hfin | exact hfin.push (hfinst _ _) _ _ (by rw [← (hall _ (RunTable.Le.refl _)).2.1]; exact BitVec.isLt _) | exact hfin.push finStore_zero _ _ (by simp)) (hcl'.rest rfl rfl rfl)
          (nonce_at hatm hat2 hnm) hpatR (AssembleTraceValue.inv_other rfl rfl _))
          (by omega) (RunTable.Le.refl T) (CreateTable.Le.refl A) fun T3 A3 hle hleA => ?_
        show SolarTV.EVM.Program.exec (FO code T3 A3) call b (.effect .returndatasize 0 :: rest) S' s' = _
        rw [AssembleCallSeg.exec_rdsC (hv T3 A3 hle hleA) (by omega)]
      · -- RETURNDATACOPY at the frame's gas, of any range within the return data.
        obtain rfl := isRdcI_eq hrdci
        obtain ⟨-, hk1, hh1, hdat, htop', hok3⟩ := blockOkC_rdc hok2
        obtain ⟨hlt, hcode, hseg'⟩ := seg_op (AssembleCallSeg.lowerInstrs_rdc _ _ _ _) I'.seg
        rcases S' with _ | ⟨x, _ | ⟨y, _ | ⟨z, S''⟩⟩⟩
        · simp at hh2; omega
        · simp at hh2; omega
        · simp at hh2; omega
        rcases T' with _ | ⟨x', _ | ⟨y', _ | ⟨z', Tr⟩⟩⟩
        · simp at hL
        · simp at hL
        · simp at hL
        have htake := hR'.data hdat
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at htake
        obtain ⟨rfl, rfl, rfl, -⟩ := htake
        have hR'' : SR c (ty'.drop 3) S'' Tr := by simpa using SR.drop 3 hR'
        simp only [List.length_cons] at hL hst hh2 hu2
        obtain ⟨hfit, M2, g2, m2, within2, hmem2, hb2, hg2, hat2, hrun2⟩ :=
          rdc_dynR I'.mem hmB (by omega) (hrd1 T A (RunTable.Le.refl T)
            (CreateTable.Le.refl A)) hatm hlt hcode within1 hrm hok
        have hext : ∀ T3 A3, T.Le T3 → A.Le A3 → returndataByte (FO code T3 A3) s'.world =
            returndataByte (FO code T A) s'.world := by
          intro T3 A3 hle hleA
          funext i
          simp only [returndataByte]
          rw [createTable_agree (baseF code) hle hleA (le_of_eq hs1.1.symm) (le_of_eq hs1.2.2.1.symm)
            (le_of_eq hs1.2.2.2.2.2.2.1.symm)]
        refine segTR_step hex (segTV (G0 := G0) G hcr hdata hvalue
          hstatic hself hcaller hbenv htx hb hok hG0 hdepth meets hPn hsites hfinL hfinst n rest (h' - 3) [] (ty'.drop 3)
          (k' - 1) S'' Tr
          { s' with
            memory := s'.memory.write x.toNat z.toNat
              (fun i => returndataByte (FO code T A) s'.world (y.toNat + i)) } (pc' + 1) M2 g2 st' ss' rd
          T A m2 within2 b1 c1 (some _) (by omega) hok3 (by omega) (by omega)
          (KR.nil _) hR'' hseg' (by omega) (size_le_top hmem2 hb2 hG0 htop') hmem2 ⟨R'.storage, R'.account, R'.logs⟩ hat2
          hs1 hrd1 hb2 hrun2 (by first | exact hfin | exact hfin.push (hfinst _ _) _ _ (by rw [← (hall _ (RunTable.Le.refl _)).2.1]; exact BitVec.isLt _) | exact hfin.push finStore_zero _ _ (by simp)) (hcl'.rest rfl rfl rfl)
          (nonce_at hatm hat2 hnm) hpatR (AssembleTraceValue.inv_other rfl rfl _))
          (by omega) (RunTable.Le.refl T) (CreateTable.Le.refl A) fun T3 A3 hle hleA => ?_
        show SolarTV.EVM.Program.exec (FO code T3 A3) call b (.effect .returndatacopy 3 :: rest) _ s' = _
        rw [AssembleCallSeg.exec_rdcC (by rw [(hrd1 T3 A3 hle hleA).1]; exact hfit)
          (by omega), hext T3 A3 hle hleA]
      · -- CALL at the frame's gas: the callee's flag, output and the storage after join the table.
        obtain rfl := isCallI_eq hcalli
        obtain ⟨-, -, hk1, hh1, hdat, htop', hok3⟩ := blockOkC_call hok2
        obtain ⟨hlt, hcode, hseg'⟩ := seg_op (lowerInstrs_call _ _ _ _) I'.seg
        rcases S' with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, S''⟩⟩⟩⟩⟩⟩⟩
        all_goals (first | (simp at hh2; omega) | skip)
        rcases T' with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, Tr⟩⟩⟩⟩⟩⟩⟩
        all_goals (first | (simp at hL; done) | skip)
        have htake := hR'.data hdat
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at htake
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := htake
        have hR'' : SR c (ty'.drop 7) S'' Tr := by simpa using SR.drop 7 hR'
        simp only [List.length_cons] at hL hst hh2 hu2
        obtain ⟨ok, out, s2, st2, ss2, M2, g2, m2, within2, hall, hw, hmem2, R2, hb2, hg2, hat2,
            hrun2, hnst⟩ : ∃ (ok : Bool) (out : ByteArray) (s2 : State) (st2 : State.TransactionState)
            (ss2 : Substate) (M2 : ByteArray) (g2 : Nat) (m2 : Evm .fusaka Nat)
            (within2 : GasMeter.gasHeld m2.gas ≤ bound),
            (∀ T'', (pushCall T ok out (storeOf st2 msg.currentTarget)).Le T'' →
              Effect.apply (tableOracle (baseF code) T'') call (.call .call)
                [x1, x2, x3, x4, x5, x6, x7] s' = some (some (if ok then 1 else 0), s2) ∧
                RdRel (tableOracle (baseF code) T'') s2.world out) ∧
            s2.world = callWorld s' x1 x2 x3 x4 x5 x6 x7 ∧ MemRel s2.memory M2 ∧
            Rel msg ss0 st2 ss2 s2 ∧ MemBudget G0 M2 g2 ∧ g2 ≤ m.gas ∧
            At code msg (pc' + 1) ((if ok then 1 else 0) :: Tr) M2 g2 st2 ss2 out m2 ∧
            runFrame (step .fusaka) (step_decreases .fusaka) bound runChild m2 within2 = .ok fin ∧
            (st'.getAccount msg.currentTarget).nonce ≤ (st2.getAccount msg.currentTarget).nonce := by
          have hnst' : 1 ≤ (st'.getAccount msg.currentTarget).nonce := by
            rw [← At.state_eq hatm]; exact hnm
          have hx3 : x3 = 0 := by
            have := AssembleTraceValue.value_zero hpat1 rfl hinv1
            simpa using this
          subst hx3
          obtain ⟨ok, out, s2, st2, ss2, M2, g2, m2, within2, hall, hw, hmem2, R2, hb2, hg2, hat2,
            hrun2, hnst⟩ := AssembleTraceCutQV.call0_cutQNV (baseF code) T I'.mem R' hmB (by omega) hatm hlt
              hcode hstatic hdepth meets hPn (hsites.call0 hatm hlt hcode hrm hnst') within1 hrm hok hfinL
              hs1.2.1 hs1.2.2.1 hs1.2.2.2.1 hs1.2.2.2.2.1
          exact ⟨ok, out, s2, st2, ss2, M2, g2, m2, within2, fun T'' hle => hall T'' hle, hw,
            hmem2, R2, hb2, hg2, hat2, hrun2, hnst⟩
        have hle1 := le_pushCall T ok out (storeOf st2 msg.currentTarget)
        have hT1 : TabF (pushCall T ok out (storeOf st2 msg.currentTarget)) A s2.world := by
          rw [hw]
          exact TabF.call hs1 ok out _ .call [x1, x2, x3] _ _ _
        have hRd1 : RdF code (pushCall T ok out (storeOf st2 msg.currentTarget)) A s2.world out := by
          intro T'' A'' h1 _
          have hl : lastCreate s2.world = false := by
            rw [hw]
            simp [callWorld, lastCreate, List.filter_append, Event.sends]
          exact rdRel_FO_of_table hl (hall T'' h1).2
        refine segTR_step hex (segTV (G0 := G0) G hcr hdata hvalue
          hstatic hself hcaller hbenv htx hb hok hG0 hdepth meets hPn hsites hfinL hfinst n rest (h' - 6) []
          (some false :: ty'.drop 7) (k' - 1) ((if ok then 1 else 0) :: S'')
          ((if ok then 1 else 0) :: Tr) s2 (pc' + 1) M2 g2 st2 ss2 out _ A m2 within2 b1 c1 (some _) (by omega)
          hok3 (by simp; omega) (by simp; omega) (KR.nil _) (SR.cons (τ := some false) rfl hR'')
          hseg' (by simp; omega) (size_le_top hmem2 hb2 hG0 htop') hmem2 R2 hat2 hT1 hRd1 hb2 hrun2 (by first | exact hfin | exact hfin.push (hfinst _ _) _ _ (by rw [← (hall _ (RunTable.Le.refl _)).2.1]; exact BitVec.isLt _) | exact hfin.push finStore_zero _ _ (by simp)) (hcl'.rest rfl rfl rfl)
          (nonce_at_le hatm hat2 hnst hnm) hpatR (AssembleTraceValue.inv_other rfl rfl _))
          (by omega) hle1 (CreateTable.Le.refl A) fun T3 A3 hle hleA => ?_
        show SolarTV.EVM.Program.exec (FO code T3 A3) call b
          (.effect (.call .call) 7 :: rest) _ s' = _
        have happ3 : Effect.apply (FO code T3 A3) call (.call .call) [x1, x2, x3, x4, x5, x6, x7] s' =
            some (some (if ok then 1 else 0), s2) := by
          rw [apply_call_createOracle]
          exact (hall T3 hle).1
        rw [exec_callC happ3 (by omega)]
      · -- CREATE2 at the frame's gas: its word, return data and the storage after join the
        -- creation table, and an entry at its message the run table.
        obtain rfl := isC2I_eq hc2i
        obtain ⟨-, -, hk1, hh1, hdat, htop', hok3⟩ := blockOkC_c2 hok2
        obtain ⟨hlt, hcode, hseg'⟩ := seg_op (lowerInstrs_c2 _ _ _ _) I'.seg
        rcases S' with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, S''⟩⟩⟩⟩
        all_goals (first | (simp at hh2; omega) | skip)
        rcases T' with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, Tr⟩⟩⟩⟩
        all_goals (first | (simp at hL; done) | skip)
        have htake := hR'.data hdat
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at htake
        obtain ⟨rfl, rfl, rfl, rfl, -⟩ := htake
        have hR'' : SR c (ty'.drop 4) S'' Tr := by simpa using SR.drop 4 hR'
        simp only [List.length_cons] at hL hst hh2 hu2
        have hle1 := le_pushCall T false .empty (fun _ => 0)
        obtain ⟨r0, out, st2, ss2, M2, g2, m2, within2, hall, hmem2, R2, hb2, hg2, hat2, hrun2, hnst⟩ :=
          create2_cutQN (tableOracle (baseF code) (pushCall T false .empty (fun _ => 0))) A I'.mem R'
            hmB hG0 hatm hlt hcode hstatic meets hPn (hsites.create2 hatm hlt hcode hrm)
            within1 hrm hok hs1.2.2.2.2.2.1 hs1.2.2.2.2.2.2.1 hs1.2.2.2.2.2.2.2
        have hleA1 := CreateTable.le_push A r0 out (storeOf st2 msg.currentTarget)
        have hT1 : TabF (pushCall T false .empty (fun _ => 0))
            (A.push r0 out (storeOf st2 msg.currentTarget))
            (postCreate (tableOracle (baseF code) (pushCall T false .empty (fun _ => 0))) s'
              (storeOf st2 msg.currentTarget) x1 x2 x3 x4).world :=
          TabF.create hs1 r0 out _ [x1, x4] _ _ _
        have hRd1 : RdF code (pushCall T false .empty (fun _ => 0))
            (A.push r0 out (storeOf st2 msg.currentTarget))
            (postCreate (tableOracle (baseF code) (pushCall T false .empty (fun _ => 0))) s'
              (storeOf st2 msg.currentTarget) x1 x2 x3 x4).world out := by
          intro T'' A'' _ h2
          have hl : lastCreate (createWorld s' x1 x2 x3 x4) = true := by
            simp [createWorld]
          exact rdRel_FO_of_create hl (hall A'' h2).2
        refine segTR_step hex (segTV (G0 := G0) G hcr hdata hvalue
          hstatic hself hcaller hbenv htx hb hok hG0 hdepth meets hPn hsites hfinL hfinst n rest (h' - 3) []
          (some false :: ty'.drop 4) (k' - 1) (r0 :: S'') (r0 :: Tr) _ (pc' + 1) M2 g2 st2 ss2 out _
          _ m2 within2 b1 c1 (some _) (by omega) hok3 (by simp; omega) (by simp; omega) (KR.nil _)
          (SR.cons (τ := some false) rfl hR'') hseg' (by simp; omega) (size_le_top hmem2 hb2 hG0 htop') hmem2 R2 hat2 hT1 hRd1 hb2 hrun2 (by first | exact hfin | exact hfin.push (hfinst _ _) _ _ (by rw [← (hall _ (RunTable.Le.refl _)).2.1]; exact BitVec.isLt _) | exact hfin.push finStore_zero _ _ (by simp)) (hcl'.rest rfl rfl rfl)
          (nonce_at_le hatm hat2 hnst hnm) hpatR (AssembleTraceValue.inv_other rfl rfl _))
          (by omega) hle1 hleA1 fun T3 A3 hle hleA => ?_
        show SolarTV.EVM.Program.exec (FO code T3 A3) call b (.effect .create2 4 :: rest) _ s' = _
        have hlA := hleA.2.2.length_le
        simp only [CreateTable.push, List.length_append, List.length_singleton] at hlA
        have htr := hs1.2.2.2.2.1
        have hAst := hs1.2.2.2.2.2.2.2
        have hsent : sent s'.world < (pushCall T false .empty (fun _ => 0)).transients.length := by
          simp only [pushCall, List.length_append, List.length_singleton]
          omega
        have happ3 : Effect.apply (FO code T3 A3) call .create2 [x1, x2, x3, x4] s' =
            some (some r0, postCreate (tableOracle (baseF code) (pushCall T false .empty (fun _ => 0)))
              s' (storeOf st2 msg.currentTarget) x1 x2 x3 x4) := by
          rw [create2_table hle hsent (by omega)]
          exact (hall A3 hleA).1
        rw [exec_c2C happ3 (by omega)]
      · -- CODECOPY at the frame's gas, at the code offset the checker knows.
        obtain rfl := isCcI_eq hcci
        obtain ⟨-, -, ⟨x0, off0, t0, rfl, hoff⟩, hk1, hh1, hdat, htop', hok3⟩ := blockOkC_cc hok2
        obtain ⟨hlt, hcode, hseg'⟩ := seg_op (lowerInstrs_cc _ _ _ _) I'.seg
        rcases S' with _ | ⟨x, _ | ⟨y, _ | ⟨z, S''⟩⟩⟩
        all_goals (first | (simp at hh2; omega) | skip)
        rcases T' with _ | ⟨x', _ | ⟨y', _ | ⟨z', Tr⟩⟩⟩
        all_goals (first | (simp at hL; done) | skip)
        have hu : off0 = y := by simpa [kAt] using (hk2 1 off0 (by simp [kAt])).symm
        obtain rfl := hu
        have htake := hR'.data hdat
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at htake
        obtain ⟨rfl, rfl, rfl, -⟩ := htake
        have hR'' : SR c (ty'.drop 3) S'' Tr := by simpa using SR.drop 3 hR'
        simp only [List.length_cons] at hL hst hh2 hu2
        obtain ⟨M2, g2, m2, within2, -, hmem2, R2, hb2, hg2, hat2, hrun2⟩ :=
          codecopy_cutR (call := call) (FO_codeOk code T A) hoff I'.mem R' hmB hG0 hatm hlt hcode
            within1 hrm hok
        refine segTR_step hex (segTV (G0 := G0) G hcr hdata hvalue
          hstatic hself hcaller hbenv htx hb hok hG0 hdepth meets hPn hsites hfinL hfinst n rest (h' - 3) []
          (ty'.drop 3) (k' - 1) S'' Tr _ (pc' + 1) M2 g2 st'
          ss' rd T A m2 within2 b1 c1 (some _) (by omega) hok3 (by omega) (by omega) (KR.nil _) hR'' hseg'
          (by omega) (size_le_top hmem2 hb2 hG0 htop') hmem2 R2 hat2 hs1 hrd1 hb2 hrun2 (by first | exact hfin | exact hfin.push (hfinst _ _) _ _ (by rw [← (hall _ (RunTable.Le.refl _)).2.1]; exact BitVec.isLt _) | exact hfin.push finStore_zero _ _ (by simp)) (hcl'.rest rfl rfl rfl)
          (nonce_at hatm hat2 hnm) hpatR (AssembleTraceValue.inv_other rfl rfl _))
          (by omega) (RunTable.Le.refl T) (CreateTable.Le.refl A) fun T3 A3 hle hleA => ?_
        show SolarTV.EVM.Program.exec (FO code T3 A3) call b (.effect .codecopy 3 :: rest) _ s' = _
        rw [exec_codecopy (by omega), codeCopied_FO code T T3 A A3]


/-- info: 'SolidCore.Refinement.Solar.AssembleTraceSegR.segTV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms segTV

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceSegR.segTR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms segTR

end SolidCore.Refinement.Solar.AssembleTraceSegR
