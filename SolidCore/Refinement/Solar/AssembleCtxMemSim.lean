import SolidCore.Refinement.Solar.AssembleCtxMem

/-!
# The forward theorem for the checker with dynamic memory in blocks

`checkXM D` accepts, in the blocks `D`, MLOAD and MSTORE at offsets the known constants do not fix
and RETURN and REVERT of a range they do not fix. The simulation of a block (`exec_simM`) is
`AssembleLoop.exec_simK`'s with the memory bound `Tm` of the invariants apart from the certificate:
every memory access of the block's run (a constant or not, LOG and KECCAK256 included) ends within
`reach`, and the block is simulated while its reach is at most `Tm`, so memory never grows past
`Tm` and the gas the invariants keep for it is `memoryGasCost Tm`'s. The run (`run_simXM`) is
`AssembleCtxKnown.run_simXK`'s with the run's reach at most `Tm` carried from block to block.

`forward_of_checkXM`: when SolarTV's run of `p` ends within `n` blocks and reaches at most `T` bytes
of memory, from `gasBoundL { cx.base with top := T } n` gas on EthLib runs the exact bytecode to
exactly that result.
-/

namespace SolidCore.Refinement.Solar.AssembleCtxMem

open SolarTV SolarTV.Machine SolidCore.Refinement SolidCore.Refinement.Final
open SolidCore.Refinement.Solar.Assemble SolidCore.Refinement.Solar.AssembleLoop
open SolidCore.Refinement.Solar.AssembleCtx SolidCore.Refinement.Solar.AssembleCtxGas
open SolidCore.Refinement.Solar.AssembleCtxKnown
open SolarTV.Assembly
open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic GasCosts
open SolidCore.Refinement.Evm.Wide

/-! ## The invariants with a memory bound -/

/-- `AssembleLoop.InvL` with the memory bound `Tm` in place of the certificate's. -/
structure InvM (c : Cert) (Tm : Nat) (code : ByteArray) (call : SolarTV.Call) (items : List Item)
    (k R pc : Nat) (S : List Word) (s : SolarTV.Machine.State) (M : ByteArray) (g : Nat) : Prop where
  seg : Seg (bytesOf code) c.offset pc items code.size
  stack : S.length + k ≤ 1000
  gas : 22100 * (k + R) + (memoryGasCost Tm - memoryGasCost M.size) ≤ g
  le_top : M.size ≤ Tm
  mem : MemRel s.memory M

/-- `AssembleLoop.EntryL` with the memory bound `Tm`. -/
structure EntryM (c : Cert) (Tm : Nat) (code : ByteArray) (call : SolarTV.Call) (items : List Item)
    (R pc : Nat) (s : SolarTV.Machine.State) (M : ByteArray) (g : Nat) : Prop where
  seg : Seg (bytesOf code) c.offset pc items code.size
  gas : 22100 * R + (memoryGasCost Tm - memoryGasCost M.size) ≤ g
  le_top : M.size ≤ Tm
  mem : MemRel s.memory M

theorem InvM.next {c : Cert} {Tm : Nat} {code : ByteArray} {call : SolarTV.Call} {item : Item}
    {items : List Item} {k R pc next : Nat} {S S' : List Word} {s : SolarTV.Machine.State}
    {M : ByteArray} {g g' : Nat} (I : InvM c Tm code call (item :: items) k R pc S s M g) (hk : 1 ≤ k)
    (hseg : Seg (bytesOf code) c.offset next items code.size) (hS : S'.length ≤ S.length + 1)
    (hg : g ≤ g' + 22100) : InvM c Tm code call items (k - 1) R next S' s M g' where
  seg := hseg
  stack := by have := I.stack; omega
  gas := by have := I.gas; omega
  le_top := I.le_top
  mem := I.mem

theorem InvM.next2 {c : Cert} {Tm : Nat} {code : ByteArray} {call : SolarTV.Call} {i1 i2 : Item}
    {items : List Item} {k R pc next : Nat} {S S' : List Word} {s : SolarTV.Machine.State}
    {M : ByteArray} {g g' : Nat} (I : InvM c Tm code call (i1 :: i2 :: items) k R pc S s M g)
    (hk : 2 ≤ k) (hseg : Seg (bytesOf code) c.offset next items code.size)
    (hS : S'.length ≤ S.length + 1) (hg : g ≤ g' + 44200) :
    InvM c Tm code call items (k - 2) R next S' s M g' where
  seg := hseg
  stack := by have := I.stack; omega
  gas := by have := I.gas; omega
  le_top := I.le_top
  mem := I.mem

/-- A block's end, falling into the next one: the entry invariant with the reserve. -/
theorem InvM.entry {c : Cert} {Tm : Nat} {code : ByteArray} {call : SolarTV.Call} {items : List Item}
    {k R pc : Nat} {S : List Word} {s : SolarTV.Machine.State} {M : ByteArray} {g : Nat}
    (I : InvM c Tm code call items k R pc S s M g) : EntryM c Tm code call items R pc s M g where
  seg := I.seg
  gas := by have := I.gas; omega
  le_top := I.le_top
  mem := I.mem

/-- A jump's target block, at its offset, from the invariant before the `m` items of the jump. -/
theorem InvM.target {p : Program} {c : Cert} {Tm : Nat} {code : ByteArray}
    (G : GlobLT p c code) {call : SolarTV.Call} {t m : Nat} {items : List Item} {k R pc : Nat}
    {S : List Word} {s : SolarTV.Machine.State} {M : ByteArray} {g g' : Nat}
    (I : InvM c Tm code call items k R pc S s M g) (htn : t < p.blocks.length)
    (htgt : isTarget p c t = true) (hm : m ≤ k) (hg : g ≤ g' + 22100 * m) :
    EntryM c Tm code call (lowerFrom p c t (p.blocks.drop t)) R (c.offset t) s M g' where
  seg := (G.target t htn htgt).2.2
  gas := by
    have := I.gas
    have hm' : 22100 * m ≤ 22100 * k := Nat.mul_le_mul_left _ hm
    rw [Nat.mul_add] at this
    omega
  le_top := I.le_top
  mem := I.mem

theorem entryM_congr {c1 c2 : Cert} (h : Same c1 c2) {Tm : Nat} {p : Assemble.Program} {code : ByteArray}
    {call : Call} {b R pc : Nat} {s : State} {M : ByteArray} {g : Nat}
    (E : EntryM c1 Tm code call (lowerFrom p c1 b (p.blocks.drop b)) R pc s M g) :
    EntryM c2 Tm code call (lowerFrom p c2 b (p.blocks.drop b)) R pc s M g := by
  obtain ⟨hseg, hg, htop, hmem⟩ := E
  refine ⟨?_, hg, htop, hmem⟩
  rw [← h.offset, ← lowerFrom_congr h.2.1]
  exact hseg

/-- `AssembleLoop.SimOutK` with the memory bound `Tm`. -/
def SimOutM (p : Program) (c : Cert) (Tm : Nat) (mx : List Nat) (kn : List Known) (code : ByteArray)
    (call : SolarTV.Call) (msg : Message .fusaka) (ss0 : Substate) (st : State.TransactionState)
    (ss : Substate) (b R pc : Nat) (T : List Word) (M : ByteArray) (g : Nat) :
    (SolarTV.Machine.Halt × SolarTV.Machine.State) ⊕ (Nat × List Word × SolarTV.Machine.State) →
      Prop
  | .inl (halt, s') =>
    SpecG .fusaka (At code msg pc T M g st ss .empty) (PostL call msg.currentTarget ss0 s' halt)
  | .inr (t, S', s') => (t ≤ p.blocks.length ∧
      (t < p.blocks.length → c.need t ≤ S'.length ∧ S'.length ≤ maxH mx t) ∧
      (t = b + 1 ∨ isTarget p c t = true)) ∧
      ∃ pc' T' M' g' st' ss', HoareG .fusaka (At code msg pc T M g st ss .empty)
        (At code msg pc' T' M' g' st' ss' .empty) ∧ SR c (c.entry t) S' T' ∧ KR (entryK kn t) S' ∧
        EntryM c Tm code call (lowerFrom p c t (p.blocks.drop t)) R pc' s' M' g' ∧
        Rel msg ss0 st' ss' s'

theorem SimOutM.pre {p : Program} {c : Cert} {Tm : Nat} {mx : List Nat} {kn : List Known}
    {code : ByteArray} {call : SolarTV.Call}
    {msg : Message .fusaka} {ss0 : Substate} {st st1 : State.TransactionState} {ss ss1 : Substate}
    {b R pc pc1 : Nat} {T T1 : List Word} {M M1 : ByteArray} {g g1 : Nat}
    {r : (SolarTV.Machine.Halt × SolarTV.Machine.State) ⊕ (Nat × List Word × SolarTV.Machine.State)}
    (h : HoareG .fusaka (At code msg pc T M g st ss .empty) (At code msg pc1 T1 M1 g1 st1 ss1 .empty))
    (h1 : SimOutM p c Tm mx kn code call msg ss0 st1 ss1 b R pc1 T1 M1 g1 r) :
    SimOutM p c Tm mx kn code call msg ss0 st ss b R pc T M g r := by
  match r, h1 with
  | .inl (_, _), hspec => exact SpecG.seq h hspec
  | .inr (_, _, _), ⟨hneed, pc', T', M', g', st', ss', hh, hR, hkr, hinv, hrel⟩ =>
    exact ⟨hneed, pc', T', M', g', st', ss', Triple.seq h hh, hR, hkr, hinv, hrel⟩

/-! ## The reach of SolarTV's steps -/

section Reach
open SolarTV.EVM.Program (exec stepOp context)

variable {o : SolarTV.Machine.Oracle} {call : SolarTV.Call} {b : Nat}

theorem reach_stack {op : SolarTV.EVM.Op} {rest : List Assemble.Instr} {S next : List Word}
    {s : SolarTV.Machine.State} (hstep : SolarTV.EVM.step (context o call s) op S = some next)
    (h1 : S.length ≤ 1024) (h2 : next.length ≤ 1024) :
    reach o call b (.op (.stack op) :: rest) S s = reach o call b rest next s := by
  simp [reach, opEnd, stepOp, SolarTV.EVM.stepChecked, hstep, Except.map,
    show ¬ 1024 < S.length by omega, show ¬ 1024 < next.length by omega]

theorem reach_load {rest : List Assemble.Instr} {x : Word} {S : List Word} {s : SolarTV.Machine.State}
    (h : S.length < 1024) :
    reach o call b (.op .load :: rest) (x :: S) s = max (x.toNat + 32)
      (reach o call b rest (s.memory.load x.toNat :: S) { s with memory := s.memory.expand x.toNat 32 }) := by
  have h1 : ¬ 1024 < S.length + 1 := by omega
  simp [reach, opEnd, stepOp, h1]

theorem reach_store {rest : List Assemble.Instr} {x y : Word} {S : List Word} {s : SolarTV.Machine.State}
    (h : S.length < 1023) :
    reach o call b (.op .store :: rest) (x :: y :: S) s =
      max (x.toNat + 32) (reach o call b rest S { s with memory := s.memory.store x.toNat y }) := by
  have h1 : ¬ 1024 < S.length + 1 + 1 := by omega
  simp [reach, opEnd, stepOp, h1]

theorem reach_effect0 {rest : List Assemble.Instr} {e : SolarTV.Machine.Effect} {w : Word} {S : List Word}
    {s : SolarTV.Machine.State} (happ : SolarTV.Machine.Effect.apply o call e [] s = some (some w, s))
    (h : S.length < 1024) :
    reach o call b (.effect e 0 :: rest) S s = max (effectEnd e []) (reach o call b rest (w :: S) s) := by
  simp [reach, happ, show ¬ 1024 < S.length + 1 by omega]

theorem reach_effect1 {rest : List Assemble.Instr} {e : SolarTV.Machine.Effect} {x w : Word}
    {S : List Word} {s : SolarTV.Machine.State}
    (happ : SolarTV.Machine.Effect.apply o call e [x] s = some (some w, s)) (h : S.length < 1024) :
    reach o call b (.effect e 1 :: rest) (x :: S) s =
      max (effectEnd e [x]) (reach o call b rest (w :: S) s) := by
  simp [reach, happ, show ¬ 1024 < S.length + 1 by omega]

theorem reach_effect2 {rest : List Assemble.Instr} {e : SolarTV.Machine.Effect} {x y : Word}
    {S : List Word} {s s' : SolarTV.Machine.State}
    (happ : SolarTV.Machine.Effect.apply o call e [x, y] s = some (none, s')) (h : S.length ≤ 1024) :
    reach o call b (.effect e 2 :: rest) (x :: y :: S) s =
      max (effectEnd e [x, y]) (reach o call b rest S s') := by
  simp [reach, happ, show ¬ 1024 < S.length by omega]

theorem reach_keccak {rest : List Assemble.Instr} {x y : Word} {S : List Word} {s : SolarTV.Machine.State}
    (h : S.length < 1024) :
    reach o call b (.effect .keccak256 2 :: rest) (x :: y :: S) s = max (rangeEnd x y)
      (reach o call b rest (o.keccak ((s.memory.expand x.toNat y.toNat).read x.toNat y.toNat) :: S)
        { s with memory := s.memory.expand x.toNat y.toNat }) := by
  simp [reach, effectEnd, SolarTV.Machine.Effect.apply, show ¬ 1024 < S.length + 1 by omega]

theorem reach_log {rest : List Assemble.Instr} {x y : Word} {tops S : List Word} {s : SolarTV.Machine.State}
    (h : S.length ≤ 1024) :
    reach o call b (.effect (.log tops.length) (tops.length + 2) :: rest) (x :: y :: (tops ++ S)) s =
      max (rangeEnd x y) (reach o call b rest S ⟨s.memory.expand x.toNat y.toNat, s.storage, s.transient,
        s.world ++ [.log tops ((s.memory.expand x.toNat y.toNat).read x.toNat y.toNat)]⟩) := by
  have ht : (x :: y :: (tops ++ S)).take (tops.length + 2) = x :: y :: tops := by simp
  have hd : (x :: y :: (tops ++ S)).drop (tops.length + 2) = S := by simp
  simp only [reach, List.length_cons, List.length_append, ht, hd]
  simp [effectEnd, SolarTV.Machine.Effect.apply, show ¬ 1024 < S.length by omega,
    show ¬ tops.length + S.length + 1 + 1 < tops.length + 2 by omega]

theorem reach_jumpi0 {t : Nat} {rest : List Assemble.Instr} {S : List Word} {s : SolarTV.Machine.State}
    (h : S.length + 1 + 1 ≤ 1024) :
    reach o call b (.jumpi t :: rest) (0 :: S) s = reach o call b rest S s := by
  simp [reach, show ¬ 1024 < S.length + 1 + 1 by omega]

theorem reach_pushLabel {t : Nat} {rest : List Assemble.Instr} {S : List Word} {s : SolarTV.Machine.State}
    (h : S.length + 1 ≤ 1024) :
    reach o call b (.pushLabel t :: rest) S s = reach o call b rest (BitVec.ofNat 256 t :: S) s := by
  simp [reach, show ¬ 1024 < S.length + 1 by omega]

theorem reach_jumpiDyn0 {rest : List Assemble.Instr} {x : Word} {S : List Word} {s : SolarTV.Machine.State} :
    reach o call b (.jumpiDyn :: rest) (x :: 0 :: S) s = reach o call b rest S s := by
  simp [reach]

theorem reach_ret {rest : List Assemble.Instr} {x y : Word} {S : List Word} {s : SolarTV.Machine.State} :
    reach o call b (.ret :: rest) (x :: y :: S) s = rangeEnd x y := by
  simp [reach]

theorem reach_revert {rest : List Assemble.Instr} {x y : Word} {S : List Word} {s : SolarTV.Machine.State} :
    reach o call b (.revert :: rest) (x :: y :: S) s = rangeEnd x y := by
  simp [reach]

end Reach

/-- A range within the reach ends within the bound. -/
theorem rangeEnd_le {x y : Word} {Tm : Nat} (h : rangeEnd x y ≤ Tm) : y = 0 ∨ x.toNat + y.toNat ≤ Tm := by
  unfold rangeEnd at h
  by_cases hy : y.toNat = 0
  · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using hy))
  · simp only [hy, ↓reduceIte] at h
    exact Or.inr h

/-! ## The check of one instruction -/

/-- Every instruction but MLOAD, MSTORE, RETURN and REVERT is checked as `blockStepK` checks it. -/
theorem blockStepM_eq {D : List Nat} {p : Program} {c : Cert} {mx : List Nat} {kn : List Known} {b : Nat}
    {ok : Nat → Known → List Ty → Nat → Bool} {h : Nat} {known : Known} {ty : List Ty} {k : Nat}
    {i : Assemble.Instr} (h1 : i ≠ .op .store) (h2 : i ≠ .op .load) (h3 : i ≠ .ret) (h4 : i ≠ .revert) :
    blockStepM D p c mx kn b ok h known ty k i = blockStepK p c mx kn b ok h known ty k i := by
  rcases i with mop | ⟨e, ar⟩ | t | t | t | _ | _ | _ | _ | _ | _ | _ <;> try rfl
  · rcases mop with sop | _ | _ | _ | _ | _ | _ <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2
  · exact absurd rfl h3
  · exact absurd rfl h4

/-- MLOAD, at a known offset or (in a block of `D`) not. -/
theorem blockStepM_load {D : List Nat} {p : Program} {c : Cert} {mx : List Nat} {kn : List Known} {b : Nat}
    {ok : Nat → Known → List Ty → Nat → Bool} {h : Nat} {known : Known} {ty : List Ty} {k : Nat}
    (H : blockStepM D p c mx kn b ok h known ty k (.op .load) = true) :
    1 ≤ k ∧ 1 ≤ h ∧ isData ty 1 = true ∧
      ok h (none :: known.drop 1) (some false :: ty.drop 1) (k - 1) = true := by
  rcases known with _ | ⟨_ | o, known⟩ <;>
    simp only [blockStepM, Bool.and_eq_true, decide_eq_true_eq] at H <;> exact ⟨by tauto, by tauto, by tauto, by tauto⟩

/-- MSTORE, at a known offset or (in a block of `D`) not. -/
theorem blockStepM_store {D : List Nat} {p : Program} {c : Cert} {mx : List Nat} {kn : List Known} {b : Nat}
    {ok : Nat → Known → List Ty → Nat → Bool} {h : Nat} {known : Known} {ty : List Ty} {k : Nat}
    (H : blockStepM D p c mx kn b ok h known ty k (.op .store) = true) :
    1 ≤ k ∧ 2 ≤ h ∧ isData ty 2 = true ∧ ok (h - 2) (known.drop 2) (ty.drop 2) (k - 1) = true := by
  rcases known with _ | ⟨_ | o, known⟩ <;>
    simp only [blockStepM, Bool.and_eq_true, decide_eq_true_eq] at H <;> exact ⟨by tauto, by tauto, by tauto, by tauto⟩

/-- A stack with a known second word has at least two. -/
private theorem kr_two_le {j : Option Word} {o : Word} {known : Known} {S : List Word}
    (h : KR (j :: some o :: known) S) : 2 ≤ S.length := by
  obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.1 (h 1 o (by simp [kAt]))
  omega

/-- RETURN and REVERT: two data words on a stack of at least two, known as constants or (in a block
of `D`) not. -/
theorem blockStepM_halt {D : List Nat} {p : Program} {c : Cert} {mx : List Nat} {kn : List Known} {b : Nat}
    {ok : Nat → Known → List Ty → Nat → Bool} {h : Nat} {known : Known} {ty : List Ty} {k : Nat}
    {i : Assemble.Instr} (hi : i = .ret ∨ i = .revert) {S : List Word}
    (H : blockStepM D p c mx kn b ok h known ty k i = true) (hk : KR known S) (hh : h ≤ S.length) :
    2 ≤ S.length ∧ isData ty 2 = true := by
  rcases hi with rfl | rfl <;>
  rcases known with _ | ⟨_ | o, _ | ⟨_ | s, known⟩⟩ <;>
    simp only [blockStepM, Bool.and_eq_true, decide_eq_true_eq] at H <;>
    first | exact ⟨kr_two_le hk, H.1⟩ | exact ⟨by omega, H.2⟩

/-! ## The simulation of a block -/

set_option hygiene false in
/-- The bound of the stack in lockstep with the height of the check. -/
local macro "hu_tac" : tactic => `(tactic| first | omega | (simp at hu ⊢; omega) | (simp; omega))

/-- An opcode item at the head of a walk: its byte at the counter, and the walk on from the next
byte. -/
private theorem op_seg {code : ByteArray} {offset : Nat → Nat} {pc e byte : Nat} {items : List Item}
    (h : Seg (bytesOf code) offset pc (.op byte :: items) e) :
    ∃ _ : pc < code.size, code[pc] = UInt8.ofNat byte ∧
      Seg (bytesOf code) offset (pc + 1) items e := by
  obtain ⟨next, hd, hseg⟩ := h.head
  obtain ⟨hlt, hcode, rfl⟩ := op_item hd
  exact ⟨hlt, hcode, hseg⟩

/-- A data word on top of SolarTV's stack is the word on top of EthLib's. -/
private theorem sr_data1 {c : Cert} {ty : List Ty} {S T : List Word} (hR : SR c ty S T)
    (hd : isData ty 1 = true) (hS : 1 ≤ S.length) :
    ∃ x S' T', S = x :: S' ∧ T = x :: T' ∧ SR c ty.tail S' T' := by
  have hL := hR.length
  rcases S with _ | ⟨x, S'⟩ <;> rcases T with _ | ⟨y, T'⟩ <;> simp at hS hL
  obtain rfl := (SR.head hR hd).symm
  exact ⟨x, S', T', rfl, rfl, (SR.uncons.1 hR).2⟩

/-- Two data words on top of SolarTV's stack are the words on top of EthLib's. -/
private theorem sr_data2 {c : Cert} {ty : List Ty} {S T : List Word} (hR : SR c ty S T)
    (hd : isData ty 2 = true) (hS : 2 ≤ S.length) :
    ∃ x y S' T', S = x :: y :: S' ∧ T = x :: y :: T' ∧ SR c (ty.drop 2) S' T' := by
  have hL := hR.length
  rcases S with _ | ⟨x, _ | ⟨y, S'⟩⟩ <;> rcases T with _ | ⟨x', _ | ⟨y', T'⟩⟩ <;> simp at hS hL
  have htake := hR.data hd
  simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at htake
  obtain ⟨rfl, rfl, -⟩ := htake
  exact ⟨x, y, S', T', rfl, rfl, by simpa using SR.drop 2 hR⟩

open SolarTV.EVM.Program in
/-- EthLib runs the code of a block's instructions from the offset of the next one as SolarTV
runs them, `AssembleLoop.exec_simK`'s statement for `blockOkM` with memory up to `Tm`: while the
reach of the block's run from here is at most `Tm`, every memory access it makes, at a known
offset or not, ends within `Tm`. -/
theorem exec_simM {D : List Nat} {p : Assemble.Program} {c : Cert} {mx : List Nat} {kn : List Known}
    {code : ByteArray} (G : GlobLT p c code) {Tm : Nat} (hT32 : Tm % 32 = 0) (hTle : Tm ≤ 2 ^ 32)
    {o : SolarTV.Machine.Oracle} {call : SolarTV.Call} {msg : Message .fusaka} {ss0 : Substate}
    (hdata : msg.data = call.calldata) (hvalue : msg.value = BitVec.ofNat 256 call.callvalue)
    (hstatic : msg.isStatic = false) (hself : msg.currentTarget = Target.address selfAddress)
    {a : Nat} (hcaller : msg.caller = Target.address a) (ho : c.env = true → OracleOkAt a o)
    (hbenv : msg.blockEnv = Target.blockEnv) (htx : c.reads = true → msg.txEnv = Target.txEnv)
    (he : c.reads = true → EnvOk o)
    (b : Nat) (hb : b < p.blocks.length) (Rv : Nat) :
    ∀ (is : List Assemble.Instr) (h : Nat) (known : Known) (ty : List Ty) (S T : List Word) (k : Nat)
      (s : SolarTV.Machine.State) (pc : Nat) (M : ByteArray) (g : Nat)
      (st : State.TransactionState) (ss : Substate),
      blockOkM D p c mx kn b h known ty k is = true → h ≤ S.length →
      S.length + c.need b ≤ h + maxH mx b → KR known S → SR c ty S T → reach o call b is S s ≤ Tm →
      InvM c Tm code call (lowerInstrs p c b is ++ lowerFrom p c (b + 1) (p.blocks.drop (b + 1))) k Rv
        pc S s M g → Rel msg ss0 st ss s →
      SimOutM p c Tm mx kn code call msg ss0 st ss b Rv pc T M g (exec o call b is S s)
  | [], h, known, ty, S, T, k, s, pc, M, g, st, ss, hok, hh, hu, hk, hR, _, I, R => by
    simp only [blockOkM, fallOkK, fallOkL, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hok, hkl⟩ := hok
    have I2 := I.entry
    simp only [lowerInstrs, List.nil_append] at I2
    simp only [exec, SimOutM]
    exact ⟨⟨by omega, fun ht => ⟨by omega, by omega⟩, by simp⟩, pc, T, M, g, st, ss,
      Triple.of_imp fun _ h => h, SR.le hok.1.2 hR, KR.of_le hk hkl, I2, R⟩
  | i :: rest, h, known, ty, S, T, k, s, pc, M, g, st, ss, hok, hh, hu, hk, hR, hre, I, R => by
    have hL := hR.length
    have hctx : (⟨BitVec.ofNat 256 msg.data.size, o.env "returndatasize" s.world []⟩ :
        SolarTV.EVM.Context) = context o call s := by rw [hdata]; rfl
    cases hT : turnedElse c b i rest with
    | some e =>
      -- A turned branch: ISZERO; PUSH e; JUMPI, falling into the next block.
      obtain ⟨rfl, rfl⟩ := turnedElse_some hT
      simp only [blockOkM, hT, jumpOkK, jumpOkL, fallOkK, fallOkL, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨hk3, h1⟩, hdat⟩, ⟨⟨⟨⟨hen, hetgt⟩, hneed⟩, hety⟩, hcost⟩, hkj⟩, ⟨⟨hfall, hfty⟩, hcost'⟩, hkf⟩ := hok
      simp only [lowerInstrs, hT, List.cons_append, List.nil_append] at I
      obtain ⟨cond, S', T', rfl, rfl, hR'⟩ := sr_data1 hR hdat (by omega)
      obtain ⟨hlt0, hcode0, hs0⟩ := op_seg I.seg
      obtain ⟨n1, hd1, hs1⟩ := hs0.head
      obtain ⟨hlt2, hcode2, hseg⟩ := op_seg hs1
      simp only [Item.expected] at hd1
      have hS := I.stack; have hG := I.gas
      simp only [List.length_cons] at hS hh hu hL
      obtain ⟨g0, hg0, hisz⟩ := stack_ruleG (msg := msg) (M := M) (st := st) (ss := ss) (gas := g)
        (op := .iszero) (stack := cond :: T') (next := EvmRules.Evm.iszero cond :: T')
        (r := o.env "returndatasize" s.world []) rfl hlt0 hcode0 rfl (by omega)
        (by simp only [List.length_cons]; omega)
      obtain ⟨g1, hg1, hpush⟩ := push_itemG (msg := msg) (M := M) (st := st) (ss := ss)
        (gas := g0) (stack := EvmRules.Evm.iszero cond :: T') hd1 (by omega)
        (by simp only [List.length_cons]; omega)
      by_cases hc : cond = 0
      · -- The condition is zero: ISZERO gives one and the code jumps to the else block.
        subst hc
        have hoff := toNat_offset (G.target e hen hetgt).2.1 G.size_lt
        have hj := Logic.jumpi_takenG (message := msg) (memory := M) (state := st)
          (substate := ss) (returnData := .empty) (destination := BitVec.ofNat 256 (c.offset e))
          (rest := T') hlt2 hcode2 (show 10 ≤ g1 by omega) iszero_zero
          (by rw [hoff]; exact (G.target e hen hetgt).1)
        rw [hoff] at hj
        simp only [exec, List.length_cons, show ¬ S'.length + 1 + 1 > 1024 by omega,
          show ¬ S'.length + 1 > 1024 by omega, ite_false, ite_true, SimOutM]
        exact ⟨⟨by omega, fun _ => ⟨by omega, by omega⟩, Or.inr hetgt⟩, c.offset e, T', M, g1 - 10, st,
          ss, Triple.seq hisz (Triple.seq hpush hj), SR.le hety hR',
          KR.of_le (by simpa using hk.drop 1) hkj,
          I.target G hen hetgt (m := 3) (by omega) (by omega), R⟩
      · -- The condition is not zero: ISZERO gives zero and the code falls into the next block.
        have hj := Logic.jumpi_of_eq_zeroG (message := msg) (memory := M) (state := st)
          (substate := ss) (returnData := .empty) (destination := BitVec.ofNat 256 (c.offset e))
          (rest := T') hlt2 hcode2 (show 10 ≤ g1 by omega) (iszero_nonzero hc)
        simp only [exec, List.length_cons, show ¬ S'.length + 1 + 1 > 1024 by omega, ite_false,
          hc, SimOutM]
        refine ⟨⟨by omega, fun _ => ⟨by omega, by omega⟩, by simp⟩, _, T', M, g1 - 10, st, ss,
          Triple.seq hisz (Triple.seq hpush hj), SR.le hfty hR',
          KR.of_le (by simpa using hk.drop 1) hkf,
          ⟨hseg, ?_, I.le_top, I.mem⟩, R⟩
        have := I.gas
        omega
    | none =>
      by_cases hD : dropped p b i rest = true
      · rcases dropped_true hD with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hn⟩
        · -- A jump to the next block, left out: the code falls into it.
          simp only [blockOkM, hT, hD, ite_true, fallOkK, fallOkL, Bool.and_eq_true, Bool.or_eq_true,
            decide_eq_true_eq] at hok
          obtain ⟨hok, hkl⟩ := hok
          simp only [lowerInstrs, hT, hD, ite_true, List.nil_append] at I
          have hS := I.stack
          simp only [exec, show ¬ S.length + 1 > 1024 by omega, ite_false, SimOutM]
          exact ⟨⟨by omega, fun _ => ⟨by omega, by omega⟩, by simp⟩, pc, T, M, g, st, ss,
            Triple.of_imp fun _ h => h, SR.le hok.1.2 hR, KR.of_le hk hkl, I.entry, R⟩
        · -- The last block's STOP, left out: the code ends.
          simp only [lowerInstrs, hT, hD, ite_true, List.nil_append] at I
          have hseg := I.seg
          rw [lowerFrom_nil p c (by omega)] at hseg
          have hpc := hseg.nil_end
          simp only [exec, SimOutM]
          exact SpecG.consequence (stop_of_size_leG (by omega))
            (fun _ h => h) fun evm h => postL_stop R hself evm h
      have hD' : dropped p b i rest = false := by simpa using hD
      have hok' : blockStepM D p c mx kn b (fun h known ty k => blockOkM D p c mx kn b h known ty k rest) h known ty k i =
          true := by
        simpa only [blockOkM, hT, hD', Bool.false_eq_true, ite_false] using hok
      have I' : InvM c Tm code call (lowerInstr i ++ (lowerInstrs p c b rest ++
          lowerFrom p c (b + 1) (p.blocks.drop (b + 1)))) k Rv pc S s M g := by
        simpa only [lowerInstrs, hT, hD', Bool.false_eq_true, ite_false, List.append_assoc] using I
      clear hok hD hD' hT
      have IH := exec_simM (D := D) (mx := mx) (kn := kn) (o := o) (ss0 := ss0) G hT32 hTle hdata hvalue hstatic hself hcaller ho hbenv htx he b hb Rv rest
      -- An effect that pushes one word on both stacks for 2 gas and keeps the rest.
      have push2 : ∀ {e : SolarTV.Machine.Effect} {byte : Nat} {w : Word} {known' : Known},
          reach o call b (.effect e 0 :: rest) S s ≤ Tm → SolarTV.Machine.Effect.apply o call e [] s = some (some w, s) → KR known' (w :: S) →
          InvM c Tm code call (.op byte :: (lowerInstrs p c b rest ++
            lowerFrom p c (b + 1) (p.blocks.drop (b + 1)))) k Rv pc S s M g → 1 ≤ k →
          blockOkM D p c mx kn b (h + 1) known' (some false :: ty) (k - 1) rest = true →
          (∀ hlt : pc < code.size, code[pc] = UInt8.ofNat byte → 2 ≤ g → T.length < STACK_LIMIT →
            HoareG .fusaka (At code msg pc T M g st ss .empty)
              (At code msg (pc + 1) (w :: T) M (g - 2) st ss .empty)) →
          SimOutM p c Tm mx kn code call msg ss0 st ss b Rv pc T M g
            (exec o call b (.effect e 0 :: rest) S s) := by
        intro e byte w known' hre0 happ hkn I' hk1 hok hrule
        obtain ⟨hlt, hcode, hseg⟩ := op_seg I'.seg
        have hS := I'.stack; have hG := I'.gas
        rw [exec_effect0 happ (by omega)]
        rw [reach_effect0 happ (by omega)] at hre0
        exact SimOutM.pre (hrule hlt hcode (by omega) (by unfold STACK_LIMIT; omega))
          (IH (h + 1) known' _ _ _ (k - 1) s (pc + 1) M (g - 2) st ss hok (by simp; omega)
            (by hu_tac) hkn (SR.cons (τ := some false) rfl hR) (le_of_max_le_right hre0)
            (I'.next hk1 hseg (by simp) (by omega)) R)
      rcases i with mop | ⟨e, ar⟩ | t | t | t | _ | _ | _ | _ | _ | _ | _
      -- Every instruction but MLOAD, MSTORE, RETURN and REVERT is checked as `blockStepK` checks it.
      all_goals try simp only [blockStepM_eq, ne_eq, not_false_eq_true, reduceCtorEq] at hok'
      -- The check refuses the instructions outside the fragment.
      all_goals try (simp [blockStepK] at hok'; done)
      · rcases mop with sop | _ | _ | _ | _ | _ | _ <;> (try simp only [blockStepM_eq, ne_eq, not_false_eq_true, reduceCtorEq, SolarTV.EVM.Program.Instr.op.injEq] at hok') <;>
          try (simp [blockStepK] at hok'; done)
        · by_cases hpush : ∃ v, sop = .push v
          · obtain ⟨v, rfl⟩ := hpush
            simp only [blockStepK, Bool.and_eq_true, decide_eq_true_eq] at hok'
            simp only [lowerInstr, List.singleton_append] at I'
            obtain ⟨next, hd, hseg⟩ := I'.seg.head
            simp only [Item.expected] at hd
            have hS := I'.stack; have hG := I'.gas
            obtain ⟨g1, hg1, hpush⟩ := push_itemG (msg := msg) (M := M) (st := st) (ss := ss) (gas := g)
              (stack := T) hd (by omega) (by omega)
            have hv : BitVec.ofNat 256 v.toNat = v := by simp
            rw [hv] at hpush
            rw [exec_stack (next := v :: S) rfl (by omega) (by simp; omega)]
            rw [reach_stack (next := v :: S) rfl (by omega) (by simp; omega)] at hre
            exact SimOutM.pre hpush (IH (h + 1) (some v :: known) _ (v :: S) (v :: T) (k - 1) s next M g1
              st ss hok'.2 (by simp; omega) (by hu_tac)
              (hk.cons_some v)
              (SR.cons (τ := some false) rfl hR) hre (I'.next hok'.1 hseg (by simp) (by omega)) R)
          · have hne : ∀ v, sop ≠ .push v := fun v he => hpush ⟨v, he⟩
            obtain ⟨hk1, byte, hbyte, h', ty', S', T', hstep, hstepT, hR', hh', hlen', hlock, known', hkn,
              hok⟩ := stack_simK (ctx := context o call s) hne hok' hh hk hR
            rw [lowerInstr_stack hne, hbyte] at I'
            simp only [Option.getD_some, List.singleton_append] at I'
            obtain ⟨hlt, hcode, hseg⟩ := op_seg I'.seg
            rw [← hctx] at hstepT
            have hS := I'.stack; have hG := I'.gas
            obtain ⟨g1, hg1, hrule⟩ := stack_ruleG (M := M) (st := st) (ss := ss) (gas := g)
              (stack := T) hbyte hlt hcode hstepT (by omega) (by omega)
            rw [exec_stack hstep (by omega) (by omega)]
            rw [reach_stack hstep (by omega) (by omega)] at hre
            exact SimOutM.pre hrule (IH h' known' ty' S' T' (k - 1) s (pc + 1) M g1 st ss hok (by omega) (by hu_tac)
              hkn hR' hre (I'.next hk1 hseg (by omega) (by omega)) R)
        · -- MLOAD, at a known offset or not: its word within the run's reach.
          obtain ⟨hk1, h1, hdat, hok'⟩ := blockStepM_load hok'
          obtain ⟨x, S', T', rfl, rfl, hR'⟩ := sr_data1 hR hdat (by omega)
          simp only [lowerInstr, List.singleton_append] at I'
          obtain ⟨hlt, hcode, hseg⟩ := op_seg I'.seg
          have hS := I'.stack; have hG := I'.gas
          simp only [List.length_cons] at hS hG hh hL hu
          rw [reach_load (by omega)] at hre
          have hin : x.toNat + 32 ≤ Tm := le_of_max_le_left hre
          have hmod : M.size % 32 = 0 := by rw [I'.mem.1]; omega
          obtain ⟨hle, hcost⟩ := extend_cost (o := x) (sz := 32) hmod hT32 I'.le_top (Or.inr hin)
          have hbound : (32 : Word) = 0 ∨ x.toNat + (32 : Word).toNat ≤ 2 ^ 32 :=
            Or.inr (Nat.le_trans hin hTle)
          have hrule := Logic.mloadG (message := msg) (memory := M) (state := st) (substate := ss)
            (returnData := .empty) (start := x) (rest := T') (gas := g) hlt hcode (by omega)
          rw [load_eq I'.mem] at hrule
          rw [exec_load (by omega)]
          have hM' := size_memoryExtend M (extendMemory M.size [(x, 32)]).expandBy
          refine SimOutM.pre hrule (IH h _ _ _ _ (k - 1) _ (pc + 1) _ _ st ss hok' (by simp; omega)
            (by hu_tac) ((hk.drop 1).cons_none _) (SR.cons (τ := some false) rfl (by simpa using hR'))
            (le_of_max_le_right hre)
            ⟨hseg, by simp; omega, ?_, by rw [hM']; omega, memRel_expand I'.mem hbound⟩
            ⟨R.storage, R.account, R.logs⟩)
          rw [hM']; omega
        · -- MSTORE, at a known offset or not: its word within the run's reach.
          obtain ⟨hk1, h2, hdat, hok'⟩ := blockStepM_store hok'
          obtain ⟨x, v, S', T', rfl, rfl, hR'⟩ := sr_data2 hR hdat (by omega)
          simp only [lowerInstr, List.singleton_append] at I'
          obtain ⟨hlt, hcode, hseg⟩ := op_seg I'.seg
          have hS := I'.stack; have hG := I'.gas
          simp only [List.length_cons] at hS hG hh hL hu
          rw [reach_store (by omega)] at hre
          have hin : x.toNat + 32 ≤ Tm := le_of_max_le_left hre
          have hmod : M.size % 32 = 0 := by rw [I'.mem.1]; omega
          obtain ⟨hle, hcost⟩ := extend_cost (o := x) (sz := 32) hmod hT32 I'.le_top (Or.inr hin)
          obtain ⟨hmem', hsize⟩ := memRel_store (o := x) (v := v) I'.mem (Nat.le_trans hin hTle)
          have hext := size_memoryExtend_extendMemory' (memory := M) (start := x) (length := 32)
            hmod (by decide)
          rw [size_memoryExtend] at hext
          have h32 : (32 : U256).toNat = 32 := rfl
          rw [h32] at hext
          have hM' := hsize.trans hext.symm
          rw [exec_store (by omega)]
          refine SimOutM.pre (Logic.mstoreG (start := x) (value := v) (rest := T') (memory := M)
            (gas := g) hlt hcode (by omega)) (IH (h - 2) _ _ S' T' (k - 1) _ (pc + 1) _ _ st ss hok'
            (by omega) (by hu_tac) (hk.drop 2) hR' (le_of_max_le_right hre)
            ⟨hseg, by omega, ?_, by rw [hM']; omega, hmem'⟩
            ⟨R.storage, R.account, R.logs⟩)
          rw [hM']; omega
      · rcases e with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n | _ | name | _
        all_goals try (simp [blockStepK] at hok'; done)
        · -- SLOAD.
          rcases ar with _ | _ | ar <;> try (simp [blockStepK] at hok'; done)
          simp only [blockStepK, Bool.and_eq_true, decide_eq_true_eq] at hok'
          obtain ⟨⟨⟨hk1, h1⟩, hdat⟩, hok⟩ := hok'
          obtain ⟨x, S', T', rfl, rfl, hR'⟩ := sr_data1 hR hdat (by omega)
          simp only [lowerInstr, List.singleton_append] at I'
          obtain ⟨hlt, hcode, hseg⟩ := op_seg I'.seg
          have hS := I'.stack; have hG := I'.gas
          simp only [List.length_cons] at hS hG hh hL hu
          rw [exec_effect1 (w := s.storage x) rfl (by omega)]
          rw [reach_effect1 (w := s.storage x) rfl (by omega)] at hre
          have hrule := Logic.sloadG (message := msg) (memory := M) (state := st) (substate := ss)
            (returnData := .empty) (key := x) (rest := T') (gas := g) (by decide) hlt hcode rfl
            (by split <;> omega)
          rw [R.storage x] at hrule
          refine SimOutM.pre hrule ?_
          have hreads := fun k : Word => State.TransactionState.recordStorageRead_reads st
            msg.currentTarget msg.currentTarget (U256.toBeBytes x) (U256.toBeBytes k) default
          refine IH h _ _ _ _ (k - 1) s (pc + 1) M _ _ _ hok (by simp; omega) (by hu_tac) ((hk.drop 1).cons_none _)
            (SR.cons (τ := some false) rfl (by simpa using hR')) (le_of_max_le_right hre)
            (I'.next hk1 hseg (by simp) (by split <;> omega))
            ⟨fun k => ?_, ?_, R.logs⟩
          · rw [(hreads k).2.1]
            exact R.storage k
          · rw [(hreads x).1]
            exact R.account
        · -- SSTORE.
          rcases ar with _ | _ | _ | ar <;> try (simp [blockStepK] at hok'; done)
          simp only [blockStepK, Bool.and_eq_true, decide_eq_true_eq] at hok'
          obtain ⟨⟨⟨hk1, h2⟩, hdat⟩, hok⟩ := hok'
          obtain ⟨x, v, S', T', rfl, rfl, hR'⟩ := sr_data2 hR hdat (by omega)
          simp only [lowerInstr, List.singleton_append] at I'
          obtain ⟨hlt, hcode, hseg⟩ := op_seg I'.seg
          have hS := I'.stack; have hG := I'.gas
          simp only [List.length_cons] at hS hG hh hL hu
          rw [exec_effect2 (s' := { s with storage := SolarTV.Machine.update s.storage x v }) rfl
            (by omega)]
          rw [reach_effect2 (s' := { s with storage := SolarTV.Machine.update s.storage x v }) rfl
            (by omega)] at hre
          have hcost := sstoreCost_le (st.getStorageOriginal msg.currentTarget (U256.toBeBytes x))
            (st.getStorage msg.currentTarget (U256.toBeBytes x)) v
            (decide (U256.toBeBytes x ∉ ss.accessedStorageKeys.getD msg.currentTarget ∅))
          obtain ⟨st', hnew, hothers, -, hacc, -, -, hrule⟩ := sstore_of_accountG
            (message := msg) (memory := M) (state := st) (substate := ss) (returnData := .empty)
            (key := x) (new := v) (rest := T') (gas := g) (by decide) (by decide) hlt hcode hstatic
            rfl (by simp only [CALL_STIPEND]; omega) (by omega) R.account
          refine SimOutM.pre hrule ?_
          refine IH (h - 2) _ _ S' T' (k - 1) _ (pc + 1) M _ _ _ hok (by omega) (by hu_tac) (hk.drop 2)
            hR' (le_of_max_le_right hre) ?_ ⟨fun k => ?_, by rw [hacc]; exact R.account, R.logs⟩
          · exact ⟨hseg, by omega, by omega, I'.le_top, I'.mem⟩
          by_cases hk : k = x
          · subst hk
            rw [hnew]
            simp [SolarTV.Machine.update]
          · rw [hothers _ _ (Or.inr fun he => hk (U256.toBeBytes_inj he)), R.storage k]
            simp [SolarTV.Machine.update, hk]
        · -- CALLDATALOAD.
          rcases ar with _ | _ | ar <;> try (simp [blockStepK] at hok'; done)
          simp only [blockStepK, Bool.and_eq_true, decide_eq_true_eq] at hok'
          obtain ⟨⟨⟨hk1, h1⟩, hdat⟩, hok⟩ := hok'
          obtain ⟨x, S', T', rfl, rfl, hR'⟩ := sr_data1 hR hdat (by omega)
          simp only [lowerInstr, List.singleton_append] at I'
          obtain ⟨hlt, hcode, hseg⟩ := op_seg I'.seg
          have hS := I'.stack; have hG := I'.gas
          simp only [List.length_cons] at hS hG hh hL hu
          rw [exec_effect1 (w := SolarTV.Machine.calldataWord call x) rfl (by omega)]
          rw [reach_effect1 (w := SolarTV.Machine.calldataWord call x) rfl (by omega)] at hre
          have hrule := Logic.calldataloadG (message := msg) (memory := M) (state := st)
            (substate := ss) (returnData := .empty) (start := x) (rest := T') (gas := g) hlt hcode
            (by omega)
          rw [hdata, ← calldataWord_eq] at hrule
          exact SimOutM.pre hrule (IH h _ _ _ _ (k - 1) s (pc + 1) M (g - 3) st ss hok (by simp; omega) (by hu_tac)
            ((hk.drop 1).cons_none _) (SR.cons (τ := some false) rfl (by simpa using hR'))
            (le_of_max_le_right hre) (I'.next hk1 hseg (by simp) (by omega)) R)
        · -- CALLDATASIZE.
          rcases ar with _ | ar <;> try (simp [blockStepK] at hok'; done)
          simp only [blockStepK, Bool.and_eq_true, decide_eq_true_eq] at hok'
          exact push2 (w := BitVec.ofNat 256 call.calldata.size) hre rfl (hk.cons_none _) I' hok'.1 hok'.2
            fun hlt hcode hg hs => by rw [← hdata]; exact Logic.calldatasizeG hlt hcode hg hs
        · -- CALLVALUE.
          rcases ar with _ | ar <;> try (simp [blockStepK] at hok'; done)
          simp only [blockStepK, Bool.and_eq_true, decide_eq_true_eq] at hok'
          exact push2 (w := BitVec.ofNat 256 call.callvalue) hre rfl (hk.cons_none _) I' hok'.1 hok'.2
            fun hlt hcode hg hs => by rw [← hvalue]; exact Logic.callvalueG hlt hcode hg hs
        · -- CALLER.
          rcases ar with _ | ar <;> try (simp [blockStepK] at hok'; done)
          simp only [blockStepK, Bool.and_eq_true, decide_eq_true_eq] at hok'
          obtain ⟨⟨henv, hk1⟩, hok⟩ := hok'
          exact push2 (w := o.caller.setWidth 256) hre rfl (hk.cons_none _) I' hk1 hok
            fun hlt hcode hg hs => by
              rw [(ho henv).1, ← hcaller]; exact Logic.callerG hlt hcode hg hs
        · -- ADDRESS.
          rcases ar with _ | ar <;> try (simp [blockStepK] at hok'; done)
          simp only [blockStepK, Bool.and_eq_true, decide_eq_true_eq] at hok'
          exact push2 (w := BitVec.ofNat 256 SolarTV.environment.callee) hre rfl (hk.cons_none _) I' hok'.1
            hok'.2 fun hlt hcode hg hs => by
              rw [← address_word, ← hself]; exact Logic.addressG hlt hcode hg hs
        · -- LOGn.
          rcases known with _ | ⟨_ | ow, _ | ⟨_ | sw, known'⟩⟩ <;> try (simp [blockStepK] at hok'; done)
          simp only [blockStepK, rangeOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok'
          obtain ⟨⟨⟨⟨⟨⟨⟨hn4, rfl⟩, hk1⟩, hnh⟩, hdat⟩, hin⟩, hlc⟩, hok⟩ := hok'
          rcases S with _ | ⟨x, _ | ⟨y, S1⟩⟩
          · exact hk.not_nil.elim
          · exact hk.not_one.elim
          obtain ⟨rfl, hk'⟩ := KR.head hk
          obtain ⟨rfl, -⟩ := KR.head hk'
          rcases T with _ | ⟨x', _ | ⟨y', T1⟩⟩
          · simp at hL
          · simp at hL
          simp only [List.length_cons] at hh hL hu
          obtain ⟨tops, S2, rfl, hlen⟩ : ∃ tops S2, S1 = tops ++ S2 ∧ tops.length = n :=
            ⟨S1.take n, S1.drop n, (List.take_append_drop n S1).symm, by simp; omega⟩
          obtain ⟨tops', T2, rfl, hlen'⟩ : ∃ tops' T2, T1 = tops' ++ T2 ∧ tops'.length = n :=
            ⟨T1.take n, T1.drop n, (List.take_append_drop n T1).symm, by simp; omega⟩
          subst hlen
          have htake := hR.data hdat
          simp only [List.take_succ_cons, List.cons.injEq, List.take_left' hlen',
            List.take_left' rfl] at htake
          obtain ⟨rfl, rfl, rfl⟩ := htake
          have hR' : SR c (ty.drop (tops.length + 2)) S2 T2 := by
            simpa using SR.drop (tops.length + 2) hR
          simp only [lowerInstr, hn4, ite_true, List.singleton_append] at I'
          obtain ⟨hlt, hcode, hseg⟩ := op_seg I'.seg
          have hS := I'.stack; have hG := I'.gas
          simp only [List.length_cons, List.length_append] at hS hG hh hL hu
          rw [reach_log (by omega)] at hre
          have hin' := rangeEnd_le (le_of_max_le_left hre)
          have hmod : M.size % 32 = 0 := by rw [I'.mem.1]; omega
          obtain ⟨hle, hcost⟩ := extend_cost (o := ow) (sz := sw) hmod hT32 I'.le_top hin'
          have hbound : sw = 0 ∨ ow.toNat + sw.toNat ≤ 2 ^ 32 :=
            hin'.imp_right fun h0 => Nat.le_trans h0 hTle
          have hrule := Logic.logG (n := ⟨tops.length, by omega⟩) (message := msg) (memory := M)
            (state := st) (substate := ss) (returnData := .empty) (start := ow) (size := sw)
            (words := tops) (rest := T2) (gas := g) rfl hlt hcode (decode_log ⟨tops.length, by omega⟩) hstatic
            (show logCost tops.length sw + (extendMemory M.size [(ow, sw)]).cost ≤ g by omega)
          dsimp only at hrule
          rw [exec_log (by omega)]
          have hM' := size_memoryExtend M (extendMemory M.size [(ow, sw)]).expandBy
          obtain ⟨L, hL1, hL2⟩ := R.logs
          refine SimOutM.pre hrule (IH (h - (tops.length + 2)) _ _ S2 T2 (k - 1) _ (pc + 1) _ _ st _
            hok (by omega) (by hu_tac) (by simpa using hk.drop (tops.length + 2)) hR' (le_of_max_le_right hre) ⟨hseg, by omega, ?_,
            by rw [hM']; omega, memRel_expand I'.mem hbound⟩ ⟨R.storage, R.account, ?_⟩)
          · rw [hM']; omega
          · refine ⟨L ++ [⟨msg.currentTarget, tops.map U256.toBeBytes,
              memoryReadBytes (memoryExtend M (extendMemory M.size [(ow, sw)]).expandBy)
                ow.toNat sw.toNat⟩], by simp [Array.toList_push, hL1],
              filter_snoc_log ▸ forall₂_snoc hL2 ⟨rfl, rfl, ?_⟩⟩
            exact read_eq I'.mem
        · -- KECCAK256.
          rcases ar with _ | _ | _ | ar <;> try (simp [blockStepK] at hok'; done)
          rcases known with _ | ⟨_ | ow, _ | ⟨_ | sw, known'⟩⟩ <;> try (simp [blockStepK] at hok'; done)
          simp only [blockStepK, rangeOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok'
          obtain ⟨⟨⟨⟨⟨⟨henv, hk1⟩, h2⟩, hdat⟩, hin⟩, hkc⟩, hok⟩ := hok'
          obtain ⟨x, y, S', T', rfl, rfl, hR'⟩ := sr_data2 hR hdat (kr_two_le hk)
          obtain ⟨rfl, hk'⟩ := KR.head hk
          obtain ⟨rfl, -⟩ := KR.head hk'
          simp only [lowerInstr, List.singleton_append] at I'
          obtain ⟨hlt, hcode, hseg⟩ := op_seg I'.seg
          have hS := I'.stack; have hG := I'.gas
          simp only [List.length_cons] at hS hG hh hL hu
          rw [reach_keccak (by omega)] at hre
          have hin' := rangeEnd_le (le_of_max_le_left hre)
          have hmod : M.size % 32 = 0 := by rw [I'.mem.1]; omega
          obtain ⟨hle, hcost⟩ := extend_cost (o := ow) (sz := sw) hmod hT32 I'.le_top hin'
          have hbound : sw = 0 ∨ ow.toNat + sw.toNat ≤ 2 ^ 32 :=
            hin'.imp_right fun h0 => Nat.le_trans h0 hTle
          obtain ⟨-, hkec⟩ := ho henv
          have hrule := Logic.keccak256G (message := msg) (memory := M) (state := st) (substate := ss)
            (returnData := .empty) (start := ow) (size := sw) (rest := T') (gas := g) hlt hcode
            (by omega)
          rw [byteArray_eq_of_map (read_eq I'.mem), ← hkec] at hrule
          rw [exec_keccak (by omega)]
          have hM' := size_memoryExtend M (extendMemory M.size [(ow, sw)]).expandBy
          refine SimOutM.pre hrule (IH (h - 1) _ _ _ _ (k - 1) _ (pc + 1) _ _ st ss hok
            (by simp; omega) (by hu_tac) ((hk.drop 2).cons_none _) (SR.cons (τ := some false) rfl hR') (le_of_max_le_right hre)
            ⟨hseg, by simp; omega, ?_,
            by rw [hM']; omega, memRel_expand I'.mem hbound⟩ ⟨R.storage, R.account, R.logs⟩)
          rw [hM']; omega
        · -- An environment read of the block or the transaction.
          rcases ar with _ | ar <;> try (simp [blockStepK] at hok'; done)
          simp only [blockStepK, Bool.and_eq_true, decide_eq_true_eq] at hok'
          obtain ⟨⟨⟨hreads, hsome⟩, hk1⟩, hok⟩ := hok'
          obtain ⟨⟨byte, w⟩, hread⟩ := Option.isSome_iff_exists.1 hsome
          simp only [lowerInstr, hread, Option.map_some, Option.getD_some,
            List.singleton_append] at I'
          exact push2 (w := BitVec.ofNat 256 w) hre
            (by simp [SolarTV.Machine.Effect.apply, he hreads name byte w hread]) (hk.cons_none _) I' hk1 hok
            fun hlt hcode hg hs => env_readG hread hlt hcode hbenv (htx hreads) hg hs
      · -- JUMP.
        simp only [blockStepK, jumpOkK, jumpOkL, Bool.and_eq_true, decide_eq_true_eq] at hok'
        obtain ⟨hk2, ⟨⟨⟨⟨⟨htn, htgt⟩, hneed⟩, hty⟩, hcost⟩, hkj⟩⟩ := hok'
        simp only [lowerInstr, List.cons_append, List.nil_append] at I'
        obtain ⟨n1, hd1, hs1⟩ := I'.seg.head
        obtain ⟨hlt2, hcode2, -⟩ := op_seg hs1
        simp only [Item.expected] at hd1
        have hS := I'.stack; have hG := I'.gas
        have hoff := toNat_offset (G.target t htn htgt).2.1 G.size_lt
        obtain ⟨g1, hg1, hpush⟩ := push_itemG (msg := msg) (M := M) (st := st) (ss := ss) (gas := g)
          (stack := T) hd1 (by omega) (by omega)
        have hj := Logic.jumpG (message := msg) (memory := M) (state := st) (substate := ss)
          (returnData := .empty) (rest := T) hlt2 hcode2 (show 8 ≤ g1 by omega)
          (by rw [hoff]; exact (G.target t htn htgt).1)
        rw [hoff] at hj
        simp only [exec, show ¬ S.length + 1 > 1024 by omega, ite_false, SimOutM]
        exact ⟨⟨by omega, fun _ => ⟨by omega, by omega⟩, Or.inr htgt⟩, c.offset t, T, M, g1 - 8, st, ss,
          Triple.seq hpush hj, SR.le hty hR, KR.of_le hk hkj,
          I'.target G htn htgt (m := 2) (by omega) (by omega), R⟩
      · -- JUMPI.
        simp only [blockStepK, jumpOkK, jumpOkL, Bool.and_eq_true, decide_eq_true_eq] at hok'
        obtain ⟨⟨⟨⟨hk2, h1⟩, hdat⟩, ⟨⟨⟨⟨⟨htn, htgt⟩, hneed⟩, hty⟩, hcost⟩, hkj⟩⟩, hok'⟩ := hok'
        obtain ⟨cond, S', T', rfl, rfl, hR'⟩ := sr_data1 hR hdat (by omega)
        simp only [lowerInstr, List.cons_append, List.nil_append] at I'
        obtain ⟨n1, hd1, hs1⟩ := I'.seg.head
        obtain ⟨hlt2, hcode2, hseg⟩ := op_seg hs1
        simp only [Item.expected] at hd1
        have hS := I'.stack; have hG := I'.gas
        simp only [List.length_cons] at hS hh hL hu
        have hoff := toNat_offset (G.target t htn htgt).2.1 G.size_lt
        obtain ⟨g1, hg1, hpush⟩ := push_itemG (msg := msg) (M := M) (st := st) (ss := ss) (gas := g)
          (stack := cond :: T') hd1 (by omega) (by simp; omega)
        by_cases hc : cond = 0
        · subst hc
          have hj := Logic.jumpi_of_eq_zeroG (message := msg) (memory := M) (state := st)
            (substate := ss) (returnData := .empty) (destination := BitVec.ofNat 256 (c.offset t))
            (rest := T') hlt2 hcode2 (show 10 ≤ g1 by omega) rfl
          simp only [exec, List.length_cons, show ¬ S'.length + 1 + 1 > 1024 by omega, ite_false,
            ite_true]
          rw [reach_jumpi0 (by omega)] at hre
          exact SimOutM.pre (Triple.seq hpush hj) (IH (h - 1) (known.drop 1) _ S' T' (k - 2) s (n1 + 1) M
            (g1 - 10) st ss hok' (by omega) (by hu_tac) (by simpa using hk.drop 1) hR' hre
            (I'.next2 hk2 hseg (by simp only [List.length_cons]; omega) (by omega)) R)
        · have hj := Logic.jumpi_takenG (message := msg) (memory := M) (state := st)
            (substate := ss) (returnData := .empty) (destination := BitVec.ofNat 256 (c.offset t))
            (rest := T') hlt2 hcode2 (show 10 ≤ g1 by omega) hc
            (by rw [hoff]; exact (G.target t htn htgt).1)
          rw [hoff] at hj
          simp only [exec, List.length_cons, show ¬ S'.length + 1 + 1 > 1024 by omega, ite_false,
            hc, SimOutM]
          exact ⟨⟨by omega, fun _ => ⟨by omega, by omega⟩, Or.inr htgt⟩, c.offset t, T', M, g1 - 10, st,
            ss, Triple.seq hpush hj, SR.le hty hR', KR.of_le (by simpa using hk.drop 1) hkj,
            I'.target G htn htgt (m := 2) (by omega) (by omega), R⟩
      · -- A pushed return label: a PUSH of the block's offset.
        simp only [blockStepK, Bool.and_eq_true, decide_eq_true_eq] at hok'
        obtain ⟨⟨⟨hk1, hmem⟩, ht32⟩, hok⟩ := hok'
        have hmem' : t ∈ c.rets := by simpa using hmem
        simp only [lowerInstr, List.singleton_append] at I'
        obtain ⟨next, hd, hseg⟩ := I'.seg.head
        simp only [Item.expected] at hd
        have hS := I'.stack; have hG := I'.gas
        obtain ⟨g1, hg1, hpush⟩ := push_itemG (msg := msg) (M := M) (st := st) (ss := ss) (gas := g)
          (stack := T) hd (by omega) (by omega)
        have htn : (BitVec.ofNat 256 t).toNat = t := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        simp only [exec, show ¬ S.length + 1 > 1024 by omega, ite_false]
        rw [reach_pushLabel (by omega)] at hre
        exact SimOutM.pre hpush (IH (h + 1) _ _ _ _ (k - 1) s next M g1 st ss hok (by simp; omega) (by hu_tac)
          (hk.cons_none _) (SR.cons ⟨by rw [htn]; exact hmem', by rw [htn]⟩ hR) hre
          (I'.next hk1 hseg (by simp) (by omega)) R)
      · -- A dynamic jump to a return label: a JUMP to the label's offset.
        simp only [blockStepK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
          List.all_eq_true] at hok'
        obtain ⟨⟨⟨hk1, h1⟩, hlab⟩, hall⟩ := hok'
        rcases S with _ | ⟨x, S'⟩
        · simp at hh; omega
        rcases T with _ | ⟨y, T'⟩
        · simp at hL
        obtain ⟨hw, hR'⟩ := SR.uncons.1 hR
        rw [hlab] at hw
        obtain ⟨hmem, rfl⟩ := hw
        have hj' := hall _ hmem
        simp only [jumpOkK, jumpOkL, Bool.and_eq_true, decide_eq_true_eq] at hj'
        obtain ⟨⟨⟨⟨⟨htn, htgt⟩, hneed⟩, hty⟩, hcost⟩, hkj⟩ := hj'
        simp only [lowerInstr, List.singleton_append] at I'
        obtain ⟨hlt, hcode, -⟩ := op_seg I'.seg
        have hS := I'.stack; have hG := I'.gas
        simp only [List.length_cons] at hS hh hL hu
        have hoff := toNat_offset (G.target _ htn htgt).2.1 G.size_lt
        have hj := Logic.jumpG (message := msg) (memory := M) (state := st) (substate := ss)
          (returnData := .empty) (destination := BitVec.ofNat 256 (c.offset x.toNat)) (rest := T')
          hlt hcode (show 8 ≤ g by omega) (by rw [hoff]; exact (G.target _ htn htgt).1)
        rw [hoff] at hj
        simp only [exec, SimOutM]
        exact ⟨⟨by omega, fun _ => ⟨by omega, by omega⟩, Or.inr htgt⟩, c.offset x.toNat, T', M, g - 8, st,
          ss, hj, SR.le hty hR', KR.of_le (by simpa using hk.drop 1) hkj,
          I'.target G htn htgt (m := 1) (by omega) (by omega), R⟩
      · -- A conditional dynamic jump to a return label (the label on top, the condition below):
        -- a JUMPI to the label's offset, or on to the next item.
        simp only [blockStepK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
          List.all_eq_true] at hok'
        obtain ⟨⟨⟨⟨⟨hk1, h2⟩, hlab⟩, hdat⟩, hall⟩, hok⟩ := hok'
        rcases S with _ | ⟨x, S1⟩
        · simp at hh; omega
        rcases T with _ | ⟨y, T1⟩
        · simp at hL
        obtain ⟨hw, hR1⟩ := SR.uncons.1 hR
        rw [hlab] at hw
        obtain ⟨hmem, rfl⟩ := hw
        obtain ⟨cond, S', T', rfl, rfl, hR'⟩ := sr_data1 hR1 hdat (by simp at hh; omega)
        simp only [lowerInstr, List.singleton_append] at I'
        obtain ⟨hlt, hcode, hseg⟩ := op_seg I'.seg
        have hS := I'.stack; have hG := I'.gas
        simp only [List.length_cons] at hS hh hL hu
        by_cases hc : cond = 0
        · subst hc
          have hj := Logic.jumpi_of_eq_zeroG (message := msg) (memory := M) (state := st)
            (substate := ss) (returnData := .empty)
            (destination := BitVec.ofNat 256 (c.offset x.toNat)) (rest := T') hlt hcode
            (show 10 ≤ g by omega) rfl
          simp only [exec, ↓reduceIte]
          rw [reach_jumpiDyn0] at hre
          exact SimOutM.pre hj (IH (h - 2) _ _ S' T' (k - 1) s (pc + 1) M (g - 10) st ss hok
            (by omega) (by hu_tac) (hk.drop 2) hR' hre (I'.next hk1 hseg (by simp; omega) (by omega)) R)
        · have hj' := hall _ hmem
          simp only [jumpOkK, jumpOkL, Bool.and_eq_true, decide_eq_true_eq] at hj'
          obtain ⟨⟨⟨⟨⟨htn, htgt⟩, hneed⟩, hty⟩, hcost⟩, hkj⟩ := hj'
          have hoff := toNat_offset (G.target _ htn htgt).2.1 G.size_lt
          have hj := Logic.jumpi_takenG (message := msg) (memory := M) (state := st)
            (substate := ss) (returnData := .empty)
            (destination := BitVec.ofNat 256 (c.offset x.toNat)) (rest := T') hlt hcode
            (show 10 ≤ g by omega) hc (by rw [hoff]; exact (G.target _ htn htgt).1)
          rw [hoff] at hj
          simp only [exec, hc, ↓reduceIte, SimOutM]
          exact ⟨⟨by omega, fun _ => ⟨by omega, by omega⟩, Or.inr htgt⟩, c.offset x.toNat, T', M,
            g - 10, st, ss, hj, SR.le hty hR', KR.of_le (by simpa using hk.drop 2) hkj,
            I'.target G htn htgt (m := 1) (by omega) (by omega), R⟩
      · -- STOP.
        simp only [lowerInstr, List.singleton_append] at I'
        obtain ⟨hlt, hcode, -⟩ := op_seg I'.seg
        simp only [exec, SimOutM]
        exact SpecG.consequence (Logic.stopG hlt hcode) (fun _ h => h)
          fun evm h => postL_stop R hself evm h
      -- RETURN and REVERT: two data words, a range within the run's reach.
      all_goals
        obtain ⟨h2S, hdat⟩ := blockStepM_halt (by simp) hok' hk hh
        obtain ⟨x, y, S', T', rfl, rfl, -⟩ := sr_data2 hR hdat h2S
        simp only [lowerInstr, List.singleton_append] at I'
        obtain ⟨hlt, hcode, -⟩ := op_seg I'.seg
        have hG := I'.gas
        have hmod : M.size % 32 = 0 := by rw [I'.mem.1]; omega
        have hin : y = 0 ∨ x.toNat + y.toNat ≤ Tm := by
          first
            | (rw [reach_ret] at hre; exact rangeEnd_le hre)
            | (rw [reach_revert] at hre; exact rangeEnd_le hre)
        obtain ⟨-, hcost⟩ := extend_cost (o := x) (sz := y) hmod hT32 I'.le_top hin
      · simp only [exec, SolarTV.EVM.Program.output, SimOutM, Bool.false_eq_true, ↓reduceIte]
        exact SpecG.consequence (return_postSG (ss := ss) hlt hcode (by omega) rfl
          (by rw [read_eq I'.mem]; rfl) rfl (R.slot hself)) (fun _ h => h)
          (fun _ h => ⟨ss, h, R.logs⟩)
      · simp only [exec, SolarTV.EVM.Program.output, SimOutM, ↓reduceIte]
        exact SpecG.consequence (revert_postSG (ss := ss) (by decide) hlt hcode (by omega) rfl
          (by rw [read_eq I'.mem]; rfl) rfl) (fun _ h => h) (fun _ h => ⟨ss, h, R.logs⟩)



/-! ## The checker's facts -/

theorem blocksXM_get {D : List Nat} {p : Assemble.Program} {cx : CtxCert} {kn : List Known} :
    ∀ (l : List (List Assemble.Instr)) (b : Nat), blocksXM D p cx kn b l = true →
      ∀ k (hk : k < l.length) j, j < cx.count (b + k) → ctxOkM D p cx kn (b + k) j l[k] = true
  | [], _, _, _, hk, _, _ => absurd hk (by simp)
  | x :: l, b, h, 0, _, j, hj => by
    simp only [blocksXM, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    simpa using h.1 j (by simpa using hj)
  | x :: l, b, h, k + 1, hk, j, hj => by
    simp only [blocksXM, Bool.and_eq_true] at h
    have := blocksXM_get l (b + 1) h.2 k (by simp at hk; omega) j
      (by rw [show b + 1 + k = b + (k + 1) by omega]; exact hj)
    rw [show b + (k + 1) = b + 1 + k by omega]
    simpa using this

/-- The facts of the checker. -/
structure GlobXM (D : List Nat) (p : Assemble.Program) (cx : CtxCert) (kn : List Known) (code : ByteArray) :
    Prop where
  glob : GlobLT p cx.base code
  block : ∀ b (hb : b < p.blocks.length) j, j < cx.count b → ctxOkM D p cx kn b j p.blocks[b] = true

theorem globXM_of_checkXM {D : List Nat} {p : Assemble.Program} {code : ByteArray} {cx : CtxCert}
    {kn : List Known} (h : checkXM D p code cx kn = true) :
    GlobXM D p cx kn code ∧ Seg (bytesOf code) cx.base.offset 0 (lower p cx.base) code.size ∧
      0 < cx.count 0 ∧ (cx.at 0 0).need = 0 ∧ KLe [] (entryK kn 0) = true := by
  simp only [checkXM, Bool.and_eq_true, decide_eq_true_eq] at h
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
  · have := blocksXM_get p.blocks 0 hblocks b hb j (by simpa using hj)
    simpa using this

/-! ## The forward simulation -/

/-- The relation at a block entry, with gas for `R` more items: `AssembleCtxKnown.EntK`'s with the
memory bound `Tm`. -/
def EntM (p : Assemble.Program) (cx : CtxCert) (kn : List Known) (code : ByteArray) (call : Call)
    (Tm R : Nat) (x : Nat × List Word × State) (pc : Nat) (T : List Word) (M : ByteArray) (g : Nat) :
    Prop :=
  ∃ (c : Cert) (mx : List Nat), Same c cx.base ∧ x.1 ≤ p.blocks.length ∧
    (x.1 < p.blocks.length → c.need x.1 ≤ x.2.1.length ∧ x.2.1.length ≤ maxH mx x.1) ∧
    SR c (c.entry x.1) x.2.1 T ∧ KR (entryK kn x.1) x.2.1 ∧
    EntryM c Tm code call (lowerFrom p c x.1 (p.blocks.drop x.1)) R pc x.2.2 M g ∧
    (x.1 < p.blocks.length → ∃ j, j < cx.count x.1 ∧ c.need x.1 = (cx.at x.1 j).need ∧
      maxH mx x.1 = (cx.at x.1 j).max ∧ c.entry x.1 = (cx.at x.1 j).types ∧
      LabOk (cx.at x.1 j).labs x.2.1)

open SolarTV.EVM.Program in
/-- **EthLib runs the bytecode as SolarTV runs `p`**, from a block whose relation holds, with gas
for `fuel` blocks and memory up to `Tm`: to SolarTV's result when its run ends within them and
reaches at most `Tm` bytes. -/
theorem run_simXM {D : List Nat} {p : Assemble.Program} {cx : CtxCert} {kn : List Known} {code : ByteArray}
    (G : GlobXM D p cx kn code) {Tm : Nat} (hT32 : Tm % 32 = 0) (hTle : Tm ≤ 2 ^ 32)
    {o : SolarTV.Machine.Oracle} {call : SolarTV.Call} {msg : Message .fusaka} {ss0 : Substate}
    (hdata : msg.data = call.calldata) (hvalue : msg.value = BitVec.ofNat 256 call.callvalue)
    (hstatic : msg.isStatic = false) (hself : msg.currentTarget = Target.address selfAddress)
    {a : Nat} (hcaller : msg.caller = Target.address a) (ho : cx.base.env = true → OracleOkAt a o)
    (hbenv : msg.blockEnv = Target.blockEnv) (htx : cx.base.reads = true → msg.txEnv = Target.txEnv)
    (he : cx.base.reads = true → EnvOk o) :
    ∀ (fuel b : Nat) (S T : List Word) (s : SolarTV.Machine.State) (pc : Nat) (M : ByteArray)
      (g : Nat) (st : State.TransactionState) (ss : Substate),
      EntM p cx kn code call Tm (fuel * bmax cx.base) (b, S, s) pc T M g → Rel msg ss0 st ss s →
      reachRun o call p fuel (b, S, s) ≤ Tm →
      ∀ r, SolarTV.Machine.iterate (block o call p) fuel (b, S, s) = some r →
        SpecG .fusaka (At code msg pc T M g st ss .empty) (PostL call msg.currentTarget ss0 r.2 r.1)
  | 0, b, S, T, s, pc, M, g, st, ss, _, _, _, r, hr => by simp [SolarTV.Machine.iterate] at hr
  | fuel + 1, b, S, T, s, pc, M, g, st, ss, hE, R, hre, r, hr => by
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
      simp only [ctxOkM, Bool.and_eq_true] at hck
      obtain ⟨⟨hblk0, hexOk⟩, hcov⟩ := hck
      have hR : SR c (c.entry b) S T := by
        rw [heb, ← he0]
        exact SR_congr hsame' hR0 (by rw [he0, hcr]; exact labsCover_mem hcov hlab)
      have E : EntryM c Tm code call (lowerFrom p c b (p.blocks.drop b)) ((fuel + 1) * bmax c) pc s M g := by
        rw [hbc]; exact entryM_congr hsame' E0
      have hn : c.need b ≤ S.length := by rw [hcb, ← hn0]; exact (hneed0 hb).1
      have hm : S.length ≤ maxH mx b := by rw [hmb, ← hm0]; exact (hneed0 hb).2
      have hGc : GlobLT p c code := globLT_congr ⟨hsame.1.symm, hsame.2.1.symm, hsame.2.2.symm⟩ G.glob
      rw [← hc, ← hmx] at hblk0
      simp only [blockCtxOkM, Bool.and_eq_true, decide_eq_true_eq] at hblk0
      obtain ⟨⟨⟨hL, hnm⟩, hstk⟩, hblock⟩ := hblk0
      have hbm := budget_le_bmax c b
      have hfm : (fuel + 1) * bmax c = fuel * bmax c + bmax c := Nat.succ_mul _ _
      obtain ⟨pc1, g1, hlabel, hg1, I1⟩ : ∃ pc1 g1, HoareG .fusaka (At code msg pc T M g st ss .empty)
          (At code msg pc1 T M g1 st ss .empty) ∧ g1 + (if isTarget p c b then 1 else 0) ≤ g ∧
          InvM c Tm code call (lowerInstrs p c b p.blocks[b] ++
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
      simp only [reachRun, List.getElem?_eq_getElem hb] at hre
      have hsim := exec_simM (D := D) (o := o) (kn := kn) hGc hT32 hTle hdata hvalue hstatic hself hcaller
        (by rw [hc]; exact ho) hbenv (by rw [hc]; exact htx) (by rw [hc]; exact he) b hb (fuel * bmax c)
        p.blocks[b] (c.need b) (entryK kn b) (c.entry b) S T _ s pc1 M g1 st ss hblock hn (by omega)
        hkr0 hR (le_of_max_le_left hre) I1 R
      cases hexE : exits b (cx.at b j).labs p.blocks[b] with
      | none => rw [hexE] at hexOk; simp [exitsOk] at hexOk
      | some Ex =>
      rw [hexE] at hexOk
      simp only [SolarTV.Machine.iterate, block_in hb] at hr
      generalize hx : exec o call b p.blocks[b] S s = x at hsim hr hre
      rcases x with ⟨halt, s'⟩ | ⟨t, S', s'⟩
      · simp only [Option.some.injEq] at hr
        subst hr
        exact SpecG.seq hlabel hsim
      · obtain ⟨⟨htle, hneedt, hj⟩, pc', T', M', g', st', ss', hh, hR', hkr', E', R'⟩ := hsim
        obtain ⟨L', hmemE, hL'⟩ := exits_sound o call b p.blocks[b] _ S s Ex _ hlab hexE hx
        have IH := run_simXM G hT32 hTle hdata hvalue hstatic hself hcaller ho hbenv htx he fuel t S' T' s'
          pc' M' g' st' ss' ⟨c, mx, hsame, htle, hneedt, hR', hkr', by rw [← hbc]; exact E', fun ht => ?_⟩
          R' (le_of_max_le_right hre) r hr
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

/-- **The forward assembly theorem with dynamic memory in blocks.** When SolarTV's run of `p` ends
within `n` blocks and reaches at most `T` bytes of memory (`reachRun`), from
`gasBoundL { cx.base with top := T } n` gas on EthLib runs the exact bytecode to exactly its result. -/
theorem forward_of_checkXM {D : List Nat} {p : Assemble.Program} {code : ByteArray} {cx : CtxCert}
    {kn : List Known}
    (hc : checkXM D p code cx kn = true) (o : SolarTV.Machine.Oracle) (ho : cx.base.env = true → OracleOk o)
    (he : cx.base.reads = true → EnvOk o) (call : SolarTV.Call) (n : Nat)
    (r : SolarTV.Machine.Halt × SolarTV.Machine.State)
    (hit : SolarTV.Machine.iterate (SolarTV.EVM.Program.block o call p) n
      (0, [], SolarTV.Machine.State.initial call) = some r)
    {T : Nat} (hT : cx.base.top ≤ T) (hT32 : T % 32 = 0) (hTle : T ≤ 2 ^ 32)
    (hreach : reachRun o call p n (0, [], SolarTV.Machine.State.initial call) ≤ T)
    {gas : Nat} (hg : gasBoundL { cx.base with top := T } n ≤ gas) :
    Final.Target.runWith gas code call = some (SolarTV.Machine.observe call r.2 r.1) := by
  obtain ⟨G, hseg, hcount, hneed0, hk0⟩ := globXM_of_checkXM hc
  have hm0 : memoryGasCost (ByteArray.empty).size = 0 := by decide
  refine Assemble.run_of_rel_with code call r.2 r.1 gas fun st R => ?_
  have h0n : 0 < p.blocks.length + 1 := by omega
  have hsame := certAt_same cx (p.blocks.length + 1) 0 0
  have hn0 : (certAt cx (p.blocks.length + 1) 0 0).need 0 = (cx.at 0 0).need := by
    rw [certAt_need h0n, pick_of_exit (exitCtx_self cx 0 0)]
  refine SpecG.toSpec (run_simXM G hT32 hTle rfl (by simp [Final.Target.messageWith, Target.message]) rfl rfl
    rfl ho rfl (fun _ => rfl) he n 0 [] [] _ 0 .empty gas st Substate.empty
    ⟨certAt cx (p.blocks.length + 1) 0 0, maxsAt cx (p.blocks.length + 1) 0 0, hsame, Nat.zero_le _,
      fun _ => ⟨by simp [hn0, hneed0], by simp⟩, SR.nil _ _, KR.of_le (KR.nil _) hk0,
      ⟨?_, ?_, by simp, memRel_initial⟩,
      fun _ => ⟨0, hcount, hn0, by rw [maxsAt_max h0n, pick_of_exit (exitCtx_self cx 0 0)],
        by rw [certAt_entry h0n, pick_of_exit (exitCtx_self cx 0 0)], LabOk.empty _⟩⟩ R hreach r hit)
  · rw [hsame.offset, lowerFrom_congr hsame.2.1, List.drop_zero]
    exact hseg
  · rw [hm0]
    unfold gasBoundL at hg
    exact Nat.le_trans (Nat.add_le_add_left (Nat.sub_le _ _) _) hg

/-- The forward stage at one gas, for the calls whose run ends within `n` blocks and reaches at
most `T` bytes of memory: `AssembleCtxKnown.stage_of_checkXK_gas`'s statement for `checkXM`. -/
theorem stage_of_checkXM_gas {D : List Nat} {p : Assemble.Program} {code : ByteArray} {cx : CtxCert}
    {kn : List Known}
    (hc : checkXM D p code cx kn = true) (o : SolarTV.Machine.Oracle) (ho : cx.base.env = true → OracleOk o)
    (he : cx.base.reads = true → EnvOk o) (call : SolarTV.Call) (n : Nat)
    (ends : ∃ r, SolarTV.Machine.iterate (SolarTV.EVM.Program.block o call p) n
      (0, [], SolarTV.Machine.State.initial call) = some r)
    {T : Nat} (hT : cx.base.top ≤ T) (hT32 : T % 32 = 0) (hTle : T ≤ 2 ^ 32)
    (hreach : reachRun o call p n (0, [], SolarTV.Machine.State.initial call) ≤ T)
    {gas : Nat} (hg : gasBoundL { cx.base with top := T } n ≤ gas) (obs : SolarTV.Observable)
    (hrun : (SolarTV.evmirSem o).run p call = some obs) :
    Final.Target.runWith gas code call = some obs := by
  obtain ⟨r, hit⟩ := ends
  have hres : (SolarTV.evmirSem o).run p call = some (SolarTV.Machine.observe call r.2 r.1) := by
    change (SolarTV.EVM.Program.layer.result o p call).map _ = _
    rw [SolarTV.EVM.Program.layer.result_of_ends ⟨n, hit⟩]
    rfl
  rw [hres] at hrun
  cases hrun
  exact forward_of_checkXM hc o ho he call n r hit hT hT32 hTle hreach hg

/-- info: 'SolidCore.Refinement.Solar.AssembleCtxMem.forward_of_checkXM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forward_of_checkXM

/-- info: 'SolidCore.Refinement.Solar.AssembleCtxMem.stage_of_checkXM_gas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stage_of_checkXM_gas

end SolidCore.Refinement.Solar.AssembleCtxMem
