import SolidCore.Refinement.Solar.AssembleCut

/-!
# The simulation of a block, for a program that ends before its code does

`AssembleLoop.exec_simC` reads a block back over the checker's walk of the lowered program, which
ends at the end of the code (`code.size`). Code that creates carries the child's init code as data
after the program, so the program's walk ends at `E < code.size`. Here the walk ends at any `E`:
`InvE`, `EntryE`, `GlobTE`, `SimOutBE`, `SimOutCE` and `exec_simCE` are `InvL`, `EntryL`, `GlobT`,
`SimOutB`, `SimOutC` and `exec_simC` with `Seg … E` for `Seg … code.size`, and every byte the
frame decodes is still `code`'s, so `CODECOPY` and `CODESIZE` read the whole code.

The walk's end is reached only by falling past the last block (off its last instruction, or at
its STOP that the assembler leaves out), where the code stops only when `E = code.size`. `HCl`
rules that out otherwise: the block is not the last, or `E = code.size`, or its instructions
`closes`: an instruction that halts or jumps comes before the block's end, with no turned final
branch and no final jump or STOP the assembler leaves out before it. A next block that
`exec_simCE` gives is below the number of blocks, or `E = code.size`.
-/

namespace SolidCore.Refinement.Solar.AssembleTraceSimE

open SolidCore.Refinement.Solar.Assemble
open SolidCore.Refinement.Solar.AssembleLoop SolidCore.Refinement.Solar.AssembleCut
open SolarTV.Assembly
open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic GasCosts
open SolidCore.Refinement.Evm.Wide
open SolarTV.EVM.Program

/-! ## Where a block's run can end -/

/-- An instruction after which a block's run never goes on to the next instruction: a halt or a
jump. -/
def haltsI : Assemble.Instr → Bool
  | .stop | .ret | .revert | .invalid | .jump _ | .jumpDyn | .jumpTable _ => true
  | _ => false

/-- Whether the rest `is` of block `b` ends before the block's end on every path: an instruction
that halts or jumps comes first, with no turned final branch (which falls into the next block)
and no final jump to the next block or last STOP that the assembler leaves out before it. -/
def closes (p : Assemble.Program) (c : Cert) (b : Nat) : List Assemble.Instr → Bool
  | [] => false
  | i :: rest =>
    (turnedElse c b i rest).isNone && !dropped p b i rest && (haltsI i || closes p c b rest)

/-- **What rules out the run of block `b`'s rest `is` reaching the program's end `E`**: the
block is not the last, or the program ends where the code does, or `is` closes. -/
def HCl (p : Assemble.Program) (c : Cert) (code : ByteArray) (E b : Nat) (is : List Assemble.Instr) :
    Prop :=
  b + 1 < p.blocks.length ∨ E = code.size ∨ closes p c b is = true

theorem HCl.rest {p : Assemble.Program} {c : Cert} {code : ByteArray} {E b : Nat}
    {i : Assemble.Instr} {rest : List Assemble.Instr} (h : HCl p c code E b (i :: rest))
    (hT : turnedElse c b i rest = none) (hD : dropped p b i rest = false) (hi : haltsI i = false) :
    HCl p c code E b rest := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · simp only [closes, hT, Option.isNone_none, hD, Bool.not_false, hi, Bool.false_or,
      Bool.true_and] at h
    exact .inr (.inr h)

/-- A rest of a block that does not close falls into a next block below the number of blocks,
or the program ends where the code does. -/
theorem HCl.fall {p : Assemble.Program} {c : Cert} {code : ByteArray} {E b : Nat}
    {is : List Assemble.Instr} (h : HCl p c code E b is) (hc : closes p c b is = false) :
    b + 1 < p.blocks.length ∨ E = code.size := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr h
  · rw [hc] at h
    cases h

/-! ## The invariants, with the walk ending at `E` -/

/-- `AssembleLoop.InvL` with the walk ending at `E`. -/
structure InvE (c : Cert) (code : ByteArray) (E : Nat) (call : SolarTV.Call) (items : List Item)
    (k R pc : Nat) (S : List Word) (s : SolarTV.Machine.State) (M : ByteArray) (g : Nat) : Prop where
  seg : Seg (bytesOf code) c.offset pc items E
  stack : S.length + k ≤ 1000
  gas : 22100 * (k + R) + (memoryGasCost c.top - memoryGasCost M.size) ≤ g
  le_top : M.size ≤ c.top
  mem : MemRel s.memory M

/-- `AssembleLoop.EntryL` with the walk ending at `E`. -/
structure EntryE (c : Cert) (code : ByteArray) (E : Nat) (call : SolarTV.Call) (items : List Item)
    (R pc : Nat) (s : SolarTV.Machine.State) (M : ByteArray) (g : Nat) : Prop where
  seg : Seg (bytesOf code) c.offset pc items E
  gas : 22100 * R + (memoryGasCost c.top - memoryGasCost M.size) ≤ g
  le_top : M.size ≤ c.top
  mem : MemRel s.memory M

theorem InvE.next {c : Cert} {code : ByteArray} {E : Nat} {call : SolarTV.Call} {item : Item}
    {items : List Item} {k R pc next : Nat} {S S' : List Word} {s : SolarTV.Machine.State}
    {M : ByteArray} {g g' : Nat} (I : InvE c code E call (item :: items) k R pc S s M g) (hk : 1 ≤ k)
    (hseg : Seg (bytesOf code) c.offset next items E) (hS : S'.length ≤ S.length + 1)
    (hg : g ≤ g' + 22100) : InvE c code E call items (k - 1) R next S' s M g' where
  seg := hseg
  stack := by have := I.stack; omega
  gas := by have := I.gas; omega
  le_top := I.le_top
  mem := I.mem

theorem InvE.next2 {c : Cert} {code : ByteArray} {E : Nat} {call : SolarTV.Call} {i1 i2 : Item}
    {items : List Item} {k R pc next : Nat} {S S' : List Word} {s : SolarTV.Machine.State}
    {M : ByteArray} {g g' : Nat} (I : InvE c code E call (i1 :: i2 :: items) k R pc S s M g)
    (hk : 2 ≤ k) (hseg : Seg (bytesOf code) c.offset next items E)
    (hS : S'.length ≤ S.length + 1) (hg : g ≤ g' + 44200) :
    InvE c code E call items (k - 2) R next S' s M g' where
  seg := hseg
  stack := by have := I.stack; omega
  gas := by have := I.gas; omega
  le_top := I.le_top
  mem := I.mem

/-- A block's end, falling into the next one: the entry invariant with the reserve. -/
theorem InvE.entry {c : Cert} {code : ByteArray} {E : Nat} {call : SolarTV.Call} {items : List Item}
    {k R pc : Nat} {S : List Word} {s : SolarTV.Machine.State} {M : ByteArray} {g : Nat}
    (I : InvE c code E call items k R pc S s M g) : EntryE c code E call items R pc s M g where
  seg := I.seg
  gas := by have := I.gas; omega
  le_top := I.le_top
  mem := I.mem

/-- `AssembleLoop.GlobT` with the walk ending at `E`: each jump target's walk ends there. -/
structure GlobTE (p : Assemble.Program) (c : Cert) (code : ByteArray) (E : Nat) : Prop where
  top_mod : c.top % 32 = 0
  top_le : c.top ≤ 2 ^ 200
  size_lt : code.size < 2 ^ 32
  target : ∀ t, t < p.blocks.length → isTarget p c t = true →
    isValidJumpDest (validJumpDestinations code) (c.offset t) = true ∧ c.offset t < code.size ∧
    Seg (bytesOf code) c.offset (c.offset t) (lowerFrom p c t (p.blocks.drop t)) E

/-- `InvL.targetT` with the walk ending at `E`. -/
theorem InvE.targetT {p : Assemble.Program} {c : Cert} {code : ByteArray} {E : Nat}
    (G : GlobTE p c code E) {call : SolarTV.Call} {t m : Nat} {items : List Item} {k R pc : Nat}
    {S : List Word} {s : SolarTV.Machine.State} {M : ByteArray} {g g' : Nat}
    (I : InvE c code E call items k R pc S s M g) (htn : t < p.blocks.length)
    (htgt : isTarget p c t = true) (hm : m ≤ k) (hg : g ≤ g' + 22100 * m) :
    EntryE c code E call (lowerFrom p c t (p.blocks.drop t)) R (c.offset t) s M g' where
  seg := (G.target t htn htgt).2.2
  gas := by
    have := I.gas
    have hm' : 22100 * m ≤ 22100 * k := Nat.mul_le_mul_left _ hm
    rw [Nat.mul_add] at this
    omega
  le_top := I.le_top
  mem := I.mem

/-- `Seg.head_op` with the walk ending anywhere. -/
theorem _root_.SolidCore.Refinement.Solar.Assemble.Seg.head_opE {code : ByteArray}
    {offset : Nat → Nat} {pc byte e : Nat} {items : List Item}
    (h : Seg (bytesOf code) offset pc (.op byte :: items) e) :
    ∃ hlt : pc < code.size, code[pc] = UInt8.ofNat byte ∧
      Seg (bytesOf code) offset (pc + 1) items e := by
  obtain ⟨next, hd, hseg⟩ := h.head
  simp only [Item.expected] at hd
  obtain ⟨hlt, hcode, rfl⟩ := op_item hd
  exact ⟨hlt, hcode, hseg⟩

/-! ## A block up to its first GAS, call or creation -/

/-- `AssembleLoop.SimOutB` with the walk ending at `E`, and a next block below the number of
blocks or `E = code.size`. -/
def SimOutBE (p : Assemble.Program) (c : Cert) (mx : List Nat) (code : ByteArray) (E : Nat) (call : SolarTV.Call)
    (msg : Message .fusaka) (ss0 : Substate) (rd : ByteArray) (st : State.TransactionState)
    (ss : Substate) (b R pc : Nat) (T : List Word) (M : ByteArray) (g Gs : Nat) :
    (SolarTV.Machine.Halt × SolarTV.Machine.State) ⊕ (Nat × List Word × SolarTV.Machine.State) →
      Prop
  | .inl (halt, s') =>
    SpecG .fusaka (At code msg pc T M g st ss rd) (PostL call msg.currentTarget ss0 s' halt)
  | .inr (t, S', s') => (t ≤ p.blocks.length ∧
      (t < p.blocks.length → c.need t ≤ S'.length ∧ S'.length ≤ maxH mx t) ∧
      (t = b + 1 ∨ isTarget p c t = true) ∧ (t < p.blocks.length ∨ E = code.size)) ∧
      ∃ pc' T' M' g' st' ss', HoareG .fusaka (At code msg pc T M g st ss rd)
        (At code msg pc' T' M' g' st' ss' rd) ∧ SR c (c.entry t) S' T' ∧
        EntryE c code E call (lowerFrom p c t (p.blocks.drop t)) R pc' s' M' g' ∧
        Rel msg ss0 st' ss' s' ∧ MemBudget Gs M' g'

theorem SimOutBE.pre {p : Assemble.Program} {c : Cert} {mx : List Nat} {code : ByteArray} {E : Nat}
    {call : SolarTV.Call} {msg : Message .fusaka} {ss0 : Substate} {st st1 : State.TransactionState}
    {ss ss1 : Substate} {rd : ByteArray} {b R pc pc1 : Nat} {T T1 : List Word} {M M1 : ByteArray}
    {g g1 Gs : Nat} {r : (SolarTV.Machine.Halt × SolarTV.Machine.State) ⊕ (Nat × List Word × SolarTV.Machine.State)}
    (h : HoareG .fusaka (At code msg pc T M g st ss rd) (At code msg pc1 T1 M1 g1 st1 ss1 rd))
    (h1 : SimOutBE p c mx code E call msg ss0 rd st1 ss1 b R pc1 T1 M1 g1 Gs r) :
    SimOutBE p c mx code E call msg ss0 rd st ss b R pc T M g Gs r := by
  match r, h1 with
  | .inl (_, _), hspec => exact SpecG.seq h hspec
  | .inr (_, _, _), ⟨hneed, pc', T', M', g', st', ss', hh, hR, hinv, hrel, hb⟩ =>
    exact ⟨hneed, pc', T', M', g', st', ss', Triple.seq h hh, hR, hinv, hrel, hb⟩

/-- `AssembleLoop.SimOutC` with the walk ending at `E`: at a stop, also `HCl` of the rest of the
block from the instruction it stops at. -/
def SimOutCE (p : Assemble.Program) (c : Cert) (mx : List Nat) (code : ByteArray) (E : Nat) (call : SolarTV.Call)
    (msg : Message .fusaka) (ss0 : Substate) (rd : ByteArray)
    (st : State.TransactionState) (ss : Substate) (b R pc : Nat) (T : List Word) (M : ByteArray)
    (g Gs : Nat) : CRes → Prop
  | .done r => SimOutBE p c mx code E call msg ss0 rd st ss b R pc T M g Gs r
  | .cut i rest S' s' => isCutI i = true ∧
    ∃ (h : Nat) (known : Known) (ty : List Ty) (k pc' : Nat) (T' : List Word) (M' : ByteArray)
      (g' : Nat) (st' : State.TransactionState) (ss' : Substate),
      HoareG .fusaka (At code msg pc T M g st ss rd) (At code msg pc' T' M' g' st' ss' rd) ∧
      blockOkC p c mx b h known ty k (i :: rest) = true ∧ h ≤ S'.length ∧
      S'.length + c.need b ≤ h + maxH mx b ∧ KR known S' ∧ SR c ty S' T' ∧
      InvE c code E call (lowerInstrs p c b (i :: rest) ++
        lowerFrom p c (b + 1) (p.blocks.drop (b + 1))) k R pc' S' s' M' g' ∧
      Rel msg ss0 st' ss' s' ∧ MemBudget Gs M' g' ∧ HCl p c code E b (i :: rest)

theorem SimOutCE.pre {p : Assemble.Program} {c : Cert} {mx : List Nat} {code : ByteArray} {E : Nat}
    {call : SolarTV.Call}
    {msg : Message .fusaka} {ss0 : Substate} {st st1 : State.TransactionState} {ss ss1 : Substate}
    {rd : ByteArray} {b R pc pc1 : Nat} {T T1 : List Word} {M M1 : ByteArray} {g g1 Gs : Nat}
    {r : CRes}
    (h : HoareG .fusaka (At code msg pc T M g st ss rd) (At code msg pc1 T1 M1 g1 st1 ss1 rd))
    (h1 : SimOutCE p c mx code E call msg ss0 rd st1 ss1 b R pc1 T1 M1 g1 Gs r) :
    SimOutCE p c mx code E call msg ss0 rd st ss b R pc T M g Gs r := by
  match r, h1 with
  | .done _, h1 => exact SimOutBE.pre h h1
  | .cut _ _ _ _, ⟨hi, hc, known, ty, k, pc', T', M', g', st', ss', hh, rest'⟩ =>
    exact ⟨hi, hc, known, ty, k, pc', T', M', g', st', ss', Triple.seq h hh, rest'⟩


set_option hygiene false in
/-- The budget after an instruction that leaves memory as it was. -/
local macro "bud_tac" : tactic => `(tactic| first | exact Hb | exact MemBudget.spend Hb (by omega))

set_option hygiene false in
/-- The budget after an instruction that grows memory and pays for it. -/
local macro "bud_mem" : tactic => `(tactic| exact MemBudget.grow hmod Hb (by omega) hM')

set_option hygiene false in
/-- The bound of the stack in lockstep with the height of the check. -/
local macro "hu_tac" : tactic => `(tactic| first | omega | (simp at hu ⊢; omega) | (simp; omega))

open SolarTV.EVM.Program in
/-- **`AssembleLoop.exec_simC` with the walk ending at `E`**: EthLib runs the code of a block's
instructions from the offset of the next one as SolarTV runs them, over steps monotone in gas, with
gas for the reserve `R` beyond the block, for a rest of the block that cannot reach `E` unless
`E = code.size` (`HCl`). -/
theorem exec_simCE {p : Assemble.Program} {c : Cert} {mx : List Nat} {code : ByteArray} {E : Nat} (G : GlobTE p c code E)
    {o : SolarTV.Machine.Oracle} {call : SolarTV.Call} {msg : Message .fusaka} {ss0 : Substate}
    (hdata : msg.data = call.calldata) (hvalue : msg.value = BitVec.ofNat 256 call.callvalue)
    (hstatic : msg.isStatic = false) (hself : msg.currentTarget = Target.address selfAddress)
    (hcaller : msg.caller = Target.address callerAddress) (ho : c.env = true → OracleOk o)
    (hbenv : msg.blockEnv = Target.blockEnv) (htx : msg.txEnv = Target.txEnv)
    (he : c.reads = true → EnvOk o)
    (b : Nat) (hb : b < p.blocks.length) (Rv Gs : Nat) (rd : ByteArray) :
    ∀ (is : List Assemble.Instr), HCl p c code E b is → ∀ (h : Nat) (known : Known) (ty : List Ty) (S T : List Word) (k : Nat)
      (s : SolarTV.Machine.State) (pc : Nat) (M : ByteArray) (g : Nat)
      (st : State.TransactionState) (ss : Substate),
      blockOkC p c mx b h known ty k is = true → h ≤ S.length →
      S.length + c.need b ≤ h + maxH mx b → KR known S → SR c ty S T →
      InvE c code E call (lowerInstrs p c b is ++ lowerFrom p c (b + 1) (p.blocks.drop (b + 1))) k Rv
        pc S s M g → Rel msg ss0 st ss s → MemBudget Gs M g →
      SimOutCE p c mx code E call msg ss0 rd st ss b Rv pc T M g Gs (execC o call b is S s)
  | [], hcl, h, known, ty, S, T, k, s, pc, M, g, st, ss, hok, hh, hu, _, hR, I, R, Hb => by
    simp only [blockOkC, fallOkL, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
    have I2 := I.entry
    simp only [lowerInstrs, List.nil_append] at I2
    simp only [execC, SimOutCE, SimOutBE]
    exact ⟨⟨by omega, fun ht => ⟨by omega, by omega⟩, by simp, hcl.fall rfl⟩, pc, T, M, g, st, ss,
      Triple.of_imp fun _ h => h, SR.le hok.1.2 hR, I2, R, Hb⟩
  | i :: rest, hcl, h, known, ty, S, T, k, s, pc, M, g, st, ss, hok, hh, hu, hk, hR, I, R, Hb => by
    have hL := hR.length
    have hctx : (⟨BitVec.ofNat 256 msg.data.size, o.env "returndatasize" s.world []⟩ :
        SolarTV.EVM.Context) = context o call s := by rw [hdata]; rfl
    cases hT : turnedElse c b i rest with
    | some e =>
      -- A turned branch: ISZERO; PUSH e; JUMPI, falling into the next block.
      have hfallE := hcl.fall (by simp [closes, hT])
      obtain ⟨rfl, rfl⟩ := turnedElse_some hT
      simp only [blockOkC, hT, jumpOkL, fallOkL, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨hk3, h1⟩, hdat⟩, ⟨⟨⟨hen, hetgt⟩, hneed⟩, hety⟩, hcost⟩, ⟨hfall, hfty⟩, hcost'⟩ := hok
      simp only [lowerInstrs, hT, List.cons_append, List.nil_append] at I
      rcases S with _ | ⟨cond, S'⟩
      · simp at hh; omega
      rcases T with _ | ⟨cond', T'⟩
      · simp at hL
      obtain rfl := (SR.head hR hdat).symm
      have hR' := (SR.uncons.1 hR).2
      simp only [List.length_cons] at hL
      obtain ⟨n0, hd0, hs0⟩ := I.seg.head
      obtain ⟨n1, hd1, hs1⟩ := hs0.head
      obtain ⟨n2, hd2, hseg⟩ := hs1.head
      simp only [Item.expected] at hd0 hd1 hd2
      obtain ⟨hlt0, hcode0, rfl⟩ := op_item hd0
      obtain ⟨hlt2, hcode2, rfl⟩ := op_item hd2
      have hS := I.stack; have hG := I.gas
      simp only [List.length_cons] at hS hh hu
      obtain ⟨g0, hg0, hisz⟩ := stack_ruleG (msg := msg) (M := M) (st := st) (ss := ss) (rd := rd) (gas := g)
        (op := .iszero) (stack := cond :: T') (next := EvmRules.Evm.iszero cond :: T')
        (r := o.env "returndatasize" s.world []) rfl hlt0 hcode0 rfl (by omega)
        (by simp only [List.length_cons]; omega)
      have hg0u := gas_le_of_hoareG hisz (by simp only [List.length_cons] at *; omega)
      obtain ⟨g1, hg1, hpush⟩ := push_itemG (msg := msg) (M := M) (st := st) (ss := ss) (rd := rd)
        (gas := g0) (stack := EvmRules.Evm.iszero cond :: T') hd1 (by omega)
        (by simp only [List.length_cons]; omega)
      have hg1u := gas_le_of_hoareG hpush (by simp only [List.length_cons] at *; omega)
      by_cases hc : cond = 0
      · -- The condition is zero: ISZERO gives one and the code jumps to the else block.
        subst hc
        have hoff := toNat_offset (G.target e hen hetgt).2.1 G.size_lt
        have hj := Logic.jumpi_takenG (message := msg) (memory := M) (state := st)
          (substate := ss) (returnData := rd) (destination := BitVec.ofNat 256 (c.offset e))
          (rest := T') hlt2 hcode2 (show 10 ≤ g1 by omega) iszero_zero
          (by rw [hoff]; exact (G.target e hen hetgt).1)
        rw [hoff] at hj
        simp only [execC, List.length_cons, show ¬ S'.length + 1 + 1 > 1024 by omega,
          show ¬ S'.length + 1 > 1024 by omega, ite_false, ite_true, SimOutCE, SimOutBE]
        exact ⟨⟨by omega, fun _ => ⟨by omega, by omega⟩, Or.inr hetgt, .inl hen⟩, c.offset e, T', M, g1 - 10, st,
          ss, Triple.seq hisz (Triple.seq hpush hj), SR.le hety hR',
          I.targetT G hen hetgt (m := 3) (by omega) (by omega), R, by bud_tac⟩
      · -- The condition is not zero: ISZERO gives zero and the code falls into the next block.
        have hj := Logic.jumpi_of_eq_zeroG (message := msg) (memory := M) (state := st)
          (substate := ss) (returnData := rd) (destination := BitVec.ofNat 256 (c.offset e))
          (rest := T') hlt2 hcode2 (show 10 ≤ g1 by omega) (iszero_nonzero hc)
        simp only [execC, List.length_cons, show ¬ S'.length + 1 + 1 > 1024 by omega, ite_false,
          hc, SimOutCE, SimOutBE]
        refine ⟨⟨by omega, fun _ => ⟨by omega, by omega⟩, by simp, hfallE⟩, _, T', M, g1 - 10, st, ss,
          Triple.seq hisz (Triple.seq hpush hj), SR.le hfty hR',
          ⟨hseg, ?_, I.le_top, I.mem⟩, R, by bud_tac⟩
        have := I.gas
        omega
    | none =>
      by_cases hD : dropped p b i rest = true
      · have hfallE := hcl.fall (by simp [closes, hT, hD])
        rcases dropped_true hD with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hn⟩
        · -- A jump to the next block, left out: the code falls into it.
          simp only [blockOkC, hT, hD, ite_true, fallOkL, Bool.and_eq_true, Bool.or_eq_true,
            decide_eq_true_eq] at hok
          simp only [lowerInstrs, hT, hD, ite_true, List.nil_append] at I
          have hS := I.stack
          simp only [execC, show ¬ S.length + 1 > 1024 by omega, ite_false, SimOutCE, SimOutBE]
          exact ⟨⟨by omega, fun _ => ⟨by omega, by omega⟩, by simp, hfallE⟩, pc, T, M, g, st, ss,
            Triple.of_imp fun _ h => h, SR.le hok.1.2 hR, I.entry, R, by bud_tac⟩
        · -- The last block's STOP, left out: the code ends.
          simp only [lowerInstrs, hT, hD, ite_true, List.nil_append] at I
          have hseg := I.seg
          rw [lowerFrom_nil p c (by omega)] at hseg
          have hpc := hseg.nil_end
          -- The last block, so the program ends where the code does.
          have hEs : E = code.size := hfallE.resolve_left (by omega)
          simp only [execC, SimOutCE, SimOutBE]
          exact SpecG.consequence (stop_of_size_leG (by omega))
            (fun _ h => h) fun evm h => postL_stop R hself evm h
      have hD' : dropped p b i rest = false := by simpa using hD
      by_cases hG : isGasI i = true
      · obtain rfl := isGasI_eq hG
        simp only [execC, cutEffect, ite_true, SimOutCE]
        exact ⟨rfl, h, known, ty, k, pc, T, M, g, st, ss, Triple.of_imp fun _ h => h,
          hok, hh, hu, hk, hR, I, R, by bud_tac, hcl⟩
      have hG' : isGasI i = false := by simpa using hG
      by_cases hMc : isMemCutI i = true
      · rw [execC_cut hMc]
        simp only [SimOutCE]
        exact ⟨by simp [isCutI, hMc], h, known, ty, k, pc, T, M, g, st, ss, Triple.of_imp fun _ h => h,
          hok, hh, hu, hk, hR, I, R, Hb, hcl⟩
      have hMc' : isMemCutI i = false := by simpa using hMc
      simp only [isMemCutI, Bool.or_eq_false_iff] at hMc'
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnl, hns⟩, hnr⟩, hnv⟩, hnk⟩, hnlog⟩, hncd⟩, hnsc⟩, hnrds⟩, hnrdc⟩, hncall⟩, hnc2⟩,
        hncc⟩ := hMc'
      by_cases hDup : isCcDup i rest = true
      · -- The DUP of a CODECOPY's destination over the code offset the check knows: the block stops at
        -- the CODECOPY, with that offset second on the stack.
        obtain ⟨j, rest', rfl, rfl⟩ : ∃ j rest', i = .op (.stack (.dup j)) ∧
            rest = .effect .codecopy 3 :: rest' := by
          unfold isCcDup at hDup
          split at hDup
          · exact ⟨_, _, rfl, rfl⟩
          · cases hDup
        obtain ⟨off, known0, rfl⟩ : ∃ off known0, known = some off :: known0 := by
          rcases known with _ | ⟨_ | off, known0⟩ <;> first | exact ⟨_, _, rfl⟩ |
            simp [blockOkC, hT, hD', hG', hnl, hns, hnr, hnv, hnk, hnlog, hncd, hnsc, hnrds, hnrdc,
              hncall, hnc2, hncc, isCcDup] at hok
        have e : blockOkC p c mx b h (some off :: known0) ty k
            (.op (.stack (.dup j)) :: .effect .codecopy 3 :: rest') = (c.calls && c.creates &&
              blockStepL p c mx b (fun h _ ty k => blockOkC p c mx b h [some 0, some off] ty k
                (.effect .codecopy 3 :: rest')) h (some off :: known0) ty k (.op (.stack (.dup j)))) := by
          simp only [blockOkC, hT, hD', hG', hnl, hns, hnr, hnv, hnk, hnlog, hncd, hnsc, hnrds, hnrdc,
            hncall, hnc2, hncc, isCcDup, Bool.or_false, Bool.false_eq_true, ite_false, ite_true]
        rw [e] at hok
        have hokd := ((Bool.and_eq_true _ _).mp hok).2
        have I' : InvE c code E call (lowerInstr (.op (.stack (.dup j))) ++
            (lowerInstrs p c b (.effect .codecopy 3 :: rest') ++
            lowerFrom p c (b + 1) (p.blocks.drop (b + 1)))) k Rv pc S s M g := by
          simpa only [lowerInstrs, hT, hD', Bool.false_eq_true, ite_false, List.append_assoc] using I
        have hne : ∀ v, SolarTV.EVM.Op.dup j ≠ .push v := fun v h => by cases h
        obtain ⟨hk1, byte, hbyte, h', ty', S', T', hstep, hstepT, hR', hh', hlen', hlock, known', hkn,
          hokn⟩ := stack_simL (ctx := context o call s) hne hokd hh hk hR
        rw [lowerInstr_stack hne, hbyte] at I'
        simp only [Option.getD_some, List.singleton_append] at I'
        obtain ⟨hlt, hcode, hseg⟩ := I'.seg.head_opE
        rw [← hctx] at hstepT
        have hS := I'.stack; have hG := I'.gas
        obtain ⟨g1, hg1, hrule⟩ := stack_ruleG (M := M) (st := st) (ss := ss) (rd := rd) (gas := g)
          (stack := T) hbyte hlt hcode hstepT (by omega) (by omega)
        have hg1u := gas_le_of_hoareG hrule
          (by omega)
        rw [execC_stack hstep (by omega) (by omega), execC_cut (show isMemCutI (.effect .codecopy 3) = true by rfl)]
        refine SimOutCE.pre hrule ?_
        obtain ⟨x, hx⟩ := ccDup_prefix hk hstep
        exact ⟨rfl, h', [some x, some off], ty', k - 1, _, T', M, g1, st, ss, Triple.of_imp fun _ h => h,
          by rw [blockOkC_cc_known x 0 off]; exact hokn, hh', by omega, hx, hR',
          I'.next hk1 hseg (by omega) (by omega), R, by bud_tac, hcl.rest rfl rfl rfl⟩
      have hDup' : isCcDup i rest = false := by simpa using hDup
      have hok' : blockStepL p c mx b (fun h known ty k => blockOkC p c mx b h known ty k rest) h known ty k i =
          true := by
        simpa only [blockOkC, hT, hD', hG', hnl, hns, hnr, hnv, hnk, hnlog, hncd, hnsc, hnrds, hnrdc,
          hncall, hnc2, hncc, hDup', Bool.and_false, Bool.or_false, Bool.false_eq_true, ite_false] using hok
      have I' : InvE c code E call (lowerInstr i ++ (lowerInstrs p c b rest ++
          lowerFrom p c (b + 1) (p.blocks.drop (b + 1)))) k Rv pc S s M g := by
        simpa only [lowerInstrs, hT, hD', Bool.false_eq_true, ite_false, List.append_assoc] using I
      have IH := fun hi : haltsI i = false => exec_simCE (mx := mx) (o := o) (ss0 := ss0) G hdata hvalue
        hstatic hself hcaller ho hbenv htx he b hb Rv Gs rd rest (hcl.rest hT hD' hi)
      clear hok hD hD' hT hcl
      rcases i with mop | ⟨e, ar⟩ | t | t | t | _ | _ | _ | _ | _ | _ | _
      · rcases mop with sop | _ | _ | _ | _ | _ | _
        · by_cases hpush : ∃ v, sop = .push v
          · obtain ⟨v, rfl⟩ := hpush
            simp only [blockStepL, Bool.and_eq_true, decide_eq_true_eq] at hok'
            simp only [lowerInstr, List.singleton_append] at I'
            obtain ⟨next, hd, hseg⟩ := I'.seg.head
            simp only [Item.expected] at hd
            have hS := I'.stack; have hG := I'.gas
            obtain ⟨g1, hg1, hpush⟩ := push_itemG (msg := msg) (M := M) (st := st) (ss := ss) (rd := rd) (gas := g)
              (stack := T) hd (by omega) (by omega)
            have hg1u := gas_le_of_hoareG hpush (by omega)
            have hv : BitVec.ofNat 256 v.toNat = v := by simp
            rw [hv] at hpush
            rw [execC_stack (next := v :: S) rfl (by omega) (by simp; omega)]
            exact SimOutCE.pre hpush (IH rfl (h + 1) (some v :: known) _ (v :: S) (v :: T) (k - 1) s next M g1
              st ss hok'.2 (by simp; omega) (by hu_tac)
              (hk.cons_some v)
              (SR.cons (τ := some false) rfl hR) (I'.next hok'.1 hseg (by simp) (by omega)) R (by bud_tac))
          · have hne : ∀ v, sop ≠ .push v := fun v he => hpush ⟨v, he⟩
            obtain ⟨hk1, byte, hbyte, h', ty', S', T', hstep, hstepT, hR', hh', hlen', hlock, known', hkn,
              hok⟩ := stack_simL (ctx := context o call s) hne hok' hh hk hR
            rw [lowerInstr_stack hne, hbyte] at I'
            simp only [Option.getD_some, List.singleton_append] at I'
            obtain ⟨hlt, hcode, hseg⟩ := I'.seg.head_opE
            rw [← hctx] at hstepT
            have hS := I'.stack; have hG := I'.gas
            obtain ⟨g1, hg1, hrule⟩ := stack_ruleG (M := M) (st := st) (ss := ss) (rd := rd) (gas := g)
              (stack := T) hbyte hlt hcode hstepT (by omega) (by omega)
            have hg1u := gas_le_of_hoareG hrule (by omega)
            rw [execC_stack hstep (by omega) (by omega)]
            exact SimOutCE.pre hrule (IH rfl h' known' ty' S' T' (k - 1) s (pc + 1) M g1 st ss hok (by omega) (by hu_tac)
              hkn hR' (I'.next hk1 hseg (by omega) (by omega)) R (by bud_tac))
        · -- MLOAD, at the frame's own gas.
          simp [isLoadI] at hnl
        · -- MSTORE, at the frame's own gas.
          simp [isStoreI] at hns
        · simp [blockStepL] at hok'
        · simp [blockStepL] at hok'
        · simp [blockStepL] at hok'
        · simp [blockStepL] at hok'
      · rcases e with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n | _ | name | _
        all_goals try (simp [blockStepL] at hok'; done)
        · -- SLOAD.
          rcases ar with _ | _ | ar
          · simp [blockStepL] at hok'
          rotate_left
          · simp [blockStepL] at hok'
          simp only [blockStepL, Bool.and_eq_true, decide_eq_true_eq] at hok'
          obtain ⟨⟨⟨hk1, h1⟩, hdat⟩, hok⟩ := hok'
          rcases S with _ | ⟨x, S'⟩
          · simp at hh; omega
          rcases T with _ | ⟨x', T'⟩
          · simp at hL
          obtain rfl := (SR.head hR hdat).symm
          have hR' := (SR.uncons.1 hR).2
          simp only [lowerInstr, List.singleton_append] at I'
          obtain ⟨hlt, hcode, hseg⟩ := I'.seg.head_opE
          have hS := I'.stack; have hG := I'.gas
          simp only [List.length_cons] at hS hG hh hL hu
          rw [execC_effect1 rfl (w := s.storage x) rfl (by omega)]
          have hrule := Logic.sloadG (message := msg) (memory := M) (state := st) (substate := ss)
            (returnData := rd) (key := x) (rest := T') (gas := g) (by decide) hlt hcode rfl
            (by split <;> omega)
          rw [R.storage x] at hrule
          refine SimOutCE.pre hrule ?_
          have hreads := fun k : Word => State.TransactionState.recordStorageRead_reads st
            msg.currentTarget msg.currentTarget (U256.toBeBytes x) (U256.toBeBytes k) default
          refine IH rfl h [] _ _ _ (k - 1) s (pc + 1) M _ _ _ hok (by simp; omega) (by hu_tac) ((KR.nil _))
            (SR.cons (τ := some false) rfl (by simpa using hR')) (I'.next hk1 hseg (by simp) (by split <;> omega))
            ⟨fun k => ?_, ?_, R.logs⟩ (by bud_tac)
          · rw [(hreads k).2.1]
            exact R.storage k
          · rw [(hreads x).1]
            exact R.account
        · -- SSTORE.
          rcases ar with _ | _ | _ | ar
          · simp [blockStepL] at hok'
          · simp [blockStepL] at hok'
          rotate_left
          · simp [blockStepL] at hok'
          simp only [blockStepL, Bool.and_eq_true, decide_eq_true_eq] at hok'
          obtain ⟨⟨⟨hk1, h2⟩, hdat⟩, hok⟩ := hok'
          rcases S with _ | ⟨x, _ | ⟨v, S'⟩⟩
          · simp at hh; omega
          · simp at hh; omega
          rcases T with _ | ⟨x', _ | ⟨v', T'⟩⟩
          · simp at hL
          · simp at hL
          have htake := hR.data hdat
          simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at htake
          obtain ⟨rfl, rfl, -⟩ := htake
          have hR' : SR c (ty.drop 2) S' T' := by simpa using SR.drop 2 hR
          simp only [lowerInstr, List.singleton_append] at I'
          obtain ⟨hlt, hcode, hseg⟩ := I'.seg.head_opE
          have hS := I'.stack; have hG := I'.gas
          simp only [List.length_cons] at hS hG hh hL hu
          rw [execC_effect2 rfl (s' := { s with storage := SolarTV.Machine.update s.storage x v }) rfl
            (by omega)]
          have hcost := sstoreCost_le (st.getStorageOriginal msg.currentTarget (U256.toBeBytes x))
            (st.getStorage msg.currentTarget (U256.toBeBytes x)) v
            (decide (U256.toBeBytes x ∉ ss.accessedStorageKeys.getD msg.currentTarget ∅))
          obtain ⟨st', hnew, hothers, -, hacc, -, -, hrule⟩ := sstore_of_accountG
            (message := msg) (memory := M) (state := st) (substate := ss) (returnData := rd)
            (key := x) (new := v) (rest := T') (gas := g) (by decide) (by decide) hlt hcode hstatic
            rfl (by simp only [CALL_STIPEND]; omega) (by omega) R.account
          refine SimOutCE.pre hrule ?_
          refine IH rfl (h - 2) [] _ S' T' (k - 1) _ (pc + 1) M _ _ _ hok (by omega) (by hu_tac) ((KR.nil _))
            hR' ?_ ⟨fun k => ?_, by rw [hacc]; exact R.account, R.logs⟩ (by bud_tac)
          · exact ⟨hseg, by omega, by omega, I'.le_top, I'.mem⟩
          by_cases hk : k = x
          · subst hk
            rw [hnew]
            simp [SolarTV.Machine.update]
          · rw [hothers _ _ (Or.inr fun he => hk (U256.toBeBytes_inj he)), R.storage k]
            simp [SolarTV.Machine.update, hk]
        · -- CALLDATALOAD.
          rcases ar with _ | _ | ar
          · simp [blockStepL] at hok'
          rotate_left
          · simp [blockStepL] at hok'
          simp only [blockStepL, Bool.and_eq_true, decide_eq_true_eq] at hok'
          obtain ⟨⟨⟨hk1, h1⟩, hdat⟩, hok⟩ := hok'
          rcases S with _ | ⟨x, S'⟩
          · simp at hh; omega
          rcases T with _ | ⟨x', T'⟩
          · simp at hL
          obtain rfl := (SR.head hR hdat).symm
          have hR' := (SR.uncons.1 hR).2
          simp only [lowerInstr, List.singleton_append] at I'
          obtain ⟨hlt, hcode, hseg⟩ := I'.seg.head_opE
          have hS := I'.stack; have hG := I'.gas
          simp only [List.length_cons] at hS hG hh hL hu
          rw [execC_effect1 rfl (w := SolarTV.Machine.calldataWord call x) rfl (by omega)]
          have hrule := Logic.calldataloadG (message := msg) (memory := M) (state := st)
            (substate := ss) (returnData := rd) (start := x) (rest := T') (gas := g) hlt hcode
            (by omega)
          rw [hdata, ← calldataWord_eq] at hrule
          exact SimOutCE.pre hrule (IH rfl h _ _ _ _ (k - 1) s (pc + 1) M (g - 3) st ss hok (by simp; omega) (by hu_tac)
            ((hk.drop 1).cons_none _) (SR.cons (τ := some false) rfl (by simpa using hR')) (I'.next hk1 hseg (by simp) (by omega)) R (by bud_tac))
        · -- CALLDATASIZE.
          rcases ar with _ | ar
          rotate_left
          · simp [blockStepL] at hok'
          simp only [blockStepL, Bool.and_eq_true, decide_eq_true_eq] at hok'
          obtain ⟨hk1, hok⟩ := hok'
          simp only [lowerInstr, List.singleton_append] at I'
          obtain ⟨hlt, hcode, hseg⟩ := I'.seg.head_opE
          have hS := I'.stack; have hG := I'.gas
          rw [execC_effect0 rfl (w := BitVec.ofNat 256 call.calldata.size) rfl (by omega)]
          have hrule := Logic.calldatasizeG (message := msg) (memory := M) (state := st)
            (substate := ss) (returnData := rd) (stack := T) (gas := g) hlt hcode (by omega)
            (by unfold STACK_LIMIT; omega)
          rw [hdata] at hrule
          exact SimOutCE.pre hrule (IH rfl (h + 1) [] _ _ _ (k - 1) s (pc + 1) M (g - 2) st ss hok
            (by simp; omega) (by hu_tac) ((KR.nil _)) (SR.cons (τ := some false) rfl hR) (I'.next hk1 hseg (by simp) (by omega)) R (by bud_tac))
        · -- CALLVALUE.
          rcases ar with _ | ar
          rotate_left
          · simp [blockStepL] at hok'
          simp only [blockStepL, Bool.and_eq_true, decide_eq_true_eq] at hok'
          obtain ⟨hk1, hok⟩ := hok'
          simp only [lowerInstr, List.singleton_append] at I'
          obtain ⟨hlt, hcode, hseg⟩ := I'.seg.head_opE
          have hS := I'.stack; have hG := I'.gas
          rw [execC_effect0 rfl (w := BitVec.ofNat 256 call.callvalue) rfl (by omega)]
          have hrule := Logic.callvalueG (message := msg) (memory := M) (state := st)
            (substate := ss) (returnData := rd) (stack := T) (gas := g) hlt hcode (by omega)
            (by unfold STACK_LIMIT; omega)
          rw [hvalue] at hrule
          exact SimOutCE.pre hrule (IH rfl (h + 1) [] _ _ _ (k - 1) s (pc + 1) M (g - 2) st ss hok
            (by simp; omega) (by hu_tac) ((KR.nil _)) (SR.cons (τ := some false) rfl hR) (I'.next hk1 hseg (by simp) (by omega)) R (by bud_tac))
        · -- CALLER.
          rcases ar with _ | ar
          rotate_left
          · simp [blockStepL] at hok'
          simp only [blockStepL, Bool.and_eq_true, decide_eq_true_eq] at hok'
          obtain ⟨⟨henv, hk1⟩, hok⟩ := hok'
          obtain ⟨hoc, -⟩ := ho henv
          simp only [lowerInstr, List.singleton_append] at I'
          obtain ⟨hlt, hcode, hseg⟩ := I'.seg.head_opE
          have hS := I'.stack; have hG := I'.gas
          rw [execC_effect0 rfl (w := o.caller.setWidth 256) rfl (by omega)]
          have hrule := Logic.callerG (message := msg) (memory := M) (state := st)
            (substate := ss) (returnData := rd) (stack := T) (gas := g) hlt hcode (by omega)
            (by unfold STACK_LIMIT; omega)
          rw [hcaller, ← hoc] at hrule
          exact SimOutCE.pre hrule (IH rfl (h + 1) _ _ _ _ (k - 1) s (pc + 1) M (g - 2) st ss hok
            (by simp; omega) (by hu_tac) (hk.cons_none _) (SR.cons (τ := some false) rfl hR) (I'.next hk1 hseg (by simp) (by omega)) R (by bud_tac))
        · -- ADDRESS.
          rcases ar with _ | ar
          rotate_left
          · simp [blockStepL] at hok'
          simp only [blockStepL, Bool.and_eq_true, decide_eq_true_eq] at hok'
          obtain ⟨hk1, hok⟩ := hok'
          simp only [lowerInstr, List.singleton_append] at I'
          obtain ⟨hlt, hcode, hseg⟩ := I'.seg.head_opE
          have hS := I'.stack; have hG := I'.gas
          rw [execC_effect0 rfl (w := BitVec.ofNat 256 SolarTV.environment.callee) rfl (by omega)]
          have hrule := Logic.addressG (message := msg) (memory := M) (state := st)
            (substate := ss) (returnData := rd) (stack := T) (gas := g) hlt hcode (by omega)
            (by unfold STACK_LIMIT; omega)
          rw [hself, address_word] at hrule
          exact SimOutCE.pre hrule (IH rfl (h + 1) [] _ _ _ (k - 1) s (pc + 1) M (g - 2) st ss hok
            (by simp; omega) (by hu_tac) ((KR.nil _)) (SR.cons (τ := some false) rfl hR) (I'.next hk1 hseg (by simp) (by omega)) R (by bud_tac))
        · -- LOGn.
          obtain _ | ⟨o, known'⟩ := known
          · simp [blockStepL] at hok'
          obtain _ | ow := o
          · simp [blockStepL] at hok'
          obtain _ | ⟨o2, known'⟩ := known'
          · simp [blockStepL] at hok'
          obtain _ | sw := o2
          · simp [blockStepL] at hok'
          simp only [blockStepL, rangeOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok'
          obtain ⟨⟨⟨⟨⟨⟨⟨hn4, rfl⟩, hk1⟩, hnh⟩, hdat⟩, hin⟩, hlc⟩, hok⟩ := hok'
          simp [isLogI, hn4] at hnlog
        · -- KECCAK256.
          rcases ar with _ | _ | _ | ar
          · simp [blockStepL] at hok'
          · simp [blockStepL] at hok'
          rotate_left
          · simp [blockStepL] at hok'
          simp [isKecI] at hnk
        · -- An environment read of the block or the transaction.
          rcases ar with _ | ar
          rotate_left
          · simp [blockStepL] at hok'
          simp only [blockStepL, Bool.and_eq_true, decide_eq_true_eq] at hok'
          obtain ⟨⟨⟨hreads, hsome⟩, hk1⟩, hok⟩ := hok'
          obtain ⟨⟨byte, w⟩, hread⟩ := Option.isSome_iff_exists.1 hsome
          simp only [lowerInstr, hread, Option.map_some, Option.getD_some,
            List.singleton_append] at I'
          obtain ⟨hlt, hcode, hseg⟩ := I'.seg.head_opE
          have hS := I'.stack; have hG := I'.gas
          rw [execC_effect0 rfl (w := BitVec.ofNat 256 w)
            (by simp [SolarTV.Machine.Effect.apply, he hreads name byte w hread]) (by omega)]
          have hrule := env_readG (msg := msg) (M := M) (st := st) (ss := ss) (rd := rd) (gas := g)
            (stack := T) hread hlt hcode hbenv htx (by omega) (by unfold STACK_LIMIT; omega)
          exact SimOutCE.pre hrule (IH rfl (h + 1) [] _ _ _ (k - 1) s (pc + 1) M (g - 2) st ss hok
            (by simp; omega) (by hu_tac) ((KR.nil _)) (SR.cons (τ := some false) rfl hR) (I'.next hk1 hseg (by simp) (by omega)) R (by bud_tac))
      · -- JUMP.
        simp only [blockStepL, jumpOkL, Bool.and_eq_true, decide_eq_true_eq] at hok'
        obtain ⟨hk2, ⟨⟨⟨⟨htn, htgt⟩, hneed⟩, hty⟩, hcost⟩⟩ := hok'
        simp only [lowerInstr, List.cons_append, List.nil_append] at I'
        obtain ⟨n1, hd1, hs1⟩ := I'.seg.head
        obtain ⟨n2, hd2, -⟩ := hs1.head
        simp only [Item.expected] at hd1 hd2
        obtain ⟨hlt2, hcode2, rfl⟩ := op_item hd2
        have hS := I'.stack; have hG := I'.gas
        have hoff := toNat_offset (G.target t htn htgt).2.1 G.size_lt
        obtain ⟨g1, hg1, hpush⟩ := push_itemG (msg := msg) (M := M) (st := st) (ss := ss) (rd := rd) (gas := g)
          (stack := T) hd1 (by omega) (by omega)
        have hg1u := gas_le_of_hoareG hpush (by omega)
        have hj := Logic.jumpG (message := msg) (memory := M) (state := st) (substate := ss)
          (returnData := rd) (rest := T) hlt2 hcode2 (show 8 ≤ g1 by omega)
          (by rw [hoff]; exact (G.target t htn htgt).1)
        rw [hoff] at hj
        simp only [execC, show ¬ S.length + 1 > 1024 by omega, ite_false, SimOutCE, SimOutBE]
        exact ⟨⟨by omega, fun _ => ⟨by omega, by omega⟩, Or.inr htgt, .inl htn⟩, c.offset t, T, M, g1 - 8, st, ss,
          Triple.seq hpush hj, SR.le hty hR,
          I'.targetT G htn htgt (m := 2) (by omega) (by omega), R, by bud_tac⟩
      · -- JUMPI.
        simp only [blockStepL, jumpOkL, Bool.and_eq_true, decide_eq_true_eq] at hok'
        obtain ⟨⟨⟨⟨hk2, h1⟩, hdat⟩, ⟨⟨⟨⟨htn, htgt⟩, hneed⟩, hty⟩, hcost⟩⟩, hok'⟩ := hok'
        rcases S with _ | ⟨cond, S'⟩
        · simp at hh; omega
        rcases T with _ | ⟨cond', T'⟩
        · simp at hL
        obtain rfl := (SR.head hR hdat).symm
        have hR' := (SR.uncons.1 hR).2
        simp only [lowerInstr, List.cons_append, List.nil_append] at I'
        obtain ⟨n1, hd1, hs1⟩ := I'.seg.head
        obtain ⟨n2, hd2, hseg⟩ := hs1.head
        simp only [Item.expected] at hd1 hd2
        obtain ⟨hlt2, hcode2, rfl⟩ := op_item hd2
        have hS := I'.stack; have hG := I'.gas
        simp only [List.length_cons] at hS hh hL hu
        have hoff := toNat_offset (G.target t htn htgt).2.1 G.size_lt
        obtain ⟨g1, hg1, hpush⟩ := push_itemG (msg := msg) (M := M) (st := st) (ss := ss) (rd := rd) (gas := g)
          (stack := cond :: T') hd1 (by omega) (by simp; omega)
        have hg1u := gas_le_of_hoareG hpush (by simp only [List.length_cons] at *; omega)
        by_cases hc : cond = 0
        · subst hc
          have hj := Logic.jumpi_of_eq_zeroG (message := msg) (memory := M) (state := st)
            (substate := ss) (returnData := rd) (destination := BitVec.ofNat 256 (c.offset t))
            (rest := T') hlt2 hcode2 (show 10 ≤ g1 by omega) rfl
          simp only [execC, List.length_cons, show ¬ S'.length + 1 + 1 > 1024 by omega, ite_false,
            ite_true]
          exact SimOutCE.pre (Triple.seq hpush hj) (IH rfl (h - 1) [] _ S' T' (k - 2) s (n1 + 1) M
            (g1 - 10) st ss hok' (by omega) (by hu_tac) ((KR.nil _)) hR'
            (I'.next2 hk2 hseg (by simp only [List.length_cons]; omega) (by omega)) R (by bud_tac))
        · have hj := Logic.jumpi_takenG (message := msg) (memory := M) (state := st)
            (substate := ss) (returnData := rd) (destination := BitVec.ofNat 256 (c.offset t))
            (rest := T') hlt2 hcode2 (show 10 ≤ g1 by omega) hc
            (by rw [hoff]; exact (G.target t htn htgt).1)
          rw [hoff] at hj
          simp only [execC, List.length_cons, show ¬ S'.length + 1 + 1 > 1024 by omega, ite_false,
            hc, SimOutCE, SimOutBE]
          exact ⟨⟨by omega, fun _ => ⟨by omega, by omega⟩, Or.inr htgt, .inl htn⟩, c.offset t, T', M, g1 - 10, st,
            ss, Triple.seq hpush hj, SR.le hty hR',
            I'.targetT G htn htgt (m := 2) (by omega) (by omega), R, by bud_tac⟩
      · -- A pushed return label: a PUSH of the block's offset.
        simp only [blockStepL, Bool.and_eq_true, decide_eq_true_eq] at hok'
        obtain ⟨⟨⟨hk1, hmem⟩, ht32⟩, hok⟩ := hok'
        have hmem' : t ∈ c.rets := by simpa using hmem
        simp only [lowerInstr, List.singleton_append] at I'
        obtain ⟨next, hd, hseg⟩ := I'.seg.head
        simp only [Item.expected] at hd
        have hS := I'.stack; have hG := I'.gas
        obtain ⟨g1, hg1, hpush⟩ := push_itemG (msg := msg) (M := M) (st := st) (ss := ss) (rd := rd) (gas := g)
          (stack := T) hd (by omega) (by omega)
        have hg1u := gas_le_of_hoareG hpush (by omega)
        have htn : (BitVec.ofNat 256 t).toNat = t := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        simp only [execC, show ¬ S.length + 1 > 1024 by omega, ite_false]
        exact SimOutCE.pre hpush (IH rfl (h + 1) [] _ _ _ (k - 1) s next M g1 st ss hok (by simp; omega) (by hu_tac)
          ((KR.nil _)) (SR.cons ⟨by rw [htn]; exact hmem', by rw [htn]⟩ hR)
          (I'.next hk1 hseg (by simp) (by omega)) R (by bud_tac))
      · -- A dynamic jump to a return label: a JUMP to the label's offset.
        simp only [blockStepL, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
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
        simp only [jumpOkL, Bool.and_eq_true, decide_eq_true_eq] at hj'
        obtain ⟨⟨⟨⟨htn, htgt⟩, hneed⟩, hty⟩, hcost⟩ := hj'
        simp only [lowerInstr, List.singleton_append] at I'
        obtain ⟨hlt, hcode, -⟩ := I'.seg.head_opE
        have hS := I'.stack; have hG := I'.gas
        simp only [List.length_cons] at hS hh hL hu
        have hoff := toNat_offset (G.target _ htn htgt).2.1 G.size_lt
        have hj := Logic.jumpG (message := msg) (memory := M) (state := st) (substate := ss)
          (returnData := rd) (destination := BitVec.ofNat 256 (c.offset x.toNat)) (rest := T')
          hlt hcode (show 8 ≤ g by omega) (by rw [hoff]; exact (G.target _ htn htgt).1)
        rw [hoff] at hj
        simp only [execC, SimOutCE, SimOutBE]
        exact ⟨⟨by omega, fun _ => ⟨by omega, by omega⟩, Or.inr htgt, .inl htn⟩, c.offset x.toNat, T', M, g - 8, st,
          ss, hj, SR.le hty hR', I'.targetT G htn htgt (m := 1) (by omega) (by omega), R, by bud_tac⟩
      · -- A conditional dynamic jump to a return label (the label on top, the condition below):
        -- a JUMPI to the label's offset, or on to the next item.
        simp only [blockStepL, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
          List.all_eq_true] at hok'
        obtain ⟨⟨⟨⟨⟨hk1, h2⟩, hlab⟩, hdat⟩, hall⟩, hok⟩ := hok'
        rcases S with _ | ⟨x, _ | ⟨cond, S'⟩⟩
        · simp at hh; omega
        · simp at hh; omega
        rcases T with _ | ⟨y, _ | ⟨cond', T'⟩⟩
        · simp at hL
        · simp at hL
        obtain ⟨hw, hR1⟩ := SR.uncons.1 hR
        rw [hlab] at hw
        obtain ⟨hmem, rfl⟩ := hw
        obtain rfl := (SR.head hR1 hdat).symm
        have hR' := (SR.uncons.1 hR1).2
        simp only [lowerInstr, List.singleton_append] at I'
        obtain ⟨hlt, hcode, hseg⟩ := I'.seg.head_opE
        have hS := I'.stack; have hG := I'.gas
        simp only [List.length_cons] at hS hh hL hu
        by_cases hc : cond = 0
        · subst hc
          have hj := Logic.jumpi_of_eq_zeroG (message := msg) (memory := M) (state := st)
            (substate := ss) (returnData := rd)
            (destination := BitVec.ofNat 256 (c.offset x.toNat)) (rest := T') hlt hcode
            (show 10 ≤ g by omega) rfl
          have hgu := gas_le_of_hoareG hj (by simp only [List.length_cons] at *; omega)
          simp only [execC, ↓reduceIte]
          exact SimOutCE.pre hj (IH rfl (h - 2) [] _ S' T' (k - 1) s (pc + 1) M (g - 10) st ss hok
            (by omega) (by hu_tac) ((KR.nil _)) hR' (I'.next hk1 hseg (by simp; omega) (by omega)) R
            (by bud_tac))
        · have hj' := hall _ hmem
          simp only [jumpOkL, Bool.and_eq_true, decide_eq_true_eq] at hj'
          obtain ⟨⟨⟨⟨htn, htgt⟩, hneed⟩, hty⟩, hcost⟩ := hj'
          have hoff := toNat_offset (G.target _ htn htgt).2.1 G.size_lt
          have hj := Logic.jumpi_takenG (message := msg) (memory := M) (state := st)
            (substate := ss) (returnData := rd)
            (destination := BitVec.ofNat 256 (c.offset x.toNat)) (rest := T') hlt hcode
            (show 10 ≤ g by omega) hc (by rw [hoff]; exact (G.target _ htn htgt).1)
          rw [hoff] at hj
          simp only [execC, hc, ↓reduceIte, SimOutCE, SimOutBE]
          exact ⟨⟨by omega, fun _ => ⟨by omega, by omega⟩, Or.inr htgt, .inl htn⟩, c.offset x.toNat, T', M,
            g - 10, st, ss, hj, SR.le hty hR', I'.targetT G htn htgt (m := 1) (by omega) (by omega), R,
            by bud_tac⟩
      · -- A jump table: outside the fragment.
        simp [blockStepL] at hok'
      · -- STOP.
        simp only [lowerInstr, List.singleton_append] at I'
        obtain ⟨hlt, hcode, -⟩ := I'.seg.head_opE
        simp only [execC, SimOutCE, SimOutBE]
        exact SpecG.consequence (Logic.stopG hlt hcode) (fun _ h => h)
          fun evm h => postL_stop R hself evm h
      · -- RETURN, at the frame's own gas.
        simp [isRetI] at hnr
      · -- REVERT, at the frame's own gas.
        simp [isRevI] at hnv
      · simp [blockStepL] at hok'





/-! ## The checker, with the program ending at `E` -/

/-- `SolarTV.Assembly.walk` ending at `E` rather than at the end of the code: decoding the whole
`code` in lockstep with `items` from `pc`, it gives the stream of instructions it reaches, or
`none` where an item does not decode to its instruction, is not placed as the layout says, or the
walk does not end exactly at `E`. -/
def walkE (code : List Nat) (offset : Nat → Nat) (E : Nat) :
    Nat → List Item → Option (List (Nat × SolarTV.Assembly.Instr))
  | pc, [] => if pc = E then some [] else none
  | pc, item :: items =>
    match decode code pc with
    | none => none
    | some (instr, next) =>
      if instr = item.expected offset ∧ item.placed code offset pc = true then
        match walkE code offset E next items with
        | some rest => some ((pc, instr) :: rest)
        | none => none
      else none

/-- At the end of the code, `walkE` is the checker's walk. -/
theorem walkE_length (code : List Nat) (offset : Nat → Nat) (items : List Item) :
    ∀ pc, walkE code offset code.length pc items = walk code offset pc items := by
  induction items with
  | nil => intro pc; rfl
  | cons item items ih =>
    intro pc
    simp only [walkE, walk]
    cases decode code pc with
    | none => rfl
    | some r =>
      obtain ⟨instr, next⟩ := r
      dsimp only
      rw [ih]
      cases walk code offset next items <;> rfl

/-- A walk that ends at `E` is a walk segment ending at `E`. -/
theorem seg_of_walkE {code : List Nat} {offset : Nat → Nat} {E : Nat} :
    ∀ {pc : Nat} {items : List Item} {stream : List (Nat × SolarTV.Assembly.Instr)},
      walkE code offset E pc items = some stream → Seg code offset pc items E
  | pc, [], stream, h => by
    simp only [walkE] at h
    by_cases e : pc = E
    · subst e; exact .nil
    · simp [e] at h
  | pc, item :: items, stream, h => by
    simp only [walkE] at h
    cases hd : decode code pc with
    | none => rw [hd] at h; cases h
    | some r =>
      obtain ⟨instr, next⟩ := r
      rw [hd] at h
      simp only at h
      by_cases ok : instr = item.expected offset ∧ item.placed code offset pc = true
      · simp only [ok, and_self, ite_true] at h
        cases hw : walkE code offset E next items with
        | none => rw [hw] at h; cases h
        | some rest =>
          rw [ok.1] at hd
          exact .cons hd (fun label he => by
            subst he; simpa [Item.placed] using ok.2) (seg_of_walkE hw)
      · simp only [ok, ite_false] at h
        cases h

/-- **No block's run reaches the program's end**: the program has a block, and every last
block closes (`closes`): what the checker asks of a program that ends before its code does. -/
def closesEnd (p : Assemble.Program) (c : Cert) : Bool :=
  decide (0 < p.blocks.length) && (List.range p.blocks.length).all fun t =>
    decide (t + 1 < p.blocks.length) || closes p c t (p.blocks.getD t [])

/-- **`AssembleCut.checkCF` for a program that ends at `E`**: the walk of the lowered program over
the whole code ends exactly at `E ≤ code.size`, and when `E < code.size` no run of the program falls
past its end (`closesEnd`). At `E = code.size` it is `checkCF` (`checkCFE_size`). -/
def checkCFE (p : Assemble.Program) (code : ByteArray) (c : Cert) (mx : List Nat) (E : Nat) : Bool :=
  (walkE (bytesOf code) c.offset E 0 (lower p c)).isSome && blocksOkC p c mx 0 p.blocks &&
    labelsValid p c code && decide (c.need 0 = 0) && decide (c.top % 32 = 0) &&
    decide (c.top ≤ 2 ^ 200) && decide (code.size < 2 ^ 32) && decide (E ≤ code.size) &&
    (decide (E = code.size) || closesEnd p c)

/-- At the end of the code, the checker for a program that ends at `E` is `checkCF`. -/
theorem checkCFE_size (p : Assemble.Program) (code : ByteArray) (c : Cert) (mx : List Nat) :
    checkCFE p code c mx code.size = checkCF p code c mx := by
  have hw := walkE_length (bytesOf code) c.offset (lower p c) 0
  rw [length_bytesOf] at hw
  simp only [checkCFE, checkCF, hw, le_refl, decide_true, Bool.true_or, Bool.and_true]

/-- `AssembleCut.GlobC` with the program ending at `E`: the facts of `GlobTE`, each block's check,
and that no run reaches the program's end unless `E = code.size`. -/
structure GlobCE (p : Assemble.Program) (c : Cert) (mx : List Nat) (code : ByteArray) (E : Nat) : Prop
    extends GlobTE p c code E where
  block : ∀ t (ht : t < p.blocks.length), labelItems p c t ≤ budget c t ∧
    c.need t ≤ maxH mx t ∧ maxH mx t + budget c t ≤ 1000 ∧
    blockOkC p c mx t (c.need t) [] (c.entry t) (budget c t - labelItems p c t) p.blocks[t] = true
  close : ∀ t (ht : t < p.blocks.length), HCl p c code E t p.blocks[t]
  start : 0 < p.blocks.length ∨ E = code.size

theorem globCE_of_checkCFE {p : Assemble.Program} {code : ByteArray} {c : Cert} {mx : List Nat}
    {E : Nat} (h : checkCFE p code c mx E = true) :
    GlobCE p c mx code E ∧ Seg (bytesOf code) c.offset 0 (lower p c) E ∧ c.need 0 = 0 ∧
      E ≤ code.size := by
  simp only [checkCFE, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hw, hblocks⟩, hlabels⟩, hneed⟩, hmod⟩, htop⟩, hsize⟩, hle⟩, hend⟩ := h
  obtain ⟨stream, hw⟩ := Option.isSome_iff_exists.1 hw
  have hseg : Seg (bytesOf code) c.offset 0 (lower p c) E := seg_of_walkE hw
  have hcl : ∀ t (ht : t < p.blocks.length), HCl p c code E t p.blocks[t] := by
    intro t ht
    rcases hend with he | he
    · exact .inr (.inl he)
    · simp only [closesEnd, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        Bool.or_eq_true] at he
      rcases he.2 t ht with h1 | h1
      · exact .inl h1
      · refine .inr (.inr ?_)
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some] at h1
  have hstart : 0 < p.blocks.length ∨ E = code.size := by
    rcases hend with he | he
    · exact .inr he
    · simp only [closesEnd, Bool.and_eq_true, decide_eq_true_eq] at he
      exact .inl he.1
  refine ⟨⟨⟨hmod, htop, hsize, fun t ht htgt => ?_⟩, fun t ht => ?_, hcl, hstart⟩, hseg, hneed, hle⟩
  · have hv : isValidJumpDest (validJumpDestinations code) (c.offset t) = true := by
      simp only [labelsValid, List.all_eq_true, List.mem_range] at hlabels
      have := hlabels t ht
      simpa [htgt] using this
    obtain ⟨pc', hs, hpc⟩ := seg_lowerFrom p c t p.blocks 0 0 hseg ht
    simp only [Nat.zero_add] at hs hpc
    rw [← hpc htgt] at hs
    refine ⟨hv, ?_, hs⟩
    have hs' := hs
    rw [lowerFrom_drop p c ht] at hs'
    simp only [lowerBlock, htgt, ite_true, List.cons_append] at hs'
    cases hs' with
    | cons d _ _ =>
      have := decode_lt d
      rwa [length_bytesOf] at this
  · have := blocksOkC_get p.blocks 0 hblocks t ht
    simpa using this

/-- `AssembleCut.EntC` with the walk ending at `E`, at a block below the number of blocks or with
`E = code.size`. -/
def EntCE (p : Assemble.Program) (c : Cert) (mx : List Nat) (code : ByteArray) (E : Nat)
    (msg : Message .fusaka) (ss0 : Substate) (x : Nat × List Word × SolarTV.Machine.State)
    (evm : Evm .fusaka Nat) : Prop :=
  ∃ (Tw : List Word) (pc : Nat) (M : ByteArray) (st : State.TransactionState) (ss : Substate)
    (rd : ByteArray),
    x.1 ≤ p.blocks.length ∧
    (x.1 < p.blocks.length → c.need x.1 ≤ x.2.1.length ∧ x.2.1.length ≤ maxH mx x.1) ∧
    (x.1 < p.blocks.length ∨ E = code.size) ∧
    SR c (c.entry x.1) x.2.1 Tw ∧
    Seg (bytesOf code) c.offset pc (lowerFrom p c x.1 (p.blocks.drop x.1)) E ∧
    M.size ≤ c.top ∧ MemRel x.2.2.memory M ∧ Rel msg ss0 st ss x.2.2 ∧
    At code msg pc Tw M evm.gas st ss rd evm

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceSimE.exec_simCE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_simCE

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceSimE.globCE_of_checkCFE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms globCE_of_checkCFE

end SolidCore.Refinement.Solar.AssembleTraceSimE
