import SolidCore.Refinement.Solar.AssembleTraceCutQR
import SolidCore.Refinement.Solar.AssembleCreateRunF
import EthLib.Execution.Proofs.Evm.Call.Nonce

/-!
# The contract's nonce along a run, at its CALLs

`AssembleCreateSegF.SitesOk` asks, at each CALL, that every frame the runner returns keeps the
contract's account, which follows from EthLib's nonce theorem only when the contract's nonce is
nonzero before the CALL. `SitesOkN` asks it only of frames whose state gives the contract a
nonzero nonce, and the bytes reader (`AssembleTraceSegR.segTR`) shows that every frame its run
reaches has one, from a start state that has one: no step lowers a nonce
(`EthLib.Execution.Evm.stepRules_nonceLe`, `nonceLe_reaches`), and under a runner of messages whose
frames keep every nonce (`KeepsN`, which `RunOutN` adds to `AssembleCreateRunF.RunOut`) neither does
a CALL or a CREATE2 (`call0_cutQN`, `callValue_cutQN`, `create2_cutQN`: the cuts of
`AssembleTraceCutQR` with the nonce after the frame's message).
-/

namespace SolidCore.Refinement.Solar.AssembleTraceCutQN

open SolarTV SolarTV.Machine
open SolidCore.Refinement.Solar.Assemble SolidCore.Refinement.Solar.RunOracle
open SolidCore.Refinement.Solar.AssembleEffects SolidCore.Refinement.Solar.AssembleLoop
open SolidCore.Refinement.Solar.AssembleCreateSeg SolidCore.Refinement.Solar.AssembleCall
open SolidCore.Refinement.Solar.AssembleCallValue SolidCore.Refinement.Solar.AssembleCallValueEffect
open SolidCore.Refinement.Solar.AssembleCallValueZero SolidCore.Refinement.Solar.AssembleCallValueSeg
open SolidCore.Refinement.Solar.AssembleCallValueZeroSeg SolidCore.Refinement.Solar.AssembleCreate
open SolidCore.Refinement.Solar.AssembleCreateBack SolidCore.Refinement.Solar.AssembleCreateCutQ
open SolidCore.Refinement.Solar.AssembleRevertCut SolidCore.Refinement.Solar.AssembleRevertCall
open SolidCore.Refinement.Solar.AssembleTraceCallR SolidCore.Refinement.Solar.AssembleCodeCopy
open SolidCore.Refinement.Solar.AssembleDyn SolarTV.Assembly SolidCore.Refinement.Evm.Wide
open SolidCore.Refinement.Solar.AssembleTraceCutQR
open SolidCore.Refinement.Solar.AssembleCreateSegF SolidCore.Refinement.Solar.AssembleCreateRunF
open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic GasCosts

/-! ## Runners whose frames keep every nonce -/

/-- **The frames `P` names keep every nonce**: each frame that ends a message has, at every address,
a nonce at least its caller's. -/
def KeepsN (P : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop) : Prop :=
  ∀ caller m child, P caller m child → ∀ a : Address,
    (caller.state.getAccount a).nonce ≤ (child.state.getAccount a).nonce

/-- `AssembleCreateRunF.RunOut` with the frames' nonces: a frame the runner returns, with every
nonce at least its caller's. -/
def RunOutN {bound : Nat} (runChild : MessageRunner .fusaka Nat bound) (caller : Evm .fusaka Nat)
    (m : Message .fusaka) (child : Evm .fusaka Nat) : Prop :=
  RunOut runChild caller m child ∧ ∀ a : Address,
    (caller.state.getAccount a).nonce ≤ (child.state.getAccount a).nonce

theorem keepsN_runOutN {bound : Nat} (runChild : MessageRunner .fusaka Nat bound) :
    KeepsN (RunOutN runChild) :=
  fun _ _ _ h => h.2

/-- **EthLib's runner of messages meets `RunOutN`**: no message lowers a nonce
(`EthLib.Execution.Evm.nonce_le_processMessage`, `nonce_le_processCreateMessage`). -/
theorem meets_runOutN (bound : Nat) :
    Meets (bound := bound) (RunOutN (processRunner .fusaka (Meter := Nat) bound))
      (processRunner .fusaka (Meter := Nat) bound) := by
  refine ⟨fun caller m lt e h => ⟨⟨lt, e, h, rfl⟩, fun a => ?_⟩, (meets_runOut bound).aborts⟩
  unfold processRunner at h
  split at h
  · exact nonce_le_processMessage h a
  · exact nonce_le_processCreateMessage h a

/-! ## No step of a frame lowers a nonce -/

/-- A frame's state is its relation's. -/
theorem At.state_eq {code : ByteArray} {msg : Message .fusaka} {pc : Nat} {T : List Word}
    {M : ByteArray} {g : Nat} {st : State.TransactionState} {ss : Substate} {rd : ByteArray}
    {e : Evm .fusaka Nat} (h : At code msg pc T M g st ss rd e) : e.state = st :=
  h.2.2.2.2.2.2.2.2.2.2.1

/-- A step of a frame that sends no message lowers no nonce. -/
theorem nonceLe_stepG {a b : Evm .fusaka Nat} (h : StepG .fusaka a b) : NonceLe a.state b.state := by
  rcases h.1 with ⟨-, hs⟩ | ⟨-, -, -⟩
  · exact nonceResult_step hs
  · exact NonceLe.refl _

/-- **The frames a frame reaches by steps that send no message lower no nonce.** -/
theorem nonceLe_reaches {a b : Evm .fusaka Nat} (h : Reaches (StepG .fusaka) a b) :
    NonceLe a.state b.state :=
  h.invariant (R := fun c => NonceLe a.state c.state) (fun hs hr => hr.trans (nonceLe_stepG hs))
    (NonceLe.refl _)

/-- A nonzero nonce of an address at a frame stays nonzero at the frames reached from it with more
gas. -/
theorem nonce_of_reaches {e1 evm m : Evm .fusaka Nat} {K : Nat} {a : Address}
    (h : Reaches (StepG .fusaka) (addGas K evm) e1) (hz : e1 = addGas K m)
    (hn : 1 ≤ (evm.state.getAccount a).nonce) : 1 ≤ (m.state.getAccount a).nonce := by
  have := nonceLe_reaches h a
  rw [hz] at this
  exact Nat.le_trans hn this

/-! ## What the sites ask, at frames with the contract's nonce -/

/-- **`AssembleCreateSegF.SitesOk` at the frames that give the contract a nonzero nonce**: the same
asks at each CALL and CREATE2 of a frame that runs to `fin`, only of frames whose state gives the
contract's account a nonzero nonce at a CALL. -/
structure SitesOkN (code : ByteArray) (msg : Message .fusaka)
    (P : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop) (bound : Nat)
    (runChild : MessageRunner .fusaka Nat bound) (fin : Evm .fusaka Nat) : Prop where
  call0 : ∀ {e : Evm .fusaka Nat} {within : GasMeter.gasHeld e.gas ≤ bound} {pc : Nat}
    {asked addr inOff inSize outOff outSize : U256} {Tr : List U256} {M : ByteArray} {g : Nat}
    {st : State.TransactionState} {ss : Substate} {rd : ByteArray},
    At code msg pc (asked :: addr :: 0 :: inOff :: inSize :: outOff :: outSize :: Tr) M g st ss rd e →
    (hlt : pc < code.size) → code[pc] = 0xf1 →
    runFrame (step .fusaka) (step_decreases .fusaka) bound runChild e within = .ok fin →
    1 ≤ (st.getAccount msg.currentTarget).nonce →
    Call0Q msg P st M addr inOff inSize outOff outSize
  callV : ∀ {e : Evm .fusaka Nat} {within : GasMeter.gasHeld e.gas ≤ bound} {pc : Nat}
    {asked dst v i isz o osz : U256} {Tr : List U256} {M : ByteArray} {g : Nat}
    {st : State.TransactionState} {ss : Substate} {rd : ByteArray},
    At code msg pc (asked :: dst :: v :: i :: isz :: o :: osz :: Tr) M g st ss rd e →
    (hlt : pc < code.size) → code[pc] = 0xf1 → v ≠ 0 →
    runFrame (step .fusaka) (step_decreases .fusaka) bound runChild e within = .ok fin →
    1 ≤ (st.getAccount msg.currentTarget).nonce →
    ∃ calleeCode, st.getCode (st.getAccount (toAddressMasked dst)).codeHash = .ok calleeCode ∧
      delegatedAddress calleeCode = none ∧ CallVQ msg P g st ss M asked dst v i isz o osz calleeCode
  create2 : ∀ {e : Evm .fusaka Nat} {within : GasMeter.gasHeld e.gas ≤ bound} {pc : Nat}
    {value start size salt : U256} {Tr : List U256} {M : ByteArray} {g : Nat}
    {st : State.TransactionState} {ss : Substate} {rd : ByteArray},
    At code msg pc (value :: start :: size :: salt :: Tr) M g st ss rd e →
    (hlt : pc < code.size) → code[pc] = 0xf5 →
    runFrame (step .fusaka) (step_decreases .fusaka) bound runChild e within = .ok fin →
    Create2Q msg P g st M value start size salt

/-- **`SitesOk` gives `SitesOkN`** under a runner assumption that names fewer frames: what it asks of
every frame at a CALL it asks of those with the contract's nonce. -/
theorem SitesOk.toN {code : ByteArray} {msg : Message .fusaka}
    {P P' : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop} {bound : Nat}
    {runChild : MessageRunner .fusaka Nat bound} {fin : Evm .fusaka Nat}
    (h : SitesOk code msg P bound runChild fin) (hP : ∀ caller m child, P' caller m child → P caller m child) :
    SitesOkN code msg P' bound runChild fin where
  call0 hat hlt hop hrun _ := fun caller m child hP' => h.call0 hat hlt hop hrun caller m child (hP _ _ _ hP')
  callV hat hlt hop hv hrun _ := by
    obtain ⟨cc, h1, h2, h3⟩ := h.callV hat hlt hop hv hrun
    exact ⟨cc, h1, h2, fun caller m child hP' => h3 caller m child (hP _ _ _ hP')⟩
  create2 hat hlt hop hrun := fun caller m child hP' =>
    h.create2 hat hlt hop hrun caller m child (hP _ _ _ hP')

/-! ## The cuts of CALL and CREATE2, with the contract's nonce -/


/-- A frame the caller takes back that logs nothing when it succeeds leaves the caller's logs. -/
private theorem logs_incorporate {caller child : Evm .fusaka Nat} {ss : Substate}
    (hcsub : caller.substate.logs = ss.logs)
    (hlogs : child.error.isNone = true → child.substate.logs.toList = []) :
    (incorporateChild .fusaka caller child).substate.logs.toList = ss.logs.toList := by
  unfold incorporateChild
  split
  · rename_i hn
    simp [Array.toList_append, hcsub, hlogs (by simpa using hn)]
  · simp [hcsub]

/-- The log relation reads only the substate's logs. -/
private theorem logsRel_of_logs {a : Address} {ss0 ss ss' : Substate} {w : List Event}
    (h : ss'.logs.toList = ss.logs.toList) (R : LogsRel a ss0 ss w) : LogsRel a ss0 ss' w :=
  let ⟨L, h1, h2⟩ := R
  ⟨L, h.trans h1, h2⟩

/-- Writing return data into memory already grown for its range keeps the budget. -/
private theorem budget_writeOut {G g : Nat} {M : ByteArray} {o osz : U256} {out : ByteArray}
    (hb : MemBudget G M g) (hfit : osz ≠ 0 → o.toNat + osz.toNat ≤ M.size) :
    MemBudget G (memoryWrite M o.toNat (out.extract 0 (min osz.toNat out.size))) g := by
  unfold MemBudget at *
  rw [size_memoryWrite_of_fit]
  · exact hb
  · intro h
    simp only [ByteArray.size_extract] at h ⊢
    have hz : osz ≠ 0 := by
      intro hz
      simp [hz] at h
    have := hfit hz
    have := Nat.min_le_left osz.toNat out.size
    omega

/-- **`AssembleTraceCutQR.callValue_cutQR` with the contract's nonce**: under a runner whose frames
keep every nonce (`KeepsN`), the frame after the CALL has the contract's nonce at least the
frame's. -/
theorem callValue_cutQN {code : ByteArray} {msg : Message .fusaka} {call : Call} {pc g G : Nat}
    {M : ByteArray} {st : State.TransactionState} {ss ss0 : Substate} {rd : ByteArray}
    {asked dst v i isz o osz : U256} {Tr : List U256} {s : State} {evm : Evm .fusaka Nat}
    (base : Oracle) (T : RunTable)
    (hm : MemRel s.memory M) (R : Rel msg ss0 st ss s) (hb : MemBudget G M g) (hG : G < 2 ^ 300)
    (hat : At code msg pc (asked :: dst :: v :: i :: isz :: o :: osz :: Tr) M g st ss rd evm)
    (hlt : pc < code.size) (hbyte : code[pc] = 0xf1) (hv : v ≠ 0)
    (hstatic : msg.isStatic = false) {calleeCode : ByteArray}
    (hcode : st.getCode (st.getAccount (toAddressMasked dst)).codeHash = .ok calleeCode)
    (hdel : delegatedAddress calleeCode = none) (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT)
    {bound : Nat} {runChild : MessageRunner .fusaka Nat bound}
    {P : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop} (meets : Meets P runChild) (hPn : KeepsN P)
    (hq : CallVQ msg P g st ss M asked dst v i isz o osz calleeCode)
    (within : GasMeter.gasHeld evm.gas ≤ bound) {fin : Evm .fusaka Nat}
    (hrun : runFrame (step .fusaka) (step_decreases .fusaka) bound runChild evm within = .ok fin)
    (hok : OkR fin)
    (hoks : T.oks.length = sent s.world) (houts : T.outs.length = sent s.world)
    (hsts : T.stores.length = sent s.world) (htrs : T.transients.length = sent s.world) :
    ∃ (ok : Bool) (out : ByteArray) (s' : State) (st' : State.TransactionState) (ss' : Substate)
      (M' : ByteArray) (g' : Nat) (m : Evm .fusaka Nat) (within' : GasMeter.gasHeld m.gas ≤ bound),
      (∀ T'', (pushCall T ok out (storeOf st' msg.currentTarget)).Le T'' →
        Effect.apply (tableOracle base T'') call (.call .call) [asked, dst, v, i, isz, o, osz] s =
            some (some (if ok then 1 else 0), s') ∧ RdRel (tableOracle base T'') s'.world out) ∧
      s'.world = callWorld s asked dst v i isz o osz ∧
      MemRel s'.memory M' ∧ Rel msg ss0 st' ss' s' ∧ MemBudget G M' g' ∧ g' ≤ g ∧
      At code msg (pc + 1) ((if ok then 1 else 0) :: Tr) M' g' st' ss' out m ∧
      runFrame (step .fusaka) (step_decreases .fusaka) bound runChild m within' = .ok fin ∧
      (st.getAccount msg.currentTarget).nonce ≤ (st'.getAccount msg.currentTarget).nonce := by
  have hmod : M.size % 32 = 0 := by rw [hm.1]; omega
  obtain ⟨hp, hcase⟩ := callValue_backR hat hlt hbyte hv hstatic hcode hdel hdepth meets within hrun hok
  have hp' : (callBaseCost .fusaka (decide (toAddressMasked dst ∉ ss.accessedAddresses)) +
      callNewAccountCost .fusaka st (toAddressMasked dst) v + callValueCost .fusaka v) +
      (extendMemory M.size [(i, isz), (o, osz)]).cost ≤ g := hp
  obtain ⟨hb1, hb2, hbud, hfit⟩ := AssembleCallCut.budget_grow2 hmod hb hG hp'
  have hbud0 : MemBudget G (memoryExtend M (extendMemory M.size [(i, isz), (o, osz)]).expandBy)
      (g - (extendMemory M.size [(i, isz), (o, osz)]).cost) := by
    have hc := extendMemory_cost M.size [(i, isz), (o, osz)]
    rw [ceil32_of_mod hmod] at hc
    have hmono := memoryGasCost_mono
      (Nat.le_add_right M.size (extendMemory M.size [(i, isz), (o, osz)]).expandBy)
    unfold MemBudget at hb ⊢
    rw [size_memoryExtend]
    omega
  have hsent : sent (callWorld s asked dst v i isz o osz) = T.oks.length + 1 := by
    simp [callWorld, hoks]
  -- SolarTV's CALL under every extension of the table with the call's answers.
  have heff := call_answers (base := base) (call := call) hm hb1 hb2 hsent (by omega) (by omega)
    (by omega)
  rcases hcase with ⟨-, m, within', hat', hrun'⟩ |
    ⟨-, caller, mm, child, after, within', hP, hcg, hcs, hcsub, hmg, hmc, hmt, hmcode, hmd, hmv, -,
      hat', hrun'⟩
  · -- The frame lacks the value: no message.
    obtain ⟨s', hall, hsto, hw, hmem⟩ := heff false .empty
      (storeOf ((st.recordAccountRead (toAddressMasked dst)).recordAccountRead msg.currentTarget)
        msg.currentTarget) (by simp)
    have hw0 : memoryWrite (memoryExtend M (extendMemory M.size [(i, isz), (o, osz)]).expandBy)
        o.toNat (ByteArray.empty.extract 0 (min osz.toNat ByteArray.empty.size)) =
        memoryExtend M (extendMemory M.size [(i, isz), (o, osz)]).expandBy := by
      simp [memoryWrite, ByteArray.size_extract]
    rw [hw0] at hmem
    refine ⟨false, .empty, s', _, { ss with
        accessedAddresses := ss.accessedAddresses.insert (toAddressMasked dst) }, _,
      g - ((mcgV g st ss M.size asked dst v i isz o osz).cost +
        (extendMemory M.size [(i, isz), (o, osz)]).cost) +
        (mcgV g st ss M.size asked dst v i isz o osz).subCall, m, within',
      hall, hw, hmem, ⟨fun k => by rw [hsto]; rfl, by simpa using R.account, ?_⟩,
      MemBudget.spend hbud0 (gas_after_le (asked := asked) hv hp le_rfl),
      le_trans (gas_after_le (asked := asked) hv hp le_rfl) (Nat.sub_le _ _),
      by simpa using hat', hrun', Nat.le_refl _⟩
    rw [hw]
    exact logsRel_call _ _ _ _ _ R.logs
  · -- The callee ran.
    obtain ⟨hacc, hlogs, hout⟩ := hq caller mm child hP hcs hmg hmc hmt hmcode hmd hmv
    obtain ⟨s', hall, hsto, hw, hmem⟩ := heff child.error.isNone child.output
      (storeOf (incorporateChild .fusaka caller child).state msg.currentTarget) hout
    have hg2 := gas_after_le (asked := asked) hv hp (c := child.gas) (by rw [← hmg]; exact hcg)
    refine ⟨child.error.isNone, child.output, s', _, _, _,
      g - ((mcgV g st ss M.size asked dst v i isz o osz).cost +
        (extendMemory M.size [(i, isz), (o, osz)]).cost) + child.gas, after, within',
      hall, hw, hmem, ⟨fun k => by rw [hsto]; rfl, ?_, ?_⟩, ?_, by omega, hat', hrun', ?_⟩
    · rw [incorporateChild_state]
      exact hacc
    · rw [hw]
      exact logsRel_of_logs (logs_incorporate (by simp [hcsub]) hlogs) (logsRel_call _ _ _ _ _ R.logs)
    · exact budget_writeOut (MemBudget.spend hbud0 (by omega))
        (fun hz => by rw [size_memoryExtend]; exact hfit hz)
    · rw [incorporateChild_state]
      have := hPn caller mm child hP msg.currentTarget
      rw [hcs] at this
      exact this

/-- **`AssembleTraceCutQR.call0_cutQR` with the contract's nonce**: under a runner whose frames keep
every nonce (`KeepsN`), the frame after the CALL has the contract's nonce at least the frame's. -/
theorem call0_cutQN {code : ByteArray} {msg : Message .fusaka} {call : Call} {pc g G : Nat}
    {M : ByteArray} {st : State.TransactionState} {ss ss0 : Substate} {rd : ByteArray}
    {asked addr inOff inSize outOff outSize : U256} {Tr : List U256} {s : State}
    {evm : Evm .fusaka Nat} (base : Oracle) (T : RunTable)
    (hm : MemRel s.memory M) (R : Rel msg ss0 st ss s) (hb : MemBudget G M g) (hG : G < 2 ^ 300)
    (hat : At code msg pc (asked :: addr :: 0 :: inOff :: inSize :: outOff :: outSize :: Tr) M g st
      ss rd evm)
    (hlt : pc < code.size) (hbyte : code[pc] = 0xf1) (hstatic : msg.isStatic = false)
    (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT)
    {bound : Nat} {runChild : MessageRunner .fusaka Nat bound}
    {P : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop} (meets : Meets P runChild) (hPn : KeepsN P)
    (hq : Call0Q msg P st M addr inOff inSize outOff outSize)
    (within : GasMeter.gasHeld evm.gas ≤ bound) {fin : Evm .fusaka Nat}
    (hrun : runFrame (step .fusaka) (step_decreases .fusaka) bound runChild evm within = .ok fin)
    (hok : OkR fin)
    (hoks : T.oks.length = sent s.world) (houts : T.outs.length = sent s.world)
    (hsts : T.stores.length = sent s.world) (htrs : T.transients.length = sent s.world) :
    ∃ (ok : Bool) (out : ByteArray) (s' : State) (st' : State.TransactionState) (ss' : Substate)
      (M' : ByteArray) (g' : Nat) (m : Evm .fusaka Nat) (within' : GasMeter.gasHeld m.gas ≤ bound),
      (∀ T'', (pushCall T ok out (storeOf st' msg.currentTarget)).Le T'' →
        Effect.apply (tableOracle base T'') call (.call .call)
            [asked, addr, 0, inOff, inSize, outOff, outSize] s =
          some (some (if ok then 1 else 0), s') ∧ RdRel (tableOracle base T'') s'.world out) ∧
      s'.world = callWorld s asked addr 0 inOff inSize outOff outSize ∧
      MemRel s'.memory M' ∧ Rel msg ss0 st' ss' s' ∧ MemBudget G M' g' ∧ g' ≤ g ∧
      At code msg (pc + 1) ((if ok then 1 else 0) :: Tr) M' g' st' ss' out m ∧
      runFrame (step .fusaka) (step_decreases .fusaka) bound runChild m within' = .ok fin ∧
      (st.getAccount msg.currentTarget).nonce ≤ (st'.getAccount msg.currentTarget).nonce := by
  have hmod : M.size % 32 = 0 := by rw [hm.1]; omega
  obtain ⟨calleeCode, route, hgc, -, hgp, caller, mm, child, after, within', g', hP, -, hcst, hcsub, hms,
    hmv, hmc, hmt, -, hmd, -, -, -, hg', hat', hrun'⟩ :=
    call0_backR hat hlt hbyte hstatic hdepth meets within hrun hok
  obtain ⟨hb1, hb2, hbud, hfit⟩ := AssembleCallCut.budget_grow2 hmod hb hG hgp
  obtain ⟨hacc, hlogs, hout⟩ := hq caller mm child hP hmt hmv hms hmd ⟨calleeCode, route, hgc, hcst, hmc⟩
  have hsent : sent (callWorld s asked addr 0 inOff inSize outOff outSize) = T.oks.length + 1 := by
    simp [callWorld, hoks]
  obtain ⟨s', hall, hsto, hw, hmem⟩ := call_answers (base := base) (call := call) hm hb1 hb2 hsent
    (by omega) (by omega) (by omega) child.error.isNone child.output
    (storeOf (incorporateChild .fusaka caller child).state msg.currentTarget) hout
  refine ⟨child.error.isNone, child.output, s', _, _, _, g', after, within', hall, hw, hmem,
    ⟨fun k => by rw [hsto]; rfl, ?_, ?_⟩, ?_, by omega, hat', hrun', ?_⟩
  · rw [incorporateChild_state]
    exact hacc
  · rw [hw]
    exact logsRel_of_logs (logs_incorporate (by rcases route with _ | ⟨d, c'⟩ <;> simp [hcsub, routeSub])
      hlogs) (logsRel_call _ _ _ _ _ R.logs)
  · exact budget_writeOut (by unfold MemBudget; rw [size_memoryExtend]; omega)
      (fun hz => by rw [size_memoryExtend]; exact hfit hz)
  · rw [incorporateChild_state]
    have := hPn caller mm child hP msg.currentTarget
    rw [hcst] at this
    cases route <;> exact this


/-- **`AssembleTraceCutQR.create2_cutQR` with the contract's nonce**: under a runner whose frames
keep every nonce (`KeepsN`), the frame after the CREATE2 has the contract's nonce at least the
frame's (the creation raises it, or leaves it when no message is sent). -/
theorem create2_cutQN {code : ByteArray} {msg : Message .fusaka} {call : Call} {pc g G : Nat}
    {M : ByteArray} {st : State.TransactionState} {ss ss0 : Substate} {rd : ByteArray}
    {value start size salt : U256} {Tr : List U256} {s : State} {evm : Evm .fusaka Nat}
    (o : Oracle) (A : CreateTable)
    (hm : MemRel s.memory M) (R : Rel msg ss0 st ss s) (hb : MemBudget G M g) (hG : G < 2 ^ 256)
    (hat : At code msg pc (value :: start :: size :: salt :: Tr) M g st ss rd evm)
    (hlt : pc < code.size) (hbyte : code[pc] = 0xf5) (hstatic : msg.isStatic = false)
    {bound : Nat} {runChild : MessageRunner .fusaka Nat bound}
    {P : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop} (meets : Meets P runChild) (hPn : KeepsN P)
    (hq : Create2Q msg P g st M value start size salt)
    (within : GasMeter.gasHeld evm.gas ≤ bound) {fin : Evm .fusaka Nat}
    (hrun : runFrame (step .fusaka) (step_decreases .fusaka) bound runChild evm within = .ok fin)
    (hok : OkR fin)
    (hA : A.addrs.length = creates s.world) (hAo : A.outs.length = creates s.world)
    (hAs : A.stores.length = creates s.world) :
    ∃ (r : Word) (out : ByteArray) (st' : State.TransactionState) (ss' : Substate) (M' : ByteArray)
      (g' : Nat) (m : Evm .fusaka Nat) (within' : GasMeter.gasHeld m.gas ≤ bound),
      (∀ A'', (A.push r out (storeOf st' msg.currentTarget)).Le A'' →
        Effect.apply (createOracle o A'') call .create2 [value, start, size, salt] s =
            some (some r, postCreate o s (storeOf st' msg.currentTarget) value start size salt) ∧
          RdRel (createOracle o A'') (createWorld s value start size salt) out) ∧
      MemRel (postCreate o s (storeOf st' msg.currentTarget) value start size salt).memory M' ∧
      Rel msg ss0 st' ss' (postCreate o s (storeOf st' msg.currentTarget) value start size salt) ∧
      MemBudget G M' g' ∧ g' ≤ g ∧
      At code msg (pc + 1) (r :: Tr) M' g' st' ss' out m ∧
      runFrame (step .fusaka) (step_decreases .fusaka) bound runChild m within' = .ok fin ∧
      (st.getAccount msg.currentTarget).nonce ≤ (st'.getAccount msg.currentTarget).nonce := by
  have hmod : M.size % 32 = 0 := by rw [hm.1]; omega
  obtain ⟨hg, -, hcase⟩ := create2_backR hat hmod hlt hbyte hstatic meets within hrun hok
  have hg' : createBaseCost .fusaka + OPCODE_KECCAK256_PER_WORD * wordCount size.toNat +
      initCodeCost size.toNat + (extendMemory M.size [(start, size)]).cost ≤ g := hg
  have hbnd : size = 0 ∨ (start.toNat + size.toNat + 31) / 32 < 2 ^ 251 := by
    by_cases hz : size = 0
    · exact .inl hz
    · have := AssembleCodeCopy.size_le_of_budget hmod hz hb hG hg'
      exact .inr (by omega)
  have hm1 := memRel_expandW hm hbnd
  have hb1 : MemBudget G (memoryExtend M (extendMemory M.size [(start, size)]).expandBy)
      (g - cost2 M.size start size) :=
    MemBudget.grow hmod hb hg' (size_memoryExtend _ _)
  rcases hcase with ⟨-, m, within', hat', hrun'⟩ |
    ⟨-, -, -, -, st', m, within', hinc, hat', hrun'⟩ |
    ⟨-, -, -, -, caller, mm, child, after, within', hP, hcg, hinc2, hcsub, hmg, hmc, hmt, hmcode, hmv, -,
      hat', hrun'⟩
  · -- No message: 0 pushed, no return data.
    refine ⟨0, .empty, _, ss, memoryExtend M (extendMemory M.size [(start, size)]).expandBy,
      g - cost2 M.size start size, m, within', fun A'' hle =>
      create2_apply hA hAo hAs hle (by simp) (by simp), hm1, ⟨fun k => rfl, ?_, ?_⟩, hb1,
      by omega, hat', hrun', Nat.le_refl _⟩
    · simpa using R.account
    · exact logsRel_create _ _ _ _ R.logs
  · -- A collision: 0 pushed, the creator's nonce grows.
    refine ⟨0, .empty, st', { ss with
        accessedAddresses := ss.accessedAddresses.insert (create2Address msg.currentTarget salt
          (memoryReadBytes (memoryExtend M (extendMemory M.size [(start, size)]).expandBy)
            start.toNat size.toNat)) },
      memoryExtend M (extendMemory M.size [(start, size)]).expandBy,
      g - cost2 M.size start size - createMessageGas .fusaka (g - cost2 M.size start size), m,
      within', fun A'' hle =>
      create2_apply hA hAo hAs hle (by simp) (by simp), hm1,
      ⟨fun k => rfl, account_incrementNonce hinc, logsRel_create _ _ _ _ R.logs⟩,
      MemBudget.spend hb1 (by omega), by omega, hat', hrun',
      nonceLe_incrementNonce hinc _⟩
  · -- The init code ran as a callee.
    obtain ⟨hacc, hlogs, hfit⟩ := hq caller mm child hP hinc2 hmc hmt hmcode hmv hmg
    have hle1 := createMessageGas_le (g - cost2 M.size start size)
    have hgas : g - cost2 M.size start size - createMessageGas .fusaka (g - cost2 M.size start size) +
        child.gas ≤ g - cost2 M.size start size := by omega
    refine ⟨if child.error.isNone then (create2Address msg.currentTarget salt (memoryReadBytes
        (memoryExtend M (extendMemory M.size [(start, size)]).expandBy) start.toNat size.toNat)).toU256
        else 0, if child.error.isNone then .empty else child.output, _, _,
      memoryExtend M (extendMemory M.size [(start, size)]).expandBy,
      g - cost2 M.size start size - createMessageGas .fusaka (g - cost2 M.size start size) +
        child.gas, after, within',
      fun A'' hle => create2_apply hA hAo hAs hle ?_ ?_, hm1, ⟨fun k => rfl, ?_, ?_⟩,
      MemBudget.spend hb1 hgas, by omega, hat', hrun', ?_⟩
    · split
      · exact toU256_lt _
      · simp
    · split
      · simp
      · exact hfit
    · rw [incorporateChild_state]
      exact hacc
    · exact logsRel_of_logs (logs_incorporate (by simp [hcsub]) hlogs) (logsRel_create _ _ _ _ R.logs)
    · rw [incorporateChild_state]
      exact (nonceLe_incrementNonce hinc2 msg.currentTarget).trans
        (hPn caller mm child hP msg.currentTarget)

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCutQN.call0_cutQN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms call0_cutQN

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCutQN.callValue_cutQN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms callValue_cutQN

/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCutQN.create2_cutQN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms create2_cutQN

end SolidCore.Refinement.Solar.AssembleTraceCutQN
