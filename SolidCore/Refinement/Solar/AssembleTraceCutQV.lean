import SolidCore.Refinement.Solar.AssembleTraceCutQN
import SolidCore.Refinement.Solar.AssembleTraceLogs

/-!
# A CALL whose callee's logs the run's end shows

`AssembleTraceCutQN.call0_cutQN` takes, at a CALL with no value, `Call0Q`: every frame the runner
may return for the CALL's message keeps the contract's account, logs nothing when it succeeds and has
an output a word can size. `call0_cutQNV` asks only the first and the last (`Call0Q0`), and reads the
second off the end of the run instead: when the frame the run ends with has logged nothing
(`fin.substate.logs = []`), no callee the run took back logged anything, since a frame's logs only
grow (`AssembleTraceLogs.logs_prefix_runFrame`) and a callee that succeeds hands its logs to its
caller (`incorporateChild`). This asks of the run's own callees only, where `Call0Q` asks of every
frame the runner may return.
-/

namespace SolidCore.Refinement.Solar.AssembleTraceCutQV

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

open SolidCore.Refinement.Solar.AssembleTraceCutQN

/-! ## The callee's logs from the run's end -/

/-- A frame's substate is its relation's. -/
theorem At.substate_eq {code : ByteArray} {msg : Message .fusaka} {pc : Nat} {T : List Word}
    {M : ByteArray} {g : Nat} {st : State.TransactionState} {ss : Substate} {rd : ByteArray}
    {e : Evm .fusaka Nat} (h : At code msg pc T M g st ss rd e) : e.substate = ss :=
  h.2.2.2.2.2.2.2.2.2.2.2.1

/-- **A callee the run took back logged nothing**, when the run ends with no log: the frame after the
CALL holds the caller's logs and, when the callee succeeded, the callee's after them, and the run
from there drops none. -/
theorem child_logs_of_fin {bound : Nat} {runChild : MessageRunner .fusaka Nat bound}
    {caller child after fin : Evm .fusaka Nat} {within' : GasMeter.gasHeld after.gas ≤ bound}
    (hsub : after.substate = (incorporateChild .fusaka caller child).substate)
    (hrun : runFrame (step .fusaka) (step_decreases .fusaka) bound runChild after within' = .ok fin)
    (hfin : fin.substate.logs.toList = []) :
    child.error.isNone = true → child.substate.logs.toList = [] := by
  intro hok
  have hp := AssembleTraceLogs.logs_prefix_runFrame hrun
  rw [hfin, hsub, List.prefix_nil] at hp
  have hn : child.error = none := by simpa using hok
  rw [(incorporateChild_of_success (caller := caller) hn).1, Array.toList_append] at hp
  exact (List.append_eq_nil_iff.mp hp).2

/-- `AssembleCallValueSeg.CallOk` without the callee's logs: the callee's frame keeps the
contract's account and has an output a word can size. -/
def CallOk0 (msg : Message .fusaka) (child : Evm .fusaka Nat) : Prop :=
  (child.state.getAccountOptional msg.currentTarget).isSome = true ∧ child.output.size < 2 ^ 256

/-- `AssembleCreateCutQ.Call0Q` with `CallOk0` for `CallOk`. -/
def Call0Q0 (msg : Message .fusaka) (P : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop)
    (st : State.TransactionState) (M : ByteArray) (addr inOff inSize outOff outSize : U256) : Prop :=
  ∀ caller m child, P caller m child → m.currentTarget = toAddressMasked addr → m.value = 0 →
    m.isStatic = false →
    m.data = memoryReadBytes (memoryExtend M
      (extendMemory M.size [(inOff, inSize), (outOff, outSize)]).expandBy) inOff.toNat inSize.toNat →
    (∃ calleeCode route, st.getCode (st.getAccount (toAddressMasked addr)).codeHash = .ok calleeCode ∧
      caller.state = (routeState (st.recordAccountRead (toAddressMasked addr)) route).recordAccountRead
        msg.currentTarget ∧ m.code = routeCode calleeCode route) →
    CallOk0 msg child

/-- **`AssembleTraceCutQN.SitesOkN` without value calls and the callees' logs**: at each CALL with no value
of a frame that runs to `fin`, at a frame whose state gives the contract a nonzero nonce, `Call0Q0`, and at
each CREATE2 `Create2Q`. -/
structure SitesOkV (code : ByteArray) (msg : Message .fusaka)
    (P : Evm .fusaka Nat → Message .fusaka → Evm .fusaka Nat → Prop) (bound : Nat)
    (runChild : MessageRunner .fusaka Nat bound) (fin : Evm .fusaka Nat) : Prop where
  call0 : ∀ {e : Evm .fusaka Nat} {within : GasMeter.gasHeld e.gas ≤ bound} {pc : Nat}
    {asked addr inOff inSize outOff outSize : U256} {Tr : List U256} {M : ByteArray} {g : Nat}
    {st : State.TransactionState} {ss : Substate} {rd : ByteArray},
    At code msg pc (asked :: addr :: 0 :: inOff :: inSize :: outOff :: outSize :: Tr) M g st ss rd e →
    (hlt : pc < code.size) → code[pc] = 0xf1 →
    runFrame (step .fusaka) (step_decreases .fusaka) bound runChild e within = .ok fin →
    1 ≤ (st.getAccount msg.currentTarget).nonce →
    Call0Q0 msg P st M addr inOff inSize outOff outSize
  create2 : ∀ {e : Evm .fusaka Nat} {within : GasMeter.gasHeld e.gas ≤ bound} {pc : Nat}
    {value start size salt : U256} {Tr : List U256} {M : ByteArray} {g : Nat}
    {st : State.TransactionState} {ss : Substate} {rd : ByteArray},
    At code msg pc (value :: start :: size :: salt :: Tr) M g st ss rd e →
    (hlt : pc < code.size) → code[pc] = 0xf5 →
    runFrame (step .fusaka) (step_decreases .fusaka) bound runChild e within = .ok fin →
    Create2Q msg P g st M value start size salt

/-! ## The cut -/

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

/-- **`AssembleTraceCutQN.call0_cutQN` with the callee's logs read off the run's end**: `Call0Q0` for
`Call0Q`, for a run whose last frame has logged nothing. -/
theorem call0_cutQNV {code : ByteArray} {msg : Message .fusaka} {call : Call} {pc g G : Nat}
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
    (hq : Call0Q0 msg P st M addr inOff inSize outOff outSize)
    (within : GasMeter.gasHeld evm.gas ≤ bound) {fin : Evm .fusaka Nat}
    (hrun : runFrame (step .fusaka) (step_decreases .fusaka) bound runChild evm within = .ok fin)
    (hok : OkR fin) (hfinL : fin.substate.logs.toList = [])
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
  obtain ⟨hacc, hout⟩ := hq caller mm child hP hmt hmv hms hmd ⟨calleeCode, route, hgc, hcst, hmc⟩
  have hlogs := child_logs_of_fin (At.substate_eq hat') hrun' hfinL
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


/-- info: 'SolidCore.Refinement.Solar.AssembleTraceCutQV.call0_cutQNV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms call0_cutQNV

end SolidCore.Refinement.Solar.AssembleTraceCutQV
