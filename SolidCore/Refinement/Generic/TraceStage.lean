import SolidCore.Refinement.Trace.SourceRun
import SolidCore.Refinement.Generic.TraceMirRun

/-!
# The trace stage: SolidCore's run with calls against the lowered MIR

A function of slice 1 that SolidCore erases to the trace tree `T1` (`eraseFnT`) and SolarTV's lowered
MIR to `T2` (`symTreeT`), with `TTree.agreeP T1 T2`: under every lawful strategy, SolidCore's run
ends with some answers `rs` (one per call it made, in order), and every MIR oracle that answers the
`k`-th `CALL` of a run as `rs` does (`TraceAgree`) runs the call to the same observable
(`stageT_fn`). `TraceAgree` is the oracle hypothesis the bytes edge discharges from one machine run.
-/

namespace SolidCore.Refinement.Generic
open SolarTV SolarTV.Machine SolarTV.MIR.Lowered
open SolidCore.Solidity.Source SolidCore.Refinement SolidCore.Refinement.Trace

/-! ## The oracle answers by position -/

/-- The oracle answers the call that ends the world `w0` as `a`: its flag, the return data's size and
bytes (in that world and after events with no call) and the caller's storage after it. -/
structure AnsIs (o : Oracle) (w0 : List Machine.Event) (a : TAns) : Prop where
  flag : (callFlag o w0).toNat = if a.ok then 1 else 0
  size : ∀ rest, machineCalls rest = [] → (returndataSize o (w0 ++ rest)).toNat = a.data.length
  byte : ∀ rest, machineCalls rest = [] → ∀ j < a.data.length,
    (returndataByte o (w0 ++ rest) j).toNat = a.data.getD j 0
  store : a.ok = true → ∀ k : BitVec 256, (o.storageAfter w0 k).toNat = a.store k.toNat

/-- **The oracle answers each `CALL` by its position**: the `CALL` after `k` calls, whatever its
target, input and storage, in a world with no creation (a run's table counts calls and creations
alike, so the two counts agree there and the trace run's worlds have none), as `ans k`. -/
def TraceAgree (o : Oracle) (ans : Nat → TAns) : Prop :=
  ∀ (pre : List Machine.Event) (seen : List (BitVec 256)) (input : List Memory.Byte) (sto tr : BitVec 256 → BitVec 256),
    NoCreate pre → AnsIs o (pre ++ [.call .call seen input sto tr]) (ans (machineCalls pre).length)

/-- The `k`-th answer of a run's answers `rs`, a failure past them, as `calleeOf`. -/
def ansAt (rs : List EvmCompiler.Simulation.CallResponse) (k : Nat) : TAns :=
  match rs[k]? with
  | some resp => toTAns resp
  | none => ⟨false, [], fun _ => 0⟩

theorem calleeOf_eq (rs : List EvmCompiler.Simulation.CallResponse) :
    calleeOf rs = fun th _ _ => ansAt rs th.length := rfl

theorem ansAt_ok (rs : List EvmCompiler.Simulation.CallResponse) (k : Nat) (ρ : Val) (m : Nat) :
    (ρ.resumed m (ansAt rs k)).Ok := by
  unfold ansAt
  split
  · exact resumed_ok ρ m _
  · intro j; rfl

theorem AnsIs.ansAt {o : Oracle} {w0 : List Machine.Event} {a : TAns} (h : AnsIs o w0 a) (ρ : Val) (m : Nat) :
    AnsAt o m (ρ.resumed m a) w0 a.c where
  val := resumed_withAns ρ m a
  len := by
    have := h.size [] rfl
    rw [List.append_nil] at this
    show a.data.length < wordSize
    rw [← this]
    exact BitVec.isLt _
  flag := h.flag
  size := h.size
  byte := h.byte

/-- **An oracle that answers by position answers every trace tree's calls as the positional callee.** -/
theorem oAnsT_of_agree {o : Oracle} {ans : Nat → TAns} (hag : TraceAgree o ans)
    (hok : ∀ (k : Nat) (ρ : Val) (m : Nat), (ρ.resumed m (ans k)).Ok) :
    ∀ (T : TTree) (th : List (CReqV × TAns)) (ρ : Val), OAnsT o (fun th _ _ => ans th.length) th ρ T
  | .tree _, _, _ => trivial
  | .ite c a b, th, ρ => by
    simp only [OAnsT]
    split
    · exact oAnsT_of_agree hag hok b th ρ
    · exact oAnsT_of_agree hag hok a th ρ
  | .call r ws n k, th, ρ =>
    ⟨hok _ _ _, fun pre seen input sto tr hlen hnc _ _ _ _ => by
      have h := hag pre seen input sto tr hnc
      rw [hlen] at h
      exact ⟨h.ansAt _ _, h.store⟩,
     oAnsT_of_agree hag hok k _ _⟩

/-! ## A rejected call -/

/-- **A call whose argument words do not decode reverts, changing nothing**, under every strategy
(as `StageIn.runIn_rejected`). -/
theorem runS_rejected (w : W0) (σS : Strategy) {fuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    {d : SolidCore.Solidity.Source.State} {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s) {sel : Nat} (hsel : sel < 2 ^ 32)
    {fn : FunctionDef} (hfind : c.core.findFunctionBySelector? sel = some fn) (args : List Nat)
    (hargs : ∀ a ∈ args, a < 2 ^ 256)
    (hdec : ABI.decodeFunctionArgs? fn (Dirty.argBytes args) = .error .empty)
    (σ : List (Nat × Nat)) :
    Source.runS w σS fuel c { calldata := Abi.calldata sel args, callvalue := 0, storage := σ } =
      some (Abi.rejected σ) := by
  rw [Wide.callAt_of_args sel args hargs σ, runS_eq_at w σS hd, Wide.map_ofNat_toNat args hargs]
  simp only [Source.ABI.Oracle.callCalldata, Dirty.readSelector_calldata _ hsel, hfind]
  rw [show ((EthLib.Base.natToBytes 4 sel).map (·.toNat) ++ Dirty.argBytes args).drop
      ABI.selectorBytes = Dirty.argBytes args by
    simp [ABI.selectorBytes, EthLib.Base.natToBytes_length], hdec]
  simp only [ABI.Contract.revertedCall?, ABI.Contract.encodeRevertData?, bind, Option.bind,
    Option.map_some, Source.observe, Abi.rejected]
  simp [Evm.Wide.callAt]

/-! ## The stage of one function -/

/-- **The trace stage of one function of slice 1**: under every lawful strategy, SolidCore's run of
a call of `fn` on argument words below `2 ^ 256`, with no value, from any storage covering the
constructor's, ends with some answers `rs` and an observable that the lowered MIR shows under every
oracle the environment flag allows and that answers each `CALL` by its position as `rs`. -/
theorem stageT_fn {code : List SolidCore.Solidity.Byte} {σS : Strategy} (hL : Lawful code σS)
    {fuel mirFuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract} {d : SolidCore.Solidity.Source.State} {s : List (Nat × Nat)}
    (hd : Wide.DeployedAt fuel c d s) (hsw : ∀ p ∈ s, p.1 < 2 ^ 256 ∧ p.2 < 2 ^ 256)
    (hnd : NoSelfDispatch c = true) {sel : Nat} (hsel : sel < 2 ^ 32) {fn : FunctionDef}
    (hfind : c.core.findFunctionBySelector? sel = some fn) {T1 : TTree}
    (hT1 : eraseFnT (envOf c.core) fuel fn = some T1) {m : Module} {env : EnvFlags} {T2 : TTree}
    (hT2 : symTreeT m sel fn.params.length mirFuel env = some T2) (hag : TTree.agreeP T1 T2 = true)
    (args : List Nat) (hlen : args.length = fn.params.length) (hargs : ∀ a ∈ args, a < 2 ^ 256)
    (σ : List (Nat × Nat)) (hcov : Covers s σ) (w : W0) :
    ∃ (rs : List EvmCompiler.Simulation.CallResponse) (obs : Observable),
      Source.runS w σS fuel c { calldata := Abi.calldata sel args, callvalue := 0, storage := σ } = some obs ∧
      ∀ o : Oracle, SourceAsk env o → TraceAgree o (ansAt rs) →
        (moduleSem o).run m { calldata := Abi.calldata sel args, callvalue := 0, storage := σ } = some obs := by
  unfold eraseFnT at hT1
  cases hw : widthsOf fn.params fn.paramAbiCleanups with
  | none => simp [hw] at hT1
  | some ws =>
  simp only [hw] at hT1
  by_cases hret : fn.returns.all wordBinding = true
  · simp only [hret, ↓reduceIte] at hT1
    cases hb : eraseStmtT { envOf c.core with facts := argFacts ws 0 } fuel ⟨true, fn.params.length⟩ fn.body
        (initState fn) with
    | none => simp [hb] at hT1
    | some b =>
    cases ht : b.toTree fn (argFacts ws 0) with
    | none => simp [hb, ht] at hT1
    | some t =>
    simp only [hb, ht, bind, Option.bind, Option.some.injEq] at hT1
    subst hT1
    have hcf := callFacts sel hsel args hargs σ
    rw [hlen] at hcf
    have hargsW : ∀ a ∈ args, a < wordSize := hargs
    by_cases hclean : argsClean ws args = true
    · obtain ⟨rs, hrun⟩ := source_runS hL hd hsw hnd hsel hfind hw hret hb ht args hlen hargs hclean σ hcov w
      refine ⟨rs, _, hrun, fun o henv hagr => ?_⟩
      have hA : OAnsT o (calleeOf rs) [] ⟨args, slotValue σ, solHash, callerWord⟩ T2 := by
        rw [calleeOf_eq]
        exact oAnsT_of_agree hagr (ansAt_ok rs) T2 [] _
      rw [symTreeT_sound hcf o m (henv.envAsk args _) hT2 (calleeOf rs) hA,
        ← (TTree.agreeP_sound _ hag [] _).1, paramGuardsT_eval _ _ [] t hargsW ws 0]
      simp only [List.drop_zero]
      rw [if_pos hclean]
    · have hdec : ABI.decodeFunctionArgs? fn (Dirty.argBytes args) = .error .empty := by
        have := decode_args hw args hlen hargs
        rw [if_neg hclean] at this
        exact this
      refine ⟨[], _, runS_rejected w σS hd hsel hfind args hargs hdec σ, fun o henv hagr => ?_⟩
      have hA : OAnsT o (calleeOf []) [] ⟨args, slotValue σ, solHash, callerWord⟩ T2 := by
        rw [calleeOf_eq]
        exact oAnsT_of_agree hagr (ansAt_ok []) T2 [] _
      rw [symTreeT_sound hcf o m (henv.envAsk args _) hT2 (calleeOf []) hA,
        ← (TTree.agreeP_sound _ hag [] _).1, paramGuardsT_eval _ _ [] t hargsW ws 0]
      simp only [List.drop_zero]
      rw [if_neg hclean]
      rfl
  · simp [hret] at hT1

/-- info: 'SolidCore.Refinement.Generic.stageT_fn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageT_fn

/-! ## The check and the stage of a contract -/

/-- A function of slice 1: its selector and number of argument words. -/
structure TFn where
  sel : Nat
  n : Nat
  deriving DecidableEq, Repr

theorem eraseFnT1_eraseFnT {E : EraseEnv} {fuel : Nat} {fn : FunctionDef} {t : TTree}
    (h : eraseFnT1 E fuel fn = some t) : eraseFnT E fuel fn = some t := by
  unfold eraseFnT1 at h
  split at h
  · split at h
    · rename_i t' ht' _
      cases h
      exact ht'
    · cases h
  · cases h

/-- Whether the function `f` of slice 1 lowers to `m`: SolidCore dispatches `f.sel` to a function of
`f.n` parameters whose trace tree (within slice 1's limits) agrees with the trace run's. -/
def checkTFn (fuel mirFuel : Nat) (core : Contract) (m : Module) (env : EnvFlags) (f : TFn) : Bool :=
  decide (f.sel < 2 ^ 32) &&
    match core.findFunctionBySelector? f.sel with
    | none => false
    | some fn =>
      decide (fn.params.length = f.n) &&
        match eraseFnT1 (envOf core) fuel fn, symTreeT m f.sel f.n mirFuel env with
        | some t1, some t2 => TTree.agreeP t1 t2
        | _, _ => false

/-- The selectors of the contract's ABI: those of its functions that have one. -/
def abiSelectors (core : Contract) : List Nat := core.functions.filterMap (·.selector?)

/-- **Whether the claimed ABI scope `abi` lowers to `m`**: the scope is not empty, names each
selector once and only selectors of the contract's ABI, `fns` checks exactly its selectors in order,
the contract installs no self-dispatch hook (a call to itself is an attempt), and every function
of `fns` lowers to `m`. A check of no selector fails (`checkT_nil`). -/
def checkT (fuel mirFuel : Nat) (core : Contract) (m : Module) (abi : List Nat) (fns : List TFn)
    (env : EnvFlags := .off) : Bool :=
  !abi.isEmpty && decide abi.Nodup && abi.all (fun sel => decide (sel ∈ abiSelectors core)) &&
    decide (fns.map TFn.sel = abi) && core.context.selfDispatch?.isNone &&
    fns.all (checkTFn fuel mirFuel core m env)

/-- **A check of no selector fails.** -/
theorem checkT_nil (fuel mirFuel : Nat) (core : Contract) (m : Module) (fns : List TFn) (env : EnvFlags) :
    checkT fuel mirFuel core m [] fns env = false := by
  simp [checkT]

/-- **A check of a scope with no function checked fails**, whatever the scope claims. -/
theorem checkT_fns_nil (fuel mirFuel : Nat) (core : Contract) (m : Module) (abi : List Nat) (env : EnvFlags) :
    checkT fuel mirFuel core m abi [] env = false := by
  cases abi with
  | nil => exact checkT_nil fuel mirFuel core m [] env
  | cons a as => simp [checkT]

/-- **The check covers exactly the claimed scope**, which is not empty and of the contract's ABI. -/
theorem checkT_scope {fuel mirFuel : Nat} {core : Contract} {m : Module} {abi : List Nat} {fns : List TFn}
    {env : EnvFlags} (h : checkT fuel mirFuel core m abi fns env = true) :
    abi ≠ [] ∧ abi.Nodup ∧ (∀ sel ∈ abi, sel ∈ abiSelectors core) ∧ fns.map TFn.sel = abi := by
  unfold checkT at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq,
    List.all_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2⟩

/-- The calls of the trace stage: a function of `fns` on argument words below `2 ^ 256`, with no
value, from any storage that writes every slot of the constructor's `s`. -/
def TValid (fns : List TFn) (s : List (Nat × Nat)) (call : Call) : Prop :=
  ∃ f ∈ fns, ∃ args σ, args.length = f.n ∧ (∀ a ∈ args, a < 2 ^ 256) ∧ Covers s σ ∧
    call = { calldata := Abi.calldata f.sel args, callvalue := 0, storage := σ }

/-- **The trace stage of a contract**: a checked contract whose constructor leaves the storage
entries `s` (words) and no logs, and a lowered MIR module that `checkT` accepts: under every lawful
strategy, SolidCore runs every call of `TValid` to an end with some answers `rs`, and the module's
lowered MIR shows the same observable under every oracle the environment flag allows and that
answers each `CALL` by its position as `rs`. -/
theorem stageT {code : List SolidCore.Solidity.Byte} {σS : Strategy} (hL : Lawful code σS)
    {fuel mirFuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract} {d : SolidCore.Solidity.Source.State}
    {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s) (hsw : ∀ p ∈ s, p.1 < 2 ^ 256 ∧ p.2 < 2 ^ 256)
    {m : Module} {abi : List Nat} {fns : List TFn} {env : EnvFlags}
    (hchk : checkT fuel mirFuel c.core m abi fns env = true)
    (w : W0) (call : Call) (hv : TValid fns s call) :
    ∃ (rs : List EvmCompiler.Simulation.CallResponse) (obs : Observable),
      Source.runS w σS fuel c call = some obs ∧
      ∀ o : Oracle, SourceAsk env o → TraceAgree o (ansAt rs) → (moduleSem o).run m call = some obs := by
  obtain ⟨f, hf, args, σ, hlen, hargs, hcov, rfl⟩ := hv
  unfold checkT at hchk
  simp only [Bool.and_eq_true] at hchk
  have hnd := hchk.1.2
  have hall := hchk.2
  have hcf := List.all_eq_true.mp hall f hf
  unfold checkTFn at hcf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcf
  obtain ⟨hsel, hcf⟩ := hcf
  cases hfind : c.core.findFunctionBySelector? f.sel with
  | none => simp [hfind] at hcf
  | some fn =>
  simp only [hfind, Bool.and_eq_true, decide_eq_true_eq] at hcf
  obtain ⟨hpl, hcf⟩ := hcf
  cases hT1 : eraseFnT1 (envOf c.core) fuel fn with
  | none => simp [hT1] at hcf
  | some T1 =>
  cases hT2 : symTreeT m f.sel f.n mirFuel env with
  | none => simp [hT1, hT2] at hcf
  | some T2 =>
  simp only [hT1, hT2] at hcf
  rw [← hpl] at hT2
  exact stageT_fn hL hd hsw hnd hsel hfind (eraseFnT1_eraseFnT hT1) hT2 hcf args (by rw [hlen, hpl]) hargs σ
    hcov w

/-- info: 'SolidCore.Refinement.Generic.stageT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageT

/-- **The stage's calls are inhabited**: a check that passes has a call in scope. -/
theorem tValid_inhabited {fuel mirFuel : Nat} {core : Contract} {m : Module} {abi : List Nat}
    {fns : List TFn} {env : EnvFlags} (h : checkT fuel mirFuel core m abi fns env = true)
    (s : List (Nat × Nat)) : ∃ call, TValid fns s call := by
  obtain ⟨hne, -, -, hmap⟩ := checkT_scope h
  cases fns with
  | nil => exact absurd hmap.symm (by simpa using hne)
  | cons f fs =>
    refine ⟨_, f, List.mem_cons_self .., List.replicate f.n 0, s, List.length_replicate .., ?_,
      fun kv hkv => ⟨kv, hkv, rfl⟩, rfl⟩
    intro a ha
    rw [(List.eq_of_mem_replicate ha)]
    decide

/-- info: 'SolidCore.Refinement.Generic.tValid_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tValid_inhabited

/-! ## The stage under a positional callee

When the strategy's call answers agree, at their positions, with the answers `bA` (`tAgree`: flag, data and,
on success, storage), SolidCore's run is the trace tree under the positional callee `bA`, and every oracle
that answers each CALL by its position as `bA` shows the same observable. A run's table gives both: the
strategy that answers from the table, and the oracle of the table (Solar/AssembleTraceTable.lean). -/

theorem stageT_fn_pos {code : List SolidCore.Solidity.Byte} {σS : Strategy} (hL : Lawful code σS)
    {fuel mirFuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract} {d : SolidCore.Solidity.Source.State} {s : List (Nat × Nat)}
    (hd : Wide.DeployedAt fuel c d s) (hsw : ∀ p ∈ s, p.1 < 2 ^ 256 ∧ p.2 < 2 ^ 256)
    (hnd : NoSelfDispatch c = true) {sel : Nat} (hsel : sel < 2 ^ 32) {fn : FunctionDef}
    (hfind : c.core.findFunctionBySelector? sel = some fn) {T1 : TTree}
    (hT1 : eraseFnT (envOf c.core) fuel fn = some T1) {m : Module} {env : EnvFlags} {T2 : TTree}
    (hT2 : symTreeT m sel fn.params.length mirFuel env = some T2) (hag : TTree.agreeP T1 T2 = true)
    (args : List Nat) (hlen : args.length = fn.params.length) (hargs : ∀ a ∈ args, a < 2 ^ 256)
    (σ : List (Nat × Nat)) (hcov : Covers s σ) (w : W0) (bA : Nat → TAns)
    (hbA : ∀ h wo q (resp : EvmCompiler.Simulation.CallResponse), q.kind = .call →
      ansOf σS h (.external wo (.call q)) = some resp →
      tAgree (toTAns resp) (bA (callAnswers h).length))
    (hokA : ∀ (k : Nat) (ρ : Val) (n : Nat), (ρ.resumed n (bA k)).Ok) :
    ∃ obs : Observable,
      Source.runS w σS fuel c { calldata := Abi.calldata sel args, callvalue := 0, storage := σ } = some obs ∧
      ∀ o : Oracle, SourceAsk env o → TraceAgree o bA →
        (moduleSem o).run m { calldata := Abi.calldata sel args, callvalue := 0, storage := σ } = some obs := by
  unfold eraseFnT at hT1
  cases hw : widthsOf fn.params fn.paramAbiCleanups with
  | none => simp [hw] at hT1
  | some ws =>
  simp only [hw] at hT1
  by_cases hret : fn.returns.all wordBinding = true
  · simp only [hret, ↓reduceIte] at hT1
    cases hb : eraseStmtT { envOf c.core with facts := argFacts ws 0 } fuel ⟨true, fn.params.length⟩ fn.body
        (initState fn) with
    | none => simp [hb] at hT1
    | some b =>
    cases ht : b.toTree fn (argFacts ws 0) with
    | none => simp [hb, ht] at hT1
    | some t =>
    simp only [hb, ht, bind, Option.bind, Option.some.injEq] at hT1
    subst hT1
    have hcf := callFacts sel hsel args hargs σ
    rw [hlen] at hcf
    have hargsW : ∀ a ∈ args, a < wordSize := hargs
    by_cases hclean : argsClean ws args = true
    · have hrun := source_runS_pos hL hd hsw hnd hsel hfind hw hret hb ht args hlen hargs hclean σ hcov w bA hbA
      refine ⟨_, hrun, fun o henv hagr => ?_⟩
      have hA : OAnsT o (fun th _ _ => bA th.length) [] ⟨args, slotValue σ, solHash, callerWord⟩ T2 :=
        oAnsT_of_agree hagr hokA T2 [] _
      rw [symTreeT_sound hcf o m (henv.envAsk args _) hT2 _ hA,
        ← (TTree.agreeP_sound _ hag [] _).1, paramGuardsT_eval _ _ [] t hargsW ws 0]
      simp only [List.drop_zero]
      rw [if_pos hclean]
    · have hdec : ABI.decodeFunctionArgs? fn (Dirty.argBytes args) = .error .empty := by
        have := decode_args hw args hlen hargs
        rw [if_neg hclean] at this
        exact this
      refine ⟨_, runS_rejected w σS hd hsel hfind args hargs hdec σ, fun o henv hagr => ?_⟩
      have hA : OAnsT o (fun th _ _ => bA th.length) [] ⟨args, slotValue σ, solHash, callerWord⟩ T2 :=
        oAnsT_of_agree hagr hokA T2 [] _
      rw [symTreeT_sound hcf o m (henv.envAsk args _) hT2 _ hA,
        ← (TTree.agreeP_sound _ hag [] _).1, paramGuardsT_eval _ _ [] t hargsW ws 0]
      simp only [List.drop_zero]
      rw [if_neg hclean]
      rfl
  · simp [hret] at hT1


theorem stageT_pos {code : List SolidCore.Solidity.Byte} {σS : Strategy} (hL : Lawful code σS)
    {fuel mirFuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract} {d : SolidCore.Solidity.Source.State}
    {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s) (hsw : ∀ p ∈ s, p.1 < 2 ^ 256 ∧ p.2 < 2 ^ 256)
    {m : Module} {abi : List Nat} {fns : List TFn} {env : EnvFlags}
    (hchk : checkT fuel mirFuel c.core m abi fns env = true)
    (w : W0) (call : Call) (hv : TValid fns s call) (bA : Nat → TAns)
    (hbA : ∀ h wo q (resp : EvmCompiler.Simulation.CallResponse), q.kind = .call →
      ansOf σS h (.external wo (.call q)) = some resp →
      tAgree (toTAns resp) (bA (callAnswers h).length))
    (hokA : ∀ (k : Nat) (ρ : Val) (n : Nat), (ρ.resumed n (bA k)).Ok) :
    ∃ obs : Observable, Source.runS w σS fuel c call = some obs ∧
      ∀ o : Oracle, SourceAsk env o → TraceAgree o bA → (moduleSem o).run m call = some obs := by
  obtain ⟨f, hf, args, σ, hlen, hargs, hcov, rfl⟩ := hv
  unfold checkT at hchk
  simp only [Bool.and_eq_true] at hchk
  have hnd := hchk.1.2
  have hall := hchk.2
  have hcf := List.all_eq_true.mp hall f hf
  unfold checkTFn at hcf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcf
  obtain ⟨hsel, hcf⟩ := hcf
  cases hfind : c.core.findFunctionBySelector? f.sel with
  | none => simp [hfind] at hcf
  | some fn =>
  simp only [hfind, Bool.and_eq_true, decide_eq_true_eq] at hcf
  obtain ⟨hpl, hcf⟩ := hcf
  cases hT1 : eraseFnT1 (envOf c.core) fuel fn with
  | none => simp [hT1] at hcf
  | some T1 =>
  cases hT2 : symTreeT m f.sel f.n mirFuel env with
  | none => simp [hT1, hT2] at hcf
  | some T2 =>
  simp only [hT1, hT2] at hcf
  rw [← hpl] at hT2
  exact stageT_fn_pos hL hd hsw hnd hsel hfind (eraseFnT1_eraseFnT hT1) hT2 hcf args (by rw [hlen, hpl]) hargs σ
    hcov w bA hbA hokA


/-- info: 'SolidCore.Refinement.Generic.stageT_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageT_pos

end SolidCore.Refinement.Generic
