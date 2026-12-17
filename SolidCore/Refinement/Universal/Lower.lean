import Verify.Generic.Unroll
import Verify.LoopSource.Equiv.CtorBridge
import SolidCore.Refinement.Universal.Agree

/-!
# One lowering proof over all calls and initial storage

Run the independent source dispatcher at a symbolic address. Erase a straight-line
body or unroll it, and prove the same relation to lowered MIR for both. No example
constructor or fixed caller chooses the scope. In particular a comparison may use the
caller's 160-bit range, but not the value of a test account.
-/

namespace SolidCore.Refinement.Universal
open EthLib.Base SolarTV SolarTV.Machine SolarTV.MIR.Lowered
open SolidCore.Solidity SolidCore.Solidity.Source SolidCore.Refinement
open SolidCore.Refinement.Abi SolidCore.Refinement.Generic

/-- Eliminate a write only if a read through the *whole older store* gives its
value. A store restoring a slot after a different write must not disappear. -/
def pruneWrites : Writes → Writes
  | [] => []
  | (k, e) :: rest =>
    if Writes.read rest k = e then pruneWrites rest else (k, e) :: pruneWrites rest

theorem store_pruneWrites {ρ : Val} (h : ρ.Ok) (ws : Writes) :
    Writes.store ρ (pruneWrites ws) = Writes.store ρ ws := by
  induction ws with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, e⟩ := p
    unfold pruneWrites
    split
    · rename_i he
      subst e
      rw [ih]
      funext n
      rw [Writes.store, Writes.eval_read h]
      split
      · rename_i hk
        rw [hk, Writes.store_mod ρ h]
      · rfl
    · funext n
      simp only [Writes.store, ih]

def simplifyStore : Tree → Tree
  | .halt true out writes logs => .halt true out (pruneWrites writes) logs
  | .halt false out _ _ => .halt false out [] []
  | .ite test a b => .ite test (simplifyStore a) (simplifyStore b)

theorem simplifyStore_eval {ρ : Val} (h : ρ.Ok) (t : Tree) : (simplifyStore t).eval ρ = t.eval ρ := by
  induction t with
  | halt ok out ws ls => cases ok <;> simp [simplifyStore, Tree.eval, store_pruneWrites h]
  | ite c t e ht he => simp only [simplifyStore, Tree.eval, ht, he]

def onCaller (t : Tree) : Tree := simplifyStore (t.canonArithComm.simp [callerFact])

theorem eval_onCaller {ρ : Val} (h : ρ.Ok) (ha : ρ.caller < 2 ^ 160) (t : Tree) :
    (onCaller t).eval ρ = t.eval ρ := by
  have facts : Facts.Hold ρ [callerFact] := by
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact callerFact_eval ρ ha
  rw [onCaller, simplifyStore_eval h, Tree.eval_simp facts, Tree.eval_canonArithComm]

/-- Use the cheap spelling first. Algebra, branch reordering, the caller bound and
read-after-write reasoning are all sufficient tests, never assumptions. -/
def compareCalls (a b : Tree) : Bool :=
  Tree.agreeAC a b || agreeComm a b || agreeComm (onCaller a) (onCaller b)

theorem compareCalls_sound {ρ : Val} (h : ρ.Ok) (ha : ρ.caller < 2 ^ 160)
    {a b : Tree} (ok : compareCalls a b = true) : a.eval ρ = b.eval ρ := by
  simp only [compareCalls, Bool.or_eq_true] at ok
  rcases ok with (ok | ok) | ok
  · exact Tree.eval_of_agreeAC ok ρ
  · exact eval_of_agreeComm ok ρ
  · rw [← eval_onCaller h ha a, ← eval_onCaller h ha b, eval_of_agreeComm ok]

/-- Start every function with exactly the same symbolic caller on the source and
compiler sides. The fact that it fits in 160 bits is discharged for every caller. -/
def eraseEntry (E : EraseEnv) (fuel : Nat) (fn : FunctionDef) : Option Tree := do
  let ws ← widthsOfT fn.params fn.paramAbiCleanups
  guard (fn.returns.all retBinding && tagsOk fn)
  let K := callerFact :: argFacts ws 0
  let env := { E with facts := K }
  let b ← eraseStmt env fuel fn.body (initFrom fn) <|> Loop.eraseLoopCall env fuel fn.body (initFrom fn)
  let t ← brTreeR fn K b
  return paramGuards ws 0 t

def lowerCore (fuel blocks : Nat) (core : Contract) (m : Module)
    (f : Fn) : Bool :=
  decide (f.sel < 2 ^ 32) &&
    match core.findFunctionBySelector? f.sel with
    | none => false
    | some fn =>
      decide (fn.params.length = f.params.length) &&
        match eraseEntry (envOf core) fuel fn, symTree m f.sel f.params.length blocks .allSym with
        | some a, some b => compareCalls a b
        | _, _ => false

def lowerFn (fuel blocks : Nat) (c : TypeCheck.CheckedContract) (m : Module) (f : Fn) : Bool :=
  lowerCore fuel blocks c.core m f

/-- The actual ABI dispatcher, from the account supplied at the call site. -/
def dispatch (fromAddr fuel : Nat) (c : TypeCheck.CheckedContract) (s : Source.State) (call : Call) :
    Option Observable :=
  (ABI.Contract.callCalldataAtFromWithContext? fuel c.core
    { c.core.context with sender := callerAddress, self := selfAddress, value := call.callvalue }
    s selfAddress fromAddr call.callvalue (call.calldata.data.toList.map (·.toNat))).map
      (Source.observe call)

structure Initial (s : Source.State) (σ : List (Nat × Nat)) : Prop where
  store : ∀ k, (s.storage[k % 2 ^ 256]?).getD 0 = slotValue σ k
  events : s.events = []

/-- Both forms of erasure must discharge the identical execution obligation. -/
def Erased (fuel : Nat) (c : TypeCheck.CheckedContract) (fn : FunctionDef) (t : Tree) : Prop :=
  ∃ ws b out, widthsOfT fn.params fn.paramAbiCleanups = some ws ∧
    fn.returns.all retBinding = true ∧ tagsOk fn = true ∧
    (∀ ctx, Loop.StmtRuns { envOf c.core with facts := callerFact :: argFacts ws 0 }
      fuel ctx fn.body (initFrom fn) b) ∧
    brTreeR fn (callerFact :: argFacts ws 0) b = some out ∧ t = paramGuards ws 0 out

variable {c : TypeCheck.CheckedContract} {fuel blocks sel : Nat} {fn : FunctionDef}
  {s : Source.State} {σ : List (Nat × Nat)} {t : Tree} {a : Nat} {o : Oracle}

theorem erased_of (h : eraseEntry (envOf c.core) fuel fn = some t) : Erased fuel c fn t := by
  unfold eraseEntry at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    pure, guard, Bool.and_eq_true] at h
  obtain ⟨ws, hw, _, g, b, hb, out, ht, rfl⟩ := h
  split at g <;> try contradiction
  rename_i hg
  refine ⟨ws, b, out, hw, hg.1, hg.2, ?_, ht, rfl⟩
  intro ctx
  let E := { envOf c.core with facts := callerFact :: argFacts ws 0 }
  change (eraseStmt E fuel fn.body (initFrom fn) <|>
    Loop.eraseLoopCall E fuel fn.body (initFrom fn)) = some b at hb
  cases hd : eraseStmt E fuel fn.body (initFrom fn) with
  | none =>
    rw [hd] at hb
    exact Loop.runs_eraseLoopCall _ ctx fuel fn.body _ b hb
  | some b' =>
    rw [hd] at hb
    change some b' = some b at hb
    cases hb
    exact fun ρ rt rel => eval_stmt ρ E ctx fuel fn.body _ _ hd rt rel

theorem dispatch_zero (hlt : a < 2 ^ 160) (hs : Initial s σ) (hsel : sel < 2 ^ 32)
    (hf : c.core.findFunctionBySelector? sel = some fn) (he : Erased fuel c fn t)
    (args : List Nat) (hlen : args.length = fn.params.length) (ha : ∀ a ∈ args, a < 2 ^ 256) :
    dispatch a fuel c s { calldata := Abi.calldata sel args, callvalue := 0, storage := σ } =
      some (t.eval ⟨args, slotValue σ, solHash, a⟩).obs := by
  obtain ⟨ws, b, out, hw, hret, htags, hb, ht, rfl⟩ := he
  rw [paramGuards_eval ⟨args, slotValue σ, solHash, a⟩ out ha ws 0, List.drop_zero]
  have hdec := decode_argsT hw args hlen ha
  unfold dispatch
  simp only [Dirty.bytes_calldata]
  by_cases clean : argsClean ws args = true
  · rw [ite_eq_left clean]
    rw [ite_eq_left clean] at hdec
    exact (abi_cleanR hsel hf hw hret fuel _ rfl a hs.store hs.events .caller
      hlen ha ((argFacts_hold ⟨args, slotValue σ, solHash, a⟩ ha ws 0 (by simpa using clean)).cons
        (callerFact_eval ⟨args, slotValue σ, solHash, a⟩ hlt)) rfl htags hdec ht
      (fun rt hrel => hb _ _ rt hrel) _ rfl).2
  · rw [ite_eq_right clean]
    rw [ite_eq_right clean] at hdec
    simp only [ABI.Contract.callCalldataAtFromWithContext?, Dirty.readSelector_calldata _ hsel, hf]
    rw [show ((natToBytes 4 sel).map (·.toNat) ++ Dirty.argBytes args).drop ABI.selectorBytes =
      Dirty.argBytes args by simp [ABI.selectorBytes, natToBytes_length], hdec]
    simp only [ABI.Contract.revertedCall?, ABI.Contract.encodeRevertData?, bind, Option.bind,
      Option.map_some, Source.observe]
    simp
    rfl

/-- The unpaid body need not have a symbolic closed form to justify
the dispatcher's refusal of a nonzero value. -/
theorem dispatch_paid_of_widths {ws : List Nat} (hsel : sel < 2 ^ 32)
    (hf : c.core.findFunctionBySelector? sel = some fn)
    (hw : widthsOfT fn.params fn.paramAbiCleanups = some ws)
    (hp : fn.payable = false) (args : List Nat) (hlen : args.length = fn.params.length)
    (ha : ∀ a ∈ args, a < 2 ^ 256) {v : Nat} (hv0 : v ≠ 0) (hv : v < 2 ^ 256) :
    dispatch a fuel c s { calldata := Abi.calldata sel args, callvalue := v, storage := σ } =
      some (rejected σ) := by
  have hvm : v % SolidCore.Solidity.Shared.wordModulus = v := Nat.mod_eq_of_lt hv
  have hacc : fn.acceptsValue v = false := by
    simp [FunctionDef.acceptsValue, hp, wordEq, SolidCore.Solidity.Shared.norm, hvm, hv0]
  simp only [dispatch, ABI.Contract.callCalldataAtFromWithContext?, Dirty.bytes_calldata,
    Dirty.readSelector_calldata _ hsel, hf]
  rw [show ((natToBytes 4 sel).map (·.toNat) ++ Dirty.argBytes args).drop ABI.selectorBytes =
    Dirty.argBytes args by simp [ABI.selectorBytes, natToBytes_length], decode_argsT hw args hlen ha]
  by_cases clean : argsClean ws args = true <;> simp only [clean, hacc, Bool.false_eq_true, ↓reduceIte, ABI.Contract.rejectedValueCall?,
    ABI.Contract.revertedEmptyCall?, ABI.Contract.revertedCall?, ABI.Contract.encodeRevertData?,
    bind, Option.bind, Option.map_some, Source.observe, rejected]

theorem dispatch_paid (hsel : sel < 2 ^ 32)
    (hf : c.core.findFunctionBySelector? sel = some fn) (he : Erased fuel c fn t)
    (hp : fn.payable = false) (args : List Nat) (hlen : args.length = fn.params.length)
    (ha : ∀ a ∈ args, a < 2 ^ 256) {v : Nat} (hv0 : v ≠ 0) (hv : v < 2 ^ 256) :
    dispatch a fuel c s { calldata := Abi.calldata sel args, callvalue := v, storage := σ } =
      some (rejected σ) := by
  obtain ⟨ws, _, _, hw, _⟩ := he
  exact dispatch_paid_of_widths hsel hf hw hp args hlen ha hv0 hv

variable {m : Module} {f : Fn} {fns : List Fn}

/-- The semantic obligations common to every source validator. -/
theorem lowered (hl : lowerFn fuel blocks c m f = true) :
    f.sel < 2 ^ 32 ∧ ∃ fn t1 t2, c.core.findFunctionBySelector? f.sel = some fn ∧
      fn.params.length = f.params.length ∧ Erased fuel c fn t1 ∧
      symTree m f.sel f.params.length blocks .allSym = some t2 ∧ compareCalls t1 t2 = true := by
  unfold lowerFn lowerCore at hl
  cases hf : c.core.findFunctionBySelector? f.sel with
  | none => simp [hf] at hl
  | some fn =>
    cases ha : eraseEntry (envOf c.core) fuel fn with
    | none => simp [hf, ha] at hl
    | some a =>
      cases hb : symTree m f.sel f.params.length blocks .allSym with
      | none => simp [hf, ha, hb] at hl
      | some b =>
        simp only [hf, ha, hb, Bool.and_eq_true, decide_eq_true_eq] at hl
        exact ⟨hl.1, fn, a, b, rfl, hl.2.1, erased_of ha, rfl, hl.2.2⟩

theorem dispatch_agree (hlt : a < 2 ^ 160) (ho : FromOk a o)
    (hl : fns.all (lowerFn fuel blocks c m) = true)
    (hv : checkValue blocks c.core m fns .allSym = true)
    {call : Call} (hc : Shapes.genericValid fns [] call) (hs : Initial s call.storage) :
    ∃ obs, dispatch a fuel c s call = some obs ∧ (moduleSem o).run m call = some obs := by
  obtain ⟨σ, v, _, hvlt, f, hf, args, hlen, ha, rfl⟩ := hc
  obtain ⟨hsel, fn, src, mir, hfnd, n, he, hm, same⟩ :=
    lowered (List.all_eq_true.mp hl f hf)
  have heo := ho.envAsk hlt args (slotValue σ)
  have hn := hlen.trans n.symm
  by_cases hv0 : v = 0
  · subst v
    refine ⟨_, dispatch_zero hlt hs hsel hfnd he args hn ha, ?_⟩
    rw [← hlen] at hm
    rw [symTree_sound (callFactsFrom f.sel hsel args ha σ a) o m heo hm,
      ← compareCalls_sound (ρ := ⟨args, slotValue σ, solHash, a⟩) (slotValue_store σ) hlt same]
  · obtain ⟨hp, t, ht, hr⟩ := checkValue_mem hv hf hfnd
    refine ⟨_, dispatch_paid (a := a) (σ := σ) (s := s) hsel hfnd he hp args hn ha hv0 hvlt, ?_⟩
    rw [← hlen] at ht
    rw [symTreeValue_sound (callFactsFromValue f.sel hsel args ha σ a hv0 hvlt)
      o m heo ht, Tree.eval_revertsEmpty _ _ hr]
    rfl

/-- Runtime agreement does not depend on the existence of a no-argument deployment. -/
theorem runtime_agree (hlt : a < 2 ^ 160) (ho : FromOk a o)
    (hl : fns.all (lowerFn fuel blocks c m) = true)
    (hv : checkValue blocks c.core m fns .allSym = true) :
    Final.Agree (Loop.solidCoreRuntimeFrom a fuel) (mirSem o) c m
      (Shapes.genericValid fns []) := by
  intro call hc
  exact dispatch_agree hlt ho hl hv hc
    (s := { Source.State.empty with
      storage :=
        call.storage.foldl
          (fun acc kv => StorageMap.insertLoop acc kv.1 kv.2) Source.State.empty.storage })
    ⟨Loop.getD_storage_empty _, rfl⟩

/-- When arguments yield a log-free deployment, the same proof covers the runtime
for that instance, starting from any storage that overwrites all its nonzero slots. -/
theorem deployed_agree (hlt : a < 2 ^ 160) (ho : FromOk a o)
    (hl : fns.all (lowerFn fuel blocks c m) = true)
    (hv : checkValue blocks c.core m fns .allSym = true) {ws : List Nat} {d : Source.State}
    (hd : Loop.LoadDeployed fuel c ws d) :
    Final.Agree (solidCoreFromArgs a fuel ws) (mirSem o) c m
      (fun call => Shapes.genericValid fns [] call ∧ Loop.CoversLoad d call.storage) := by
  rintro call ⟨hc, cov⟩
  obtain ⟨vs, cons⟩ := hd.cons
  obtain ⟨obs, ran, first⟩ := dispatch_agree hlt ho hl hv hc
    (s := { d with
      storage :=
        call.storage.foldl
          (fun acc kv => StorageMap.insertLoop acc kv.1 kv.2) d.storage })
    ⟨Loop.getD_load_cover cov, hd.events⟩
  refine ⟨obs, ?_, first⟩
  change Source.runFromArgs a _ _ _ _ = _
  simp only [Source.runFromArgs, Source.resultFromArgs?, cons]
  exact ran

/-- The same selectors operate on arbitrary storage and after any successful deployment
satisfying the load cover. This follows via the first MIR, without comparing stores
syntactically or requiring a proof about how the arguments were found. -/
theorem runtime_deployed (hlt : a < 2 ^ 160) (ho : FromOk a o)
    (hl : fns.all (lowerFn fuel blocks c m) = true)
    (hv : checkValue blocks c.core m fns .allSym = true)
    {call : Call} (hc : Shapes.genericValid fns [] call)
    {ws : List Nat} {d : Source.State} (hd : Loop.LoadDeployed fuel c ws d)
    (cov : Loop.CoversLoad d call.storage) :
    (solidCoreFromArgs a fuel ws).run c call =
      (Loop.solidCoreRuntimeFrom a fuel).run c call := by
  obtain ⟨_, hs, hm⟩ := deployed_agree hlt ho hl hv hd call ⟨hc, cov⟩
  obtain ⟨_, hr, hm'⟩ := runtime_agree hlt ho hl hv call hc
  exact hs.trans (hm.symm.trans (hm'.trans hr.symm))

/-- info: 'SolidCore.Refinement.Universal.runtime_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runtime_agree

/-- info: 'SolidCore.Refinement.Universal.runtime_deployed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runtime_deployed

end SolidCore.Refinement.Universal
