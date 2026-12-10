import SolidCore.Refinement.Generic.Value

/-!
# Clean sub-word slots in the generic source stage

A field at byte 0 of fewer than 32 bytes alone in its slot (OpenZeppelin's `Ownable._owner`)
holds a slot whose high bits SolidCore, like solc, keeps on every write
(`or (and old (clearMask 0 n)) v`), while solar writes the field's word to the whole slot. The
two agree on every storage whose lone slots have clean high bits, not on every storage, so the
generic check refuses them (the trees differ). This file gives the erasure that clean storage:

* `loneFacts lone`: for each lone slot `(k, b)` (slot, field bits, as `loneSubword` lists them),
  the fact that the slot's initial word `init k` is at most `2 ^ b - 1`. In the erasure's facts
  it lets `writeFieldK` (SourceStmt.lean) write the field's masked word alone. A lone slot the
  facts do not name keeps `writeField`, so the check still refuses it.
* `eraseFnLone` and `eraseFnSymLone`: `eraseFn` and `eraseFnSym` with those facts first;
  with `lone = []` they are `eraseFn` and `eraseFnSym` (`eraseFnLone_nil`, `eraseFnSymLone_nil`).
* `checkLone` and `checkSymLone`: `check` and `checkSym` over those erasures, and, for each
  function, `Tree.keepsLone`: every successful leaf of the source tree writes each lone slot a
  word its bound fits, and writes only literal slots and mapping slots (`hash`).
* `stageAtLone` and `stageFromLone`: the generic stages from any storage whose lone slots are
  clean (`∀ p ∈ lone, slotValue σ p.1 < 2 ^ p.2`).
* `source_run_lone_clean` and `source_run_from_lone_clean`, and at the level of the checks
  `stepLone` and `stepFromLone`: **every SolidCore run of a checked function from clean storage
  leaves every lone slot clean**, given that the mapping slots the call writes are not lone
  slots (`HashAvoid`, which a keccak separation premise over the call's preimages gives, since
  lone slots are below `2 ^ 128`; a tree that writes no mapping slot needs nothing,
  `HashAvoid.of_noHash`, and a contract whose functions write none, `callsAvoid_of_noHash`).
* At every value (`LoneScopeValue`, with `checkValue`): `stageAtLoneValueWith`,
  `stageFromLoneValue`, `stepLoneValue` and `stepFromLoneValue`; a call with a value reverts and
  keeps the storage, so the steps need no success.
-/

namespace SolidCore.Refinement.Generic

open EthLib.Base EthLib.Execution EthLib.Execution.Evm
open SolarTV SolarTV.Machine SolarTV.MIR.Lowered SolidCore.Solidity SolidCore.Solidity.Source
open SolidCore.Refinement SolidCore.Refinement.Abi SolidCore.Refinement.Evm

/-! ## The facts of clean lone slots -/

/-- The fact that the lone slot `p.1` of `p.2` bits holds at most `2 ^ p.2 - 1` at the call's start. -/
def loneFact (p : Nat × Nat) : WExpr × Bool := (.bin .gt (.init p.1) (.lit (2 ^ p.2 - 1)), false)

/-- The facts of the lone slots below 256 bits (a slot of 256 bits or more is clean anyway). -/
def loneFacts (lone : List (Nat × Nat)) : Facts := (lone.filter fun p => p.2 < 256).map loneFact

theorem Facts.Hold.append {ρ : Val} {K L : Facts} (hK : K.Hold ρ) (hL : L.Hold ρ) :
    (K ++ L).Hold ρ := fun p hp => (List.mem_append.mp hp).elim (hK p) (hL p)

/-- On a storage whose lone slots are clean, their facts hold. -/
theorem loneFacts_hold (ρ : Val) {lone : List (Nat × Nat)} (h : ∀ p ∈ lone, ρ.store p.1 < 2 ^ p.2) :
    (loneFacts lone).Hold ρ := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  obtain ⟨hpl, hp2⟩ := List.mem_filter.mp hp
  have hp2 : p.2 < 256 := by simpa using hp2
  have hs := h p hpl
  have hw : 2 ^ p.2 - 1 < wordSize := by
    have := Nat.pow_lt_pow_right (show 1 < 2 by decide) hp2
    simp only [wordSize]; omega
  have hle : ρ.store p.1 % wordSize ≤ 2 ^ p.2 - 1 := by
    have := Nat.mod_le (ρ.store p.1) wordSize
    omega
  simp only [loneFact, WExpr.eval, BinOp.eval, Nat.mod_eq_of_lt hw, iff_true]
  rw [if_neg (by omega)]
  rfl

/-- No lone slots, no facts. -/
theorem loneFacts_nil : loneFacts [] = [] := rfl

/-! ## The erasures -/

/-- `eraseFn` knowing that the lone slots are clean at the call's start. -/
def eraseFnLone (lone : List (Nat × Nat)) (E : EraseEnv) (fuel : Nat) (fn : FunctionDef) :
    Option Tree :=
  match widthsOfT fn.params fn.paramAbiCleanups with
  | none => none
  | some ws =>
    if fn.returns.all retBinding && tagsOk fn then do
      let b ← eraseStmt { E with facts := loneFacts lone ++ argFacts ws 0 } fuel fn.body
        (initState fn)
      let t ← brTreeR fn (loneFacts lone ++ argFacts ws 0) b
      some (paramGuards ws 0 t)
    else none

theorem eraseFnLone_nil : eraseFnLone [] = eraseFn := rfl

/-- `eraseFnSym` knowing that the lone slots are clean at the call's start. -/
def eraseFnSymLone (lone : List (Nat × Nat)) (E : EraseEnv) (fuel : Nat) (fn : FunctionDef) :
    Option Tree :=
  match widthsOfT fn.params fn.paramAbiCleanups with
  | none => none
  | some ws =>
    if fn.returns.all retBinding && tagsOk fn then do
      let b ← eraseStmt { E with facts := loneFacts lone ++ callerFact :: argFacts ws 0 } fuel
        fn.body (initFrom fn)
      let t ← brTreeR fn (loneFacts lone ++ callerFact :: argFacts ws 0) b
      some (paramGuards ws 0 t)
    else none

theorem eraseFnSymLone_nil : eraseFnSymLone [] = eraseFnSym := rfl

/-! ## SolidCore's run as the erased tree, from clean storage -/

theorem source_run_lone {lone : List (Nat × Nat)} {fuel : Nat} {c : TypeCheck.CheckedContract}
    {d : Source.State} {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s)
    {σ : List (Nat × Nat)} (hcov : Covers s σ) (hlone : ∀ p ∈ lone, slotValue σ p.1 < 2 ^ p.2)
    {sel : Nat} (hsel : sel < 2 ^ 32) {fn : FunctionDef}
    (hfind : c.core.findFunctionBySelector? sel = some fn) {T : Tree}
    (hT : eraseFnLone lone (envOf c.core) fuel fn = some T) (args : List Nat)
    (hlen : args.length = fn.params.length) (hargs : ∀ a ∈ args, a < 2 ^ 256) :
    Source.run fuel c { calldata := Abi.calldata sel args, callvalue := 0, storage := σ } =
      some (T.eval ⟨args, slotValue σ, solHash, callerWord⟩).obs := by
  unfold eraseFnLone at hT
  split at hT
  · simp at hT
  rename_i ws hw
  split at hT
  case isFalse => simp at hT
  rename_i hret'
  obtain ⟨hret, htags⟩ := Bool.and_eq_true _ _ ▸ hret'
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hT
  obtain ⟨b, hb, t, ht, rfl⟩ := hT
  rw [paramGuards_eval ⟨args, slotValue σ, solHash, callerWord⟩ t hargs ws 0, List.drop_zero]
  have hdec := decode_argsT hw args hlen hargs
  by_cases hclean : argsClean ws args = true
  · rw [if_pos hclean]
    rw [if_pos hclean] at hdec
    rw [Wide.callAt_of_args sel args hargs σ, Wide.run_eq_at hd, Wide.map_ofNat_toNat args hargs]
    exact (abi_cleanR hsel hfind hw hret fuel _ rfl callerAddress
      (st0 := { d with storage := σ.foldl (fun acc kv => acc.insertLoop kv.1 kv.2) d.storage })
      (getD_storage_cover hd hcov) hd.events
      (.lit callerWord) hlen hargs
      ((loneFacts_hold _ hlone).append (argFacts_hold _ hargs ws 0 (by simpa using hclean))) rfl
      htags hdec ht (fun rt hrel => eval_stmt _ _ _ fuel fn.body _ b hb rt hrel) _ rfl).2
  · rw [if_neg hclean]
    rw [if_neg hclean] at hdec
    rw [run_rejected hd hsel hfind args hdec σ]
    rfl

theorem source_run_from_lone {lone : List (Nat × Nat)} (a : Nat) (ha : a < 2 ^ 160) {fuel : Nat}
    {c : TypeCheck.CheckedContract} {d : Source.State} {s : List (Nat × Nat)}
    (hd : Wide.DeployedAt fuel c d s) {σ : List (Nat × Nat)} (hcov : Covers s σ)
    (hlone : ∀ p ∈ lone, slotValue σ p.1 < 2 ^ p.2) {sel : Nat} (hsel : sel < 2 ^ 32)
    {fn : FunctionDef} (hfind : c.core.findFunctionBySelector? sel = some fn) {T : Tree}
    (hT : eraseFnSymLone lone (envOf c.core) fuel fn = some T) (args : List Nat)
    (hlen : args.length = fn.params.length) (hargs : ∀ a ∈ args, a < 2 ^ 256) :
    Source.runFrom a fuel c { calldata := Abi.calldata sel args, callvalue := 0, storage := σ } =
      some (T.eval ⟨args, slotValue σ, solHash, a⟩).obs := by
  unfold eraseFnSymLone at hT
  split at hT
  · simp at hT
  rename_i ws hw
  split at hT
  case isFalse => simp at hT
  rename_i hret'
  obtain ⟨hret, htags⟩ := Bool.and_eq_true _ _ ▸ hret'
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hT
  obtain ⟨b, hb, t, ht, rfl⟩ := hT
  rw [paramGuards_eval ⟨args, slotValue σ, solHash, a⟩ t hargs ws 0, List.drop_zero]
  have hdec := decode_argsT hw args hlen hargs
  by_cases hclean : argsClean ws args = true
  · rw [if_pos hclean]
    rw [if_pos hclean] at hdec
    rw [Wide.callAt_of_args sel args hargs σ, run_eq_at_from a hd, Wide.map_ofNat_toNat args hargs]
    exact And.right (abi_cleanR hsel hfind hw hret fuel _ rfl a (getD_storage_cover hd hcov)
      (by exact hd.events) .caller hlen hargs
      ((loneFacts_hold ⟨args, slotValue σ, solHash, a⟩ hlone).append
        ((argFacts_hold ⟨args, slotValue σ, solHash, a⟩ hargs ws 0 (by simpa using hclean)).cons
          (callerFact_eval ⟨args, slotValue σ, solHash, a⟩ ha))) rfl htags hdec ht
      (fun rt hrel => eval_stmt _ _ _ fuel fn.body _ b hb rt hrel) _ rfl)
  · rw [if_neg hclean]
    rw [if_neg hclean] at hdec
    rw [run_rejected_from a hd hsel hfind args hdec σ]
    rfl

/-! ## Which writes keep the lone slots clean -/

/-- Whether the write `q` keeps the lone slot `p` clean: a literal slot that is not `p.1`, a literal
slot `p.1` written a word the facts `K` bound below `2 ^ p.2`, or a mapping slot (`HashAvoid`
excludes `p.1`). Any other slot word is refused. -/
def slotKeeps (K : Facts) (p : Nat × Nat) (q : WExpr × WExpr) : Bool :=
  match q.1 with
  | .lit n => decide (n % wordSize ≠ p.1 % wordSize) || decide (bound K q.2 < 2 ^ p.2)
  | .hash _ _ => true
  | _ => false

/-- Whether every successful leaf of the tree keeps every lone slot clean. -/
def Tree.keepsLone (lone : List (Nat × Nat)) (K : Facts) : Tree → Bool
  | .halt ok _ ws _ => !ok || ws.all fun q => lone.all fun p => slotKeeps K p q
  | .ite _ t e => t.keepsLone lone K && e.keepsLone lone K

/-- The slot words the successful leaves of the tree write. -/
def Tree.writeSlots : Tree → List WExpr
  | .halt ok _ ws _ => if ok then ws.map (·.1) else []
  | .ite _ t e => t.writeSlots ++ e.writeSlots

/-- **The call's mapping slots are not lone slots**: no mapping slot a successful leaf of `T` writes
is, on the call `ρ`, a lone slot. A keccak separation premise over the call's preimages gives it
(their images are at least `2 ^ 128`, lone slots are below). -/
def HashAvoid (lone : List (Nat × Nat)) (T : Tree) (ρ : Val) : Prop :=
  ∀ a b, WExpr.hash a b ∈ T.writeSlots → ∀ p ∈ lone, (WExpr.hash a b).eval ρ ≠ p.1 % wordSize

/-- Whether the successful leaves of the tree write no mapping slot. -/
def Tree.noHashWrites (T : Tree) : Bool := T.writeSlots.all fun s => match s with
  | .hash _ _ => false
  | _ => true

/-- A tree that writes no mapping slot avoids the lone slots on every call. -/
theorem HashAvoid.of_noHash {lone : List (Nat × Nat)} {T : Tree} (h : T.noHashWrites = true)
    (ρ : Val) : HashAvoid lone T ρ := by
  intro a b hm
  have := List.all_eq_true.mp h _ hm
  simp at this

theorem Writes.store_keeps {ρ : Val} {K : Facts} (hK : K.Hold ρ) {p : Nat × Nat} :
    ∀ ws : Writes, (∀ q ∈ ws, slotKeeps K p q = true) →
      (∀ a b, WExpr.hash a b ∈ ws.map (·.1) → (WExpr.hash a b).eval ρ ≠ p.1 % wordSize) →
      ρ.store p.1 < 2 ^ p.2 → Writes.store ρ ws p.1 < 2 ^ p.2
  | [], _, _, h0 => h0
  | (k, e) :: rest, hk, hh, h0 => by
    simp only [Writes.store]
    have ih := Writes.store_keeps hK rest (fun q hq => hk q (List.mem_cons_of_mem _ hq))
      (fun a b hm => hh a b (List.mem_cons_of_mem _ hm)) h0
    split
    · rename_i he
      have hq := hk (k, e) List.mem_cons_self
      unfold slotKeeps at hq
      cases k
      case lit n =>
        simp only [WExpr.eval] at he
        simp only [he, ne_eq, not_true_eq_false, decide_false, Bool.false_or,
          decide_eq_true_eq] at hq
        exact Nat.lt_of_le_of_lt (bound_sound hK e) hq
      case hash a b => exact absurd he (hh a b List.mem_cons_self)
      all_goals simp at hq
    · exact ih

/-- **A tree that keeps the lone slots clean leaves them clean** on a call whose lone slots are
clean, whose facts hold and whose mapping slots avoid the lone slots. -/
theorem Tree.keepsLone_store {ρ : Val} {K : Facts} (hK : K.Hold ρ) {lone : List (Nat × Nat)}
    (hclean : ∀ p ∈ lone, ρ.store p.1 < 2 ^ p.2) :
    ∀ T : Tree, T.keepsLone lone K = true → HashAvoid lone T ρ →
      ∀ p ∈ lone, (T.eval ρ).store p.1 < 2 ^ p.2
  | .halt ok out ws ls, hT, hav, p, hp => by
    simp only [Tree.eval]
    cases ok
    · exact hclean p hp
    · simp only [Tree.keepsLone, Bool.not_true, Bool.false_or, List.all_eq_true] at hT
      simp only [↓reduceIte]
      refine Writes.store_keeps hK ws (fun q hq => hT q hq p hp) ?_ (hclean p hp)
      intro a b hm
      exact hav a b (by simpa [Tree.writeSlots] using hm) p hp
  | .ite c t e, hT, hav, p, hp => by
    simp only [Tree.keepsLone, Bool.and_eq_true] at hT
    simp only [Tree.eval]
    split
    · exact Tree.keepsLone_store hK hclean e hT.2
        (fun a b hm => hav a b (by simp [Tree.writeSlots, hm])) p hp
    · exact Tree.keepsLone_store hK hclean t hT.1
        (fun a b hm => hav a b (by simp [Tree.writeSlots, hm])) p hp

/-! ## Preservation: SolidCore's run keeps the lone slots clean -/

/-- **SolidCore's run of a function the clean erasure accepts, from storage whose lone slots are
clean, leaves them clean** (with the fixed caller), when its tree keeps them (`Tree.keepsLone`)
and the call's mapping slots avoid them (`HashAvoid`). -/
theorem source_run_lone_clean {lone : List (Nat × Nat)} {fuel : Nat}
    {c : TypeCheck.CheckedContract} {d : Source.State} {s : List (Nat × Nat)}
    (hd : Wide.DeployedAt fuel c d s) {σ : List (Nat × Nat)} (hcov : Covers s σ)
    (hlone : ∀ p ∈ lone, slotValue σ p.1 < 2 ^ p.2) {sel : Nat} (hsel : sel < 2 ^ 32)
    {fn : FunctionDef} (hfind : c.core.findFunctionBySelector? sel = some fn) {T : Tree}
    (hT : eraseFnLone lone (envOf c.core) fuel fn = some T)
    (hkeep : T.keepsLone lone (loneFacts lone) = true) (args : List Nat)
    (hlen : args.length = fn.params.length) (hargs : ∀ a ∈ args, a < 2 ^ 256)
    (hav : HashAvoid lone T ⟨args, slotValue σ, solHash, callerWord⟩) {obs : Observable}
    (hrun : Source.run fuel c { calldata := Abi.calldata sel args, callvalue := 0, storage := σ } =
      some obs) :
    ∀ p ∈ lone, obs.storage p.1 < 2 ^ p.2 := by
  rw [source_run_lone hd hcov hlone hsel hfind hT args hlen hargs] at hrun
  cases hrun
  exact Tree.keepsLone_store (loneFacts_hold _ hlone) hlone T hkeep hav

/-- `source_run_lone_clean` for the caller `a`. -/
theorem source_run_from_lone_clean {lone : List (Nat × Nat)} (a : Nat) (ha : a < 2 ^ 160)
    {fuel : Nat} {c : TypeCheck.CheckedContract} {d : Source.State} {s : List (Nat × Nat)}
    (hd : Wide.DeployedAt fuel c d s) {σ : List (Nat × Nat)} (hcov : Covers s σ)
    (hlone : ∀ p ∈ lone, slotValue σ p.1 < 2 ^ p.2) {sel : Nat} (hsel : sel < 2 ^ 32)
    {fn : FunctionDef} (hfind : c.core.findFunctionBySelector? sel = some fn) {T : Tree}
    (hT : eraseFnSymLone lone (envOf c.core) fuel fn = some T)
    (hkeep : T.keepsLone lone (loneFacts lone) = true) (args : List Nat)
    (hlen : args.length = fn.params.length) (hargs : ∀ a ∈ args, a < 2 ^ 256)
    (hav : HashAvoid lone T ⟨args, slotValue σ, solHash, a⟩) {obs : Observable}
    (hrun : Source.runFrom a fuel c
      { calldata := Abi.calldata sel args, callvalue := 0, storage := σ } = some obs) :
    ∀ p ∈ lone, obs.storage p.1 < 2 ^ p.2 := by
  rw [source_run_from_lone a ha hd hcov hlone hsel hfind hT args hlen hargs] at hrun
  cases hrun
  exact Tree.keepsLone_store (loneFacts_hold _ hlone) hlone T hkeep hav

/-! ## The checks and the stages -/

/-- `checkFn` over `eraseFnLone`, with the source tree keeping the lone slots clean. -/
def checkFnLone (lone : List (Nat × Nat)) (fuel mirFuel : Nat) (core : Contract) (m : Module)
    (env : EnvFlags) (f : Fn) : Bool :=
  decide (f.sel < 2 ^ 32) &&
    match core.findFunctionBySelector? f.sel with
    | none => false
    | some fn =>
      decide (fn.params.length = f.params.length) &&
        match eraseFnLone lone (envOf core) fuel fn, symTree m f.sel f.params.length mirFuel env with
        | some t1, some t2 => Tree.agree t1 t2 && t1.keepsLone lone (loneFacts lone)
        | _, _ => false

/-- Whether every function of `fns` lowers to `m` on storage whose lone slots are clean, and keeps
them clean. -/
def checkLone (lone : List (Nat × Nat)) (fuel mirFuel : Nat) (core : Contract) (m : Module)
    (fns : List Fn) (env : EnvFlags := .off) : Bool :=
  fns.all (checkFnLone lone fuel mirFuel core m env)

/-- `checkFnSym` over `eraseFnSymLone`, with the source tree keeping the lone slots clean. -/
def checkFnSymLone (lone : List (Nat × Nat)) (fuel mirFuel : Nat) (core : Contract) (m : Module)
    (f : Fn) : Bool :=
  decide (f.sel < 2 ^ 32) &&
    match core.findFunctionBySelector? f.sel with
    | none => false
    | some fn =>
      decide (fn.params.length = f.params.length) &&
        match eraseFnSymLone lone (envOf core) fuel fn,
          symTree m f.sel f.params.length mirFuel .allSym with
        | some t1, some t2 => Tree.agree t1 t2 && t1.keepsLone lone (loneFacts lone)
        | _, _ => false

/-- `checkSym` on storage whose lone slots are clean. -/
def checkSymLone (lone : List (Nat × Nat)) (fuel mirFuel : Nat) (core : Contract) (m : Module)
    (fns : List Fn) : Bool :=
  fns.all (checkFnSymLone lone fuel mirFuel core m)

theorem checkLone_mem {lone : List (Nat × Nat)} {fuel mirFuel : Nat} {core : Contract}
    {m : Module} {fns : List Fn} {env : EnvFlags}
    (hchk : checkLone lone fuel mirFuel core m fns env = true) {f : Fn} (hf : f ∈ fns) :
    f.sel < 2 ^ 32 ∧ ∃ fn t1 t2, core.findFunctionBySelector? f.sel = some fn ∧
      fn.params.length = f.params.length ∧ eraseFnLone lone (envOf core) fuel fn = some t1 ∧
      symTree m f.sel f.params.length mirFuel env = some t2 ∧ Tree.agree t1 t2 = true ∧
      t1.keepsLone lone (loneFacts lone) = true := by
  have hcf := List.all_eq_true.mp hchk f hf
  unfold checkFnLone at hcf
  cases hfind : core.findFunctionBySelector? f.sel with
  | none => simp [hfind] at hcf
  | some fn =>
  cases ht1 : eraseFnLone lone (envOf core) fuel fn with
  | none => simp [hfind, ht1] at hcf
  | some t1 =>
  cases ht2 : symTree m f.sel f.params.length mirFuel env with
  | none => simp [hfind, ht1, ht2] at hcf
  | some t2 =>
  simp only [hfind, ht1, ht2, Bool.and_eq_true, decide_eq_true_eq] at hcf
  exact ⟨hcf.1, fn, t1, t2, rfl, hcf.2.1, ht1, rfl, hcf.2.2.1, hcf.2.2.2⟩

theorem checkSymLone_mem {lone : List (Nat × Nat)} {fuel mirFuel : Nat} {core : Contract}
    {m : Module} {fns : List Fn} (hchk : checkSymLone lone fuel mirFuel core m fns = true) {f : Fn}
    (hf : f ∈ fns) :
    f.sel < 2 ^ 32 ∧ ∃ fn t1 t2, core.findFunctionBySelector? f.sel = some fn ∧
      fn.params.length = f.params.length ∧ eraseFnSymLone lone (envOf core) fuel fn = some t1 ∧
      symTree m f.sel f.params.length mirFuel .allSym = some t2 ∧ Tree.agree t1 t2 = true ∧
      t1.keepsLone lone (loneFacts lone) = true := by
  have hcf := List.all_eq_true.mp hchk f hf
  unfold checkFnSymLone at hcf
  cases hfind : core.findFunctionBySelector? f.sel with
  | none => simp [hfind] at hcf
  | some fn =>
  cases ht1 : eraseFnSymLone lone (envOf core) fuel fn with
  | none => simp [hfind, ht1] at hcf
  | some t1 =>
  cases ht2 : symTree m f.sel f.params.length mirFuel .allSym with
  | none => simp [hfind, ht1, ht2] at hcf
  | some t2 =>
  simp only [hfind, ht1, ht2, Bool.and_eq_true, decide_eq_true_eq] at hcf
  exact ⟨hcf.1, fn, t1, t2, rfl, hcf.2.1, ht1, rfl, hcf.2.2.1, hcf.2.2.2⟩

/-- The storages a stage on clean lone slots starts from: they write every slot of `s` and their
lone slots are clean. -/
def LoneScope (lone : List (Nat × Nat)) (fns : List Fn) (s : List (Nat × Nat)) (call : Call) : Prop :=
  ∃ σ, Covers s σ ∧ (∀ p ∈ lone, slotValue σ p.1 < 2 ^ p.2) ∧ fullScope fns σ call

/-- **The generic source stage on clean lone slots** (`stageAtWith` over `checkLone`): from any
storage that writes every slot of `s` and whose lone slots `lone` are clean. -/
theorem stageAtLone (o : Oracle) {lone : List (Nat × Nat)} {fuel mirFuel : Nat}
    {c : TypeCheck.CheckedContract} {d : Source.State} {s : List (Nat × Nat)}
    (hd : SolidCore.Refinement.Wide.DeployedAt fuel c d s) {m : Module} {fns : List Fn}
    {env : EnvFlags} (henv : SourceAsk env o) (hchk : checkLone lone fuel mirFuel c.core m fns env = true) :
    Stage (solidCore fuel) (moduleSem o) c m (LoneScope lone fns s) := by
  rintro _ ⟨σ, hcov, hlone, f, hf, args, hlen, hargs, rfl⟩ obs hrun
  obtain ⟨hsel, fn, t1, t2, hfind, hpl, ht1, ht2, hcf, -⟩ := checkLone_mem hchk hf
  change Source.run fuel c _ = some obs at hrun
  rw [source_run_lone hd hcov hlone hsel hfind ht1 args (by rw [hlen, hpl]) hargs] at hrun
  cases hrun
  rw [← hlen] at ht2
  rw [symTree_sound (callFacts f.sel hsel args hargs σ) o m (henv.envAsk _ _) ht2,
    ← Tree.eval_of_agree hcf]

/-- **The generic source stage for every caller on clean lone slots** (`stageFrom` over
`checkSymLone`). -/
theorem stageFromLone (a : Nat) (ha : a < 2 ^ 160) (o : Oracle) (ho : FromOk a o)
    {lone : List (Nat × Nat)} {fuel mirFuel : Nat} {c : TypeCheck.CheckedContract}
    {d : Source.State} {s : List (Nat × Nat)} (hd : SolidCore.Refinement.Wide.DeployedAt fuel c d s)
    {m : Module} {fns : List Fn} (hchk : checkSymLone lone fuel mirFuel c.core m fns = true) :
    Stage (solidCoreFrom a fuel) (moduleSem o) c m (LoneScope lone fns s) := by
  rintro _ ⟨σ, hcov, hlone, f, hf, args, hlen, hargs, rfl⟩ obs hrun
  obtain ⟨hsel, fn, t1, t2, hfind, hpl, ht1, ht2, hcf, -⟩ := checkSymLone_mem hchk hf
  change Source.runFrom a fuel c _ = some obs at hrun
  rw [source_run_from_lone a ha hd hcov hlone hsel hfind ht1 args (by rw [hlen, hpl]) hargs] at hrun
  cases hrun
  rw [← hlen] at ht2
  rw [symTree_sound (callFactsFrom f.sel hsel args hargs σ a) o m (ho.envAsk ha _ _) ht2,
    ← Tree.eval_of_agree hcf]

/-- The mapping slots every call's source tree writes avoid the lone slots (`HashAvoid`), for the
functions `fns` of the contract with the fixed caller. -/
def CallsAvoid (lone : List (Nat × Nat)) (fuel : Nat) (c : TypeCheck.CheckedContract)
    (fns : List Fn) : Prop :=
  ∀ f ∈ fns, ∀ fn T, c.core.findFunctionBySelector? f.sel = some fn →
    eraseFnLone lone (envOf c.core) fuel fn = some T →
      ∀ args σ, HashAvoid lone T ⟨args, slotValue σ, solHash, callerWord⟩

/-- `CallsAvoid` for the caller `a`. -/
def CallsAvoidFrom (lone : List (Nat × Nat)) (a fuel : Nat) (c : TypeCheck.CheckedContract)
    (fns : List Fn) : Prop :=
  ∀ f ∈ fns, ∀ fn T, c.core.findFunctionBySelector? f.sel = some fn →
    eraseFnSymLone lone (envOf c.core) fuel fn = some T →
      ∀ args σ, HashAvoid lone T ⟨args, slotValue σ, solHash, a⟩

/-- **The invariant's step** (fixed caller): every SolidCore run of a call `checkLone` accepts,
from storage whose lone slots are clean, leaves them clean, when the calls' mapping slots avoid
them (`CallsAvoid`). -/
theorem stepLone {lone : List (Nat × Nat)} {fuel mirFuel : Nat} {c : TypeCheck.CheckedContract}
    {d : Source.State} {s : List (Nat × Nat)} (hd : SolidCore.Refinement.Wide.DeployedAt fuel c d s)
    {m : Module} {fns : List Fn} {env : EnvFlags}
    (hchk : checkLone lone fuel mirFuel c.core m fns env = true) (hav : CallsAvoid lone fuel c fns)
    (call : Call) (hcall : LoneScope lone fns s call) (obs : Observable)
    (hrun : (solidCore fuel).run c call = some obs) :
    ∀ p ∈ lone, obs.storage p.1 < 2 ^ p.2 := by
  obtain ⟨σ, hcov, hlone, f, hf, args, hlen, hargs, rfl⟩ := hcall
  obtain ⟨hsel, fn, t1, -, hfind, hpl, ht1, -, -, hkeep⟩ := checkLone_mem hchk hf
  exact source_run_lone_clean hd hcov hlone hsel hfind ht1 hkeep args (by rw [hlen, hpl]) hargs
    (hav f hf fn t1 hfind ht1 args σ) hrun

/-- **The invariant's step** for the caller `a` (`stepLone` over `checkSymLone`). -/
theorem stepFromLone (a : Nat) (ha : a < 2 ^ 160) {lone : List (Nat × Nat)} {fuel mirFuel : Nat}
    {c : TypeCheck.CheckedContract} {d : Source.State} {s : List (Nat × Nat)}
    (hd : SolidCore.Refinement.Wide.DeployedAt fuel c d s) {m : Module} {fns : List Fn}
    (hchk : checkSymLone lone fuel mirFuel c.core m fns = true)
    (hav : CallsAvoidFrom lone a fuel c fns) (call : Call) (hcall : LoneScope lone fns s call)
    (obs : Observable) (hrun : (solidCoreFrom a fuel).run c call = some obs) :
    ∀ p ∈ lone, obs.storage p.1 < 2 ^ p.2 := by
  obtain ⟨σ, hcov, hlone, f, hf, args, hlen, hargs, rfl⟩ := hcall
  obtain ⟨hsel, fn, t1, -, hfind, hpl, ht1, -, -, hkeep⟩ := checkSymLone_mem hchk hf
  exact source_run_from_lone_clean a ha hd hcov hlone hsel hfind ht1 hkeep args
    (by rw [hlen, hpl]) hargs (hav f hf fn t1 hfind ht1 args σ) hrun


/-! ## Calls with a value -/

/-- A function the clean erasure accepts has the widths of its parameters. -/
theorem eraseFnLone_widths {lone : List (Nat × Nat)} {E : EraseEnv} {fuel : Nat} {fn : FunctionDef}
    {t : Tree} (h : eraseFnLone lone E fuel fn = some t) :
    ∃ ws, widthsOfT fn.params fn.paramAbiCleanups = some ws := by
  unfold eraseFnLone at h
  cases hw : widthsOfT fn.params fn.paramAbiCleanups with
  | none => simp [hw] at h
  | some ws => exact ⟨ws, rfl⟩

/-- `eraseFnLone_widths` for the symbolic caller. -/
theorem eraseFnSymLone_widths {lone : List (Nat × Nat)} {E : EraseEnv} {fuel : Nat}
    {fn : FunctionDef} {t : Tree} (h : eraseFnSymLone lone E fuel fn = some t) :
    ∃ ws, widthsOfT fn.params fn.paramAbiCleanups = some ws := by
  unfold eraseFnSymLone at h
  cases hw : widthsOfT fn.params fn.paramAbiCleanups with
  | none => simp [hw] at h
  | some ws => exact ⟨ws, rfl⟩

/-- `LoneScope` at every value below `2 ^ 256`. -/
def LoneScopeValue (lone : List (Nat × Nat)) (fns : List Fn) (s : List (Nat × Nat)) (call : Call) :
    Prop :=
  ∃ σ v, Covers s σ ∧ (∀ p ∈ lone, slotValue σ p.1 < 2 ^ p.2) ∧ fullScopeValue fns σ v call

/-- **The generic source stage at every value on clean lone slots** (`stageAtValueWith` over
`checkLone`). -/
theorem stageAtLoneValueWith (o : Oracle) {lone : List (Nat × Nat)} {fuel mirFuel : Nat}
    {c : TypeCheck.CheckedContract} {d : Source.State} {s : List (Nat × Nat)}
    (hd : SolidCore.Refinement.Wide.DeployedAt fuel c d s) {m : Module} {fns : List Fn}
    {env : EnvFlags} (henv : SourceAsk env o)
    (hchk : checkLone lone fuel mirFuel c.core m fns env = true)
    (hval : checkValue mirFuel c.core m fns env = true) :
    Stage (solidCore fuel) (moduleSem o) c m (LoneScopeValue lone fns s) := by
  rintro _ ⟨σ, v, hcov, hlone, hv, f, hf, args, hlen, hargs, rfl⟩ obs hrun
  by_cases hv0 : v = 0
  · subst hv0
    exact stageAtLone o hd henv hchk _ ⟨σ, hcov, hlone, f, hf, args, hlen, hargs, rfl⟩ obs hrun
  obtain ⟨hsel, fn, t1, -, hfind, hpl, ht1, -⟩ := checkLone_mem hchk hf
  obtain ⟨hpay, T, ht2, hrev⟩ := checkValue_mem hval hf hfind
  obtain ⟨ws, hw⟩ := eraseFnLone_widths ht1
  change Source.run fuel c _ = some obs at hrun
  rw [source_run_value hd hsel hfind hw hpay args (by rw [hlen, hpl]) hargs hv0 hv σ] at hrun
  cases hrun
  rw [← hlen] at ht2
  rw [symTreeValue_sound (callFactsFromValue f.sel hsel args hargs σ callerWord hv0 hv) o m
    (henv.envAsk _ _) ht2, Tree.eval_revertsEmpty _ _ hrev]
  rfl

/-- **The generic source stage at every value for every caller on clean lone slots**
(`stageAtValueFrom` over `checkSymLone`). -/
theorem stageFromLoneValue (a : Nat) (ha : a < 2 ^ 160) (o : Oracle) (ho : FromOk a o)
    {lone : List (Nat × Nat)} {fuel mirFuel : Nat} {c : TypeCheck.CheckedContract}
    {d : Source.State} {s : List (Nat × Nat)} (hd : SolidCore.Refinement.Wide.DeployedAt fuel c d s)
    {m : Module} {fns : List Fn} (hchk : checkSymLone lone fuel mirFuel c.core m fns = true)
    (hval : checkValue mirFuel c.core m fns .allSym = true) :
    Stage (solidCoreFrom a fuel) (moduleSem o) c m (LoneScopeValue lone fns s) := by
  rintro _ ⟨σ, v, hcov, hlone, hv, f, hf, args, hlen, hargs, rfl⟩ obs hrun
  by_cases hv0 : v = 0
  · subst hv0
    exact stageFromLone a ha o ho hd hchk _ ⟨σ, hcov, hlone, f, hf, args, hlen, hargs, rfl⟩ obs hrun
  obtain ⟨hsel, fn, t1, -, hfind, hpl, ht1, -⟩ := checkSymLone_mem hchk hf
  obtain ⟨hpay, T, ht2, hrev⟩ := checkValue_mem hval hf hfind
  obtain ⟨ws, hw⟩ := eraseFnSymLone_widths ht1
  change Source.runFrom a fuel c _ = some obs at hrun
  rw [source_run_value_from a hd hsel hfind hw hpay args (by rw [hlen, hpl]) hargs hv0 hv σ] at hrun
  cases hrun
  rw [← hlen] at ht2
  rw [symTreeValue_sound (callFactsFromValue f.sel hsel args hargs σ a hv0 hv) o m
    (ho.envAsk ha _ _) ht2, Tree.eval_revertsEmpty _ _ hrev]
  rfl

/-- **The invariant's step at every value** (fixed caller): every SolidCore run of a call of
`LoneScopeValue` leaves the lone slots clean; a call with a value reverts and keeps the storage
(`checkValue`: no function is payable). -/
theorem stepLoneValue {lone : List (Nat × Nat)} {fuel mirFuel : Nat}
    {c : TypeCheck.CheckedContract} {d : Source.State} {s : List (Nat × Nat)}
    (hd : SolidCore.Refinement.Wide.DeployedAt fuel c d s) {m : Module} {fns : List Fn}
    {env : EnvFlags} (hchk : checkLone lone fuel mirFuel c.core m fns env = true)
    (hval : checkValue mirFuel c.core m fns env = true) (hav : CallsAvoid lone fuel c fns)
    (call : Call) (hcall : LoneScopeValue lone fns s call) (obs : Observable)
    (hrun : (solidCore fuel).run c call = some obs) :
    ∀ p ∈ lone, obs.storage p.1 < 2 ^ p.2 := by
  obtain ⟨σ, v, hcov, hlone, hv, f, hf, args, hlen, hargs, rfl⟩ := hcall
  by_cases hv0 : v = 0
  · subst hv0
    exact stepLone hd hchk hav _ ⟨σ, hcov, hlone, f, hf, args, hlen, hargs, rfl⟩ obs hrun
  obtain ⟨hsel, fn, t1, -, hfind, hpl, ht1, -⟩ := checkLone_mem hchk hf
  obtain ⟨hpay, -⟩ := checkValue_mem hval hf hfind
  obtain ⟨ws, hw⟩ := eraseFnLone_widths ht1
  change Source.run fuel c _ = some obs at hrun
  rw [source_run_value hd hsel hfind hw hpay args (by rw [hlen, hpl]) hargs hv0 hv σ] at hrun
  cases hrun
  exact hlone

/-- `stepLoneValue` for the caller `a`. -/
theorem stepFromLoneValue (a : Nat) (ha : a < 2 ^ 160) {lone : List (Nat × Nat)}
    {fuel mirFuel : Nat} {c : TypeCheck.CheckedContract} {d : Source.State} {s : List (Nat × Nat)}
    (hd : SolidCore.Refinement.Wide.DeployedAt fuel c d s) {m : Module} {fns : List Fn}
    (hchk : checkSymLone lone fuel mirFuel c.core m fns = true)
    (hval : checkValue mirFuel c.core m fns .allSym = true)
    (hav : CallsAvoidFrom lone a fuel c fns) (call : Call) (hcall : LoneScopeValue lone fns s call)
    (obs : Observable) (hrun : (solidCoreFrom a fuel).run c call = some obs) :
    ∀ p ∈ lone, obs.storage p.1 < 2 ^ p.2 := by
  obtain ⟨σ, v, hcov, hlone, hv, f, hf, args, hlen, hargs, rfl⟩ := hcall
  by_cases hv0 : v = 0
  · subst hv0
    exact stepFromLone a ha hd hchk hav _ ⟨σ, hcov, hlone, f, hf, args, hlen, hargs, rfl⟩ obs hrun
  obtain ⟨hsel, fn, t1, -, hfind, hpl, ht1, -⟩ := checkSymLone_mem hchk hf
  obtain ⟨hpay, -⟩ := checkValue_mem hval hf hfind
  obtain ⟨ws, hw⟩ := eraseFnSymLone_widths ht1
  change Source.runFrom a fuel c _ = some obs at hrun
  rw [source_run_value_from a hd hsel hfind hw hpay args (by rw [hlen, hpl]) hargs hv0 hv σ] at hrun
  cases hrun
  exact hlone

/-! ## Contracts that write no mapping slot -/

/-- Whether no function of `fns` the clean erasure accepts writes a mapping slot. -/
def checkNoHash (lone : List (Nat × Nat)) (fuel : Nat) (core : Contract) (fns : List Fn) : Bool :=
  fns.all fun f => match core.findFunctionBySelector? f.sel with
    | none => true
    | some fn => match eraseFnLone lone (envOf core) fuel fn with
      | none => true
      | some T => T.noHashWrites

/-- `checkNoHash` for the symbolic caller. -/
def checkNoHashSym (lone : List (Nat × Nat)) (fuel : Nat) (core : Contract) (fns : List Fn) : Bool :=
  fns.all fun f => match core.findFunctionBySelector? f.sel with
    | none => true
    | some fn => match eraseFnSymLone lone (envOf core) fuel fn with
      | none => true
      | some T => T.noHashWrites

/-- A contract whose functions write no mapping slot avoids the lone slots on every call. -/
theorem callsAvoid_of_noHash {lone : List (Nat × Nat)} {fuel : Nat} {c : TypeCheck.CheckedContract}
    {fns : List Fn} (h : checkNoHash lone fuel c.core fns = true) : CallsAvoid lone fuel c fns := by
  intro f hf fn T hfind hT args σ
  have := List.all_eq_true.mp h f hf
  simp only [hfind, hT] at this
  exact HashAvoid.of_noHash this _

/-- `callsAvoid_of_noHash` for the caller `a`. -/
theorem callsAvoidFrom_of_noHash {lone : List (Nat × Nat)} {a fuel : Nat}
    {c : TypeCheck.CheckedContract} {fns : List Fn} (h : checkNoHashSym lone fuel c.core fns = true) :
    CallsAvoidFrom lone a fuel c fns := by
  intro f hf fn T hfind hT args σ
  have := List.all_eq_true.mp h f hf
  simp only [hfind, hT] at this
  exact HashAvoid.of_noHash this _

end SolidCore.Refinement.Generic
