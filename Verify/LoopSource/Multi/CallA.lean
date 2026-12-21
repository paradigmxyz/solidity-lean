import Verify.LoopSource.Multi.BodyA

/-!
# A call whose body ends at an abstract exit

`abi_clean` (SolidCore `Generic/SourceRun.lean`) shows a call on clean argument words as its body's tree
`T` evaluated at the call valuation `ρ = ⟨args, slotValue σ, solHash, rc⟩`, from a body that runs to
the leaf `b` selects at `ρ`. A body around a `while` loop that ends at its abstract exit
(`bodyRunsA`) runs to a leaf at some other valuation `τ`: the call's words with the loop's header
words above them. `abi_cleanA` is `abi_clean` for such a body: its premise gives, for each related
runtime, a valuation `τ` with the call's storage (`τ.store = slotValue σ`), at which the facts and a
property `A` hold, and the run ends at `b.eval τ`; it concludes that the call shows `T.eval τ` for
one such `τ`. The proof is `abi_clean`'s: the entry, the dispatcher and the ABI steps at `ρ`, the
leaf's observable at `τ` (which reads only `τ`'s storage, through `loadSlot_eq`, and the leaf's words).
-/

namespace Verify.LoopSource.Multi
open SolidCore.Solidity SolidCore.Solidity.Source SolidCore.Refinement SolidCore.Refinement.Generic

/-- **A call on clean argument words shows its body's tree at the valuation its run ends at.** -/
theorem abi_cleanA {A : Val → Prop} {c : TypeCheck.CheckedContract} {sel : Nat} (hsel : sel < 2 ^ 32)
    {fn : FunctionDef} (hfind : c.core.findFunctionBySelector? sel = some fn) {ws : List Nat}
    (hw : widthsOfT fn.params fn.paramAbiCleanups = some ws)
    (hret : fn.returns.all retBinding = true) (fuel : Nat) (base : Source.Context) (a : Nat)
    {st0 : Source.State} {σ : List (Nat × Nat)}
    (hstore : ∀ k, (st0.storage[k % 2 ^ 256]?).getD 0 = slotValue σ k) (hev : st0.events = [])
    {K : Facts} {args : List Nat} {rc : Nat} (cw : WExpr)
    (hlen : args.length = fn.params.length) (hargs : ∀ a ∈ args, a < 2 ^ 256)
    (hK : K.Hold ⟨args, slotValue σ, solHash, rc⟩)
    (hcw : SolidCore.Solidity.Shared.norm a = cw.eval ⟨args, slotValue σ, solHash, rc⟩)
    (htags : tagsOk fn = true)
    (hdec : ABI.decodeFunctionArgs? fn (Dirty.argBytes args) =
      .ok (tyVals (fn.params.map BindingDecl.ty) args))
    {b : Br} {T : Tree} (hT : brTree fn K b = some T)
    (hb : ∀ rt, StmtRel ⟨args, slotValue σ, solHash, rc⟩ { envOf c.core with facts := K }
        (ABI.Contract.callContextAtWithBase c.core base selfAddress a 0
          ((EthLib.Base.natToBytes 4 sel).map (·.toNat) ++ Dirty.argBytes args)) rt
        { initState fn with caller := cw } →
      ∃ τ : Val, τ.store = slotValue σ ∧ K.Hold τ ∧ A τ ∧ ∃ r, Stmt.eval fuel c.core.table (ABI.Contract.callContextAtWithBase c.core base selfAddress a 0
          ((EthLib.Base.natToBytes 4 sel).map (·.toNat) ++ Dirty.argBytes args)) rt fn.body =
          .done (.ok r) ∧
        LeafRel τ { envOf c.core with facts := K }
          (ABI.Contract.callContextAtWithBase c.core base selfAddress a 0
            ((EthLib.Base.natToBytes 4 sel).map (·.toNat) ++ Dirty.argBytes args)) r
          (b.eval τ))
    (call : Call) (hcs : call.storage = σ) :
    (∃ R, fn.call fuel c.core.table (ABI.Contract.callContextAtWithBase c.core base selfAddress a 0
        ((EthLib.Base.natToBytes 4 sel).map (·.toNat) ++ Dirty.argBytes args)) st0 (argVals (fn.params.map BindingDecl.ty) args) =
        some (.done (.ok R))) ∧
      ∃ τ : Val, τ.store = slotValue σ ∧ A τ ∧
        Option.map (Source.observe call) (ABI.Contract.callCalldataAtFromWithContext? fuel c.core base
          st0 selfAddress a 0 ((EthLib.Base.natToBytes 4 sel).map (·.toNat) ++ Dirty.argBytes args)) =
          some (T.eval τ).obs := by
  set ρ : Val := ⟨args, slotValue σ, solHash, rc⟩ with hρ
  have hρok : ρ.Ok := slotValue_store σ
  have hclean : argsClean ws args = true := by
    have hd := decode_argsT hw args hlen hargs
    rw [hdec] at hd
    by_contra hn
    rw [ite_eq_right hn] at hd
    exact absurd hd (by simp)
  obtain ⟨rt, hrel, hcall⟩ := call_entry (c := c) hw hret htags fuel base a
    ((EthLib.Base.natToBytes 4 sel).map (·.toNat) ++ Dirty.argBytes args) hstore hev cw hlen hargs
    hclean hK hcw
  have hbind : BindingDecl.bindArgs? fn.params (tyVals (fn.params.map BindingDecl.ty) args) =
      BindingDecl.bindArgs? fn.params (argVals (fn.params.map BindingDecl.ty) args) :=
    bindArgs_tyVals fn.params args (widthsOf_spec hw).2.2.1 hargs hlen
  obtain ⟨τ, hτs, hKτ, hA, r, hrun, hleaf⟩ := hb rt hrel
  have hτok : τ.Ok := fun k => by rw [hτs]; exact slotValue_store σ k
  rw [hrun] at hcall
  refine ⟨⟨_, hcall⟩, τ, hτs, hA, ?_⟩
  have hdrop : ((EthLib.Base.natToBytes 4 sel).map (·.toNat) ++ Dirty.argBytes args).drop
      ABI.selectorBytes = Dirty.argBytes args := by
    simp [ABI.selectorBytes, EthLib.Base.natToBytes_length]
  simp only [ABI.Contract.callCalldataAtFromWithContext?, Dirty.readSelector_calldata _ hsel, hfind,
    hdrop, hdec]
  have hacc : fn.acceptsValue 0 = true := by simp [FunctionDef.acceptsValue, wordEq]
  have hcall' : fn.call? fuel c.core.table (ABI.Contract.callContextAtWithBase c.core base
      selfAddress a 0 ((EthLib.Base.natToBytes 4 sel).map (·.toNat) ++ Dirty.argBytes args)) st0
      (argVals (fn.params.map BindingDecl.ty) args) = some (fn.callBodyResult st0 r) := by
    simp only [FunctionDef.call?, hcall]
    rfl
  have hcallT : fn.call? fuel c.core.table (ABI.Contract.callContextAtWithBase c.core base
      selfAddress a 0 ((EthLib.Base.natToBytes 4 sel).map (·.toNat) ++ Dirty.argBytes args)) st0
      (tyVals (fn.params.map BindingDecl.ty) args) = some (fn.callBodyResult st0 r) := by
    rw [← hcall']
    simp only [FunctionDef.call?, FunctionDef.call, FunctionDef.evalBodyEntry,
      FunctionDef.initialFrame?, hbind]
  obtain ⟨T', hT', hTe⟩ := brTree_eval fn K τ b T hT
  rw [hacc, ite_eq_left rfl, hcallT, ← hTe]
  generalize b.eval τ = l at hT' hleaf
  cases l with
  | normal S =>
    cases r <;> simp only [LeafRel] at hleaf
    rename_i rt
    simp only [leafTree, Option.bind_eq_bind, Option.bind_eq_some_iff] at hT'
    obtain ⟨ws, hws, hT'⟩ := hT'
    split at hT'
    case isFalse => simp at hT'
    rename_i hok
    simp only [Option.some.injEq] at hT'
    subst hT'
    simp only [FunctionDef.callBodyResult, FunctionDef.collectReturns, collectReturnBindings,
      collect_vals τ rt S hKτ hleaf fn.returns ws hok hws, untag_vals τ _ ws hKτ hok,
      encode_vals τ hKτ fn.returns _ ws hok, bind, Option.bind, Option.map_some]
    simp only [Source.observe, Tree.eval, Res.obs, ↓reduceIte, logEntries_map,
      hleaf.logs, Option.some.injEq, Observable.mk.injEq, true_and]
    funext slot
    exact loadSlot_eq _ S.writes τ hτok hleaf.store slot
  | returned S vs ts =>
    cases r <;> simp only [LeafRel] at hleaf
    rename_i rt vals
    obtain ⟨hst', rfl⟩ := hleaf
    by_cases hv : vs = []
    · subst hv
      simp only [retVals_nil_vals]
      simp only [leafTree, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hT'
      obtain ⟨ws, hws, hT'⟩ := hT'
      split at hT'
      case isFalse => simp at hT'
      rename_i hok
      simp only [Option.some.injEq] at hT'
      subst hT'
      simp only [FunctionDef.callBodyResult, List.isEmpty_nil, ite_true,
        FunctionDef.collectReturns, collectReturnBindings,
        collect_vals τ rt S hKτ hst' fn.returns ws hok hws, untag_vals τ _ ws hKτ hok,
        encode_vals τ hKτ fn.returns _ ws hok, bind, Option.bind, Option.map_some]
      simp only [Source.observe, Tree.eval, Res.obs, ↓reduceIte, logEntries_map,
        hst'.logs, Option.some.injEq, Observable.mk.injEq, true_and]
      funext slot
      exact loadSlot_eq _ S.writes τ hτok hst'.store slot
    · simp only [leafTree, hv, ite_false] at hT'
      split at hT'
      case isFalse => simp at hT'
      rename_i hok
      simp only [Option.some.injEq] at hT'
      subst hT'
      have hne : (retVals τ ts vs).isEmpty = false := by
        cases vs with
        | nil => exact absurd rfl hv
        | cons _ _ => cases ts <;> rfl
      simp only [FunctionDef.callBodyResult, hne, Bool.false_eq_true, ite_false,
        FunctionDef.coerceReturnValues, coerceReturnBindings,
        coerce_vals τ rt hKτ fn.returns ts vs hok, untag_vals τ ts vs hKτ hok,
        encode_vals τ hKτ fn.returns ts vs hok, bind, Option.bind, Option.map_some]
      simp only [Source.observe, Tree.eval, Res.obs, ↓reduceIte, logEntries_map,
        hst'.logs, Option.some.injEq, Observable.mk.injEq, true_and]
      funext slot
      exact loadSlot_eq _ S.writes τ hτok hst'.store slot
  | reverted p =>
    cases r <;> simp only [LeafRel] at hleaf
    subst hleaf
    cases p with
    | empty =>
      simp only [leafTree, Option.some.injEq] at hT'
      subst hT'
      simp [FunctionDef.callBodyResult, RevertData.untagFixedBytes, Fail.data,
        ABI.Contract.encodeRevertData?, Source.observe, Tree.eval, Res.obs, hτs, hcs]
    | panic c =>
      simp only [leafTree, Option.some.injEq] at hT'
      subst hT'
      simp [FunctionDef.callBodyResult, RevertData.untagFixedBytes, Fail.data, encode_panic τ,
        Source.observe, Tree.eval, Res.obs, hτs, hcs]
    | error m =>
      simp only [leafTree, Option.map_eq_some_iff] at hT'
      obtain ⟨bs, hbs, rfl⟩ := hT'
      simp [FunctionDef.callBodyResult, RevertData.untagFixedBytes, Fail.data, encode_error τ _ hbs,
        Source.observe, Tree.eval, Res.obs, hτs, hcs]
  | raised _ => simp [leafTree] at hT'

/-- info: 'Verify.LoopSource.Multi.abi_cleanA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms abi_cleanA

end Verify.LoopSource.Multi
