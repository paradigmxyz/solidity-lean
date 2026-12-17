import SolidCore.Refinement.Generic.TraceMir

/-!
# The trace run over SolarTV's lowered MIR is sound

`symRunT_sound`: on a call that gives the run what `TFacts` says, under every oracle that
answers the calls a path reaches as the callee `A` does (`OAnsT`), the lowered MIR shows the
trace run's result, rolled back to the call's storage on failure.
-/

namespace SolidCore.Refinement.Generic
open SolarTV SolarTV.Machine SolarTV.MIR.Lowered EvmRules

/-! ## The phase through a step -/

/-- The phase a step goes on in, if it goes on without a call. -/
def CNext.ph? : CNext → Option Phase
  | .go _ _ _ _ ph => some ph
  | .fork _ _ _ _ _ _ _ _ ph => some ph
  | _ => none

theorem symTermC_phase {m : Module} {n : Nat} {K : Facts} {stack : List CReturn} {fn b : Nat} {env : CEnv}
    {st : SState} {ph : Phase} {term : Terminator} {r : CNext}
    (h : symTermC m n K stack fn b env st ph term = some r) : ∀ ph', r.ph? = some ph' → ph' = ph := by
  intro ph' hph
  cases term <;> simp only [symTermC] at h
  all_goals
    repeat' split at h
  all_goals
    first
      | (simp at h; done)
      | (simp only [Option.some.injEq] at h; subst h; simp only [CNext.ph?, Option.some.injEq] at hph;
         exact hph.symm)
      | (simp only [Option.some.injEq] at h; subst h; simp [CNext.ph?] at hph)
      | (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, -, rfl⟩ := h; simp [CNext.ph?] at hph)
      | (subst h; simp only [CNext.ph?, Option.some.injEq] at hph; exact hph.symm)
      | (subst h; simp [CNext.ph?] at hph)

theorem symSegmentPlainT_phase {ev : EnvFlags} {cv : SV} {m : Module} {sel np nr na : Nat} {K : Facts}
    {stack : List CReturn} {fn b : Nat} {insts : List Inst} {term : Terminator} {env : CEnv} {st : SState}
    {ph : Phase} {cl cl' : Bool} {r : CNext}
    (h : symSegmentPlainT ev cv m sel np nr na K stack fn b insts term env st ph cl = some (r, cl')) :
    ∀ ph', r.ph? = some ph' → ph'.isPre = ph.isPre := by
  intro ph' hph
  unfold symSegmentPlainT at h
  split at h
  · split at h
    · simp at h
    · rename_i env2 st2 ph2 cl2 hi
      split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [CNext.ph?, Option.some.injEq] at hph
            subst hph
            exact symInstsT_phase _ _ _ _ _ _ _ _ _ hi
          · simp at h
  · simp at h
  · split at h
    · simp at h
    · rename_i env2 st2 ph2 cl2 hi
      obtain ⟨r0, hr0, he0⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he0
      obtain ⟨rfl, rfl⟩ := he0
      rw [symTermC_phase hr0 ph' hph]
      exact symInstsT_phase _ _ _ _ _ _ _ _ _ hi

theorem symSegmentT_phase {ev : EnvFlags} {cv : SV} {m : Module} {sel np nr na : Nat} {K : Facts}
    {stack : List CReturn} {fn b : Nat} {insts : List Inst} {term : Terminator} {env : CEnv} {st : SState}
    {ph : Phase} {cl cl' : Bool} {r : CNext}
    (h : symSegmentT ev cv m sel np nr na K stack fn b insts term env st ph cl = some (r, cl')) :
    ∀ ph', r.ph? = some ph' → ph'.isPre = ph.isPre := by
  intro ph' hph
  unfold symSegmentT at h
  split at h
  · split at h
    · split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [CNext.ph?] at hph
        · simp at h
      · simp at h
    · simp at h
  · exact symSegmentPlainT_phase h ph' hph

/-- **A step stays on its side of the first call.** -/
theorem symStepT_phase {ev : EnvFlags} {cv : SV} {m : Module} {sel np nr na : Nat} {K : Facts}
    {stack : List CReturn} {pos : Pos} {env : CEnv} {st : SState} {ph : Phase} {cl cl' : Bool} {r : CNext}
    (h : symStepT ev cv m sel np nr na K stack pos env st ph cl = some (r, cl')) :
    ∀ ph', r.ph? = some ph' → ph'.isPre = ph.isPre := by
  cases pos with
  | enter fn pred b =>
    simp only [symStepT] at h
    repeat' split at h
    all_goals first
      | exact symSegmentT_phase h
      | simp at h
  | resume fn b insts term => exact symSegmentT_phase h

/-! ## The history and the world -/

/-- The history agrees with the world: no answer before the first call; after one, a call in the
last call's world for each answer. -/
def WorldCount (th : List (CReqV × TAns)) (w0 : List Event) : Phase → Prop
  | .pre => th = []
  | .post _ => (machineCalls w0).length = th.length

theorem WorldCount.of_isPre {th : List (CReqV × TAns)} {w0 : List Event} :
    ∀ {ph ph' : Phase}, WorldCount th w0 ph → ph'.isPre = ph.isPre → WorldCount th w0 ph'
  | .pre, .pre, h, _ => h
  | .post _, .post _, h, _ => h
  | .pre, .post _, _, e => by simp [Phase.isPre] at e
  | .post _, .pre, _, e => by simp [Phase.isPre] at e

/-- At a call, the world has a call for each answer so far. -/
theorem WorldCount.calls {ρ : Val} {o : Oracle} {n : Nat} {w0 : List Event} {a : CAns} {s : State}
    {st : SState} {th : List (CReqV × TAns)} :
    ∀ {ph : Phase}, WorldCount th w0 ph → Generic.readOk ph = true → PhRel ρ o n w0 a s st ph →
      (machineCalls s.world).length = th.length
  | .pre, hw, _, hs => by
    simp only [WorldCount] at hw
    subst hw
    rw [hs.calls]
    rfl
  | .post none, hw, _, hs => by
    obtain ⟨rest, hr, hc⟩ := hs.2.2
    rw [hr, machineCalls_append, hc, List.append_nil]
    exact hw
  | .post (some _), _, hr, _ => by simp [Generic.readOk] at hr

/-! ## What a call keeps -/

theorem Facts.Hold.clean {ρ : Val} {K : Facts} (h : K.Hold ρ) (m : Nat) (a : TAns) :
    (Facts.clean m K).Hold (ρ.resumed m a) := by
  intro p hp
  simp only [Facts.clean, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp
  rw [WExpr.eval_resumed ρ m a p.1 hp.2.1 hp.2.2]
  exact h p hp.1

theorem CStackRel.clean {ρ : Val} {call : Call} (m : Nat) (a : TAns) :
    ∀ {ms : List Return} {stack : List CReturn}, CStackRel ρ call ms stack →
      CStackRel (ρ.resumed m a) call ms (stack.map (CReturn.clean m))
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2, h3, h4, h5, h6, h7, he, hr⟩ =>
    ⟨h1, h2, h3, h4, h5, h6, h7, he.clean m a, CStackRel.clean m a hr⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem EnvAsk.resumed {ev : EnvFlags} {o : Oracle} {ρ : Val} (h : EnvAsk ev o ρ) (m : Nat) (a : TAns) :
    EnvAsk ev o (ρ.resumed m a) :=
  ⟨fun hc => by rw [h.caller hc]; unfold EnvFlags.callerExpr; split <;> rfl, h.hash⟩

/-! ## The run -/

/-- What a run's end shows: the trace tree's result for the callee from the history, or the bubbled
failure, rolled back to the call's storage `ρ0`. -/
def TOutM.res (A : TCallee) (th : List (CReqV × TAns)) (ρ0 ρ : Val) (a : CAns) : TOutM → Res
  | .tree T => rollback ρ0 (T.eval A th ρ)
  | .bubble => bubbleRes ρ0 a

/-- The run after a `CALL` with the flag `flag`, as `symRunT` takes it (its `after`). -/
def symAfterT (ev : EnvFlags) (cv : SV) (m : Module) (sel np fuel budget na : Nat) (stack : List CReturn)
    (dst : Option Nat) (pos : Pos) (env : CEnv) (st : SState) (oo os : Nat) (K : Facts) (cl : Bool)
    (flag : Nat) : Option TOutM :=
  if os = 0 then
    symRunT ev cv m sel np fuel (budget - 1) na (na + 2) (stack.map (CReturn.clean na)) pos
      (setDst (CEnv.clean na env) dst flag) { st with writes := [] } (.post none) (Facts.clean na K) cl
  else
    match symRunT ev cv m sel np fuel (budget - 1) na (na + 2) (stack.map (CReturn.clean na)) pos
        (setDst (CEnv.clean na env) dst flag) { st with writes := [], mem := memShort st.mem na oo os }
        (.post none) ((Facts.clean na K).add (shortCond na os) true) cl,
      symRunT ev cv m sel np fuel (budget - 1) na (na + 2) (stack.map (CReturn.clean na)) pos
        (setDst (CEnv.clean na env) dst flag) { st with writes := [], mem := memLong st.mem na oo os }
        (.post none) ((Facts.clean na K).add (shortCond na os) false) cl with
    | some (.tree t), some (.tree f) => some (.tree (.ite (shortCond na os) t f))
    | some .bubble, some .bubble => some .bubble
    | _, _ => none

/-- **The run after a `CALL` is sound**, given the run's soundness on less fuel: from the state the
call leaves, over the resumed valuation and the oracle's answer, the run shows its result. -/
theorem symAfterT_sound {ev : EnvFlags} {cv : SV} {sel np : Nat} {call : Call} {ρ0 : Val}
    (hcv : ∀ ρ : Val, SV.Rel ρ call (BitVec.ofNat 256 call.callvalue) cv)
    {o : Oracle} {m : Module} {A : TCallee} {fuel : Nat}
    (ih : ∀ (budget nr na : Nat) (stack : List CReturn) (pos : Pos) (cenv : CEnv) (st : SState)
      (ph : Phase) (K : Facts) (cl : Bool) (out : TOutM),
      symRunT ev cv m sel np fuel budget nr na stack pos cenv st ph K cl = some out →
      ∀ (ρ : Val) (th : List (CReqV × TAns)) (w0 : List Event) (a : CAns) (ms : List Return) (env : Env)
        (s : State), TFacts cv sel np ρ call → EnvAsk ev o ρ → np ≤ na →
        CStackRel ρ call ms stack → CEnvRel ρ call env cenv → PhRel ρ o nr w0 a s st ph →
        K.Hold ρ → (cl = true → MemClean na st.mem) → WorldCount th w0 ph → NoCreate s.world →
        (∀ T, out = .tree T → OAnsT o A th ρ T) →
        ∃ k r, iterate (moduleBlock o call m) k (ms, pos, env, s) = some r ∧
          observe call r.2 r.1 = (out.res A th ρ0 ρ a).obs)
    {budget na : Nat} {stack : List CReturn} {dst : Option Nat} {pos : Pos} {cenv : CEnv} {st : SState}
    {K : Facts} {cl : Bool} {flag : Nat} {outA : TOutM}
    {ρ : Val} {th th' : List (CReqV × TAns)} {ms : List Return} {env : Env} {s : State} {seen : List Word}
    {input : List Memory.Byte} {mem : Mem} {ooW osW : Word}
    (h : symAfterT ev cv m sel np fuel budget na stack dst pos cenv st ooW.toNat osW.toNat K cl flag = some outA)
    (hc : TFacts cv sel np ρ call) (henv : EnvAsk ev o ρ) (hnp : np ≤ na)
    (hst : CStackRel ρ call ms stack) (he : CEnvRel ρ call env cenv) (hs : StRel ρ s st)
    (hmem : mem.bytes = s.memory.bytes) (hos32 : osW.toNat ≤ 32) (hK : K.Hold ρ) (hclean : MemClean na st.mem)
    (hlogs : st.logs = []) (hwc : (machineCalls s.world).length = th.length) (hncS : NoCreate s.world) (hth : th'.length = th.length + 1)
    {aT : TAns} (hok : (ρ.resumed na aT).Ok)
    (hAns : AnsAt o na (ρ.resumed na aT) (s.world ++ [.call .call seen input s.storage s.transient]) aT.c)
    (hstore : ∀ k : Word,
      (o.storageAfter (s.world ++ [.call .call seen input s.storage s.transient]) k).toNat = aT.store k.toNat)
    (hflag : flag = if aT.ok then 1 else 0)
    (hAk : ∀ T, outA = .tree T → OAnsT o A th' (ρ.resumed na aT) T) :
    ∃ k r, iterate (moduleBlock o call m) k
        (ms, pos, bindDst env dst (some (callFlag o (s.world ++ [.call .call seen input s.storage s.transient]))),
          called o .call s mem ooW osW (s.world ++ [.call .call seen input s.storage s.transient])) = some r ∧
      observe call r.2 r.1 = (outA.res A th' ρ0 (ρ.resumed na aT) aT.c).obs := by
  have hc' : TFacts cv sel np (ρ.resumed na aT) call := hc.resumed hnp aT hok (hcv _)
  have henv' := henv.resumed na aT
  have hst' := hst.clean na aT
  have he' : CEnvRel (ρ.resumed na aT) call
      (bindDst env dst (some (callFlag o (s.world ++ [.call .call seen input s.storage s.transient]))))
      (setDst (CEnv.clean na cenv) dst flag) := by
    cases dst with
    | none => exact he.clean na aT
    | some d =>
      refine (he.clean na aT).set ?_ d
      show (callFlag o (s.world ++ [.call .call seen input s.storage s.transient])).toNat = flag % wordSize
      rw [hAns.flag, hflag]
      simp only [TAns.c]
      by_cases hb : aT.ok = true <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] <;> rfl
  have hK' := hK.clean na aT
  have hw' : WorldCount th' (s.world ++ [.call .call seen input s.storage s.transient]) (.post none) := by
    show (machineCalls _).length = th'.length
    rw [machineCalls_append, List.length_append, hwc, hth]
    rfl
  have hlogsS : logs s = [] := by rw [hs.world, hlogs]; rfl
  have hncA : NoCreate (called o .call s mem ooW osW
      (s.world ++ [.call .call seen input s.storage s.transient])).world := by
    rw [called_world]; exact hncS.snoc rfl
  have hsm : ∀ i, (s.memory.bytes i).toNat = (st.mem i).eval (ρ.resumed na aT) := mem_resumed aT hclean hs.mem
  have hworld : ∃ rest, (called o .call s mem ooW osW
      (s.world ++ [.call .call seen input s.storage s.transient])).world =
      (s.world ++ [.call .call seen input s.storage s.transient]) ++ rest ∧ machineCalls rest = [] :=
    ⟨[], by simp [called], rfl⟩
  have hrel : ∀ mem' : Nat → OByte,
      (∀ i, ((called o .call s mem ooW osW (s.world ++ [.call .call seen input s.storage s.transient])).memory.bytes
        i).toNat = (mem' i).eval (ρ.resumed na aT)) →
      PhRel (ρ.resumed na aT) o na (s.world ++ [.call .call seen input s.storage s.transient]) aT.c
        (called o .call s mem ooW osW (s.world ++ [.call .call seen input s.storage s.transient]))
        { st with writes := [], mem := mem' } (.post none) := by
    intro mem' hm
    refine ⟨hAns, ?_, hworld⟩
    have := stRel_calledT (st := st) hlogsS mem ooW osW seen input s.transient hstore mem' hm
    have e : ({ st with writes := [], mem := mem' } : SState) = { st with writes := [], logs := [], mem := mem' } := by
      cases st
      simp only at hlogs
      subst hlogs
      rfl
    rw [e]
    exact this
  unfold symAfterT at h
  split at h
  · rename_i hos0
    have hm : ∀ i, ((called o .call s mem ooW osW
        (s.world ++ [.call .call seen input s.storage s.transient])).memory.bytes i).toNat =
        (st.mem i).eval (ρ.resumed na aT) := by
      intro i
      rw [called_bytes_call, hos0, Nat.zero_min, Nat.add_zero]
      have : ¬ (ooW.toNat ≤ i ∧ i < ooW.toNat) := by omega
      rw [if_neg this, hmem]
      exact hsm i
    exact ih (budget - 1) na (na + 2) _ pos _ _ _ _ cl outA h (ρ.resumed na aT) th' _ aT.c ms _ _ hc' henv'
      (by omega) hst' he' (hrel _ hm) hK' (fun _ => hclean.mono (by omega)) hw' hncA hAk
  · rename_i hos0
    have hosl := osW.isLt
    have hcond : (shortCond na osW.toNat).eval (ρ.resumed na aT) =
        if aT.c.data.length < osW.toNat then 1 else 0 := by
      unfold shortCond
      rw [lt_eval, hAns.arg_size]
      have : (WExpr.lit osW.toNat).eval (ρ.resumed na aT) = osW.toNat := Nat.mod_eq_of_lt hosl
      rw [this]
      split <;> decide
    split at h
    · rename_i t f hsr hlr
      simp only [Option.some.injEq] at h
      subst h
      by_cases hshort : aT.c.data.length < osW.toNat
      · have hAt : ∀ T, TOutM.tree t = .tree T → OAnsT o A th' (ρ.resumed na aT) T := by
          intro T hT
          cases hT
          have := hAk _ rfl
          simpa [OAnsT, hcond, hshort] using this
        obtain ⟨k, r, hk, hobs⟩ := ih (budget - 1) na (na + 2) _ pos _ _ _ _ cl _ hsr (ρ.resumed na aT) th' _ aT.c
          ms _ _ hc' henv' (by omega) hst' he' (hrel _ (memShortT_eval hsm hmem hAns hshort))
          (hK'.add _ true (by rw [hcond, if_pos hshort]; decide))
          (fun _ => memClean_memShort hclean (by omega) (by omega) hos32) hw' hncA hAt
        refine ⟨k, r, hk, ?_⟩
        simp only [TOutM.res, TTree.eval, hcond, if_pos hshort, one_ne_zero, ↓reduceIte] at hobs ⊢
        exact hobs
      · have hlong : osW.toNat ≤ aT.c.data.length := by omega
        have hAf : ∀ T, TOutM.tree f = .tree T → OAnsT o A th' (ρ.resumed na aT) T := by
          intro T hT
          cases hT
          have := hAk _ rfl
          simpa [OAnsT, hcond, hshort] using this
        obtain ⟨k, r, hk, hobs⟩ := ih (budget - 1) na (na + 2) _ pos _ _ _ _ cl _ hlr (ρ.resumed na aT) th' _ aT.c
          ms _ _ hc' henv' (by omega) hst' he' (hrel _ (memLongT_eval hsm hmem hAns hlong))
          (hK'.add _ false (by rw [hcond, if_neg hshort]; simp))
          (fun _ => memClean_memLong hclean (by omega) (by omega) hos32) hw' hncA hAf
        refine ⟨k, r, hk, ?_⟩
        simp only [TOutM.res, TTree.eval, hcond, if_neg hshort, ↓reduceIte] at hobs ⊢
        exact hobs
    · rename_i hsr hlr
      simp only [Option.some.injEq] at h
      subst h
      by_cases hshort : aT.c.data.length < osW.toNat
      · obtain ⟨k, r, hk, hobs⟩ := ih (budget - 1) na (na + 2) _ pos _ _ _ _ cl _ hsr (ρ.resumed na aT) th' _ aT.c
          ms _ _ hc' henv' (by omega) hst' he' (hrel _ (memShortT_eval hsm hmem hAns hshort))
          (hK'.add _ true (by rw [hcond, if_pos hshort]; decide))
          (fun _ => memClean_memShort hclean (by omega) (by omega) hos32) hw' hncA (fun _ hT => by cases hT)
        exact ⟨k, r, hk, hobs⟩
      · have hlong : osW.toNat ≤ aT.c.data.length := by omega
        obtain ⟨k, r, hk, hobs⟩ := ih (budget - 1) na (na + 2) _ pos _ _ _ _ cl _ hlr (ρ.resumed na aT) th' _ aT.c
          ms _ _ hc' henv' (by omega) hst' he' (hrel _ (memLongT_eval hsm hmem hAns hlong))
          (hK'.add _ false (by rw [hcond, if_neg hshort]; simp))
          (fun _ => memClean_memLong hclean (by omega) (by omega) hos32) hw' hncA (fun _ hT => by cases hT)
        exact ⟨k, r, hk, hobs⟩
    · simp at h

theorem symRunT_sound {ev : EnvFlags} {cv : SV} {sel np : Nat} {call : Call} {ρ0 : Val}
    (hρ0 : ρ0.store = slotValue call.storage)
    (hcv : ∀ ρ : Val, SV.Rel ρ call (BitVec.ofNat 256 call.callvalue) cv)
    (o : Oracle) (m : Module) (A : TCallee) :
    ∀ (fuel budget nr na : Nat) (stack : List CReturn) (pos : Pos) (cenv : CEnv) (st : SState)
      (ph : Phase) (K : Facts) (cl : Bool) (out : TOutM),
      symRunT ev cv m sel np fuel budget nr na stack pos cenv st ph K cl = some out →
      ∀ (ρ : Val) (th : List (CReqV × TAns)) (w0 : List Event) (a : CAns) (ms : List Return) (env : Env)
        (s : State), TFacts cv sel np ρ call → EnvAsk ev o ρ → np ≤ na →
        CStackRel ρ call ms stack → CEnvRel ρ call env cenv → PhRel ρ o nr w0 a s st ph →
        K.Hold ρ → (cl = true → MemClean na st.mem) → WorldCount th w0 ph → NoCreate s.world →
        (∀ T, out = .tree T → OAnsT o A th ρ T) →
        ∃ k r, iterate (moduleBlock o call m) k (ms, pos, env, s) = some r ∧
          observe call r.2 r.1 = (out.res A th ρ0 ρ a).obs
  | 0, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [symRunT] at h
  | fuel + 1, budget, nr, na, stack, pos, cenv, st, ph, K, cl, out, h, ρ, th, w0, a, ms, env, s,
      hc, henv, hnp, hst, he, hs, hK, hcl, hw, hnc, hA => by
    simp only [symRunT] at h
    cases hx : symStepT ev cv m sel np nr na K stack pos cenv st ph cl with
    | none => simp [hx] at h
    | some x =>
      obtain ⟨x, cl'⟩ := x
      have hn := symStepT_sound (ρ0 := ρ0) hc hρ0 henv m hK hx hst he hs hnc
      have hcl' := symStepT_clean hx hcl
      have hph := symStepT_phase hx
      simp only [hx] at h
      cases x with
      | done T' =>
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨r, hr, hobs⟩ := hn
        exact ⟨1, r, iterate_inl hr, hobs⟩
      | bubble =>
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨r, hr, hobs⟩ := hn
        exact ⟨1, r, iterate_inl hr, hobs⟩
      | go stack' pos' cenv' st' ph' =>
        obtain ⟨ms', env', s', hr, hst', he', hs', hnc'⟩ := hn
        obtain ⟨k, r, hk, hobs⟩ := symRunT_sound hρ0 hcv o m A fuel budget nr na stack' pos' cenv' st' ph' K cl'
          out h ρ th w0 a ms' env' s' hc henv hnp hst' he' hs' hK (fun h1 => hcl' h1 st' rfl)
          (hw.of_isPre (hph ph' rfl)) hnc' hA
        exact ⟨k + 1, r, by rw [iterate_inr hr]; exact hk, hobs⟩
      | fork e stack' fn b yes no cenv' st' ph' =>
        obtain ⟨ms', env', s', hr, hst', he', hs', hnc'⟩ := hn
        have hw' := hw.of_isPre (hph ph' rfl)
        have hcl2 : cl' = true → MemClean na st'.mem := fun h1 => hcl' h1 st' rfl
        cases ht : symRunT ev cv m sel np fuel budget nr na stack' (.enter fn b yes) cenv' st' ph' (K.add e true) cl' with
        | none => simp [ht] at h
        | some t =>
          cases hf : symRunT ev cv m sel np fuel budget nr na stack' (.enter fn b no) cenv' st' ph' (K.add e false) cl' with
          | none => simp [ht, hf] at h
          | some f =>
            by_cases h0 : e.eval ρ = 0
            · simp only [h0, ite_true] at hr
              have hAf : ∀ T, f = .tree T → OAnsT o A th ρ T := by
                intro T hT
                subst hT
                cases t with
                | tree t' =>
                  simp only [ht, hf, Option.some.injEq] at h
                  have := hA _ h.symm
                  simpa [OAnsT, h0] using this
                | bubble => simp [ht, hf] at h
              obtain ⟨k, r, hk, hobs⟩ := symRunT_sound hρ0 hcv o m A fuel budget nr na stack' _ cenv' st' ph' _ cl'
                f hf ρ th w0 a ms' env' s' hc henv hnp hst' he' hs' (hK.add e false (by simp [h0])) hcl2 hw' hnc' hAf
              refine ⟨k + 1, r, by rw [iterate_inr hr]; exact hk, ?_⟩
              cases t <;> cases f <;> simp only [ht, hf, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
                simp only [TOutM.res, TTree.eval, h0, ite_true] at hobs ⊢ <;> exact hobs
            · simp only [h0, ite_false] at hr
              have hAt : ∀ T, t = .tree T → OAnsT o A th ρ T := by
                intro T hT
                subst hT
                cases f with
                | tree f' =>
                  simp only [ht, hf, Option.some.injEq] at h
                  have := hA _ h.symm
                  simpa [OAnsT, h0] using this
                | bubble => simp [ht, hf] at h
              obtain ⟨k, r, hk, hobs⟩ := symRunT_sound hρ0 hcv o m A fuel budget nr na stack' _ cenv' st' ph' _ cl'
                t ht ρ th w0 a ms' env' s' hc henv hnp hst' he' hs' (hK.add e true (by simp [h0])) hcl2 hw' hnc' hAt
              refine ⟨k + 1, r, by rw [iterate_inr hr]; exact hk, ?_⟩
              cases t <;> cases f <;> simp only [ht, hf, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
                simp only [TOutM.res, TTree.eval, h0, ite_false] at hobs ⊢ <;> exact hobs
      | callAt rq stack' dst pos' cenv' st' oo os =>
        obtain ⟨ms', env1, s1, seen, input, mem, ooW, osW, ph1, hxm, hst1, he1, hro, hph1, hs1, hmem, hoo, hos,
          htgt, hv, hin, hstat, hval, hnc1⟩ := hn
        subst hoo hos
        simp only at h
        split at h
        · rename_i hcnd
          obtain ⟨-, hcl1, hlogs, hos32⟩ := hcnd
          subst hcl1
          have hclean : MemClean na st'.mem := hcl' rfl st' rfl
          have hstS : StRel ρ s1 st' := hs1.readOk hro
          have hwc := WorldCount.calls (hw.of_isPre hph1) hro hs1
          split at h
          · rename_i t h1 h0
            simp only [Option.some.injEq] at h
            subst h
            obtain ⟨hOk, hNode, hRest⟩ := hA _ rfl
            obtain ⟨hAns, hstore⟩ := hNode s1.world seen input s1.storage s1.transient hwc hnc1 htgt hv hin hstS.store
            have hth : (th ++ [(rq.eval ρ, A th (rq.eval ρ) (Writes.store ρ st'.writes))]).length = th.length + 1 :=
              List.length_append ..
            have hstep : ∀ k r, iterate (moduleBlock o call m) k (ms', pos',
                bindDst env1 dst (some (callFlag o (s1.world ++ [.call .call seen input s1.storage s1.transient]))),
                called o .call s1 mem ooW osW (s1.world ++ [.call .call seen input s1.storage s1.transient])) =
                  some r → iterate (moduleBlock o call m) k (ms, pos, env, s) = some r := by
              intro k r hk
              cases k with
              | zero => simp [iterate] at hk
              | succ k =>
                simp only [iterate] at hk ⊢
                rw [hxm]
                exact hk
            cases hokA : (A th (rq.eval ρ) (Writes.store ρ st'.writes)).ok with
            | true =>
              obtain ⟨k, r, hk, hobs⟩ := symAfterT_sound (ρ0 := ρ0) hcv (symRunT_sound hρ0 hcv o m A fuel) h1 hc henv
                hnp hst1 he1 hstS hmem hos32 hK hclean hlogs hwc hnc1 hth hOk hAns (hstore hokA) (by rw [hokA]; rfl)
                (fun T hT => by cases hT; exact hRest)
              refine ⟨k, r, hstep k r hk, ?_⟩
              simp only [TOutM.res, TTree.eval, hokA, ↓reduceIte, rollback_rollback] at hobs ⊢
              exact hobs
            | false =>
              -- A failed call's storage never reaches the observable: run the failure side over the
              -- valuation that holds the oracle's storage after the call.
              let wc := s1.world ++ [.call .call seen input s1.storage s1.transient]
              let aF : TAns := { A th (rq.eval ρ) (Writes.store ρ st'.writes) with
                store := fun k => (o.storageAfter wc (BitVec.ofNat 256 k)).toNat }
              have hokF : (ρ.resumed na aF).Ok := by
                intro k
                show (o.storageAfter wc (BitVec.ofNat 256 (k % wordSize))).toNat % wordSize =
                  (o.storageAfter wc (BitVec.ofNat 256 k)).toNat
                rw [Nat.mod_eq_of_lt (BitVec.isLt _)]
                congr 2
                apply BitVec.eq_of_toNat_eq
                simp [wordSize]
              have hAnsF : AnsAt o na (ρ.resumed na aF) wc aF.c :=
                ⟨resumed_withAns ρ na aF, hAns.len, hAns.flag, hAns.size, hAns.byte⟩
              have hstoreF : ∀ k : Word, (o.storageAfter wc k).toNat = aF.store k.toNat := fun k => by
                show _ = (o.storageAfter wc (BitVec.ofNat 256 k.toNat)).toNat
                rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
              obtain ⟨k, r, hk, hobs⟩ := symAfterT_sound (ρ0 := ρ0) (aT := aF) hcv (symRunT_sound hρ0 hcv o m A fuel)
                h0 hc henv hnp hst1 he1 hstS hmem hos32 hK hclean hlogs hwc hnc1 hth hokF hAnsF hstoreF
                (by show 0 = if (A th (rq.eval ρ) (Writes.store ρ st'.writes)).ok then 1 else 0; rw [hokA]; rfl)
                (fun _ hT => by cases hT)
              refine ⟨k, r, hstep k r hk, ?_⟩
              simp only [TOutM.res, TTree.eval, hokA, Bool.false_eq_true, ↓reduceIte, rollback_bubble] at hobs ⊢
              exact hobs
          · simp at h
        · simp at h

/-- info: 'SolidCore.Refinement.Generic.symRunT_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms symRunT_sound

theorem memClean_entryStart (m : Module) (na : Nat) : MemClean na (symEntryStart m SState.initial).mem := by
  unfold symEntryStart
  split
  · exact memClean_symStart _ (memClean_initial na)
  · exact memClean_initial na

/-- **SolarTV's lowered MIR runs a module as its trace tree**: on a call that gives the trace run what
`CallFacts` says, under every oracle that the environment flag allows and that answers the calls each
path reaches as the callee `A` does (`OAnsT`), the fuel-free semantics shows the trace tree's result
for `A`, rolled back to the call's storage on failure. -/
theorem symTreeT_sound {sel np : Nat} {ρ : Val} {call : Call} (hc : CallFacts sel np ρ call)
    (o : Oracle) (m : Module) {fuel : Nat} {env : EnvFlags} (henv : EnvAsk env o ρ) {T : TTree}
    (h : symTreeT m sel np fuel env = some T) (A : TCallee) (hA : OAnsT o A [] ρ T) :
    (moduleSem o).run m call = some (rollback ρ (T.eval A [] ρ)).obs := by
  unfold symTreeT at h
  cases hr : symRunT env (.w (.lit 0)) m sel np fuel 2 np np [] (.enter m.entry 0 0) (fun _ => .v (.w (.lit 0)))
      (symEntryStart m SState.initial) .pre [] true with
  | none => simp [hr] at h
  | some out =>
    cases out with
    | bubble => simp [hr] at h
    | tree T' =>
      simp only [hr, Option.some.injEq] at h
      subst h
      have hs0 := (StRel.initial call hc.store hc.ok).entryStart m
      have hpre : PreRel ρ (m.startState (State.initial call)) (symEntryStart m SState.initial) :=
        ⟨hs0, by rw [startState_world]; rfl, by rw [startState_transient]; rfl⟩
      have hcv : ∀ ρ' : Val, SV.Rel ρ' call (BitVec.ofNat 256 call.callvalue) (.w (.lit 0)) := fun _ => by
        simp [SV.Rel, WExpr.eval, hc.value]
      obtain ⟨k, r, hk, hobs⟩ := symRunT_sound (ρ0 := ρ) hc.store hcv o m A fuel 2 np np [] _ _ _ .pre [] true
        (.tree T') hr ρ [] [] ⟨false, []⟩ [] _ _ (TFacts.of hc.at) henv le_rfl trivial (CEnvRel.zero ρ call) hpre
        (fun _ hp => absurd hp List.not_mem_nil) (fun _ => memClean_entryStart m np) rfl
        (by rw [startState_world]; exact noCreate_nil) (fun _ hT => by cases hT; exact hA)
      have e : moduleLayer.result o m call = some r := moduleLayer.result_of_ends ⟨k, hk⟩
      show (moduleLayer.result o m call).map _ = _
      rw [e]
      exact congrArg some hobs

/-- info: 'SolidCore.Refinement.Generic.symTreeT_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms symTreeT_sound

end SolidCore.Refinement.Generic
