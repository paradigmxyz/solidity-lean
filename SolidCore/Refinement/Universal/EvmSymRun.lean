import SolidCore.Refinement.Universal.EvmSym
import SolidCore.Refinement.Generic.MirRun
import SolarTV.Composition

/-!
# The symbolic run of EVM IR is sound

`evmSymTree_sound`: on a call that gives the symbolic run what `Generic.CallFacts` says (no value,
call data of `4 + 32 * n` bytes whose words are the arguments and whose selector is `sel`,
storage `ρ.store`), under every oracle whose environment the flags ask for (`EnvAsk`), SolarTV's
EVM IR semantics `evmirSem o` runs the program to the result of the tree `evmSymTree` computes.
`evmSymTreeValue_sound` is the same for a call with a value other than 0 (`CallFactsAt .paid`).

The proof follows `Generic.MirRun`: a machine stack holds a symbolic stack word by word
(`ArgsRel`, so the two have the same length and every stack-limit check decides alike), the
machine state holds the symbolic state (`StRel`), and each instruction keeps them: word
operations through `symPure_sound` (`step_pure` puts EVM IR's stack operation in `evalPure`'s
form), effects and memory instructions through `symEffect_sound`, branches by the facts of the
path (`condLit_sound`, `condNorm_zero`). `evmSymExec_sound` runs a block's instructions given
that the run from each block it may reach is sound (`ContOk`), and `evmSymRun_sound` ties the knot
by induction on the fuel.
-/

namespace SolidCore.Refinement.Universal
open SolarTV SolarTV.Machine SolarTV.EVM.Program SolidCore.Refinement.Generic EvmRules

/-! ## Words -/

theorem mask_shift (x j : Nat) (hj : j ≤ 256) :
    x * 2 ^ j % wordSize / 2 ^ j = x % 2 ^ (256 - j) := by
  have hw : wordSize = 2 ^ (256 - j) * 2 ^ j := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hj]
  rw [hw, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (Nat.two_pow_pos j)]

theorem wNorm_eval (ρ : Val) (e : WExpr) : (wNorm e).eval ρ = e.eval ρ := by
  unfold wNorm
  split
  · rename_i k k' x
    split
    · rename_i hc
      obtain ⟨hkk, h0, h256⟩ := hc
      have hx := x.eval_lt ρ
      have hlt : 2 ^ (256 - k % wordSize) - 1 < wordSize := by
        have : 2 ^ (256 - k % wordSize) ≤ wordSize :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      simp only [WExpr.eval, BinOp.eval, Nat.mod_eq_of_lt hlt, ← hkk, h256, ite_true]
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx),
        Nat.mod_mod, mask_shift _ _ (by omega)]
      have : x.eval ρ % 2 ^ (256 - k % wordSize) < wordSize :=
        Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx
      rw [Nat.mod_eq_of_lt this]
    · rfl
  · rfl

/-- A word holds a symbolic value with its word in `wNorm`'s spelling. -/
theorem rel_svNorm {ρ : Val} {call : Call} {v : Word} {s : SV} (h : SV.Rel ρ call v s) :
    SV.Rel ρ call v (svNorm s) := by
  cases s with
  | w e => simp only [svNorm, SV.Rel] at h ⊢; rw [wNorm_eval]; exact h
  | cd0 => exact h
  | paid => exact h

theorem condLit_sound {ρ : Val} {K : Facts} (hK : K.Hold ρ) {e : WExpr} {v : Nat}
    (h : condLit K e = some v) : e.eval ρ = v % wordSize := by
  have hs := WExpr.eval_simp hK e
  unfold condLit at h
  split at h
  · rename_i v' he
    simp only [Option.some.injEq] at h
    subst h
    rw [← hs, he]
    rfl
  · rename_i a b he
    split at h
    · rename_i hab
      subst hab
      simp only [Option.some.injEq] at h
      subst h
      rw [← hs, he]
      have := a.eval_lt ρ
      simp only [WExpr.eval, BinOp.eval]
      rw [Nat.add_sub_cancel' (Nat.le_of_lt this), Nat.mod_self]
    · simp at h
  · rename_i a b he
    split at h
    · rename_i hab
      subst hab
      simp only [Option.some.injEq] at h
      subst h
      rw [← hs, he]
      simp [WExpr.eval, BinOp.eval]
    · simp at h
  · simp at h

theorem isZeroLit_eval {ρ : Val} {e : WExpr} (h : isZeroLit e = true) : e.eval ρ = 0 := by
  unfold isZeroLit at h
  split at h
  · simp only [beq_iff_eq] at h
    simp only [WExpr.eval, h]
  · simp at h

theorem condNorm_zero (ρ : Val) : ∀ e : WExpr, (condNorm e).eval ρ = 0 ↔ e.eval ρ = 0
  | .bin .or a b => by
    have ha := condNorm_zero ρ a
    have hb := condNorm_zero ρ b
    have hal := a.eval_lt ρ
    have hbl := b.eval_lt ρ
    have hor : (WExpr.bin .or a b).eval ρ = 0 ↔ a.eval ρ = 0 ∧ b.eval ρ = 0 := by
      simp only [WExpr.eval, BinOp.eval, Nat.mod_eq_of_lt (Nat.or_lt_two_pow hal hbl)]
      exact Nat.or_eq_zero_iff
    rw [hor]
    simp only [condNorm]
    split
    · rename_i hz
      have := isZeroLit_eval (ρ := ρ) hz
      rw [hb]
      exact ⟨fun h => ⟨ha.mp this, h⟩, fun h => h.2⟩
    · split
      · rename_i _ hz
        have := isZeroLit_eval (ρ := ρ) hz
        rw [ha]
        exact ⟨fun h => ⟨h, hb.mp this⟩, fun h => h.1⟩
      · have hal' := (condNorm a).eval_lt ρ
        have hbl' := (condNorm b).eval_lt ρ
        simp only [WExpr.eval, BinOp.eval, Nat.mod_eq_of_lt (Nat.or_lt_two_pow hal' hbl'),
          Nat.or_eq_zero_iff, ha, hb]
  | .lit _ | .arg _ | .init _ | .un _ _ | .bin .add _ _ | .bin .sub _ _ | .bin .mul _ _
  | .bin .div _ _ | .bin .lt _ _ | .bin .gt _ _ | .bin .eq _ _ | .bin .and _ _
  | .bin .xor _ _ | .bin .shl _ _ | .bin .shr _ _ | .bin .byte _ _ | .bin .mod _ _ | .sinit _ | .sel _ _ _
  | .hash _ _ | .caller => by simp only [condNorm]; exact eval_condMask ρ _

/-! ## Stacks -/

theorem argsRel_length {ρ : Val} {call : Call} :
    ∀ {xs : List Word} {ss : List SV}, ArgsRel ρ call xs ss → xs.length = ss.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [argsRel_length h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem argsRel_take {ρ : Val} {call : Call} :
    ∀ (k : Nat) {xs : List Word} {ss : List SV}, ArgsRel ρ call xs ss →
      ArgsRel ρ call (xs.take k) (ss.take k)
  | 0, _, _, _ => trivial
  | _ + 1, [], [], _ => trivial
  | k + 1, _ :: _, _ :: _, h => ⟨h.1, argsRel_take k h.2⟩
  | _ + 1, [], _ :: _, h => h.elim
  | _ + 1, _ :: _, [], h => h.elim

theorem argsRel_drop {ρ : Val} {call : Call} :
    ∀ (k : Nat) {xs : List Word} {ss : List SV}, ArgsRel ρ call xs ss →
      ArgsRel ρ call (xs.drop k) (ss.drop k)
  | 0, _, _, h => h
  | _ + 1, [], [], _ => trivial
  | k + 1, _ :: _, _ :: _, h => argsRel_drop k h.2
  | _ + 1, [], _ :: _, h => h.elim
  | _ + 1, _ :: _, [], h => h.elim

theorem argsRel_getElem? {ρ : Val} {call : Call} :
    ∀ (i : Nat) {xs : List Word} {ss : List SV} {v : SV}, ArgsRel ρ call xs ss → ss[i]? = some v →
      ∃ x, xs[i]? = some x ∧ SV.Rel ρ call x v
  | _, [], [], _, _, h => by simp at h
  | 0, x :: _, s :: _, v, hr, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨x, rfl, hr.1⟩
  | i + 1, _ :: _, _ :: _, _, hr, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact argsRel_getElem? i hr.2 h
  | _, [], _ :: _, _, hr, _ => hr.elim
  | _, _ :: _, [], _, hr, _ => hr.elim

theorem argsRel_set {ρ : Val} {call : Call} {x : Word} {v : SV} (hv : SV.Rel ρ call x v) :
    ∀ (i : Nat) {xs : List Word} {ss : List SV}, ArgsRel ρ call xs ss →
      ArgsRel ρ call (xs.set i x) (ss.set i v)
  | _, [], [], _ => trivial
  | 0, _ :: _, _ :: _, hr => ⟨hv, hr.2⟩
  | i + 1, _ :: _, _ :: _, hr => ⟨hr.1, argsRel_set hv i hr.2⟩
  | _, [], _ :: _, hr => hr.elim
  | _, _ :: _, [], hr => hr.elim

/-! ## Stack operations -/

/-- A word operation of `pureArity` on the stack is `evalPure` on its top operands. -/
theorem step_pure (ctx : EVM.Context) {op : EVM.Op} (h : 0 < pureArity op) (stack : List Word)
    (hl : pureArity op ≤ stack.length) :
    EVM.step ctx op stack =
      (MIR.Lowered.evalPure op (stack.take (pureArity op))).map (· :: stack.drop (pureArity op)) := by
  rcases stack with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
    cases op <;> simp only [pureArity, Nat.lt_irrefl, List.length_nil, List.length_cons] at h hl <;>
    (try omega) <;> rfl

/-- The context the stack operations of a call read: its call data size. -/
theorem context_calldataSize (o : Oracle) (call : Call) (s : State) :
    (context o call s).calldataSize = BitVec.ofNat 256 call.calldata.size := rfl

theorem stackPure_sound {cv : SV} {sel n : Nat} {ρ : Val} {call : Call}
    (hc : CallFactsAt cv sel n ρ call)
    {op : EVM.Op} {args : List Word} {sargs : List SV} {sv : SV}
    (h : stackPure sel op sargs = some sv) (hr : ArgsRel ρ call args sargs) :
    ∃ v, MIR.Lowered.evalPure op args = some v ∧ SV.Rel ρ call v sv := by
  unfold stackPure at h
  split at h
  · match args, hr with
    | [x, y], ⟨hx, hy, _⟩ =>
      exact symPure_sound (args := [y, x]) hc h ⟨hy, hx, trivial⟩
  · exact symPure_sound hc h hr

theorem evmSymPure_sound {cv : SV} {sel n : Nat} {ρ : Val} {call : Call}
    (hc : CallFactsAt cv sel n ρ call) (ctx : EVM.Context) {op : EVM.Op} {ss ss' : List SV}
    (h : evmSymPure sel op ss = some ss') {stack : List Word} (hr : ArgsRel ρ call stack ss) :
    ∃ stack', EVM.step ctx op stack = some stack' ∧ ArgsRel ρ call stack' ss' := by
  unfold evmSymPure at h
  split at h
  · rename_i hk
    obtain ⟨sv, hsv, rfl⟩ := Option.map_eq_some_iff.mp h
    have hlen := argsRel_length hr
    obtain ⟨v, hv, hrel⟩ := stackPure_sound hc hsv (argsRel_take (pureArity op) hr)
    refine ⟨v :: stack.drop (pureArity op), ?_, rel_svNorm hrel, argsRel_drop _ hr⟩
    rw [step_pure ctx hk.1 stack (by omega), hv]
    rfl
  · simp at h

theorem evmSymStack_sound {cv : SV} {sel n : Nat} {ρ : Val} {call : Call}
    (hc : CallFactsAt cv sel n ρ call) (ctx : EVM.Context)
    (hctx : ctx.calldataSize = BitVec.ofNat 256 call.calldata.size) {op : EVM.Op}
    {ss ss' : List SV} (h : evmSymStack sel n op ss = some ss') {stack : List Word}
    (hr : ArgsRel ρ call stack ss) :
    ∃ stack', EVM.step ctx op stack = some stack' ∧ ArgsRel ρ call stack' ss' := by
  unfold evmSymStack at h
  split at h
  · exact evmSymPure_sound hc ctx h hr
  · split at h
    · rename_i v _
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨v :: stack, rfl, ?_, hr⟩
      simp only [SV.Rel, WExpr.eval]
      exact (Nat.mod_eq_of_lt v.isLt).symm
    · rename_i a rest
      simp only [Option.some.injEq] at h
      subst h
      match stack, hr with
      | x :: xs, hr => exact ⟨xs, rfl, hr.2⟩
    · rename_i _ i _
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x, hx, hxr⟩ := argsRel_getElem? i.val hr hv
      exact ⟨x :: stack, by simp [EVM.step, hx], hxr, hr⟩
    · rename_i i a rest _
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
      match stack, hr with
      | y :: xs, hr =>
        obtain ⟨x, hx, hxr⟩ := argsRel_getElem? i.val hr.2 hv
        exact ⟨x :: xs.set i.val y, by simp [EVM.step, hx], hxr, argsRel_set hr.1 i.val hr.2⟩
    · simp only [Option.some.injEq] at h
      subst h
      refine ⟨ctx.calldataSize :: stack, rfl, ?_, hr⟩
      simp only [SV.Rel, WExpr.eval, hctx, BitVec.toNat_ofNat, hc.size]
    · simp at h

/-- A stack whose length passes a check passes it with every stack that holds the same values. -/
theorem stepChecked_of_step {ctx : EVM.Context} {op : EVM.Op} {stack stack' : List Word}
    (h : EVM.step ctx op stack = some stack') (hl : ¬ stack.length > 1024) :
    EVM.stepChecked ctx op stack =
      if stack'.length > 1024 then .error .overflow else .ok stack' := by
  unfold EVM.stepChecked
  simp only [hl, ite_false, h]

theorem evmSymOp_sound {ev : EnvFlags} {cv : SV} {sel n : Nat} {ρ : Val} {call : Call}
    (hc : CallFactsAt cv sel n ρ call) {o : Oracle} (henv : EnvAsk ev o ρ)
    {op : EVM.Memory.Op} {ss ss' : List SV} {st st' : SState}
    (h : evmSymOp ev cv sel n op ss st = some (ss', st')) {stack : List Word} {s : State}
    (hr : ArgsRel ρ call stack ss) (hs : StRel ρ s st) (hl : ¬ stack.length > 1024) :
    ∃ stack' m', ArgsRel ρ call stack' ss' ∧ StRel ρ { s with memory := m' } st' ∧
      stepOp (context o call s) op stack s.memory =
        if ss'.length > 1024 then .error .overflow else .ok (stack', m') := by
  have hlen := argsRel_length hr
  unfold evmSymOp at h
  split at h
  · rename_i op ss st
    obtain ⟨ss2, h2, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨stack', hst, hr'⟩ := evmSymStack_sound hc (context o call s)
      (context_calldataSize o call s) h2 hr
    refine ⟨stack', s.memory, hr', hs, ?_⟩
    unfold stepOp
    simp only [hl, ite_false]
    rw [stepChecked_of_step hst hl, argsRel_length hr']
    split <;> rfl
  · rename_i a rest st
    split at h
    · rename_i v st2 he
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      match stack, hr with
      | x :: xs, hr =>
        obtain ⟨res', s', happ, hres, hs'⟩ := symEffect_sound hc henv he (args := [x]) ⟨hr.1, trivial⟩ hs
        simp only [Effect.apply, Option.some.injEq, Prod.mk.injEq] at happ
        obtain ⟨rfl, rfl⟩ := happ
        refine ⟨s.memory.load x.toNat :: xs, s.memory.expand x.toNat 32, ⟨hres, hr.2⟩, hs', ?_⟩
        split
        · rename_i hgt
          simp only [List.length_cons] at hlen hl hgt
          omega
        · unfold stepOp
          simp only [hl, ite_false]
    · simp at h
  · rename_i a b rest st
    split at h
    · rename_i st2 he
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      match stack, hr with
      | x :: y :: xs, hr =>
        obtain ⟨res', s', happ, hres, hs'⟩ :=
          symEffect_sound hc henv he (args := [x, y]) ⟨hr.1, hr.2.1, trivial⟩ hs
        simp only [Effect.apply, Option.some.injEq, Prod.mk.injEq] at happ
        obtain ⟨rfl, rfl⟩ := happ
        refine ⟨xs, s.memory.store x.toNat y, hr.2.2, hs', ?_⟩
        split
        · rename_i hgt
          simp only [List.length_cons] at hlen hl hgt
          omega
        · unfold stepOp
          simp only [hl, ite_false]
    · simp at h
  · simp at h

/-! ## Blocks -/

theorem observe_invalid {cv : SV} {sel n : Nat} {ρ : Val} {call : Call}
    (hc : CallFactsAt cv sel n ρ call) (s : State) :
    observe call s .invalid = (invalidT.eval ρ).obs := by
  simp only [observe, invalidT, Tree.eval, Res.obs, hc.store, Bool.false_eq_true, ite_false,
    List.map_nil]

theorem observe_stop {cv : SV} {sel n : Nat} {ρ : Val} {call : Call}
    (hc : CallFactsAt cv sel n ρ call) {s : State} {st : SState} (hs : StRel ρ s st) :
    observe call s .stop = ((Tree.halt true [] st.writes st.logs).eval ρ).obs := by
  simp only [observe, Tree.eval, Res.obs, ite_true, hs.world, storageOf_eq hc hs, List.map_nil]

/-- Where a block's run lands, with the fuel left for the blocks after it: its end, or the end the
run reaches from the next block. -/
def Lands (o : Oracle) (call : Call) (q : Program) (fuel : Nat) :
    (Halt × State) ⊕ (Nat × List Word × State) → Halt × State → Prop
  | .inl r', r => r' = r
  | .inr nx, r => iterate (block o call q) fuel nx = some r

/-- What a block's run gives, held by a tree: it lands in an end that shows the tree's result. -/
def ExecOk (ρ : Val) (call : Call) (o : Oracle) (q : Program) (fuel : Nat)
    (x : (Halt × State) ⊕ (Nat × List Word × State)) (T : Tree) : Prop :=
  ∃ r, Lands o call q fuel x r ∧ observe call r.2 r.1 = (T.eval ρ).obs

/-- A continuation is sound: the tree it computes for a block, a stack and a state is the end
the program's run reaches, with the fuel, from every machine stack and state that hold them. -/
def ContOk (ρ : Val) (call : Call) (o : Oracle) (q : Program) (fuel : Nat)
    (k : Nat → List SV → SState → Facts → Option Tree) : Prop :=
  ∀ b ss st K T, k b ss st K = some T → K.Hold ρ → ∀ stack s, ArgsRel ρ call stack ss →
    StRel ρ s st → ∃ r, iterate (block o call q) fuel (b, stack, s) = some r ∧
      observe call r.2 r.1 = (T.eval ρ).obs

theorem execOk_invalid {cv : SV} {sel n : Nat} {ρ : Val} {call : Call}
    (hc : CallFactsAt cv sel n ρ call) (o : Oracle) (q : Program) (fuel : Nat) (s : State) :
    ExecOk ρ call o q fuel (.inl (.invalid, s)) invalidT :=
  ⟨_, rfl, observe_invalid hc s⟩

theorem execOk_inr {ρ : Val} {call : Call} {o : Oracle} {q : Program} {fuel : Nat}
    {k : Nat → List SV → SState → Facts → Option Tree} (hk : ContOk ρ call o q fuel k)
    {b : Nat} {ss : List SV} {st : SState} {K : Facts} {T : Tree} (h : k b ss st K = some T)
    (hK : K.Hold ρ) {stack : List Word} {s : State} (hr : ArgsRel ρ call stack ss)
    (hs : StRel ρ s st) : ExecOk ρ call o q fuel (.inr (b, stack, s)) T :=
  hk b ss st K T h hK stack s hr hs

/-- A word that holds the constant `t` numbers the block `t % 2 ^ 256`. -/
theorem toNat_lit {ρ : Val} {call : Call} {x : Word} {t : Nat} (h : SV.Rel ρ call x (.w (.lit t))) :
    x.toNat = t % wordSize := h

/-- A branch's sides, for a word of the path whose zero-ness `c` shares. -/
theorem execOk_ite {ρ : Val} {call : Call} {o : Oracle} {q : Program} {fuel : Nat}
    {x : Word} {e c : WExpr} (hx : SV.Rel ρ call x (.w e)) (hce : c.eval ρ = 0 ↔ e.eval ρ = 0)
    {yes no : Tree} {xa xb : (Halt × State) ⊕ (Nat × List Word × State)}
    (ha : c.eval ρ ≠ 0 → ExecOk ρ call o q fuel xa yes)
    (hb : c.eval ρ = 0 → ExecOk ρ call o q fuel xb no) :
    ExecOk ρ call o q fuel (if x = 0 then xb else xa) (.ite c yes no) := by
  have hz := rel_zero_iff hx
  by_cases h0 : c.eval ρ = 0
  · have : x = 0 := hz.mpr (hce.mp h0)
    obtain ⟨r, hl, ho⟩ := hb h0
    refine ⟨r, ?_, by simp only [Tree.eval, h0, ite_true]; exact ho⟩
    split
    · exact hl
    · contradiction
  · have : ¬ x = 0 := fun h => h0 (hce.mpr (hz.mp h))
    obtain ⟨r, hl, ho⟩ := ha h0
    refine ⟨r, ?_, by simp only [Tree.eval, h0, ite_false]; exact ho⟩
    split
    · contradiction
    · exact hl

theorem cond_zero {ρ : Val} {K : Facts} (hK : K.Hold ρ) (e : WExpr) :
    (condNorm (e.simp K)).eval ρ = 0 ↔ e.eval ρ = 0 := by
  rw [condNorm_zero, WExpr.eval_simp hK]

/-- **A block's instructions run as the symbolic run says**, given that the run from each block a
transfer reaches is sound. -/
theorem evmSymExec_sound {ev : EnvFlags} {cv : SV} {sel n : Nat} {ρ : Val} {call : Call}
    (hc : CallFactsAt cv sel n ρ call) {o : Oracle} (henv : EnvAsk ev o ρ) (q : Program)
    {fuel : Nat} {k : Nat → List SV → SState → Facts → Option Tree}
    (hk : ContOk ρ call o q fuel k) (b : Nat) :
    ∀ (instrs : List Instr) (ss : List SV) (st : SState) (K : Facts) (T : Tree),
      evmSymExec ev cv sel n k b instrs ss st K = some T → K.Hold ρ →
      ∀ stack s, ArgsRel ρ call stack ss → StRel ρ s st →
        ExecOk ρ call o q fuel (EVM.Program.exec o call b instrs stack s) T
  | [], ss, st, K, T, h, hK, stack, s, hr, hs => by
    simp only [evmSymExec] at h
    exact execOk_inr hk h hK hr hs
  | .op op :: rest, ss, st, K, T, h, hK, stack, s, hr, hs => by
    have hlen := argsRel_length hr
    simp only [evmSymExec] at h
    by_cases hl : ss.length > 1024
    · simp only [hl, ite_true, Option.some.injEq] at h
      subst h
      have : stepOp (context o call s) op stack s.memory = .error .overflow := by
        unfold stepOp
        split
        · rfl
        · omega
      simp only [EVM.Program.exec, this]
      exact execOk_invalid hc o q fuel s
    · simp only [hl, ite_false] at h
      cases hop : evmSymOp ev cv sel n op ss st with
      | none => simp [hop] at h
      | some p =>
        obtain ⟨ss', st'⟩ := p
        simp only [hop] at h
        obtain ⟨stack', m', hr', hs', hstep⟩ := evmSymOp_sound hc henv hop hr hs (by omega)
        by_cases hl2 : ss'.length > 1024
        · simp only [hl2, ite_true, Option.some.injEq] at h hstep
          subst h
          simp only [EVM.Program.exec, hstep]
          exact execOk_invalid hc o q fuel s
        · simp only [hl2, ite_false] at h hstep
          simp only [EVM.Program.exec, hstep]
          exact evmSymExec_sound hc henv q hk b rest ss' st' K T h hK stack' _ hr' hs'
  | .effect eff arity :: rest, ss, st, K, T, h, hK, stack, s, hr, hs => by
    have hlen := argsRel_length hr
    simp only [evmSymExec] at h
    by_cases hl : ss.length < arity
    · simp only [hl, ite_true, Option.some.injEq] at h
      subst h
      have : stack.length < arity := by omega
      simp only [EVM.Program.exec, this, ite_true]
      exact execOk_invalid hc o q fuel s
    · simp only [hl, ite_false] at h
      have hl' : ¬ stack.length < arity := by omega
      cases he : symEffect ev cv n eff (ss.take arity) st with
      | none => simp [he] at h
      | some p =>
        obtain ⟨res, st'⟩ := p
        simp only [he] at h
        obtain ⟨res', s', happ, hres, hs'⟩ :=
          symEffect_sound hc henv he (argsRel_take arity hr) hs
        have hd := argsRel_drop arity hr
        cases res' <;> cases res <;> simp only [OptRel] at hres
        · -- no result
          simp only [pushRes] at h
          have hdl := argsRel_length hd
          by_cases hl2 : (ss.drop arity).length > 1024
          · simp only [hl2, ite_true, Option.some.injEq] at h
            subst h
            simp only [EVM.Program.exec, hl', ite_false, happ, hdl, hl2, ite_true]
            exact execOk_invalid hc o q fuel s'
          · simp only [hl2, ite_false] at h
            simp only [EVM.Program.exec, hl', ite_false, happ, hdl, hl2]
            exact evmSymExec_sound hc henv q hk b rest _ st' K T h hK _ s' hd hs'
        · -- a result
          rename_i v sv
          simp only [pushRes] at h
          have hdl := argsRel_length hd
          by_cases hl2 : (sv :: ss.drop arity).length > 1024
          · simp only [hl2, ite_true, Option.some.injEq] at h
            subst h
            have : (v :: stack.drop arity).length > 1024 := by
              simp only [List.length_cons] at hl2 ⊢; omega
            simp only [EVM.Program.exec, hl', ite_false, happ, this, ite_true]
            exact execOk_invalid hc o q fuel s'
          · simp only [hl2, ite_false] at h
            have : ¬ (v :: stack.drop arity).length > 1024 := by
              simp only [List.length_cons] at hl2 ⊢; omega
            simp only [EVM.Program.exec, hl', ite_false, happ, this]
            exact evmSymExec_sound hc henv q hk b rest _ st' K T h hK _ s' ⟨hres, hd⟩ hs'
  | .jump t :: rest, ss, st, K, T, h, hK, stack, s, hr, hs => by
    have hlen := argsRel_length hr
    simp only [evmSymExec] at h
    by_cases hl : ss.length + 1 > 1024
    · simp only [hl, ite_true, Option.some.injEq] at h
      subst h
      have : stack.length + 1 > 1024 := by omega
      simp only [EVM.Program.exec, this, ite_true]
      exact execOk_invalid hc o q fuel s
    · simp only [hl, ite_false] at h
      have : ¬ stack.length + 1 > 1024 := by omega
      simp only [EVM.Program.exec, this, ite_false]
      exact execOk_inr hk h hK hr hs
  | .jumpi t :: rest, ss, st, K, T, h, hK, stack, s, hr, hs => by
    have hlen := argsRel_length hr
    simp only [evmSymExec] at h
    by_cases hl : ss.length + 1 > 1024
    · simp only [hl, ite_true, Option.some.injEq] at h
      subst h
      have : stack.length + 1 > 1024 := by omega
      simp only [EVM.Program.exec, this, ite_true]
      exact execOk_invalid hc o q fuel s
    · simp only [hl, ite_false] at h
      have hl' : ¬ stack.length + 1 > 1024 := by omega
      simp only [EVM.Program.exec, hl', ite_false]
      rcases ss with _ | ⟨sv, ss0⟩
      · simp at h
      rcases stack with _ | ⟨x, xs⟩
      · exact hr.elim
      cases sv with
      | cd0 => simp at h
      | paid =>
        simp only at h
        have hx0 : ¬ x = 0 := hr.1
        simp only [hx0, ite_false]
        exact execOk_inr hk h hK hr.2 hs
      | w e =>
        simp only at h
        cases hcl : condLit K e with
        | some v =>
          simp only [hcl] at h
          have hev := condLit_sound hK hcl
          have hz := rel_zero_iff hr.1
          by_cases hv : v % wordSize = 0
          · simp only [hv, ite_true] at h
            have hx0 : x = 0 := hz.mpr (by rw [hev, hv])
            simp only [hx0, ite_true]
            exact evmSymExec_sound hc henv q hk b rest ss0 st K T h hK xs s hr.2 hs
          · simp only [hv, ite_false] at h
            have hx0 : ¬ x = 0 := fun h0 => hv (by rw [← hev]; exact hz.mp h0)
            simp only [hx0, ite_false]
            exact execOk_inr hk h hK hr.2 hs
        | none =>
          simp only [hcl] at h
          cases hy : k t ss0 st (K.add (condNorm (e.simp K)) true) with
          | none => simp [hy] at h
          | some yes =>
            cases hn : evmSymExec ev cv sel n k b rest ss0 st (K.add (condNorm (e.simp K)) false) with
            | none => simp [hy, hn] at h
            | some no =>
              simp only [hy, hn, Option.some.injEq] at h
              subst h
              exact execOk_ite hr.1 (cond_zero hK e)
                (fun h0 => execOk_inr hk hy (hK.add _ true (by simp [h0])) hr.2 hs)
                (fun h0 => evmSymExec_sound hc henv q hk b rest ss0 st _ no hn
                  (hK.add _ false (by simp [h0])) xs s hr.2 hs)
  | .pushLabel t :: rest, ss, st, K, T, h, hK, stack, s, hr, hs => by
    have hlen := argsRel_length hr
    simp only [evmSymExec] at h
    by_cases hl : ss.length + 1 > 1024
    · simp only [hl, ite_true, Option.some.injEq] at h
      subst h
      have : stack.length + 1 > 1024 := by omega
      simp only [EVM.Program.exec, this, ite_true]
      exact execOk_invalid hc o q fuel s
    · simp only [hl, ite_false] at h
      have : ¬ stack.length + 1 > 1024 := by omega
      simp only [EVM.Program.exec, this, ite_false]
      refine evmSymExec_sound hc henv q hk b rest _ st K T h hK _ s ⟨?_, hr⟩ hs
      simp only [SV.Rel, WExpr.eval, BitVec.toNat_ofNat]
  | .jumpDyn :: rest, ss, st, K, T, h, hK, stack, s, hr, hs => by
    simp only [evmSymExec] at h
    split at h
    · rename_i t ss0
      match stack, hr with
      | x :: xs, hr =>
        simp only [EVM.Program.exec, toNat_lit hr.1]
        exact execOk_inr hk h hK hr.2 hs
    · simp at h
  | .jumpiDyn :: rest, ss, st, K, T, h, hK, stack, s, hr, hs => by
    simp only [evmSymExec] at h
    split at h
    · rename_i t e ss0
      match stack, hr with
      | x :: y :: xs, hr =>
        simp only [EVM.Program.exec, toNat_lit hr.1]
        cases hcl : condLit K e with
        | some v =>
          simp only [hcl] at h
          have hev := condLit_sound hK hcl
          have hz := rel_zero_iff hr.2.1
          by_cases hv : v % wordSize = 0
          · simp only [hv, ite_true] at h
            have hy0 : y = 0 := hz.mpr (by rw [hev, hv])
            simp only [hy0, ite_true]
            exact evmSymExec_sound hc henv q hk b rest ss0 st K T h hK xs s hr.2.2 hs
          · simp only [hv, ite_false] at h
            have hy0 : ¬ y = 0 := fun h0 => hv (by rw [← hev]; exact hz.mp h0)
            simp only [hy0, ite_false]
            exact execOk_inr hk h hK hr.2.2 hs
        | none =>
          simp only [hcl] at h
          cases hy : k (t % wordSize) ss0 st (K.add (condNorm (e.simp K)) true) with
          | none => simp [hy] at h
          | some yes =>
            cases hn : evmSymExec ev cv sel n k b rest ss0 st (K.add (condNorm (e.simp K)) false) with
            | none => simp [hy, hn] at h
            | some no =>
              simp only [hy, hn, Option.some.injEq] at h
              subst h
              exact execOk_ite hr.2.1 (cond_zero hK e)
                (fun h0 => execOk_inr hk hy (hK.add _ true (by simp [h0])) hr.2.2 hs)
                (fun h0 => evmSymExec_sound hc henv q hk b rest ss0 st _ no hn
                  (hK.add _ false (by simp [h0])) xs s hr.2.2 hs)
    · rename_i t ss0
      match stack, hr with
      | x :: y :: xs, hr =>
        have hy0 : ¬ y = 0 := hr.2.1
        simp only [EVM.Program.exec, toNat_lit hr.1, hy0, ite_false]
        exact execOk_inr hk h hK hr.2.2 hs
    · simp at h
  | .jumpTable targets :: rest, ss, st, K, T, h, hK, stack, s, hr, hs => by
    simp only [evmSymExec] at h
    split at h
    · rename_i i ss0
      match stack, hr with
      | x :: xs, hr =>
        simp only [EVM.Program.exec, toNat_lit hr.1]
        split at h
        · rename_i t ht
          simp only [ht]
          exact execOk_inr hk h hK hr.2 hs
        · rename_i ht
          simp only [Option.some.injEq] at h
          subst h
          simp only [ht]
          exact execOk_invalid hc o q fuel s
    · simp at h
  | .stop :: rest, ss, st, K, T, h, hK, stack, s, hr, hs => by
    simp only [evmSymExec, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, observe_stop hc hs⟩
  | .ret :: rest, ss, st, K, T, h, hK, stack, s, hr, hs => by
    simp only [evmSymExec] at h
    split at h
    · rename_i ov sv tail
      simp only [Option.some.injEq] at h
      subst h
      match stack, hr with
      | x :: y :: xs, hr =>
        refine ⟨_, rfl, ?_⟩
        simp only [output, observe, Tree.eval, Res.obs, ite_true, toNat_lit hr.1,
          toNat_lit hr.2.1, Bool.false_eq_true, ite_false]
        congr 1
        · exact read_eq hs _ (bytes_expand _ _ _) _ _
        · exact hs.world
        · exact storageOf_eq hc (s := s) hs
    · simp at h
  | .revert :: rest, ss, st, K, T, h, hK, stack, s, hr, hs => by
    simp only [evmSymExec] at h
    split at h
    · rename_i ov sv tail
      simp only [Option.some.injEq] at h
      subst h
      match stack, hr with
      | x :: y :: xs, hr =>
        refine ⟨_, rfl, ?_⟩
        simp only [output, observe, Tree.eval, Res.obs, ite_true, toNat_lit hr.1,
          toNat_lit hr.2.1, hc.store, Bool.false_eq_true, ite_false]
        congr 1
        exact read_eq hs _ (bytes_expand _ _ _) _ _
    · simp at h
  | .invalid :: rest, ss, st, K, T, h, hK, stack, s, hr, hs => by
    simp only [evmSymExec, Option.some.injEq] at h
    subst h
    exact execOk_invalid hc o q fuel s

/-! ## Runs -/

/-- **The symbolic run is sound**: with any fuel, the tree the symbolic run computes from a block,
a stack and a state is the end the program's run reaches from every machine stack and state that
hold them, on a path whose facts hold, under every oracle the flags allow. -/
theorem evmSymRun_sound {ev : EnvFlags} {cv : SV} {sel n : Nat} {ρ : Val} {call : Call}
    (hc : CallFactsAt cv sel n ρ call) (o : Oracle) (henv : EnvAsk ev o ρ) (q : Program) :
    ∀ fuel : Nat, ContOk ρ call o q fuel (evmSymRun ev cv q sel n fuel)
  | 0 => fun _ _ _ _ _ h => by simp [evmSymRun] at h
  | fuel + 1 => fun b ss st K T h hK stack s hr hs => by
    simp only [evmSymRun] at h
    cases hb : q.blocks[b]? with
    | none =>
      simp only [hb, Option.some.injEq] at h
      subst h
      refine ⟨(if b = q.blocks.length then .stop else .invalid, s),
        by simp only [iterate, block, hb], ?_⟩
      by_cases hbl : b = q.blocks.length
      · simp only [hbl, ite_true]
        exact observe_stop hc hs
      · simp only [hbl, ite_false]
        exact observe_invalid hc s
    | some instrs =>
      simp only [hb] at h
      obtain ⟨r, hl, ho⟩ := evmSymExec_sound hc henv q (evmSymRun_sound hc o henv q fuel) b instrs
        ss st K T h hK stack s hr hs
      refine ⟨r, ?_, ho⟩
      simp only [iterate, block, hb]
      cases hx : EVM.Program.exec o call b instrs stack s with
      | inl r' =>
        rw [hx] at hl
        simp only [Lands] at hl
        subst hl
        rfl
      | inr nx =>
        rw [hx] at hl
        exact hl

/-- The run from block 0 with an empty stack, whose value is `cv`, is sound on a call that gives it
what `CallFactsAt` says. -/
theorem evmSymRun_entry_sound {ev : EnvFlags} {cv : SV} {sel n : Nat} {ρ : Val} {call : Call}
    (hc : CallFactsAt cv sel n ρ call) (o : Oracle) (henv : EnvAsk ev o ρ) (q : Program)
    {fuel : Nat} {T : Tree} (h : evmSymRun ev cv q sel n fuel 0 [] SState.initial [] = some T) :
    (SolarTV.evmirSem o).run q call = some (T.eval ρ).obs := by
  obtain ⟨r, hk, hr⟩ := evmSymRun_sound hc o henv q fuel 0 [] _ [] T h
    (fun _ hp => absurd hp List.not_mem_nil) [] (State.initial call) trivial
    (StRel.initial call hc.store hc.ok)
  have e : EVM.Program.layer.result o q call = some r := EVM.Program.layer.result_of_ends ⟨fuel, hk⟩
  show (EVM.Program.layer.result o q call).map _ = _
  rw [e, ← hr]
  rfl

/-- **SolarTV's EVM IR runs a program as its symbolic tree**: on a call that gives the symbolic
run what `CallFacts` says, under every oracle that gives the flags what `EnvAsk` says they ask, the
fuel-free semantics shows the result of the tree `evmSymTree` computes. -/
theorem evmSymTree_sound {sel n : Nat} {ρ : Val} {call : Call} (hc : CallFacts sel n ρ call)
    (o : Oracle) (q : Program) {fuel : Nat} {env : EnvFlags} (henv : EnvAsk env o ρ) {T : Tree}
    (h : evmSymTree q sel n fuel env = some T) :
    (SolarTV.evmirSem o).run q call = some (T.eval ρ).obs := by
  unfold evmSymTree at h
  exact evmSymRun_entry_sound hc.at o henv q h

/-- **SolarTV's EVM IR runs a program as its symbolic tree with a value**: on a call with a value
other than 0 that gives the symbolic run the rest of what `CallFacts` says, under every oracle
that gives the flags what `EnvAsk` says they ask, the fuel-free semantics shows the result of the
tree `evmSymTreeValue` computes. -/
theorem evmSymTreeValue_sound {sel n : Nat} {ρ : Val} {call : Call}
    (hc : CallFactsAt .paid sel n ρ call) (o : Oracle) (q : Program) {fuel : Nat}
    {env : EnvFlags} (henv : EnvAsk env o ρ) {T : Tree}
    (h : evmSymTreeValue q sel n fuel env = some T) :
    (SolarTV.evmirSem o).run q call = some (T.eval ρ).obs := by
  unfold evmSymTreeValue at h
  exact evmSymRun_entry_sound hc o henv q h

/-- **The run of a program its symbolic tree describes ends within the run's fuel**: from block 0
with an empty stack, SolarTV's EVM IR run reaches, within `fuel` blocks, an end that shows the tree's
result. A fuel-indexed form of `evmSymTree_sound`, for checkers (such as the assembler's with gas)
that need to know how many blocks a run takes. -/
theorem evmSymTree_ends {sel n : Nat} {ρ : Val} {call : Call} (hc : CallFacts sel n ρ call)
    (o : Oracle) (q : Program) {fuel : Nat} {env : EnvFlags} (henv : EnvAsk env o ρ) {T : Tree}
    (h : evmSymTree q sel n fuel env = some T) :
    ∃ r, iterate (block o call q) fuel (0, [], State.initial call) = some r ∧
      observe call r.2 r.1 = (T.eval ρ).obs :=
  evmSymRun_sound hc.at o henv q fuel 0 [] _ [] T h (fun _ hp => absurd hp List.not_mem_nil) []
    (State.initial call) trivial (StRel.initial call hc.store hc.ok)

/-- `evmSymTree_ends` for a call with a value other than 0 and the tree `evmSymTreeValue`
computes. -/
theorem evmSymTreeValue_ends {sel n : Nat} {ρ : Val} {call : Call}
    (hc : CallFactsAt .paid sel n ρ call) (o : Oracle) (q : Program) {fuel : Nat}
    {env : EnvFlags} (henv : EnvAsk env o ρ) {T : Tree}
    (h : evmSymTreeValue q sel n fuel env = some T) :
    ∃ r, iterate (block o call q) fuel (0, [], State.initial call) = some r ∧
      observe call r.2 r.1 = (T.eval ρ).obs :=
  evmSymRun_sound hc o henv q fuel 0 [] _ [] T h (fun _ hp => absurd hp List.not_mem_nil) []
    (State.initial call) trivial (StRel.initial call hc.store hc.ok)

/--
info: 'SolidCore.Refinement.Universal.evmSymTree_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms evmSymTree_sound

/--
info: 'SolidCore.Refinement.Universal.evmSymTreeValue_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms evmSymTreeValue_sound

/--
info: 'SolidCore.Refinement.Universal.evmSymTree_ends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms evmSymTree_ends

/--
info: 'SolidCore.Refinement.Universal.evmSymTreeValue_ends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms evmSymTreeValue_ends

end SolidCore.Refinement.Universal
