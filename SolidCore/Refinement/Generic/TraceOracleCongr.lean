import SolidCore.Refinement.Generic.TraceMir

/-!
# A module that creates nothing runs alike under oracles that agree without creation

The trace stage holds under the oracle of a run's table by call (Solar/AssembleTraceTable.callOracle) and
the bytes edge under the CREATE bytes edge's oracle (`AssembleCreateRun.FO`), which answer alike on every world with
no creation (`OAgree`) and differ only after one. A lowered MIR module with no `CREATE` or `CREATE2` effect
(`modNoCreate`) never makes such a world, so its run is the same under both (`moduleRun_congr`):

* `apply_congr`, `execInsts_congr`: an effect, and instructions, that create nothing read two agreeing
  oracles alike on a world with no creation;
* `FNC`: a frame whose world has no creation and whose instructions still to run (a resumed block's,
  each pending return's) create nothing; `moduleBlock_congr` and `moduleBlock_fnc`: a step is the same under
  both oracles and keeps `FNC`;
* `moduleRun_congr`: the fuel-free run.
-/

namespace SolidCore.Refinement.Generic
open SolarTV SolarTV.Machine SolarTV.MIR.Lowered EvmRules

/-- Two oracles that answer alike on every world with no creation. -/
structure OAgree (o o' : Oracle) : Prop where
  env : ∀ w, NoCreate w → ∀ n a, o.env n w a = o'.env n w a
  result : ∀ w, NoCreate w → o.result w = o'.result w
  storageAfter : ∀ w, NoCreate w → o.storageAfter w = o'.storageAfter w
  transientAfter : ∀ w, NoCreate w → o.transientAfter w = o'.transientAfter w
  keccak : o.keccak = o'.keccak
  caller : o.caller = o'.caller

theorem noCreate_snoc_iff {w : List Event} {e : Event} (he : evCreates e = false) :
    NoCreate (w ++ [e]) ↔ NoCreate w :=
  ⟨fun h e' he' => h e' (List.mem_append_left _ he'), fun h => h.snoc he⟩

@[simp] theorem noCreate_snoc_call (w : List Event) (k : CallKind) (ops : List Word) (i : List Memory.Byte)
    (st tr : Word → Word) : NoCreate (w ++ [.call k ops i st tr]) ↔ NoCreate w := noCreate_snoc_iff rfl

@[simp] theorem noCreate_snoc_read (w : List Event) (n : String) : NoCreate (w ++ [.read n]) ↔ NoCreate w :=
  noCreate_snoc_iff rfl

@[simp] theorem noCreate_snoc_log (w : List Event) (t : List Word) (d : List Memory.Byte) :
    NoCreate (w ++ [.log t d]) ↔ NoCreate w := noCreate_snoc_iff rfl

theorem OAgree.callFlag {o o' : Oracle} (hA : OAgree o o') {w : List Event} (hw : NoCreate w) :
    callFlag o w = callFlag o' w := by
  simp only [SolarTV.Machine.callFlag, hA.result w hw]

theorem OAgree.called {o o' : Oracle} (hA : OAgree o o') (kind : CallKind) (s : State) (mem : Mem)
    (oo os : Word) {w : List Event} (hw : NoCreate w) :
    called o kind s mem oo os w = called o' kind s mem oo os w := by
  have e := hA.env w hw
  have h1 : returndataByte o w = returndataByte o' w := funext fun i => by simp only [returndataByte, e]
  have h2 : returndataSize o w = returndataSize o' w := by simp only [returndataSize, e]
  unfold SolarTV.Machine.called
  rw [h1, h2, hA.storageAfter w hw, hA.transientAfter w hw]

set_option maxHeartbeats 1000000 in
/-- **An effect that creates nothing reads two agreeing oracles alike** on a world with no creation. -/
theorem apply_congr {o o' : Oracle} (hA : OAgree o o') {call : Call} {eff : Effect}
    (hcr : effCreates eff = false) (args : List Word) {s : State} (hw : NoCreate s.world) :
    eff.apply o call args s = eff.apply o' call args s := by
  have e0 : ∀ n a, o.env n [] a = o'.env n [] a := hA.env _ noCreate_nil
  have e1 : ∀ n a, o.env n s.world a = o'.env n s.world a := hA.env _ hw
  have e2 : ∀ n a, o.env n (s.world ++ [.read "gas"]) a = o'.env n (s.world ++ [.read "gas"]) a :=
    hA.env _ ((noCreate_snoc_read _ _).mpr hw)
  have c1 : ∀ k ops i st tr n a, o.env n (s.world ++ [.call k ops i st tr]) a =
      o'.env n (s.world ++ [.call k ops i st tr]) a :=
    fun k ops i st tr => hA.env _ ((noCreate_snoc_call _ _ _ _ _ _).mpr hw)
  have c2 : ∀ k ops i st tr, o.result (s.world ++ [.call k ops i st tr]) =
      o'.result (s.world ++ [.call k ops i st tr]) :=
    fun k ops i st tr => hA.result _ ((noCreate_snoc_call _ _ _ _ _ _).mpr hw)
  have c3 : ∀ k ops i st tr, o.storageAfter (s.world ++ [.call k ops i st tr]) =
      o'.storageAfter (s.world ++ [.call k ops i st tr]) :=
    fun k ops i st tr => hA.storageAfter _ ((noCreate_snoc_call _ _ _ _ _ _).mpr hw)
  have c4 : ∀ k ops i st tr, o.transientAfter (s.world ++ [.call k ops i st tr]) =
      o'.transientAfter (s.world ++ [.call k ops i st tr]) :=
    fun k ops i st tr => hA.transientAfter _ ((noCreate_snoc_call _ _ _ _ _ _).mpr hw)
  unfold Effect.apply
  repeat' split
  all_goals first
    | rfl
    | (simp [effCreates] at hcr; done)
    | (simp only [e0, e1, e2, c1, c2, c3, c4, hA.keccak, hA.caller, immutableWord, immutableValue, codeByte,
        returndataSize, returndataByte, callFlag, called]; done)
    | (simp only [hA.callFlag ((noCreate_snoc_call _ _ _ _ _ _).mpr hw),
        hA.called _ _ _ _ _ ((noCreate_snoc_call _ _ _ _ _ _).mpr hw)]; done)
    | (simp only [returndataSize, e1] at *; simp_all)

/-! ## Instructions, segments and steps -/

/-- Instructions that create nothing. -/
def insNC (is : List Inst) : Bool := is.all fun i => !instCreates i

/-- **A lowered MIR module with no CREATE or CREATE2 effect.** -/
def modNoCreate (m : Module) : Bool := m.functions.all fun f => f.blocks.all fun b => insNC b.insts

theorem modNoCreate_block {m : Module} (h : modNoCreate m = true) {fn : Nat} {f : Function}
    (hf : m.functions[fn]? = some f) {b : Nat} {blk : Block} (hb : f.blocks[b]? = some blk) :
    insNC blk.insts = true := by
  unfold modNoCreate at h
  have h1 := List.all_eq_true.mp h f (List.mem_of_getElem? hf)
  exact List.all_eq_true.mp h1 blk (List.mem_of_getElem? hb)

/-- **Instructions that create nothing read two agreeing oracles alike**, from a world with no
creation. -/
theorem execInsts_congr {o o' : Oracle} (hA : OAgree o o') (call : Call) :
    ∀ (insts : List Inst) (env : Env) (s : State), insNC insts = true → NoCreate s.world →
      execInsts o call insts env s = execInsts o' call insts env s
  | [], _, _, _, _ => rfl
  | i :: rest, env, s, hall, hw => by
    simp only [insNC, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hall
    obtain ⟨hi, hrest⟩ := hall
    have hrest' : insNC rest = true := hrest
    cases i
    case effect dst eff args =>
      have hcr : effCreates eff = false := by simpa [instCreates] using hi
      simp only [execInsts]
      rw [apply_congr hA hcr _ hw]
      cases hap : eff.apply o' call (args.map (Operand.eval env)) s with
      | none => rfl
      | some p =>
        obtain ⟨res, s1⟩ := p
        exact execInsts_congr hA call rest _ s1 hrest' (apply_noCreate hcr hap hw)
    case alloc dst pl =>
      cases pl <;> simp only [execInsts] <;> exact execInsts_congr hA call rest _ _ hrest' hw
    case call => rfl
    all_goals
      simp only [execInsts]
      repeat' split
    all_goals first
      | rfl
      | exact execInsts_congr hA call rest _ _ hrest' hw

theorem execInsts_nc {o : Oracle} {call : Call} {insts : List Inst} {env env' : Env} {s s' : State}
    (h : execInsts o call insts env s = some (env', s')) (hi : insNC insts = true) (hw : NoCreate s.world) :
    NoCreate s'.world :=
  execInsts_noCreate insts env env' s s' hi h hw

theorem splitCall_nc : ∀ (insts : List Inst), insNC insts = true →
    insNC (splitCall insts).1 = true ∧
      ∀ d c a e p rest, (splitCall insts).2 = some (d, c, a, e, p, rest) → insNC rest = true
  | [], _ => ⟨rfl, fun _ _ _ _ _ _ h => by simp [splitCall] at h⟩
  | i :: rest, h => by
    simp only [insNC, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hi, hr⟩ := h
    cases i
    case call d c a e p =>
      refine ⟨rfl, fun _ _ _ _ _ r hs => ?_⟩
      simp only [splitCall, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨-, -, -, -, -, rfl⟩ := hs
      exact hr
    all_goals
      have ih := splitCall_nc rest hr
      refine ⟨?_, fun d c a e p r hs => ih.2 d c a e p r (by simpa [splitCall] using hs)⟩
      simp only [splitCall, insNC, List.all_cons, Bool.and_eq_true]
      exact ⟨hi, ih.1⟩

theorem publishResults_world (s : State) (pub : Option Word) (vs : List Word) :
    (publishResults s pub vs).world = s.world := by
  unfold publishResults; split <;> rfl

/-- A frame whose world has no creation and whose instructions still to run create nothing. -/
def FNC : Frame → Prop
  | (stack, pos, _, s) => NoCreate s.world ∧ (∀ r ∈ stack, insNC r.rest = true) ∧
      (match pos with
       | .resume _ _ is _ => insNC is = true
       | .enter .. => True)

/-- **A segment that creates nothing is the same under two agreeing oracles, and goes on to a frame
that creates nothing.** -/
theorem segment_congr {o o' : Oracle} (hA : OAgree o o') (call : Call) {m : Module} (hm : modNoCreate m = true)
    (stack : List Return) (fn b : Nat) (insts : List Inst) (term : Terminator) (env : Env) (s : State)
    (hi : insNC insts = true) (hw : NoCreate s.world) (hst : ∀ r ∈ stack, insNC r.rest = true) :
    segment o call m stack fn b insts term env s = segment o' call m stack fn b insts term env s ∧
      ∀ fr, segment o' call m stack fn b insts term env s = some (.inr fr) → FNC fr := by
  have hsp := splitCall_nc insts hi
  unfold segment
  cases hs : splitCall insts with
  | mk before next =>
  rw [hs] at hsp
  simp only at hsp
  obtain ⟨hbefore, hrest⟩ := hsp
  cases next with
  | some x =>
    obtain ⟨dst, callee, args, extras, publish, rest⟩ := x
    simp only
    rw [execInsts_congr hA call before env s hbefore hw]
    refine ⟨rfl, fun fr hfr => ?_⟩
    cases he : execInsts o' call before env s with
    | none => simp [he] at hfr
    | some q =>
      obtain ⟨env1, s1⟩ := q
      simp only [he] at hfr
      have hw1 := execInsts_nc he hbefore hw
      repeat' split at hfr
      all_goals first
        | (simp at hfr; done)
        | (simp only [Option.some.injEq, Sum.inr.injEq] at hfr
           subst hfr
           refine ⟨by rw [start_world]; exact hw1, fun r hr => ?_, trivial⟩
           rcases List.mem_cons.mp hr with rfl | hr
           · exact hrest _ _ _ _ _ _ rfl
           · exact hst r hr)
  | none =>
    simp only
    rw [execInsts_congr hA call before env s hbefore hw]
    refine ⟨rfl, fun fr hfr => ?_⟩
    cases he : execInsts o' call before env s with
    | none => simp [he] at hfr
    | some q =>
      obtain ⟨env1, s1⟩ := q
      simp only [he] at hfr
      have hw1 := execInsts_nc he hbefore hw
      repeat' split at hfr
      all_goals first
        | (simp at hfr; done)
        | (simp only [Option.some.injEq, Sum.inr.injEq] at hfr
           subst hfr
           first
             | exact ⟨hw1, hst, trivial⟩
             | exact ⟨by rw [start_world]; exact hw1, hst, trivial⟩)
        | (simp only [Option.some.injEq, Sum.inr.injEq] at hfr
           subst hfr
           subst_vars
           exact ⟨by rw [publishResults_world]; exact hw1,
             fun r hr => hst r (List.mem_cons_of_mem _ hr), hst _ List.mem_cons_self⟩)

/-- **A step of a module that creates nothing is the same under two agreeing oracles**, from a frame
that creates nothing, and goes on to one. -/
theorem moduleBlock_congr {o o' : Oracle} (hA : OAgree o o') (call : Call) {m : Module}
    (hm : modNoCreate m = true) (fr : Frame) (hfr : FNC fr) :
    moduleBlock o call m fr = moduleBlock o' call m fr ∧
      ∀ fr', moduleBlock o' call m fr = some (.inr fr') → FNC fr' := by
  obtain ⟨stack, pos, env, s⟩ := fr
  obtain ⟨hw, hst, hpos⟩ := hfr
  cases pos with
  | enter fn pred b =>
    simp only [moduleBlock]
    cases hf : m.functions[fn]? with
    | none => exact ⟨rfl, fun _ h => by simp at h⟩
    | some f =>
      simp only
      cases hb : f.blocks[b]? with
      | none => exact ⟨rfl, fun _ h => by simp at h⟩
      | some blk =>
        simp only
        cases hp : bindPhis env pred blk.phis env with
        | none => exact ⟨rfl, fun _ h => by simp at h⟩
        | some env1 =>
          simp only
          exact segment_congr hA call hm stack fn b blk.insts blk.term env1 s
            (modNoCreate_block hm hf hb) hw hst
  | resume fn b insts term =>
    simp only [moduleBlock]
    exact segment_congr hA call hm stack fn b insts term env s hpos hw hst

theorem iterate_congr {o o' : Oracle} (hA : OAgree o o') (call : Call) {m : Module} (hm : modNoCreate m = true) :
    ∀ (k : Nat) (fr : Frame), FNC fr →
      SolarTV.Machine.iterate (moduleBlock o call m) k fr = SolarTV.Machine.iterate (moduleBlock o' call m) k fr
  | 0, _, _ => rfl
  | k + 1, fr, hfr => by
    obtain ⟨he, hnext⟩ := moduleBlock_congr hA call hm fr hfr
    simp only [SolarTV.Machine.iterate, he]
    cases h : moduleBlock o' call m fr with
    | none => rfl
    | some x =>
      cases x with
      | inl r => rfl
      | inr y => exact iterate_congr hA call hm k y (hnext y h)

/-- **A lowered MIR module with no CREATE or CREATE2 effect runs alike under two oracles that agree
on every world with no creation.** -/
theorem moduleRun_congr {o o' : Oracle} (hA : OAgree o o') {m : Module} (hm : modNoCreate m = true)
    (call : Call) : (moduleSem o).run m call = (moduleSem o').run m call := by
  have hfr : FNC ([], .enter m.entry 0 0, fun _ => 0, m.startState (State.initial call)) :=
    ⟨by rw [startState_world]; exact noCreate_nil, fun _ h => absurd h List.not_mem_nil, trivial⟩
  have hrun : ∀ n, moduleLayer.run o m call n = moduleLayer.run o' m call n :=
    fun n => iterate_congr hA call hm n _ hfr
  have hE : ∀ r, moduleLayer.Ends o m call r ↔ moduleLayer.Ends o' m call r := fun r =>
    ⟨fun ⟨n, h⟩ => ⟨n, by rw [← hrun n]; exact h⟩, fun ⟨n, h⟩ => ⟨n, by rw [hrun n]; exact h⟩⟩
  have hres : moduleLayer.result o m call = moduleLayer.result o' m call := by
    cases ho : moduleLayer.result o m call with
    | some r => exact (moduleLayer.result_of_ends ((hE r).mp (moduleLayer.ends_of_result ho))).symm
    | none =>
      cases ho' : moduleLayer.result o' m call with
      | none => rfl
      | some r =>
        have := moduleLayer.result_of_ends ((hE r).mpr (moduleLayer.ends_of_result ho'))
        rw [ho] at this
        cases this
  show (moduleLayer.result o m call).map _ = (moduleLayer.result o' m call).map _
  rw [hres]

/-- info: 'SolidCore.Refinement.Generic.moduleRun_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms moduleRun_congr

end SolidCore.Refinement.Generic
