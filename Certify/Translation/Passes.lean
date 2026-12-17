import Certify.Translation.Cost

/-!
# Composition without a termination premise

The interface between passes is agreement on the existence of *each result*.
A proof about a loop can use the two simulations of its cut points. An acyclic
pass can instead use the equation checked by symbolic execution. Neither an
invariant nor a ranking function belongs in the statement of a pass.

On this route the source need not have a uniform fuel, and there need not be a
uniform gas bound. A source result has a finite execution in the final IR; that
execution determines its own gas threshold. Conversely the assembly simulation
recovers a finite execution from a successful execution of the bytes. In
particular it is not enough to prove only that target successes are safe.
-/

namespace Certify.Translation
open SolidCore.Solidity SolidCore.Refinement SolidCore.Refinement.Universal SolarTV

/-- The semantics of a pass may be partial. It is indexed by the actual caller. -/
abbrev Behavior := Nat → Call → Observable → Prop

def OnCalls (c : TypeCheck.CheckedContract) (P : Nat → Call → Prop) : Prop :=
  ∀ a, a < 2 ^ 160 → a ≠ selfAddress → ∀ call, Certificate.valid c call → P a call

def rowResult (r : Row) : Behavior :=
  fun a call obs => r.run (oracleFrom a) call = some obs

def Edge (c : TypeCheck.CheckedContract) (left right : Behavior) : Prop :=
  OnCalls c fun a call => ∀ obs, left a call obs ↔ right a call obs

/-- Adjacent edges in precisely the supplied order. -/
def Chain (c : TypeCheck.CheckedContract) (start : Behavior) : List Row → Prop
  | [] => True
  | r :: rs => Edge c start (rowResult r) ∧ Chain c (rowResult r) rs

variable {c : TypeCheck.CheckedContract} {A B C : Behavior} {rs : List Row}

theorem Edge.trans (ab : Edge c A B) (bc : Edge c B C) : Edge c A C :=
  fun a ha hn call hc obs => (ab a ha hn call hc obs).trans (bc a ha hn call hc obs)

theorem Edge.symm (e : Edge c A B) : Edge c B A :=
  fun a ha hn call hc obs => (e a ha hn call hc obs).symm

theorem chain_iff : Chain c A rs ↔ ∀ r ∈ rs, Edge c A (rowResult r) := by
  induction rs generalizing A with
  | nil => simp [Chain]
  | cons r rs ih =>
    rw [Chain, ih]
    constructor
    · rintro ⟨h, rest⟩ row mem
      rcases List.mem_cons.mp mem with rfl | ht
      · exact h
      · exact h.trans (rest _ ht)
    · intro h
      have hr := h r List.mem_cons_self
      exact ⟨hr, fun row mem => hr.symm.trans (h row (List.mem_cons_of_mem _ mem))⟩

/-- Consume existing forward and backward SolarTV proofs, including cut-point
proofs. The scope must cover the complete source domain for this caller. -/
theorem of_stages {r t : Row} {X Y : Nat → Sem} {x : ∀ a, (X a).Prog}
    {y : ∀ a, (Y a).Prog} {scope : Nat → Call → Prop}
    (lx : ∀ a call, r.run (oracleFrom a) call = (X a).run (x a) call)
    (ly : ∀ a call, t.run (oracleFrom a) call = (Y a).run (y a) call)
    (all : OnCalls c scope)
    (fwd : ∀ a, Stage (X a) (Y a) (x a) (y a) (scope a))
    (back : ∀ a, Stage (Y a) (X a) (y a) (x a) (scope a)) :
    Edge c (rowResult r) (rowResult t) := by
  intro a ha hn call hc obs
  have ok := all a ha hn call hc
  rw [rowResult, rowResult, lx, ly]
  exact ⟨fwd a call ok obs, back a call ok obs⟩

namespace Subject

def stages (s : Subject) : List Row := .mir s.w.path.first :: s.w.path.tail

/-- Nothing here mentions a global fuel, upper bound on iterations, proof of
termination or user property. The finite list is the number of passes, not
the number of iterations. -/
structure ByPasses (s : Subject) (c : TypeCheck.CheckedContract) : Prop where
  input : TypeCheck.CheckedInput.contract s.unit s.contract = .ok c
  interface : matchesInterface s.abi c = true
  passes : Chain c (SourceResult c) s.stages
  environment : s.w.assembly.cert.reads = false
  assembly : s.w.assembly.check s.w.path.last s.bytes = true

/-- Common guarantee of translation, even for a partial source semantics.
The first conjunct prevents credit for an empty call domain. -/
def Preserves (s : Subject) : Prop :=
  ∃ c, TypeCheck.CheckedInput.contract s.unit s.contract = .ok c ∧
    matchesInterface s.abi c = true ∧ (∃ call, Certificate.valid c call) ∧
    (∀ r ∈ s.stages, Edge c (SourceResult c) (rowResult r)) ∧
    OnCalls c fun a call => ∀ obs,
      (SourceResult c a call obs →
        ∃ enough, ∀ g ≥ enough, Final.Target.runWithFrom a g s.bytes call = some obs) ∧
      (∀ g, Final.Target.runWithFrom a g s.bytes call = some obs →
        SourceResult c a call obs ∨ Shapes.Inert call obs)

variable {s : Subject}

/-- A nonempty domain follows from the independently derived selectors. -/
theorem domain (hi : matchesInterface s.abi c = true) : ∃ call, Certificate.valid c call := by
  have hne : (selectors c).isEmpty = false := by
    unfold matchesInterface at hi
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_map] at hi
    exact hi.1.1.1
  unfold Certificate.valid
  cases h : selectors c with
  | nil => simp [h] at hne
  | cons f fs => exact Shapes.genericValid_inhabited f fs _

/-- Compose a path, including both directions at the bytes. The gas threshold
comes from the final run, not from an upper bound on the source loop. -/
theorem ByPasses.correct (h : ByPasses s c) : s.Preserves := by
  have rows := chain_iff.mp h.passes
  refine ⟨c, h.input, h.interface, domain h.interface, rows, ?_⟩
  intro a ha hne call hc obs
  have last := rows (.evm s.w.path.last) (by simp [stages, Universal.Path.tail]) a ha hne call hc obs
  constructor
  · intro src
    have hr := last.mp src
    change (EVM.Program.layer.sem (oracleFrom a)).run s.w.path.last call = some obs at hr
    simp only [Machine.Layer.sem, Option.map_eq_some_iff] at hr
    obtain ⟨r, res, rfl⟩ := hr
    obtain ⟨n, hit⟩ := EVM.Program.layer.ends_of_result res
    exact ⟨s.w.assembly.bound n, fun _ hg =>
      Assembly.forward_from ha hne h.environment h.assembly (call := call) (n := n) hit hg⟩
  · exact fun _ run => (Assembly.within_from ha hne h.environment h.assembly run).imp last.mpr id

/-- Our executable route constructs such a chain. One can replace the proof
of any adjacent edge with cut-point simulations without changing the conclusion. -/
theorem passes_of_check (ok : s.check = true) : ∃ c, ByPasses s c := by
  obtain ⟨c, hc, hi, _, hp, _⟩ := s.of_check ok
  have hw : s.w.check c s.bytes = true := by
    unfold check at ok
    rw [hc] at ok
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  have asm := (Bool.and_eq_true_iff.mp hw).2
  refine ⟨c, hc, hi, chain_iff.mpr ?_, ?_, (Bool.and_eq_true_iff.mp asm).2⟩
  · intro r mem a ha hn call hv out
    obtain ⟨obs, hr, _, rows, _⟩ := hp a ha hn call hv
    have src : SourceResult c a call obs := ⟨s.w.fuel, hr⟩
    have row := rows r mem
    constructor
    · intro h
      exact row.trans (congrArg some (src.unique h))
    · intro h
      have eq := Option.some.inj (row.symm.trans h)
      exact eq ▸ src
  · simpa using (Bool.and_eq_true_iff.mp asm).1

theorem preserves (h : s.check = true) : s.Preserves :=
  let ⟨_, path⟩ := passes_of_check h
  path.correct


/-- A divergent or stuck source cannot gain a successful execution by
translation. No claim that we have decided which calls diverge. -/
theorem Preserves.no_invented_success (h : s.Preserves)
    (decl : TypeCheck.CheckedInput.contract s.unit s.contract = .ok c)
    {a : Nat} (ha : a < 2 ^ 160) (hne : a ≠ selfAddress)
    {call : Call} (hc : Certificate.valid c call)
    (stuck : ¬ ∃ obs, SourceResult c a call obs)
    {gas : Nat} {out : Observable} (run : Final.Target.runWithFrom a gas s.bytes call = some out) :
    Shapes.Inert call out := by
  obtain ⟨_, hdecl, _, _, _, all⟩ := h
  cases hdecl.symm.trans decl
  exact ((all a ha hne call hc out).2 gas run).resolve_left fun r => stuck ⟨_, r⟩

/-- The statement issued by the executable route: translation and its stronger
resource guarantee. A proof of partial translation alone does not confer the latter. -/
def Validated (s : Subject) : Prop := s.Preserves ∧ s.Output

theorem validated (s : Subject) (ok : s.check = true) : s.Validated :=
  ⟨preserves ok, s.output ok⟩

theorem validated_inhabited (s : Subject) (h : s.Validated) : s.InhabitedScope :=
  s.output_inhabited h.2

/-- A uniform statement for calls regardless of which selectors have a loop. -/
def Terminates (s : Subject) : Prop :=
  ∀ c, TypeCheck.CheckedInput.contract s.unit s.contract = .ok c →
    OnCalls c fun a call => ∃ obs, SourceResult c a call obs

/-- A proof-only result has no uniform gas bound. A bytecode result that names
one must carry the entire resource theorem too. -/
def Guarantee (s : Subject) : Prop :=
  s.Preserves ∧ s.Terminates ∧ ∀ g, s.bound = some g → s.Output

theorem Guarantee.inhabited (s : Subject) (h : s.Guarantee) : s.InhabitedScope := by
  obtain ⟨c, hc, _, inh, _⟩ := h.1
  exact ⟨c, hc, inh⟩

theorem translation (s : Subject) (ok : s.check = true) : s.Guarantee := by
  have hv := s.validated ok
  refine ⟨hv.1, ?_, fun _ _ => hv.2⟩
  obtain ⟨c, hc, _, _, hp, _⟩ := hv.2.1
  intro d hd a ha hn call valid
  cases hc.symm.trans hd
  obtain ⟨out, run, _⟩ := hp a ha hn call valid
  exact ⟨out, s.w.fuel, run⟩

/-- info: 'Certify.Translation.Subject.ByPasses.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ByPasses.correct

/-- info: 'Certify.Translation.Subject.validated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms validated

/-- info: 'Certify.Translation.Subject.Preserves.no_invented_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Preserves.no_invented_success

/-- The actual ABI interpreter started on a *given* source state, not
only on a map reconstructed from the call. The call supplies all storage
by value. Internal map order, prior deployment, sender and all other
fields of the state cannot weaken the conclusion. Logs of earlier calls
are not logs emitted by this call. -/
def Framed (s : Subject) : Prop :=
  ∀ c, TypeCheck.CheckedInput.contract s.unit s.contract = .ok c →
    OnCalls c fun a call => ∀ d, Initial d call.storage →
      ∃ out, dispatch a s.w.fuel c d call = some out ∧ SourceResult c a call out

/-- A finite, executable threshold for each individual call. The quoted
gas can be large. In particular, this does not add a uniform cap for
loops. Every counter limit produces the same price once it produces any. -/
def Quoted (s : Subject) : Prop :=
  ∀ c, TypeCheck.CheckedInput.contract s.unit s.contract = .ok c →
    OnCalls c fun a call =>
      ∃ obs blocks gas, SourceResult c a call obs ∧ 0 < blocks ∧
        (∀ cap, s.reserve? a call cap = if blocks ≤ cap then some gas else none) ∧
        (∀ g ≥ gas, Final.Target.runWithFrom a g s.bytes call = some obs) ∧
        (∀ g out, Final.Target.runWithFrom a g s.bytes call = some out →
          out = obs ∨ (Shapes.Inert call out ∧ g < gas))

theorem ByPasses.priced (valid : s.ByPasses c) (total : s.Terminates) : s.Quoted := by
  intro d hd a ha hn call hv
  cases valid.input.symm.trans hd
  obtain ⟨obs, source⟩ := total c valid.input a ha hn call hv
  have last := chain_iff.mp valid.passes (.evm s.w.path.last)
    (by simp [stages, Universal.Path.tail]) a ha hn call hv
  have hr := (last obs).mp source
  change (EVM.Program.layer.sem (oracleFrom a)).run s.w.path.last call = some obs at hr
  simp only [Machine.Layer.sem, Option.map_eq_some_iff] at hr
  obtain ⟨r, res, rfl⟩ := hr
  obtain ⟨n, hit⟩ := EVM.Program.layer.ends_of_result res
  obtain ⟨k, pos, _, counted, key⟩ := s.reserve_of_run (n := n) hit
  have high := fun (g : Nat) (ge : s.w.assembly.bound k ≤ g) =>
    Assembly.forward_from ha hn valid.environment valid.assembly counted ge
  refine ⟨_, k, _, source, pos, key, high, ?_⟩
  intro g out run
  by_cases low : g < s.w.assembly.bound k
  · rcases Assembly.within_from ha hn valid.environment valid.assembly run with ran | inert
    · exact .inl (((last out).mpr ran).unique source)
    · exact .inr ⟨inert, low⟩
  · exact .inl (Option.some.inj (run.symm.trans (high g (Nat.le_of_not_lt low))))

/-- An estimate is useful at exactly the stated invocation, not just
on runs the source or target happens to complete. -/
theorem Quoted.sound {a cap gas : Nat} {call : Call} (h : s.Quoted)
    (decl : TypeCheck.CheckedInput.contract s.unit s.contract = .ok c)
    (ha : a < 2 ^ 160) (hn : a ≠ selfAddress) (hv : Certificate.valid c call)
    (got : s.reserve? a call cap = some gas) :
    ∃ obs, SourceResult c a call obs ∧
      (∀ g ≥ gas, Final.Target.runWithFrom a g s.bytes call = some obs) ∧
      ∀ g out, Final.Target.runWithFrom a g s.bytes call = some out →
        out = obs ∨ (Shapes.Inert call out ∧ g < gas) := by
  obtain ⟨obs, k, q, src, _, estimates, high, low⟩ := h _ decl a ha hn call hv
  rw [estimates] at got
  split at got
  · cases got
    exact ⟨obs, src, high, low⟩
  · contradiction

/-- info: 'Certify.Translation.Subject.ByPasses.priced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ByPasses.priced

/-- info: 'Certify.Translation.Subject.Quoted.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Quoted.sound

/-- The single statement instantiated by the checker. It is strictly
additive: keep the complete earlier guarantee, including any named bound. -/
def RuntimeCorrect (s : Subject) : Prop := s.Guarantee ∧ s.Framed ∧ s.Quoted

theorem ByPasses.runtime (h : s.ByPasses c) (g : s.Guarantee) (f : s.Framed) :
    s.RuntimeCorrect := ⟨g, f, h.priced g.2.1⟩

theorem RuntimeCorrect.inhabited (s : Subject) (h : s.RuntimeCorrect) : s.InhabitedScope :=
  Guarantee.inhabited s h.1

theorem checkedRuntime (s : Subject) (ok : s.check = true) : s.RuntimeCorrect := by
  obtain ⟨_, valid⟩ := passes_of_check ok
  refine valid.runtime (s.translation ok) ?_
  intro c decl a ha hn call hv d init
  simp only [check, decl, Certificate.check, Bool.and_eq_true] at ok
  obtain ⟨⟨_, ⟨⟨⟨⟨_, lowering⟩, value⟩, _⟩, _⟩⟩, _⟩ := ok
  obtain ⟨obs, hs, hm⟩ := dispatch_agree ha (fromOk ha) lowering value hv init
  obtain ⟨_, hr, hm'⟩ := runtime_agree ha (fromOk ha) lowering value call hv
  exact ⟨obs, hs, s.w.fuel, hr.trans (hm'.symm.trans hm)⟩

/-- Equality of the observations from this state, through the last byte. -/
def AgreesAt (s : Subject) (c : TypeCheck.CheckedContract) (a : Nat) (call : Call)
    (d : Source.State) : Prop :=
    ∃ out, dispatch a s.w.fuel c d call = some out ∧
      (∀ r ∈ s.stages, r.run (oracleFrom a) call = some out) ∧
      (∃ n, ∀ g ≥ n, Final.Target.runWithFrom a g s.bytes call = some out) ∧
      ∀ g observed, Final.Target.runWithFrom a g s.bytes call = some observed →
        observed = out ∨ Shapes.Inert call observed

theorem RuntimeCorrect.atState (h : s.RuntimeCorrect) {c : TypeCheck.CheckedContract}
    (decl : TypeCheck.CheckedInput.contract s.unit s.contract = .ok c)
    {a : Nat} (ha : a < 2 ^ 160) (hn : a ≠ selfAddress)
    {call : Call} (hv : Certificate.valid c call)
    {d : Source.State} (init : Initial d call.storage) :
    s.AgreesAt c a call d := by
  obtain ⟨obs, hit, src⟩ := h.2.1 c decl a ha hn call hv d init
  obtain ⟨_, hd, _, _, rows, bytes⟩ := h.1.1
  cases hd.symm.trans decl
  refine ⟨obs, hit, fun r hr => (rows r hr a ha hn call hv obs).mp src,
    (bytes a ha hn call hv obs).1 src, ?_⟩
  intro g actual run
  exact ((bytes a ha hn call hv actual).2 g run).imp (·.unique src) id


/-- The first call after a deployment, or any fresh call after an earlier
transaction. Preserve the source state; reset only the per-call log. No
choice of constructor evaluation order is hidden in this theorem. -/
theorem RuntimeCorrect.after (h : s.RuntimeCorrect) {c : TypeCheck.CheckedContract}
    (decl : TypeCheck.CheckedInput.contract s.unit s.contract = .ok c)
    {a : Nat} (ha : a < 2 ^ 160) (hn : a ≠ selfAddress)
    {call : Call} (hv : Certificate.valid c call)
    (d : Source.State) (loads : ∀ k, d.loadSlot k = slotValue call.storage k) :
    s.AgreesAt c a call { d with events := [] } := by
  exact h.atState decl ha hn hv ⟨fun k => (Generic.Loop.loadSlot_eq_getD d k).symm.trans (loads k), rfl⟩

/-- info: 'Certify.Translation.Subject.checkedRuntime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkedRuntime

/-- info: 'Certify.Translation.Subject.RuntimeCorrect.after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeCorrect.after

end Subject
end Certify.Translation
