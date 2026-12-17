import Certify.WP.Core
import SolarTV.Composition

/-! # WP refinement, and why it is what the driver already states

A layer program `p` guarantees `Q` on a call when some fuel reaches an end of `p` meeting
`Q` (`LWp`; for lowered MIR and EVM IR this is the inductive `Wp` from the entry,
`mir_lwp_iff`, `evmir_lwp_iff`). `q` WP-refines `p` on a scope when every postcondition `p`
guarantees and no observer can falsify by swapping an end for an agreeing one, `q` guarantees
too (`Refines`). This is the paper's specification preservation ⟨σ⟩ s ⟨Q⟩ → ⟨σ⟩ t ⟨Q⟩, with
postconditions over ends rather than over arbitrary states.

`refines_iff_certified` shows it is exactly SolarTV's `Certified`: the singleton
postcondition `Agree r ·` is Agree-closed, which is the paper's Theorem 34 (4)⇔(3) for a
deterministic language. So adopting WP refinement changes no top-level statement: every
`Stage`, `mir_to_evmir`, `stage_match` and `spec_to_bytecode` is unchanged, and a pass proved
in WP form drops into today's chain (`mir_to_evmir_refines`). -/

namespace SolarTV.WP

open Machine

/-- The layer-level judgment: some fuel reaches an end of `p` on `call` that meets `Q`. -/
def LWp (L : Layer) (o : Oracle) (p : L.Prog) (call : Call) (Q : Halt × State → Prop) : Prop :=
  ∃ r, L.Ends o p call r ∧ Q r

/-- The configuration lowered MIR starts a call in. -/
def mirStart (m : MIR.Lowered.Module) (call : Call) : MIR.Lowered.Frame :=
  ([], .enter m.entry 0 0, fun _ => 0, m.startState (State.initial call))

theorem mir_lwp_iff (o : Oracle) (m : MIR.Lowered.Module) (call : Call) (Q : Halt × State → Prop) :
    LWp MIR.Lowered.moduleLayer o m call Q ↔ Wp (MIR.Lowered.moduleBlock o call m) Q (mirStart m call) := by
  rw [Wp.iff_iterate]
  constructor
  · rintro ⟨r, ⟨n, hn⟩, hq⟩; exact ⟨n, r, hn, hq⟩
  · rintro ⟨n, r, hn, hq⟩; exact ⟨r, ⟨n, hn⟩, hq⟩

theorem evmir_lwp_iff (o : Oracle) (p : EVM.Program.Program) (call : Call) (Q : Halt × State → Prop) :
    LWp EVM.Program.layer o p call Q ↔ Wp (EVM.Program.block o call p) Q (0, [], State.initial call) := by
  rw [Wp.iff_iterate]
  constructor
  · rintro ⟨r, ⟨n, hn⟩, hq⟩; exact ⟨n, r, hn, hq⟩
  · rintro ⟨n, r, hn, hq⟩; exact ⟨r, ⟨n, hn⟩, hq⟩

/-! ## Postcondition-level relations

Unobservable state is handled at the level of postconditions: a pass may only be asked to
preserve postconditions that are closed under a relation `E` between ends that no observer can
tell apart. `Machine.Agree` is the one the driver uses: it ignores memory (so memory above
the free pointer, and the memory a keccak read), and transient storage of a revert. A stricter
relation (equality of ends, as feat/lean-solar's all-of-memory comparison) refines a coarser one
(`RefinesBy.weaken`), never the other way, so both validators certify the same statement. -/

/-- Postconditions an `E`-step cannot falsify. -/
def Closed (E : Halt × State → Halt × State → Prop) (Q : Halt × State → Prop) : Prop :=
  ∀ a b, E a b → Q a → Q b

/-- WP refinement up to `E`. -/
def RefinesBy (E : Halt × State → Halt × State → Prop) (A B : Layer) (o : Oracle) (p : A.Prog)
    (q : B.Prog) (scope : Call → Prop) : Prop :=
  ∀ call, scope call → ∀ Q, Closed E Q → LWp A o p call Q → LWp B o q call Q

/-- The ends of `p` are matched by `E`-related ends of `q`. -/
def MatchedBy (E : Halt × State → Halt × State → Prop) (A B : Layer) (o : Oracle) (p : A.Prog)
    (q : B.Prog) (scope : Call → Prop) : Prop :=
  ∀ call, scope call → ∀ r, A.Ends o p call r → ∃ r', B.Ends o q call r' ∧ E r r'

/-- **Theorem 34 for a deterministic layer**: preserving every `E`-closed postcondition is
preserving the singleton ones, for any reflexive, transitive `E`. -/
theorem refinesBy_iff {E : Halt × State → Halt × State → Prop} (refl : ∀ a, E a a)
    (trans : ∀ a b c, E a b → E b c → E a c) {A B : Layer} {o : Oracle} {p : A.Prog}
    {q : B.Prog} {scope : Call → Prop} :
    RefinesBy E A B o p q scope ↔ MatchedBy E A B o p q scope := by
  constructor
  · intro h call inScope r ends
    exact h call inScope (fun r' => E r r') (fun a b ab ra => trans _ _ _ ra ab) ⟨r, ends, refl r⟩
  · intro h call inScope Q closed ⟨r, ends, hq⟩
    obtain ⟨r', ends', e⟩ := h call inScope r ends
    exact ⟨r', ends', closed _ _ e hq⟩

/-- A coarser relation is implied. -/
theorem RefinesBy.weaken {E E' : Halt × State → Halt × State → Prop}
    (refl' : ∀ a, E' a a) (trans' : ∀ a b c, E' a b → E' b c → E' a c)
    (sub : ∀ a b, E a b → E' a b)
    {A B : Layer} {o : Oracle} {p : A.Prog} {q : B.Prog} {scope : Call → Prop}
    (h : RefinesBy E A B o p q scope) : RefinesBy E' A B o p q scope := by
  intro call inScope Q closed w
  exact h call inScope Q (fun a b e => closed a b (sub a b e)) w

/-- WP refinement for the driver's observation, `Agree`. -/
abbrev Refines := RefinesBy Agree

/-- **WP refinement is `Certified`.** -/
theorem refines_iff_certified {A B : Layer} {o : Oracle} {p : A.Prog} {q : B.Prog}
    {scope : Call → Prop} : Refines A B o p q scope ↔ Certified A B o p q scope :=
  refinesBy_iff Agree.refl (fun _ _ _ => Agree.trans)

/-- Equality of ends (all of memory) refines up to `Agree`. -/
theorem Refines.of_exact {A B : Layer} {o : Oracle} {p : A.Prog} {q : B.Prog}
    {scope : Call → Prop} (h : RefinesBy (· = ·) A B o p q scope) : Refines A B o p q scope :=
  RefinesBy.weaken Agree.refl (fun _ _ _ => Agree.trans) (fun a b (e : a = b) => e ▸ Agree.refl a) h

theorem Refines.refl (A : Layer) (o : Oracle) (p : A.Prog) (scope : Call → Prop) :
    Refines A A o p p scope := fun _ _ _ _ w => w

theorem Refines.trans {A B C : Layer} {o : Oracle} {p : A.Prog} {q : B.Prog} {r : C.Prog}
    {scope : Call → Prop} (first : Refines A B o p q scope) (second : Refines B C o q r scope) :
    Refines A C o p r scope :=
  fun call inScope Q closed w => second call inScope Q closed (first call inScope Q closed w)

theorem stage_of_refines {A B : Layer} {o : Oracle} {p : A.Prog} {q : B.Prog}
    {scope : Call → Prop} (h : Refines A B o p q scope) : Stage (A.sem o) (B.sem o) p q scope :=
  stage_of_certified (refines_iff_certified.mp h)

/-- Every postcondition on what a call observes is `Agree`-closed. -/
theorem closed_observe (call : Call) (P : Observable → Prop) :
    Closed Agree (fun r => P (observe call r.2 r.1)) :=
  fun _ _ e h => by simp only at h ⊢; rw [← observe_of_agree call e]; exact h

/-- **Specification transfer**: a source proof of any property of the observable carries to
every refining program. This is where the per-contract source proof meets the class-level
compiler proof. -/
theorem Refines.spec {A B : Layer} {o : Oracle} {p : A.Prog} {q : B.Prog} {scope : Call → Prop}
    (h : Refines A B o p q scope) {call : Call} (inScope : scope call) {P : Observable → Prop}
    (src : LWp A o p call (fun r => P (observe call r.2 r.1))) :
    ∃ obs, (B.sem o).run q call = some obs ∧ P obs := by
  obtain ⟨r, ends, hp⟩ := h call inScope _ (closed_observe call P) src
  exact ⟨_, by simp [Layer.sem, B.result_of_ends ends], hp⟩

/-! ## The contract-level statement is already WP refinement

`Stage`, the interface the driver's `Final.Statement` and every receipt compose through, is
specification preservation for the fuel-free semantics: `stage_iff_spec`. -/

def SWp (S : Sem) (p : S.Prog) (call : Call) (P : Observable → Prop) : Prop :=
  ∃ obs, S.run p call = some obs ∧ P obs

theorem stage_iff_spec {A B : Sem} {p : A.Prog} {q : B.Prog} {scope : Call → Prop} :
    Stage A B p q scope ↔ ∀ call, scope call → ∀ P, SWp A p call P → SWp B q call P := by
  constructor
  · rintro h call inScope P ⟨obs, ran, hp⟩
    exact ⟨obs, h call inScope obs ran, hp⟩
  · intro h call inScope obs ran
    obtain ⟨obs', ran', e⟩ := h call inScope (· = obs) ⟨obs, ran, rfl⟩
    exact e ▸ ran'

/-! ## The backend chain in WP form -/

def RefinesSteps (L : Layer) (o : Oracle) (scope : Call → Prop) : List L.Prog → Prop
  | [] | [_] => True
  | p :: q :: rest => Refines L L o p q scope ∧ RefinesSteps L o scope (q :: rest)

theorem RefinesSteps.certified {L : Layer} {o : Oracle} {scope : Call → Prop} :
    ∀ ps : List L.Prog, RefinesSteps L o scope ps → CertifiedSteps L o scope ps
  | [], _ | [_], _ => trivial
  | _ :: q :: rest, ⟨first, steps⟩ =>
    ⟨refines_iff_certified.mp first, RefinesSteps.certified (q :: rest) steps⟩

/-- Today's `mir_to_evmir_certified` with any stage given in WP form: passes proved once as
WP refinements and passes still checked per compile mix freely in one chain. -/
theorem mir_to_evmir_refines (o : Oracle) (scope : Call → Prop) (p : Compilation)
    (mirPasses : RefinesSteps MIR.Lowered.moduleLayer o scope (p.mir :: p.mirPasses))
    (scheduling : Refines MIR.Lowered.moduleLayer EVM.Program.layer o p.scheduledFrom p.scheduled scope)
    (evmirPasses : RefinesSteps EVM.Program.layer o scope (p.scheduled :: p.evmirPasses)) :
    Refines MIR.Lowered.moduleLayer EVM.Program.layer o p.mir p.evmir scope :=
  refines_iff_certified.mpr
    (by
      exact (((CertifiedSteps.certified _ _ (RefinesSteps.certified _ mirPasses)).trans
        (refines_iff_certified.mp scheduling)).trans
        (CertifiedSteps.certified _ _ (RefinesSteps.certified _ evmirPasses))))

end SolarTV.WP
