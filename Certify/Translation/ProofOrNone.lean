import Certify.Translation.Images

/-!
An optional exact-image check, with a proof attributable to this function,
not to every binary that may supply its input. This uses the real literal
reader, both assembly paths and the constructor checker. No public key,
claim text, external compiler theorem or pre-proved proposition is supplied
to the executable. The check reconstructs immutable values from execution;
no hash reduction or proof-producing search is required *as an input*.

This data-only route declines policies. Existing positive literal policy
proofs can enter through Checked.annotated without erasing the policy.
The cost of kernel reduction on a closed example is a separate question.
-/

namespace Certify.Translation.Images

open SolidCore.Solidity SolidCore.Refinement SolidCore.Refinement.Universal SolarTV

/-- The template belongs to the image, not to this suggestion. -/
structure Layout where
  bindings : List (Nat × String)
  holes : List (Nat × Nat × Nat)

def Layout.plan (r : Layout) (i : Image) : Link.Plan :=
  ⟨octets i.template, r.bindings, r.holes⟩

structure Suggestion where
  abi : List (Nat × Nat)
  w : Certificate
  relocate : Option Layout

abbrev Ticket (q : Job) (i : Image) := { p : PathData // Checked q i p }

private theorem finishLink (s : Subject) (x : CreationInput) (l : Link.Plan)
    (c : TypeCheck.CheckedContract) (d : Source.State) (ws : Link.Words)
    (hc : TypeCheck.CheckedInput.contract s.unit s.contract = .ok c)
    (hi : matchesInterface s.abi c = true) (ok : x.check c s.bytes = true)
    (cap : s.bound = some s.w.gas) (small : s.w.gas < 2 ^ 64)
    (post : resultState (x.source c) = some d)
    (words : l.words s.w.path c.core.immutableFields d = some ws)
    (layout : l.check s.w ws s.bytes = true)
    (body : Link.checkRuntime s.w c d ws s.bytes = true) :
    Link.Statement s (some x) l :=
  let ⟨d', obs, hit⟩ := CreationInput.sound ok
  let ⟨_, src, _⟩ := hit.2
  let eq := Option.some.inj ((congrArg resultState src).symm.trans post)
  let installed : x.installed c s.bytes d obs :=
    Eq.mp (congrArg (fun st => x.installed c s.bytes st obs) eq) hit
  let ⟨_, _, _, _, _, _, _, stored, _⟩ := installed
  let keep : Link.Preserves s c d ws := Link.runtime (s := s) (c := c) (d := d) (ws := ws) body
  let joined := fun (t : Nat → Nat) (es : List Interaction) =>
    (History c (Link.source c d) d.loadSlot es ↔ History c (Above s.bytes s.w.gas) t es) ∧
      ∀ r ∈ s.stages, History c (Link.source c d) d.loadSlot es ↔
        History c (Link.originalRow ws r) t es
  ⟨x, c, d, obs, ws, rfl, hc, hi, Subject.domain hi, installed, words,
    Link.Plan.bound layout, cap, small, keep, fun es =>
      Eq.mpr (congrArg (fun t => joined t es) (funext stored)) (Link.histories keep es)⟩

private def tryLink (s : Subject) (x : CreationInput) (l : Link.Plan) :
    Option { _u : Unit // Link.Statement s (some x) l } :=
  match hc : TypeCheck.CheckedInput.contract s.unit s.contract with
  | .error _ => none
  | .ok c =>
    if hi : matchesInterface s.abi c = true then
      if ok : x.check c s.bytes = true then
        if cap : s.bound = some s.w.gas then
          if small : s.w.gas < 2 ^ 64 then
            match post : resultState (x.source c) with
            | none => none
            | some d =>
              match words : l.words s.w.path c.core.immutableFields d with
              | none => none
              | some ws =>
                if layout : l.check s.w ws s.bytes = true then
                  if body : Link.checkRuntime s.w c d ws s.bytes = true then
                    some ⟨(), finishLink s x l c d ws hc hi ok cap small post words layout body⟩
                  else none
                else none
          else none
        else none
      else none
    else none

private def data (r : SourceFile.Contents) (t : Suggestion) : PathData :=
  ⟨r.unit, t.abi, t.w⟩

private theorem sameReading (q : Job) (i : Image) (t : Suggestion) (r : SourceFile.Contents)
    (src : SourceFile.resolve q.file = some r) (name : r.contract = q.name)
    (abi : r.interface = SourceFile.order t.abi) :
    SourceFile.resolve q.file = some (SourceFile.expected ((data r t).bind q i) r.policy) :=
  let first := congrArg (fun n => SourceFile.Contents.mk r.unit n r.interface r.policy) name
  let second := congrArg (fun a => SourceFile.Contents.mk r.unit q.name a r.policy) abi
  src.trans (congrArg some (first.trans second))

/-- The input is only data. In particular there is no supplied source unit,
    stored map, verified bit, gas estimate accepted on trust, or fallback. -/
def validate (q : Job) (i : Image) (t : Suggestion) : Option (Ticket q i) :=
  match src : SourceFile.resolve q.file with
  | none => none
  | some r =>
    if name : r.contract = q.name then
      if abi : r.interface = SourceFile.order t.abi then
        if clear : SourceFile.unannotated r.policy = true then
          let p := data r t
          let s := p.bind q i
          let x := q.creation i
          let eq := sameReading q i t r src name abi
          match t.relocate with
          | none =>
            if same : octets i.template = octets i.runtime then
              if built : s.check = true then
                if creation : s.installCheck x = true then
                  some ⟨p, .plain same (SourceFile.Plain.compose q.file s (some x) r.policy eq clear
                    (s.creationClaim x (s.checkedRuntime built) creation))⟩
                else none
              else none
            else none
          | some links =>
            let l := links.plan i
            (tryLink s x l).map fun ok =>
              ⟨p, .linked l rfl (SourceFile.Plain.deployment q.file s (some x) l r.policy eq clear ok.2)⟩
        else none
      else none
    else none

/-- Ordinary Solar emits init and template. Keep these distinct from the
runtime installed with the caller's arguments and a certified price. -/
structure Artifacts where
  init : ByteArray
  template : ByteArray

def Image.emitted (i : Image) : Artifacts := ⟨i.init, i.template⟩

structure Permit (q : Job) (a : Artifacts) where
  installed : ByteArray
  price : Nat
  ticket : Ticket q ⟨a.init, a.template, installed, price⟩

def Permit.image {q : Job} {a : Artifacts} (p : Permit q a) : Image :=
  ⟨a.init, a.template, p.installed, p.price⟩

structure Offer where
  installed : ByteArray
  price : Nat
  suggestion : Suggestion

def permit? (q : Job) (a : Artifacts) (x : Offer) : Option (Permit q a) :=
  (validate q ⟨a.init, a.template, x.installed, x.price⟩ x.suggestion).map
    fun cert => ⟨x.installed, x.price, cert⟩

abbrev Backend (Ω : Type) := Job → Ω → Option Artifacts
abbrev Search (Ω : Type) := Job → Ω → Artifacts → Option Offer
abbrev Gate (Ω : Type) := (q : Job) → Ω → (a : Artifacts) → Option (Permit q a)

variable {Ω : Type} {backend : Backend Ω} {gate : Gate Ω}
  {q : Job} {opt : Ω} {i : Image}

/-- No proof parameter. Even an adversarial backend and search can only
offer data. A miss is not allowed to switch to a different backend. -/
def certify (search : Search Ω) : Gate Ω :=
  fun job flags raw => (search job flags raw).bind (permit? job raw)

def run (produce : Backend Ω) (guarded : Gate Ω) (job : Job) (flags : Ω) : Option Image :=
  (produce job flags).bind fun raw => (guarded job flags raw).map Permit.image

theorem exact_output (hit : run backend gate q opt = some i) :
    backend q opt = some i.emitted ∧ Realizes q i :=
  let ⟨a, produced, ok⟩ := Option.bind_eq_some_iff.mp hit
  let ⟨p, _, eq⟩ := Option.map_eq_some_iff.mp ok
  ⟨produced.trans (congrArg (fun x : Image => some x.emitted) eq),
    Eq.mp (congrArg (Realizes q) eq) p.ticket.2.realizes⟩

theorem checked_compiler {search : Search Ω}
    (hit : run backend (certify search) q opt = some i) :
    backend q opt = some i.emitted ∧ Realizes q i :=
  exact_output hit

/-- No equality premise for the backend, options, pass order, price, proof
method, constructor bytecode or runtime code. Only the job is shared. -/
theorem across {Δ : Type} {other : Backend Δ} {second : Gate Δ} {mode : Δ}
    {j : Image} (left : run backend gate q opt = some i)
    (right : run other second q mode = some j) : Agree q i j :=
  (exact_output left).2.agree (exact_output right).2

def CoversAll (backend : Backend Ω) (gate : Gate Ω) : Prop :=
  ∀ job flags raw, backend job flags = some raw → ∃ g, gate job flags raw = some g

def Transparent (backend : Backend Ω) (gate : Gate Ω) : Prop :=
  ∀ job flags, (run backend gate job flags).map Image.emitted = backend job flags

private theorem transparentAt (f : (a : Artifacts) → Option (Permit q a))
    (x : Option Artifacts) (cov : ∀ a, x = some a → ∃ g, f a = some g) :
    (x.bind fun a => (f a).map Permit.image).map Image.emitted = x :=
  match x, cov with
  | none, _ => rfl
  | some a, all =>
    let ⟨_, present⟩ := all a rfl
    congrArg (fun o : Option (Permit q a) => (o.map Permit.image).map Image.emitted) present

private theorem locate {a : Artifacts}
    (hit : (run backend gate q opt).map Image.emitted = some a) :
    ∃ g, gate q opt a = some g :=
  let ⟨_, runOK, toA⟩ := Option.map_eq_some_iff.mp hit
  let ⟨b, _, passed⟩ := Option.bind_eq_some_iff.mp runOK
  let ⟨g, present, eq⟩ := Option.map_eq_some_iff.mp passed
  let same : b = a := (congrArg Image.emitted eq).trans toA
  Eq.mp (congrArg (fun raw => ∃ grant, gate q opt raw = some grant) same) ⟨g, present⟩

/-- Necessary AND sufficient to preserve the existing success domain with
the exact original byte pair. Not the converse of semantic correctness. -/
theorem transparent_iff : Transparent backend gate ↔ CoversAll backend gate :=
  ⟨fun tr j o a h => locate ((tr j o).trans h),
    fun cov j o => transparentAt (gate j o) (backend j o) (cov j o)⟩

/-- The missing proof for an ordinary producer, made explicit. -/
theorem whole_backend (cov : CoversAll backend gate)
    {a : Artifacts} (raw : backend q opt = some a) :
    ∃ image : Image, image.emitted = a ∧ Realizes q image :=
  let same := (transparent_iff.mpr cov q opt).trans raw
  let ⟨i', runOK, eq⟩ := Option.map_eq_some_iff.mp same
  ⟨i', eq, (exact_output runOK).2⟩

/-- Any one genuine counterexample precludes even a hypothetical complete
proof-producing gate for this reference semantics. -/
theorem gap {a : Artifacts} (raw : backend q opt = some a)
    (wrong : ∀ out, Image.emitted out = a → ¬Realizes q out) :
    ¬CoversAll backend gate :=
  fun all =>
    let ⟨_, same, certified⟩ := whole_backend all raw
    wrong _ same certified

/-- Retain the particular successful gate response and the proposition for
its path. This identifies the checked rows in that response, not unexported
internal compiler steps, nor the issuer's executable identity. -/
theorem proof_output (hit : run backend gate q opt = some i) :
    ∃ a, backend q opt = some a ∧
      ∃ p : Permit q a, gate q opt a = some p ∧ p.image = i ∧ Checked q i p.ticket.val :=
  let ⟨a, prod, ok⟩ := Option.bind_eq_some_iff.mp hit
  let ⟨p, got, eq⟩ := Option.map_eq_some_iff.mp ok
  ⟨a, prod, p, got, eq,
    Eq.mp (congrArg (fun img => Checked q img p.ticket.val) eq) p.ticket.property⟩

def CorrectOn (backend : Backend Ω) : Prop :=
  ∀ job flags raw, backend job flags = some raw →
    ∃ image : Image, image.emitted = raw ∧ Realizes job image

/-- Only on raw successes admitting a correct deployed interpretation.
This is an extra proof obligation, not a theorem about discovery. -/
def FindsAllCorrect (backend : Backend Ω) (gate : Gate Ω) : Prop :=
  ∀ job flags raw, backend job flags = some raw →
    (∃ image : Image, image.emitted = raw ∧ Realizes job image) →
    ∃ g, gate job flags raw = some g

theorem exact_boundary :
    Transparent backend gate ↔ CorrectOn backend ∧ FindsAllCorrect backend gate :=
  ⟨fun tr =>
      let all := transparent_iff.mp tr
      ⟨fun _ _ _ prod => whole_backend all prod, fun job flags a prod _ => all job flags a prod⟩,
   fun pair => transparent_iff.mpr
     fun job flags a prod => pair.2 job flags a prod (pair.1 job flags a prod)⟩

/-- Independent positive deployment domain. A Solidity compile may succeed
even for callers who supply a malformed argument or deliberately revert.
Do not count a refusal on those jobs as a miscompilation. -/
def Ready (q : Job) : Prop :=
  ∃ c d, Reads q c ∧ start q c = some d ∧
    (⟨ByteArray.empty, q.args⟩ : CreationInput).canonical c = true

theorem Realizes.ready (h : Realizes q i) : Ready q :=
  let ⟨c, d, h₁, h₂, facts⟩ := h
  let ⟨_, installed⟩ := facts.creation
  ⟨c, d, h₁, h₂, installed.1⟩

theorem not_ready {a : Artifacts} (h : backend q opt = some a) (bad : ¬Ready q) :
    ¬CoversAll backend gate :=
  gap h (fun _ _ ok => bad ok.ready)

/-- An explicit domain, not a filter defined by validator success.
It can include an arbitrary application-specific admissibility condition. -/
def CoversOn (domain : Job → Ω → Prop) (backend : Backend Ω) (gate : Gate Ω) : Prop :=
  ∀ job flags, domain job flags → ∀ raw, backend job flags = some raw →
    ∃ g, gate job flags raw = some g

theorem transparent_on_iff {domain : Job → Ω → Prop} :
    (∀ job flags, domain job flags →
      (run backend gate job flags).map Image.emitted = backend job flags) ↔
    CoversOn domain backend gate :=
  ⟨fun tr j o hj a h => locate ((tr j o hj).trans h),
    fun cov j o hj => transparentAt (gate j o) (backend j o) (cov j o hj)⟩

theorem on_successful_deployments
    (cov : CoversOn (fun job _ => Ready job) backend gate)
    (ready : Ready q) {a : Artifacts} (hit : backend q opt = some a) :
    ∃ img : Image, img.emitted = a ∧ Realizes q img :=
  let same := (transparent_on_iff.mpr cov q opt ready).trans hit
  let ⟨img, ran, eq⟩ := Option.map_eq_some_iff.mp same
  ⟨img, eq, (exact_output ran).2⟩

/-- A successful constructor does not imply any admissible calls exist. -/
def Callable (q : Job) : Prop :=
  ∃ c, Reads q c ∧ ∃ call, Certificate.valid c call

theorem Realizes.callable (h : Realizes q i) : Callable q :=
  let ⟨c, _, read, _, facts⟩ := h
  let ⟨call, ok, _⟩ := facts.ready
  ⟨c, read, call, ok⟩

theorem empty_scope {a : Artifacts} (prod : backend q opt = some a) (empty : ¬Callable q) :
    ¬CoversAll backend gate :=
  gap prod (fun _ _ certified => empty certified.callable)

end Certify.Translation.Images
