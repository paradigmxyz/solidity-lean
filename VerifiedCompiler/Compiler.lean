import VerifiedCompiler.Validation.Alternatives

namespace VerifiedCompiler

open SolarTV EvmRules Harvest LedgerVM
open Harvest.Driver (Proposal)
open LedgerVM.Language

/-!
## An executable compiler with a proof at its boundary

Each profile names a source reader, a domain and a semantic contract.
The caller chooses a profile explicitly: a failed check must not be
retried under different semantics. No profile consumes a trusted IR.
The search budgets and alternative byte strings are arbitrary inputs.
-/

/-- `Domain` is a source-side check, including representation limits.
`Preserves` specifies the behavior of the two literal byte strings.
In particular neither definition mentions the caller's search budget. -/
structure Pipeline where
  Domain : Bytes → Prop
  Preserves : Image → Prop
  run : Bytes → Nat → Nat → List Proposal → Option Image
  total : ∀ s n j xs, Domain s → ∃ m, run s n j xs = some m ∧ m.source = s ∧ Preserves m
  sound : ∀ s n j xs m, run s n j xs = some m → Domain s ∧ m.source = s ∧ Preserves m

private def words : Pipeline where
  Domain := WordVM.Compiler.Domain
  Preserves := Harvest.Certified
  run := Harvest.Driver.compile
  total s n j xs := (Harvest.Driver.every.1 s n j xs).mp
  sound := Harvest.Driver.every.2.1

private def stateful {α : Type} {f : Language.Front α} (k : Circuit f) : Pipeline where
  Domain := Language.Domain k
  Preserves := Language.Preserves f.read
  run := Language.compile k
  total s n j xs := ((Language.every k).1 s n j xs).mp
  sound := (Language.every k).2.1

private def mapping : Pipeline where
  Domain := Variable.Domain
  Preserves := Variable.Preserves Variable.read
  run := Variable.compile
  total s n j xs := (Variable.every.1 s n j xs).mp
  sound := Variable.every.2.1

private def nested : Pipeline where
  Domain := Cascades.Domain
  Preserves := Variable.Preserves Cascades.read
  run := Cascades.compile
  total s n j xs := (Cascades.every.1 s n j xs).mp
  sound := Cascades.every.2.1

/-- In addition to the slot-level theorem, the abstract vector theorem
requires the compiler to check that the length slot and data are separate. -/
private def vector : Pipeline where
  Domain s := EffectTree.Domain ArrayReader.front s ∧ ArrayFaith.layoutSafe s = true
  Preserves m := EffectTree.Preserves ArrayReader.front m ∧ ArrayFaith.Model m
  run s n _ xs :=
    if ArrayFaith.layoutSafe s then CheckedChoice.build ArrayReader.front s n xs else none
  total s n _ xs dom :=
    (ArrayFaith.complete.2.1 s n xs dom.1 dom.2).elim fun m hm =>
      let ok := CheckedChoice.emits ArrayReader.front hm.1
      ⟨m, (ite_eq_left dom.2).trans hm.1, ok.2.1, ok.2.2, hm.2⟩
  sound s n _ xs m h := by
    split at h
    next valid =>
      exact
        let ok := CheckedChoice.emits ArrayReader.front h
        ⟨⟨ok.1, valid⟩, ok.2.1, ok.2.2, (ArrayFaith.complete.2.2 s n xs m h valid).2⟩
    next => cases h

/-- A second check may select a better candidate, but never changes the
accepted source language or the semantic theorem. -/
abbrev Pipeline.Check (d : Pipeline) := (m : Image) → Nat → Option (PLift (d.Preserves m))

private def prefer (d : Pipeline) (test : d.Check) (s : Bytes) (n : Nat) :
    List Proposal → Option {m : Image // m.source = s ∧ d.Preserves m}
  | [] => none
  | x :: xs =>
    match test (x.claim s) n with
    | some h => some ⟨x.claim s, rfl, h.down⟩
    | none => prefer d test s n xs

private def choose {d : Pipeline} {s : Bytes}
    (q : Option {m : Image // m.source = s ∧ d.Preserves m}) (b : Image) : Image :=
  match q with
  | some m => m.val
  | none => b

private theorem chosen {d : Pipeline} {s : Bytes}
    (q : Option {m : Image // m.source = s ∧ d.Preserves m}) {b : Image}
    (ok : b.source = s ∧ d.Preserves b) :
    (choose q b).source = s ∧ d.Preserves (choose q b) :=
  match q with
  | some m => m.property
  | none => ok

private def Pipeline.also (d : Pipeline) (test : d.Check) : Pipeline where
  Domain := d.Domain
  Preserves := d.Preserves
  run s n j xs := (d.run s n j xs).map (choose (prefer d test s n xs))
  total s n j xs dom :=
    (d.total s n j xs dom).elim fun m ok =>
      ⟨_, Option.map_eq_some_iff.mpr ⟨m, ok.1, rfl⟩, chosen (prefer d test s n xs) ok.2⟩
  sound s n j xs _ h :=
    (Option.map_eq_some_iff.mp h).elim fun m out =>
      let ok := d.sound s n j xs m out.1
      ⟨ok.1, out.2 ▸ chosen (prefer d test s n xs) ok.2⟩

private def specialized {α : Type} {f : Language.Front α} (k : Circuit f)
    (hints : α → List Shape) : Pipeline :=
  (stateful k).also (Alternatives.compare k hints)

/-- Grammar and source interpretation. Choose exactly one before validation. -/
inductive Profile where
  | word
  | scalar
  | arithmetic
  | packed
  | product
  | indexed
  | keyed
  | nested
  | vector
  deriving Repr

def Profile.pipeline : Profile → Pipeline
  | .word => words
  | .scalar => (stateful (Language.generator Language.scalarFile)).also
      (Alternatives.compare (Language.fast Language.scalarFile) guesses)
  | .arithmetic => specialized (Width.Path.target (Width.Path.allWidths false))
      (fun v => guesses v.core)
  | .packed => specialized (Packing.optimize (Width.Path.allWidths false))
      (fun v => guesses v.toWidth.core)
  | .product => specialized Product.compiler
      (fun v => Alternatives.hints (v.methods.map (·.args)))
  | .indexed => (specialized Indexed.compiler
      (fun v => Alternatives.hints (v.methods.map (·.args)))).also Alternatives.indexed
  | .keyed => mapping.also Alternatives.keyed
  | .nested => VerifiedCompiler.nested
  | .vector => VerifiedCompiler.vector

def compile (p : Profile) := p.pipeline.run

/-- An exact serialized target, including its resource claim. -/
abbrev Contents := Bytes × Bytes × Bytes × Nat × Nat

def contents (m : Image) : Contents :=
  (m.source, m.target.init, m.target.code, m.reserve.gas, m.reserve.steps)

private def unpack (x : Contents) : Image :=
  ⟨x.1, ⟨x.2.1, x.2.2.1⟩, ⟨x.2.2.2.1, x.2.2.2.2⟩⟩

/-- Fallback may generate a different artifact. A request to check specific
bytes is never a request to approve the fallback instead. -/
def check (p : Profile) (s : Bytes) (n j : Nat) (xs : List Proposal) (y : Proposal) : Bool :=
  decide ((compile p s n j xs).map contents = some (contents (y.claim s)))

theorem checked {p : Profile} {s n j xs y} (h : check p s n j xs y = true) :
    compile p s n j xs = some (y.claim s) :=
  (Option.map_eq_some_iff.mp (of_decide_eq_true h)).elim fun _ out =>
    out.1.trans (congrArg some (congrArg unpack out.2))

def Claim (p : Profile) (s : Bytes) (n j : Nat) (xs : List Proposal) (y : Proposal) : Prop :=
  compile p s n j xs = some (y.claim s) ∧ p.pipeline.Domain s ∧ p.pipeline.Preserves (y.claim s)

theorem certify {p : Profile} {s n j xs y} (h : check p s n j xs y = true) :
    Claim p s n j xs y :=
  let ok := p.pipeline.sound s n j xs _ (checked h)
  ⟨checked h, ok.1, ok.2.2⟩

theorem check_iff {p : Profile} {s n j xs y} :
    check p s n j xs y = true ↔ Claim p s n j xs y :=
  ⟨certify, fun claim =>
    decide_eq_true (Option.map_eq_some_iff.mpr ⟨_, claim.1, rfl⟩)⟩

/-- Two distinct assurances: the independently specified domain has a
result for any offers and budgets, and no emitted result escapes it.
The reverse direction rules out an unaccounted success on an input
outside the domain. No claim that any optimizer is complete is needed. -/
def Statement : Prop :=
  (∀ (p : Profile) s n j xs, p.pipeline.Domain s ↔ ∃ m, compile p s n j xs = some m) ∧
  (∀ (p : Profile) s n j xs m, compile p s n j xs = some m →
    p.pipeline.Domain s ∧ m.source = s ∧ p.pipeline.Preserves m) ∧
  (∀ (p : Profile) s n j xs y, check p s n j xs y = true ↔ Claim p s n j xs y)

theorem correct : Statement :=
  ⟨fun p s n j xs =>
    ⟨fun h => (p.pipeline.total s n j xs h).elim fun m ok => ⟨m, ok.1⟩,
     fun h => h.elim fun m hit => (p.pipeline.sound s n j xs m hit).1⟩,
   fun p => p.pipeline.sound, fun _ _ _ _ _ _ => check_iff⟩

/-!
## Intermediate values for reducing large closed applications

A direct reduction can repeatedly evaluate the same source expression
while normalizing different control-flow paths. For a singleton offer,
the caller may supply intermediate trees instead. Their equalities,
the source domain, resource bounds and all branch comparisons must still
be proved. These lemmas conclude the original `Claim`; they do not add
a new acceptance predicate or change the compiler's selection rule.
-/
namespace Steps

private theorem useOffer (d : Pipeline) (test : d.Check) (s : Bytes) (n j : Nat) (y : Proposal)
    (valid : (d.run s n j [y]).isSome = true)
    (hit : (test (y.claim s) n).isSome = true) :
    (d.also test).run s n j [y] = some (y.claim s) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp valid
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hit
  simp only [Pipeline.also, hx, Option.map_some, prefer, hz, choose]

private theorem finish {p : Profile} {s : Bytes} {n j : Nat} {y : Proposal}
    (h : compile p s n j [y] = some (y.claim s)) :
    Claim p s n j [y] y :=
  let ok := p.pipeline.sound s n j [y] _ h
  ⟨h, ok.1, ok.2.2⟩

variable {α : Type} {f : Language.Front α}

def table (f : Language.Front α) (s : Bytes) : Layout :=
  ((f.parse s).map (fun t => (f.semantics t).layout)).getD []

def assumptions (f : Language.Front α) (suggest : α → List Shape) (s : Bytes) : List Shape :=
  ((f.parse s).map suggest).getD []

private theorem matchPair (k : Circuit f) (suggest : α → List Shape)
    {m : Image} {n : Nat} {x y : Tree}
    (parsed : (f.parse m.source).isSome = true)
    (src : sourceTree k m.source (table f m.source) = some x)
    (dst : nativeTree m (table f m.source) n = some y)
    (eq : Reaching.matchesAt (assumptions f suggest m.source) x y = true) :
    (Alternatives.compare k suggest m n).isSome = true := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp parsed
  simp only [table, assumptions, hp, Option.map_some, Option.getD_some] at src dst eq
  simp only [Alternatives.compare, hp, Option.bind_eq_bind, Option.bind_some]
  split
  next a b s t =>
    cases Option.some.inj (s.symm.trans src)
    cases Option.some.inj (t.symm.trans dst)
    simp [eq]
  next => simp_all

/-- The base emitter establishes membership in the domain. Both trees and
the comparison must agree with the route for the selected profile. -/
theorem paired {profile : Profile} (base k : Circuit f) (suggest : α → List Shape)
    (route : profile.pipeline = (stateful base).also (Alternatives.compare k suggest))
    {s : Bytes} {n j : Nat} {out : Proposal} (x y : Tree)
    (valid : (Language.compile base s n j [out]).isSome = true)
    (parsed : (f.parse s).isSome = true)
    (src : sourceTree k s (table f s) = some x)
    (dst : nativeTree (out.claim s) (table f s) n = some y)
    (eq : Reaching.matchesAt (assumptions f suggest s) x y = true) :
    Claim profile s n j [out] out := by
  apply finish
  unfold compile
  rw [route]
  apply useOffer _ _ _ _ _ _ valid
  exact matchPair k suggest parsed src dst eq

/-- Witness the two semantic trees without treating their computation
as part of each comparison. Equalities are still kernel checked. -/
def keyedCheck (m : Image) (n : Nat) (x y : Tree) : Bool :=
  (Variable.parse m.source).any fun p =>
    let hs := guesses ⟨Keyed.layout 0, p.entries⟩
    priceSafe m &&
      decide (Reaching.sourceTree m.source p.field.base = some x) &&
      decide (Reaching.targetTree m p.field.base hs n = some y) &&
      Reaching.matchesAt hs x y

theorem keyed {s n j} {out : Proposal} (x y : Tree)
    (valid : (Variable.compile s n j [out]).isSome = true)
    (accepted : keyedCheck (out.claim s) n x y = true) :
    Claim .keyed s n j [out] out := by
  apply finish
  apply useOffer mapping Alternatives.keyed s n j out valid
  let m := out.claim s
  change (Alternatives.keyed m n).isSome = true
  change keyedCheck m n x y = true at accepted
  cases hp : Variable.parse m.source with
  | none => simp [keyedCheck, hp] at accepted
  | some p =>
    simp only [keyedCheck, hp, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at accepted
    obtain ⟨⟨⟨price, hx⟩, hy⟩, check⟩ := accepted
    simp only [Alternatives.keyed, hp, Option.bind_eq_bind, Option.bind_some, dite_eq_left price]
    split
    next a b left right =>
      cases Option.some.inj (left.symm.trans hx)
      cases Option.some.inj (right.symm.trans hy)
      simp
      exact check
    next => simp_all

def nestedCheck (m : Image) (n j : Nat) (x y : Tree) : Bool :=
  (Cascades.sourceTree m.source).any fun q =>
     priceSafe m &&
       decide (q.semantics = x) &&
       decide (Cascades.runCode m q n = some y) &&
       (Reaching.matchesAt q.hints x y || Harvest.agrees j x y)

theorem nestedKeys {s n j} {out : Proposal} (x y : Tree)
    (valid : (Cascades.baseline s).isSome = true)
    (accepted : nestedCheck (out.claim s) n j x y = true) :
    Claim .nested s n j [out] out := by
  apply finish
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp valid
  let m := out.claim s
  have ok : Cascades.judge m n j = true := by
    change nestedCheck m n j x y = true at accepted
    cases hp : Cascades.sourceTree m.source with
    | none => simp [nestedCheck, hp] at accepted
    | some q =>
      simp only [nestedCheck, hp, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at accepted
      obtain ⟨⟨⟨price, hx⟩, hy⟩, check⟩ := accepted
      cases hx
      exact Cascades.composed price hp hy check
  change Cascades.compile s n j [out] = some m
  simp only [Cascades.compile, hz, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Cascades.prefer, show Cascades.judge (out.claim s) n j = true from ok, ite_true]
  rfl

/-- A checked partition covers the last case as well as the individual indices. -/
theorem indexed {s n j} {out : Proposal} (x : Tree)
    (valid : (Language.compile Indexed.compiler s n j [out]).isSome = true)
    (accepted : Alternatives.indexedBy (out.claim s) n x = true) :
    Claim .indexed s n j [out] out := by
  apply finish
  let base := specialized Indexed.compiler (fun v => Alternatives.hints (v.methods.map (·.args)))
  apply useOffer base Alternatives.indexed s n j out _ (Alternatives.indexedBy_ok accepted)
  simpa only [base, specialized, Pipeline.also, Option.isSome_map, stateful] using valid

-- Array histories additionally require separation of the data and length slots.
open EffectTree in
theorem array {s n j} {out : Proposal} (p q : Plan)
    (free : ArrayFaith.layoutSafe s = true)
    (valid : (baseline ArrayReader.front s).isSome = true)
    (safe : priceSafe (out.claim s) = true)
    (src : program ArrayReader.front s = some p)
    (dst : extract (out.claim s) n = some q)
    (eq : CheckedChoice.agrees ArrayReader.front s p q = true) :
    Claim .vector s n j [out] out := by
  apply finish
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp valid
  have ok := CheckedChoice.composed ArrayReader.front (n := n) safe src dst eq
  change (if ArrayFaith.layoutSafe s then CheckedChoice.build ArrayReader.front s n [out] else none) =
    some (out.claim s)
  simp only [ite_eq_left free, CheckedChoice.build, hm, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, CheckedChoice.pick, ok, ite_true]
  rfl

end Steps
end VerifiedCompiler
