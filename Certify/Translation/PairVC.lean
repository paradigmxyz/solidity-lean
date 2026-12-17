import Certify.Translation.Blocks
import Verify.LoopSource.Multi.CoupleSeqs

/-!
# Relational obligations at the source and MIR headers

The untrusted hint gives an expression over MIR words for each live
source word, a decreasing measure, and optional extra MIR facts. Every
back edge has to advance *both* machines, with no arithmetic failure.
Every exit has to be an actual exit or a failed source guard, and the
exit observations have to agree. This rule is independent of the number
of iterations and does not assume that an accumulator never overflows.
-/

namespace Certify.Translation.Paired
open SolidCore.Solidity.Source SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Refinement.Generic.Loop Verify.LoopSource.Invariant Verify.LoopSource.Multi
open SolarTV Verify.LoopSource.Equiv Verify.LoopSource.Equiv.Inv Verify.LoopSource.Interface

structure Hint where
  words : List WExpr
  measure : WExpr
  facts : List F
  deriving Repr

def Hint.θ (p : Hint) (i : Nat) : WExpr := p.words.getD i (.lit 0)

/-- The result of some source path, starting with the actual source locals. -/
def Same (E : EraseEnv) (w : WhileData) (T : Tree) (ρ : Val) (o : Observable) : Prop :=
  ∃ τ, Trail E w (start E w ρ) Generic.wordSize τ ∧ (T.eval τ).obs = o

/-- The source takes one normal step exactly when the condition is true
and no guard in the iteration exits. -/
def continues (w : WhileData) (n : Nat) (θ : Nat → WExpr) : List F :=
  F.fact (instW n w.len θ w.c) true ::
    w.gs.map fun g => F.fact (instW n w.len θ g) false

abbrev All (K : List F) (σ : Val) : Prop := ∀ f ∈ K, f.Holds σ
abbrev Valid (qs : List Inv.Seq) : Prop := ∀ s ∈ qs, s.Valid

variable {w : WhileData} {n : Nat} {θ : Nat → WExpr} {σ ρ : Val} {K : List F}
  {T t : Tree} {E : EraseEnv} {p : Hint}

theorem continues_iff :
    All (continues w n θ) σ ↔
      let v := extV σ n w.len fun j => (θ j).eval σ
      w.c.eval v ≠ 0 ∧ fires w v = false := by
  simp [All, continues, F.Holds, eval_instW, fires, List.any_eq_false]

def exits (w : WhileData) (n : Nat) (θ : Nat → WExpr) (K : List F) (t T : Tree) :
    List Inv.Seq :=
  (K ++ continues w n θ, none) :: endSeqsA [] K t (instT n w.len θ T)

theorem exits_sound (hv : Valid (exits w n θ K t T)) (ok : σ.Ok) (hyps : All K σ) (m : Nat) :
    let v := extV σ n w.len fun j => (θ j).eval σ
    Trail E w v m v ∧ (T.eval v).obs = (t.eval σ).obs := by
  refine ⟨.stop ?_, ?_⟩
  · by_contra! h
    have go : All (continues w n θ) σ := continues_iff.mpr
      ⟨h.1, Bool.eq_false_iff.mpr h.2⟩
    apply hv _ List.mem_cons_self σ
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact hyps f h
    · exact go f h
  · rw [← eval_instT]
    exact (endSeqsA_sound (fun _ h => hv _ (List.mem_cons_of_mem _ h)) ok
      (fun _ h => absurd h List.not_mem_nil) hyps).symm


def requireAll (K goals : List F) : List Inv.Seq :=
  goals.map fun g => (K, some g)

theorem requireAll_sound {G : List F} (h : Valid (requireAll K G)) (hK : All K σ) :
    All G σ :=
  fun g hg => h _ (List.mem_map.mpr ⟨g, hg, rfl⟩) σ hK

theorem splitValid {a b : List Inv.Seq} (hv : Valid (a ++ b)) : Valid a ∧ Valid b :=
  ⟨fun x hx => hv x (List.mem_append_left b hx), fun x hx => hv x (List.mem_append_right a hx)⟩

/-- Each source word at the next header must have the same value as
the appropriate expression on the current side. -/
def aligns (w : WhileData) (n : Nat) (p : Hint) (hs : List WExpr) (v : Nat → WExpr) : List F :=
  (List.range w.len).map (fun j => F.eq (Inv.sub n hs (p.θ j)) (v j)) ++
    p.facts.map (·.sub n hs)

def view (w : WhileData) (n : Nat) (p : Hint) (σ : Val) : Val :=
  extV σ n w.len fun j => (p.θ j).eval σ

theorem aligns_sound {hs : List WExpr} {v : Nat → WExpr} (hl : n ≤ σ.args.length)
    (h : All (aligns w n p hs v) σ) :
    view w n p (nextVal n σ hs) = (extV σ n w.len fun j => (v j).eval σ) ∧
      All p.facts (nextVal n σ hs) := by
  constructor
  · unfold view
    rw [← extV_trunc, trunc_nextVal hl, extV_trunc]
    apply extV_congr
    intro j hj
    have eq := h _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
    simpa only [F.Holds, Inv.sub_eval hl hs] using eq
  · intro x hx
    exact (F.sub_holds hl hs x).mp
      (h _ (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩)))

def record (E : EraseEnv) (w : WhileData) (n : Nat) (p : Hint) (T : Tree) (ρ : Val) : LoopRecord :=
  { H := w.H E, c := instW n w.len p.θ w.c, m := p.measure.eval
    -- OblR uses only the measure, condition and invariant. The normal back edge
    -- is not the exit tree: blockAt gets that tree from the actual source.
    bb := .leaf (.normal w.S2)
    P := fun σ => ∀ τ, Trail E w (view w n p σ) (p.measure.eval σ) τ → Same E w T ρ (T.eval τ).obs }

/-- Entry is checked at the call valuation. There need not be a back
edge if the loop exits immediately. -/
def before (w : WhileData) (n : Nat) (p : Hint) (T : Tree) (row : Facts × Out) : List Inv.Seq :=
  let K := Inv.factsF row.1
  match row.2 with
  | .back hs => requireAll K (aligns w n p hs w.θ0)
  | .exit t => exits w n w.θ0 K t T

def during (w : WhileData) (n : Nat) (p : Hint) (T : Tree) (row : Facts × Out) : List Inv.Seq :=
  let K := Inv.factsF row.1 ++ p.facts
  match row.2 with
  | .back hs =>
    let moved := fun j => instW n w.len p.θ (w.step j)
    requireAll K (continues w n p.θ ++ aligns w n p hs moved ++
      [.lt (Inv.sub n hs p.measure) p.measure])
  | .exit t => exits w n p.θ K t T

def sequents (w : WhileData) (n : Nat) (p : Hint) (T : Tree)
    (cases : List Facts) (le li : List (Facts × Out)) : List Inv.Seq :=
  le.flatMap (before w n p T) ++ li.flatMap (during w n p T) ++
    [(p.facts ++ cases.map Inv.noCase, none)]


theorem reenter (hb : w.base E = n) (σ : Val) :
    next E w (view w n p σ) =
      extV σ n w.len (fun j => (instW n w.len p.θ (w.step j)).eval σ) := by
  simp only [next, view, hb, eval_instW, extV_extV]
  rfl

theorem sequent_sound {cases : List Facts} {le li : List (Facts × Out)}
    (hb : w.base E = n) (hv : Valid (sequents w n p T cases le li)) :
    OblR (record E w n p T) id (All p.facts) (fun _ => True) n cases (Same E w T) le li := by
  obtain ⟨pairs, cover⟩ := splitValid hv
  obtain ⟨entry, body⟩ := splitValid pairs
  constructor
  · rintro ρ len ok _ ⟨K, edge⟩ he path
    have proof : Valid (before w n p T (K, edge)) :=
      fun _ h => entry _ (List.mem_flatMap.mpr ⟨_, he, h⟩)
    have init : start E w ρ = extV ρ n w.len (fun j => (w.θ0 j).eval ρ) := by
      rw [start, headVal, hb]
      rfl
    cases edge with
    | exit t =>
      obtain ⟨tr, hit⟩ := exits_sound (E := E) (w := w) (n := n) (θ := w.θ0) (t := t)
        (T := T) proof ok (factsF_holds path) Generic.wordSize
      rw [← init] at tr hit
      exact ⟨_, tr, hit⟩
    | back hs =>
      have align : All (aligns w n p hs w.θ0) ρ := requireAll_sound proof (factsF_holds path)
      obtain ⟨eq, inv⟩ := aligns_sound len.ge align
      refine ⟨?_, inv⟩
      intro τ tr
      refine ⟨τ, ?_, rfl⟩
      rw [init, ← eq]
      exact tr.mono (WExpr.eval_lt _ _).le
  · rintro σ hl ok _ ready inv ⟨K, edge⟩ he path
    have proof : Valid (during w n p T (K, edge)) :=
      fun _ h => body _ (List.mem_flatMap.mpr ⟨_, he, h⟩)
    have H : All (factsF K ++ p.facts) σ := by
      intro f hf
      rcases List.mem_append.mp hf with h | h
      · exact factsF_holds path _ h
      · exact inv _ h
    change ∀ τ, Trail E w (view w n p σ) (p.measure.eval σ) τ →
      Same E w T (trunc n σ) (T.eval τ).obs at ready
    cases edge with
    | exit t =>
      obtain ⟨tr, hit⟩ := exits_sound (w := w) (E := E) (n := n) (θ := p.θ) (T := T)
        (t := t) proof ok H (p.measure.eval σ)
      show Same E w T _ (t.eval σ).obs
      rw [← hit]
      exact ready _ tr
    | back hs =>
      let move := fun j => instW n w.len p.θ (w.step j)
      have all : All (continues w n p.θ ++ aligns w n p hs move ++
          [.lt (Inv.sub n hs p.measure) p.measure]) σ := requireAll_sound proof H
      obtain ⟨go, safe⟩ := (continues_iff (w := w) (n := n) (θ := p.θ) (σ := σ)).mp
        (fun _ h => all _ (List.mem_append_left _ (List.mem_append_left _ h)))
      have aligned : All (aligns w n p hs move) σ :=
        fun _ h => all _ (List.mem_append_left _ (List.mem_append_right _ h))
      have dec := all _ (List.mem_append_right _ List.mem_cons_self)
      simp only [F.Holds, Inv.sub_eval hl hs] at dec
      obtain ⟨eq, inv'⟩ := aligns_sound hl aligned
      rw [← reenter hb] at eq
      refine ⟨⟨ready, ?_, ?_, dec⟩, inv'⟩
      · simpa only [record, id, eval_instW] using go
      · intro τ tr
        apply ready
        refine .more go safe ?_ dec
        rw [← eq]
        exact tr
  · intro σ _ _ _ _ inv
    by_contra nope
    apply cover _ List.mem_cons_self σ
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact inv f hf
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
      exact noCase_holds fun h => nope ⟨k, hk, h⟩

/-- info: 'Certify.Translation.Paired.sequent_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sequent_sound
end Certify.Translation.Paired
