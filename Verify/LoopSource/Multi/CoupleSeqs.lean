import Verify.LoopSource.Multi.Couple
import Verify.LoopSource.Multi.SeqsA
import Verify.LoopSource.Equiv.Seq
import Verify.LoopSource.Multi.EndA

/-!
# The coupled MIR leaves' obligations as sequents: substitution

`oblF_coupled` (`Couple.lean`) states its premises at the source header valuation `toSrcθ E wd n θ σ`, the
call's words with `θ`'s words over the MIR header valuation `σ` above them. When the source header starts
right after the call's words (`wd.base E = n`), a source word or tree at that valuation is the word or
tree with its fresh words replaced by `θ`, at `σ` itself, so every premise is a sequent over the MIR
header valuation, of the forms `Inv.Seq` already decides:

* `instT`: a tree with its fresh words replaced (`instW` on its conditions, bytes, writes and logs), and
  `eval_instT`: its value at `ρ` is the tree's at `extV ρ base len (θ · ρ)`;
* `extV_trunc`: extending a valuation above its first `n` words does not read the words above `n`, so
  `toSrcθ` is `extV` of `σ` itself;
* `eval_toSrcθ`, `holds_toSrcθ`, `tree_toSrcθ`: words, formulas and trees at `toSrcθ σ` are their `θ`-instances
  at `σ`.

The sequent builders and their soundness into `oblF_coupled`'s premises build on these.
-/

namespace Verify.LoopSource.Multi
open SolidCore.Refinement SolidCore.Refinement.Generic SolidCore.Refinement.Generic.Loop
open Verify.LoopSource.Invariant Verify.LoopSource.Equiv
open Verify.LoopSource.Equiv.Inv (F Seq)

/-- A tree with its fresh words `.arg (base + j)`, `j < len`, replaced by `θ j`. -/
def instT (base len : Nat) (θ : Nat → WExpr) : Tree → Tree
  | .halt ok out ws ls =>
    .halt ok (out.map (instO base len θ)) (instWs base len θ ws) (ls.map (instLog base len θ))
  | .ite c t e => .ite (instW base len θ c) (instT base len θ t) (instT base len θ e)

theorem eval_instT (ρ : Val) (base len : Nat) (θ : Nat → WExpr) :
    ∀ T : Tree, (instT base len θ T).eval ρ = T.eval (extV ρ base len fun j => (θ j).eval ρ)
  | .halt ok out ws ls => by
    simp only [instT, Tree.eval, List.map_map]
    have ho : (OByte.eval ρ ∘ instO base len θ) = OByte.eval (extV ρ base len fun j => (θ j).eval ρ) :=
      funext fun o => eval_instO ρ base len θ o
    have hl : (Log.eval ρ ∘ instLog base len θ) = Log.eval (extV ρ base len fun j => (θ j).eval ρ) :=
      funext fun l => logEval_inst ρ base len θ l
    have hw : Writes.store ρ (instWs base len θ ws) =
        Writes.store (extV ρ base len fun j => (θ j).eval ρ) ws :=
      funext fun k => store_instWs ρ base len θ k ws
    rw [ho, hl, hw]
    rfl
  | .ite c t e => by
    simp only [instT, Tree.eval, eval_instW, eval_instT ρ base len θ t, eval_instT ρ base len θ e]

/-- Extending above the first `n` words reads only those words of the valuation. -/
theorem extV_trunc (σ : Val) (n len : Nat) (f : Nat → Nat) :
    extV (trunc n σ) n len f = extV σ n len f := by
  have h : (List.range n).map (fun i => (List.take n σ.args).getD i 0) =
      (List.range n).map (fun i => σ.args.getD i 0) := by
    apply List.map_congr_left
    intro i hi
    have hi' : i < n := List.mem_range.mp hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi', ite_true]
  simp only [extV, trunc, h]

theorem toSrcθ_eq {E : EraseEnv} {wd : WhileData} {n : Nat} (hb : wd.base E = n) (θ : Nat → WExpr)
    (σ : Val) : toSrcθ E wd n θ σ = extV σ n wd.len fun j => (θ j).eval σ := by
  simp only [toSrcθ, WhileData.at_, hb, extV_trunc]

/-- A source word at the coupled valuation is its `θ`-instance at the MIR header valuation. -/
theorem eval_toSrcθ {E : EraseEnv} {wd : WhileData} {n : Nat} (hb : wd.base E = n)
    (θ : Nat → WExpr) (σ : Val) (w : WExpr) :
    w.eval (toSrcθ E wd n θ σ) = (instW n wd.len θ w).eval σ := by
  rw [toSrcθ_eq hb, eval_instW]

/-- A source formula at the coupled valuation is its `θ`-instance at the MIR header valuation. -/
theorem holds_toSrcθ {E : EraseEnv} {wd : WhileData} {n : Nat} (hb : wd.base E = n)
    (θ : Nat → WExpr) (σ : Val) (g : F) :
    g.Holds (toSrcθ E wd n θ σ) ↔ (instF n wd.len θ g).Holds σ := by
  rw [toSrcθ_eq hb, holds_instF]

/-- A source tree at the coupled valuation is its `θ`-instance at the MIR header valuation. -/
theorem tree_toSrcθ {E : EraseEnv} {wd : WhileData} {n : Nat} (hb : wd.base E = n)
    (θ : Nat → WExpr) (σ : Val) (T : Tree) :
    T.eval (toSrcθ E wd n θ σ) = (instT n wd.len θ T).eval σ := by
  rw [toSrcθ_eq hb, eval_instT]

/-- info: 'Verify.LoopSource.Multi.tree_toSrcθ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms tree_toSrcθ

/-! ## The coupled leaves' sequents and their soundness -/

/-- The hypotheses of an entry leaf with facts `K`, at the call valuation. -/
def entryHypsC (E : EraseEnv) (K : Facts) : List F := Inv.factsF E.facts ++ Inv.factsF K

/-- The hypotheses of an iteration leaf with facts `K`, at the MIR header valuation: its facts, the
MIR-only invariant `X`, and the call's facts and the source invariant `Is` at the coupled valuation. -/
def iterHypsC (E : EraseEnv) (wd : WhileData) (n : Nat) (θ : Nat → WExpr) (Is X : List F)
    (K : Facts) : List F :=
  Inv.factsF K ++ X ++ (Inv.factsF E.facts ++ Is).map (instF n wd.len θ)

/-- **The coupled leaves' sequents are valid**: one statement per kind of leaf, each a `Seq.Valid` the
generator emits and the kernel checks. -/
structure CoupledValid (E : EraseEnv) (wd : WhileData) (n : Nat) (θ : Nat → WExpr) (Is X : List F)
    (cases : List Facts) (T : Tree) (le li : List (Facts × Out)) : Prop where
  entryBack : ∀ p ∈ le, ∀ hs, p.2 = .back hs →
    (∀ j, j < wd.len →
      Seq.Valid (entryHypsC E p.1, some (F.eq (Inv.sub n hs (θ j)) (wd.θ0 j)))) ∧
    ∀ x ∈ X, Seq.Valid (entryHypsC E p.1, some (x.sub n hs))
  entryExit : ∀ p ∈ le, ∀ T', p.2 = .exit T' →
    Seq.Valid (entryHypsC E p.1, some (F.fact (instW n wd.len wd.θ0 wd.c) false)) ∧
    ∀ s ∈ endSeqsA [] (entryHypsC E p.1) T' (instT n wd.len wd.θ0 T), s.Valid
  iterBack : ∀ p ∈ li, ∀ hs, p.2 = .back hs →
    Seq.Valid (iterHypsC E wd n θ Is X p.1, some (F.fact (instW n wd.len θ wd.c) true)) ∧
    (∀ j, j < wd.len → Seq.Valid (iterHypsC E wd n θ Is X p.1,
      some (F.eq (Inv.sub n hs (θ j)) (instW n wd.len θ (wd.step j))))) ∧
    ∀ x ∈ X, Seq.Valid (iterHypsC E wd n θ Is X p.1, some (x.sub n hs))
  iterExit : ∀ p ∈ li, ∀ T', p.2 = .exit T' →
    Seq.Valid (iterHypsC E wd n θ Is X p.1, some (F.fact (instW n wd.len θ wd.c) false)) ∧
    ∀ s ∈ endSeqsA [] (iterHypsC E wd n θ Is X p.1) T' (instT n wd.len θ T), s.Valid
  cover : Seq.Valid (X ++ (Inv.factsF E.facts ++ Is).map (instF n wd.len θ) ++
    cases.map Inv.noCase, none)

theorem iterV_zero {E : EraseEnv} {wd : WhileData} {n : Nat} (hb : wd.base E = n) (ρ : Val) :
    iterV E wd ρ 0 = extV ρ n wd.len fun j => (wd.θ0 j).eval ρ := by
  simp only [iterV, headVal, hb]
  rfl

/-- **Valid coupled sequents give the coupled MIR obligations**, for a prefix that always reaches the
loop (`G := fun _ => True`). -/
theorem oblF_of_coupledValid {E : EraseEnv} {wd : WhileData} {Is : List F} {μ : Val → Val → Nat}
    (ho : OblA E wd (InvP Is) μ) {n : Nat} (hb : wd.base E = n)
    (hK : factsBelow (wd.base E) E.facts = true) {θ : Nat → WExpr} {X : List F}
    {cases : List Facts} {T : Tree} {le li : List (Facts × Out)}
    (cv : CoupledValid E wd n θ Is X cases T le li) :
    OblF (recA E wd (InvP Is) μ (fun _ => True)) (toSrcθ E wd n θ) (fun σ => ∀ x ∈ X, x.Holds σ)
      (fun ρ => E.facts.Hold ρ ∧ ρ.Ok) n cases
      (fun ρ => (T.eval (srcVal E wd (fun _ => True) ρ)).obs) le li := by
  have hiter : ∀ σ : Val, E.facts.Hold (trunc n σ) → IterP E wd (InvP Is) (trunc n σ) (toSrcθ E wd n θ σ) →
      (∀ x ∈ X, x.Holds σ) → ∀ K : Facts, K.Hold σ → ∀ f ∈ iterHypsC E wd n θ Is X K, f.Holds σ := by
    intro σ hA hP hX K hKσ f hf
    have hEσ : E.facts.Hold (toSrcθ E wd n θ σ) :=
      (hold_extV (trunc n σ) (wd.base E) wd.len _ hK).mpr hA
    simp only [iterHypsC, List.mem_append, List.mem_map] at hf
    rcases hf with (hf | hf) | ⟨g, hg, rfl⟩
    · exact Inv.factsF_holds hKσ f hf
    · exact hX f hf
    · rw [← holds_toSrcθ hb θ σ g]
      rcases hg with hg | hg
      · exact Inv.factsF_holds hEσ g hg
      · exact hP.1 g hg
  have hentry : ∀ ρ : Val, E.facts.Hold ρ → ∀ K : Facts, K.Hold ρ → ∀ f ∈ entryHypsC E K, f.Holds ρ := by
    intro ρ hE K hKρ f hf
    simp only [entryHypsC, List.mem_append] at hf
    rcases hf with hf | hf
    · exact Inv.factsF_holds hE f hf
    · exact Inv.factsF_holds hKρ f hf
  refine oblF_coupled ho ?_ ?_ ?_ ?_ ?_
  · intro ρ hlen hok hE p hp hh T' h2
    obtain ⟨hc, hv⟩ := cv.entryExit p hp T' h2
    have hH := hentry ρ hE p.1 hh
    have hz : (instW n wd.len wd.θ0 wd.c).eval ρ = 0 := (hc ρ hH).mpr rfl
    rw [eval_instW, ← iterV_zero hb] at hz
    rw [srcVal_pos trivial, srcExit_eq (k := 0) hz (fun _ h => absurd h (Nat.not_lt_zero _)),
      iterV_zero hb, ← eval_instT]
    exact endSeqsA_sound hv hok (fun _ h => absurd h List.not_mem_nil) hH
  · intro ρ hlen hok hE p hp hh hs h2
    obtain ⟨hθ, hX⟩ := cv.entryBack p hp hs h2
    have hH := hentry ρ hE p.1 hh
    refine ⟨fun j hj => ?_, fun x hx => ?_, trivial⟩
    · have h := hθ j hj ρ hH
      simp only [F.Holds, Inv.sub_eval hlen.ge hs] at h
      exact h
    · exact (Inv.F.sub_holds hlen.ge hs x).mp (hX x hx ρ hH)
  · intro σ hl hok hA hP hX p hp hh T' h2
    obtain ⟨hc, hv⟩ := cv.iterExit p hp T' h2
    have hH := hiter σ hA hP hX p.1 hh
    refine ⟨?_, ?_⟩
    · rw [eval_toSrcθ hb]
      exact (hc σ hH).mpr rfl
    · rw [tree_toSrcθ hb]
      exact endSeqsA_sound hv hok (fun _ h => absurd h List.not_mem_nil) hH
  · intro σ hl hok hA hP hX p hp hh hs h2
    obtain ⟨hc, hθ, hXs⟩ := cv.iterBack p hp hs h2
    have hH := hiter σ hA hP hX p.1 hh
    refine ⟨?_, fun j hj => ?_, fun x hx => ?_⟩
    · rw [eval_toSrcθ hb]
      intro h0
      exact absurd ((hc σ hH).mp h0) (by simp)
    · have h := hθ j hj σ hH
      simp only [F.Holds, Inv.sub_eval hl hs] at h
      rw [eval_toSrcθ hb]
      exact h
    · exact (Inv.F.sub_holds hl hs x).mp (hXs x hx σ hH)
  · intro σ hl hok hA hP hX
    by_contra hno
    have hall : ∀ c ∈ cases, ¬ c.Hold σ := fun c hc h => hno ⟨c, hc, h⟩
    apply cv.cover σ
    intro f hf
    simp only [List.mem_append, List.mem_map] at hf
    rcases hf with (hf | ⟨g, hg, rfl⟩) | ⟨c, hc, rfl⟩
    · exact hX f hf
    · exact hiter σ hA hP hX [] (fun _ h => absurd h List.not_mem_nil) _
        (List.mem_append_right _ (List.mem_map_of_mem (List.mem_append.mpr hg)))
    · exact Inv.noCase_holds (hall c hc)

/-- info: 'Verify.LoopSource.Multi.oblF_of_coupledValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms oblF_of_coupledValid

/-! ## The coupled sequents as one list -/

/-- The sequents of an entry leaf. -/
def entrySeqsC (E : EraseEnv) (wd : WhileData) (n : Nat) (θ : Nat → WExpr) (X : List F) (T : Tree)
    (p : Facts × Out) : List Seq :=
  match p.2 with
  | .back hs =>
    (List.range wd.len).map (fun j => (entryHypsC E p.1, some (F.eq (Inv.sub n hs (θ j)) (wd.θ0 j)))) ++
      X.map fun x => (entryHypsC E p.1, some (x.sub n hs))
  | .exit T' =>
    (entryHypsC E p.1, some (F.fact (instW n wd.len wd.θ0 wd.c) false)) ::
      endSeqsA [] (entryHypsC E p.1) T' (instT n wd.len wd.θ0 T)

/-- The sequents of an iteration leaf. -/
def iterSeqsC (E : EraseEnv) (wd : WhileData) (n : Nat) (θ : Nat → WExpr) (Is X : List F) (T : Tree)
    (p : Facts × Out) : List Seq :=
  match p.2 with
  | .back hs =>
    (iterHypsC E wd n θ Is X p.1, some (F.fact (instW n wd.len θ wd.c) true)) ::
      ((List.range wd.len).map (fun j => (iterHypsC E wd n θ Is X p.1,
        some (F.eq (Inv.sub n hs (θ j)) (instW n wd.len θ (wd.step j))))) ++
      X.map fun x => (iterHypsC E wd n θ Is X p.1, some (x.sub n hs)))
  | .exit T' =>
    (iterHypsC E wd n θ Is X p.1, some (F.fact (instW n wd.len θ wd.c) false)) ::
      endSeqsA [] (iterHypsC E wd n θ Is X p.1) T' (instT n wd.len θ T)

/-- **All coupled sequents**: every entry leaf's, every iteration leaf's, and the cover. -/
def coupledSeqs (E : EraseEnv) (wd : WhileData) (n : Nat) (θ : Nat → WExpr) (Is X : List F)
    (cases : List Facts) (T : Tree) (le li : List (Facts × Out)) : List Seq :=
  le.flatMap (entrySeqsC E wd n θ X T) ++ li.flatMap (iterSeqsC E wd n θ Is X T) ++
    [(X ++ (Inv.factsF E.facts ++ Is).map (instF n wd.len θ) ++ cases.map Inv.noCase, none)]

/-- **Valid coupled sequents are `CoupledValid`.** -/
theorem coupledValid_of_seqs {E : EraseEnv} {wd : WhileData} {n : Nat} {θ : Nat → WExpr}
    {Is X : List F} {cases : List Facts} {T : Tree} {le li : List (Facts × Out)}
    (hv : ∀ s ∈ coupledSeqs E wd n θ Is X cases T le li, s.Valid) :
    CoupledValid E wd n θ Is X cases T le li := by
  have hE : ∀ p ∈ le, ∀ s ∈ entrySeqsC E wd n θ X T p, s.Valid := fun p hp s hs =>
    hv s (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, hs⟩)))
  have hI : ∀ p ∈ li, ∀ s ∈ iterSeqsC E wd n θ Is X T p, s.Valid := fun p hp s hs =>
    hv s (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, hs⟩)))
  refine ⟨?_, ?_, ?_, ?_, hv _ (List.mem_append_right _ (List.mem_singleton_self _))⟩
  · intro p hp hs h2
    have h := hE p hp
    simp only [entrySeqsC, h2] at h
    exact ⟨fun j hj => h _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)),
      fun x hx => h _ (List.mem_append_right _ (List.mem_map_of_mem hx))⟩
  · intro p hp T' h2
    have h := hE p hp
    simp only [entrySeqsC, h2] at h
    exact ⟨h _ (List.mem_cons_self ..), fun s hs => h s (List.mem_cons_of_mem _ hs)⟩
  · intro p hp hs h2
    have h := hI p hp
    simp only [iterSeqsC, h2] at h
    exact ⟨h _ (List.mem_cons_self ..),
      fun j hj => h _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))),
      fun x hx => h _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hx)))⟩
  · intro p hp T' h2
    have h := hI p hp
    simp only [iterSeqsC, h2] at h
    exact ⟨h _ (List.mem_cons_self ..), fun s hs => h s (List.mem_cons_of_mem _ hs)⟩

/-- info: 'Verify.LoopSource.Multi.coupledValid_of_seqs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms coupledValid_of_seqs

end Verify.LoopSource.Multi
