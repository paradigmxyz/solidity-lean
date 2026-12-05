import Verify.Gas.Loop.PerCall

/-!
# Gas of a loop tree: loops in sequence and nested, composed per loop

A function's control flow, as far as its gas goes, is a tree (`LTree`): straight-line runs of
blocks (`leaf n`), one part after another (`seq a b`), and counted loops (`loop K body x`: at most
`K` iterations of `body`, then `x` blocks to leave). Its block fuel and its gas at a per-block cost
`w` follow the tree:

    fuel (leaf n) = n                     gas w (leaf n) = w * n
    fuel (seq a b) = fuel a + fuel b      gas w (seq a b) = gas w a + gas w b
    fuel (loop K b x) = K * fuel b + x    gas w (loop K b x) = K * gas w b + w * x

so a nested body's gas holds the inner loop's `K_inner * pi_inner + ex_inner`. With the loop checker's
cost `w = 22100 * bmax c` the bound `gasBoundL c (fuel t)` is `gas w t + memory` (`gasBoundL_tree`).

The run follows the tree (`TreeRuns`): a leaf reaches its continuation within its blocks, a sequence
composes, and a loop node is the bridge of one loop (a header relation over an index, a measure at
most `K` on entry, each iteration a run of the body back to the header at a lower measure, and the
exit, once the loop stops, within `x` blocks to the continuation). Every step may instead end
the run. `TreeRuns.leads` proves, by induction on the tree and on each loop's measure, that the run
reaches the continuation or ends within `fuel t` blocks: per-iteration accounting, no bound beyond
each loop's own `K`. From the entry with no continuation (`False`) that is the `ends` premise of the
loop checker's forward theorem, so `resources_of_tree` gives `Shapes.Resources` at the tree's gas,
call by call (the tree, and so each `K`, may depend on the call).

A loop that stops by ending the run (`Verify.Gas.FixedFuel.Loops`: the exit ends within `X`) is the
tree `seq (leaf E) (loop K (leaf B) X)` (`treeRuns_of_loops`), whose gas is
`K * perIterGas c B + exitGas c E X` (`gasBoundL_single`). Loops in sequence or nested need each loop's
exit to reach the next part rather than end the run, which `Loops` does not state: the loop node
takes that bridge.

`Le` orders trees of one shape by their iteration bounds; gas is monotone in it (`gas_mono`), so a fit
at each loop's largest bound `Kmax_i` is a fit at every call's own bounds (`fit_of_le`).
-/

namespace Verify.Gas.Loop

open SolarTV SolarTV.Machine
open SolidCore.Refinement.Solar.Assemble SolarTV.Assembly
open SolidCore.Refinement.Solar.AssembleLoop
open Verify.Gas.FixedFuel Verify.LoopSource.Interface
open SolidCore.Refinement.Generic (Val)
open EthLib.Execution.Evm (memoryGasCost)

/-- A function's gas shape: straight-line blocks, sequences and counted loops. -/
inductive LTree where
  | leaf (n : Nat)
  | seq (a b : LTree)
  | loop (K : Nat) (body : LTree) (exit : Nat)
  deriving Repr, DecidableEq

namespace LTree

/-- The tree's block fuel. -/
def fuel : LTree → Nat
  | leaf n => n
  | seq a b => a.fuel + b.fuel
  | loop K body x => K * body.fuel + x

/-- The tree's gas at a per-block cost `w`. -/
def gas (w : Nat) : LTree → Nat
  | leaf n => w * n
  | seq a b => a.gas w + b.gas w
  | loop K body x => K * body.gas w + w * x

theorem gas_eq (w : Nat) (t : LTree) : t.gas w = w * t.fuel := by
  induction t with
  | leaf n => rfl
  | seq a b iha ihb => simp only [gas, fuel, iha, ihb, Nat.mul_add]
  | loop K body x ih =>
    simp only [gas, fuel, ih, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm K w]

/-- Trees of one shape, each loop's bound at most the other's. -/
inductive Le : LTree → LTree → Prop
  | leaf (n : Nat) : Le (leaf n) (leaf n)
  | seq {a b a' b' : LTree} : Le a a' → Le b b' → Le (seq a b) (seq a' b')
  | loop {K K' : Nat} {body body' : LTree} {x : Nat} :
      K ≤ K' → Le body body' → Le (loop K body x) (loop K' body' x)

/-- **Gas is monotone in each loop's bound.** -/
theorem gas_mono {w : Nat} {t t' : LTree} (h : Le t t') : t.gas w ≤ t'.gas w := by
  induction h with
  | leaf n => exact Nat.le_refl _
  | seq _ _ iha ihb => exact Nat.add_le_add iha ihb
  | loop hK _ ih => exact Nat.add_le_add_right (Nat.mul_le_mul hK ih) _

end LTree

/-! ## Runs that follow the tree -/

variable {ς : Type} {step : ς → Option (Res ⊕ ς)}

theorem reach_trans {j k : Nat} {x y z : ς} (h1 : Reach step j x y) (h2 : Reach step k y z) :
    Reach step (j + k) x z := by
  induction h1 with
  | refl => simpa using h2
  | cont hs _ ih => rw [Nat.add_right_comm]; exact .cont hs (ih h2)

theorem within_trans {j k : Nat} {x y z : ς} (h1 : Within step j x y) (h2 : Within step k y z) :
    Within step (j + k) x z := by
  obtain ⟨a, ha, r1⟩ := h1
  obtain ⟨b, hb, r2⟩ := h2
  exact ⟨a + b, Nat.add_le_add ha hb, reach_trans r1 r2⟩

/-- From `x`, within `k` blocks, the run reaches a configuration where `Q` holds, or ends. -/
def Leads (step : ς → Option (Res ⊕ ς)) (k : Nat) (x : ς) (Q : ς → Prop) : Prop :=
  (∃ y, Within step k x y ∧ Q y) ∨ ∃ r, iterate step k x = some r

theorem Leads.mono {k k' : Nat} {x : ς} {Q : ς → Prop} (h : Leads step k x Q) (hk : k ≤ k') :
    Leads step k' x Q := by
  rcases h with ⟨y, ⟨j, hj, hr⟩, hq⟩ | ⟨r, hr⟩
  · exact .inl ⟨y, ⟨j, by omega, hr⟩, hq⟩
  · exact .inr ⟨r, iterate_mono_le hk hr⟩

theorem Leads.seq {k1 k2 : Nat} {x : ς} {Q1 Q2 : ς → Prop} (h1 : Leads step k1 x Q1)
    (h2 : ∀ y, Q1 y → Leads step k2 y Q2) : Leads step (k1 + k2) x Q2 := by
  rcases h1 with ⟨y, hw, hq⟩ | ⟨r, hr⟩
  · rcases h2 y hq with ⟨z, hw', hq'⟩ | ⟨r, hr⟩
    · exact .inl ⟨z, within_trans hw hw', hq'⟩
    · exact .inr ⟨r, iterate_of_within hw hr⟩
  · exact .inr ⟨r, iterate_mono_le (Nat.le_add_right _ _) hr⟩

/-- **A run that follows the tree** from `x` to the continuation `Q`. A loop node is one loop's bridge:
the header relation `At` over an index `ι` (such as a loop record's valuations), its measure `μ`
and its condition `go`; on entry the measure is at most `K`; an iteration (`go`) has a positive
measure and runs the body back to the header at a lower measure; a stop (not `go`) reaches `Q`
within the exit's blocks. Every step may end the run instead. -/
inductive TreeRuns (step : ς → Option (Res ⊕ ς)) : LTree → ς → (ς → Prop) → Prop
  | leaf {n : Nat} {x : ς} {Q : ς → Prop} : Leads step n x Q → TreeRuns step (.leaf n) x Q
  | seq {a b : LTree} {x : ς} {Q1 Q : ς → Prop} :
      TreeRuns step a x Q1 → (∀ y, Q1 y → TreeRuns step b y Q) → TreeRuns step (.seq a b) x Q
  | loop {K : Nat} {body : LTree} {ex : Nat} {x : ς} {Q : ς → Prop} {ι : Type}
      (At : ι → ς → Prop) (μ : ι → Nat) (go : ι → Prop) (i0 : ι) :
      At i0 x → μ i0 ≤ K →
      (∀ i y, At i y → go i → 0 < μ i) →
      (∀ i y, At i y → go i → TreeRuns step body y (fun z => ∃ j, At j z ∧ μ j < μ i)) →
      (∀ i y, At i y → ¬go i → Leads step ex y Q) →
      TreeRuns step (.loop K body ex) x Q

/-- **The run reaches the continuation or ends within the tree's fuel**: by induction on the tree,
and in a loop on its measure, each iteration charged the body's fuel. -/
theorem TreeRuns.leads {t : LTree} {x : ς} {Q : ς → Prop} (h : TreeRuns step t x Q) :
    Leads step t.fuel x Q := by
  induction h with
  | leaf h => exact h
  | seq _ _ iha ihb => exact Leads.seq iha ihb
  | @loop K body ex x Q ι At μ go i0 hx hK hpos _ hstop ihb =>
    have key : ∀ n i y, At i y → μ i ≤ n → Leads step (n * body.fuel + ex) y Q := by
      intro n
      induction n with
      | zero =>
        intro i y hy hle
        by_cases hg : go i
        · exact absurd (hpos i y hy hg) (by omega)
        · simpa using hstop i y hy hg
      | succ n ihn =>
        intro i y hy hle
        by_cases hg : go i
        · have h := Leads.seq (ihb i y hy hg) (k2 := n * body.fuel + ex) (Q2 := Q)
            (fun z ⟨j, hj, hlt⟩ => ihn j z hj (by omega))
          rw [show body.fuel + (n * body.fuel + ex) = (n + 1) * body.fuel + ex by
            rw [Nat.succ_mul]; omega] at h
          exact h
        · exact (hstop i y hy hg).mono (Nat.le_add_left _ _)
    exact key K i0 x hx hK

/-- **From the entry with no continuation, the run ends within the tree's fuel.** -/
theorem TreeRuns.ends {t : LTree} {x : ς} (h : TreeRuns step t x (fun _ => False)) :
    ∃ r, iterate step t.fuel x = some r := by
  rcases h.leads with ⟨_, _, hf⟩ | hr
  · exact hf.elim
  · exact hr

/-! ## One loop that ends the run: today's `Loops` -/

/-- **`Loops` is a tree run**: the entry's `E` blocks, then the loop of `B`-block iterations at most
`K` times, whose exit ends the run within `X` blocks. -/
theorem treeRuns_of_loops {init : ς} {R : LoopRecord} {E B X K : Nat}
    (h : Loops step init R E B X K) :
    TreeRuns step (.seq (.leaf E) (.loop K (.leaf B) X)) init (fun _ => False) := by
  obtain ⟨Bd, σ0, x, hw, hx, hp, hM⟩ := h
  refine .seq (Q1 := fun y => y = x) (.leaf (.inl ⟨x, hw, rfl⟩)) fun y hy => ?_
  subst hy
  refine .loop (fun σ y => Bd.At σ y ∧ R.P σ) R.m (fun σ => R.c.eval σ ≠ 0) σ0 ⟨hx, hp⟩ hM
    ?_ ?_ ?_
  · intro σ y hy hg
    obtain ⟨σ', y', hs, _, _⟩ := Bd.iter hy.1 hy.2 hg
    have := hs.2.2.2
    omega
  · intro σ y hy hg
    obtain ⟨σ', y', hs, hy', hw'⟩ := Bd.iter hy.1 hy.2 hg
    exact .leaf (.inl ⟨y', hw', σ', ⟨hy', hs.2.2.1⟩, hs.2.2.2⟩)
  · intro σ y hy hg
    obtain ⟨r, hr⟩ := Bd.done hy.1 hy.2 (Classical.not_not.mp hg)
    exact .inr ⟨r, hr⟩

theorem fuel_single (E B X K : Nat) :
    (LTree.seq (.leaf E) (.loop K (.leaf B) X)).fuel = fixedFuel E B X K := by
  simp only [LTree.fuel, fixedFuel]; omega

/-! ## The loop checker's bound and resources -/

/-- The loop checker's per-block cost. -/
def blockCost (c : Cert) : Nat := 22100 * bmax c

/-- **The loop checker's bound at the tree's fuel is the tree's gas plus memory.** -/
theorem gasBoundL_tree (c : Cert) (t : LTree) :
    gasBoundL c t.fuel = t.gas (blockCost c) + memoryGasCost c.top := by
  rw [LTree.gas_eq]
  unfold gasBoundL blockCost
  rw [Nat.mul_comm t.fuel (bmax c), Nat.mul_assoc]

/-- **One loop's tree has the fixed-fuel gas** `K * perIterGas c B + exitGas c E X`. -/
theorem gasBoundL_single (c : Cert) (E B X K : Nat) :
    (LTree.seq (.leaf E) (.loop K (.leaf B) X)).gas (blockCost c) + memoryGasCost c.top =
      K * perIterGas c B + exitGas c E X := by
  rw [← gasBoundL_tree, fuel_single, gasBoundL_fixed]; rfl

/-- **Resources at the tree's gas**, call by call: when every valid call's run follows its tree
from the entry and the tree's gas fits, from that gas on the bytecode gives the source's result. -/
theorem resources_of_tree {S : SolarTV.Sem} {ps : S.Prog}
    {p : SolidCore.Refinement.Solar.Assemble.Program} {code : ByteArray} {c : Cert} {mx : List Nat}
    {Valid : Call → Prop} {t : Call → LTree}
    (hc : checkL p code c mx = true) (o : SolarTV.Machine.Oracle) (ho : c.env = true → OracleOk o)
    (he : c.reads = true → EnvOk o)
    (total : ∀ call, Valid call → ∃ obs, S.run ps call = some obs)
    (stage : SolarTV.Stage S (SolarTV.evmirSem o) ps p Valid)
    (runs : ∀ call, Valid call → TreeRuns (SolarTV.EVM.Program.block o call p) (t call)
      (0, [], SolarTV.Machine.State.initial call) (fun _ => False))
    (fit : ∀ call, Valid call → (t call).gas (blockCost c) + memoryGasCost c.top < 2 ^ 64) :
    SolidCore.Refinement.Shapes.Resources S ps code Valid
      (fun call => (t call).gas (blockCost c) + memoryGasCost c.top) :=
  SolidCore.Refinement.Shapes.resources_of_forward total stage fun call hv =>
    ⟨fit call hv, fun _ hg _ obs hrun =>
      stage_of_checkL_gas hc o ho he call (t call).fuel (runs call hv).ends
        (by rw [gasBoundL_tree]; exact hg) obs hrun⟩

/-- **The fit at each loop's largest bound is the fit at every call's**: a call's tree below a tree
whose gas fits fits too. -/
theorem fit_of_le {c : Cert} {t tmax : LTree} (hle : LTree.Le t tmax)
    (hfit : tmax.gas (blockCost c) + memoryGasCost c.top < 2 ^ 64) :
    t.gas (blockCost c) + memoryGasCost c.top < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (LTree.gas_mono hle) _) hfit

/-- **Totality from the tree**: every valid call's final EVM IR run has a result. -/
theorem total_of_tree {o : SolarTV.Machine.Oracle} {p : SolarTV.EVM.Program.Program}
    {Valid : Call → Prop} {t : Call → LTree}
    (runs : ∀ call, Valid call → TreeRuns (SolarTV.EVM.Program.block o call p) (t call)
      (0, [], SolarTV.Machine.State.initial call) (fun _ => False)) :
    ∀ call, Valid call → ∃ obs, (SolarTV.evmirSem o).run p call = some obs := by
  intro call hv
  obtain ⟨r, hr⟩ := (runs call hv).ends
  have hr' : SolarTV.EVM.Program.run o p call (t call).fuel = some r := hr
  exact ⟨_, by
    change (SolarTV.EVM.Program.layer.result o p call).map _ = _
    rw [SolarTV.EVM.Program.layer.result_of_ends ⟨(t call).fuel, hr'⟩]
    rfl⟩

end Verify.Gas.Loop
