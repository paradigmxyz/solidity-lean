import Verify.Gas.FixedFuel.Counted

/-!
# A counted loop's gas, per call

The fixed-fuel stage (`Verify/Gas/FixedFuel`) states one gas bound for every valid call: `M`
iterations of the loop checker's per-iteration gas and the exit, at an iteration bound `M` over all
the calls in scope. For a limit the call chooses, `M` is either the word's whole range (and the bound
needs `2 ^ 64` gas) or one tier `K` of a family (the calls whose limit is at most `K`, at
`K * perIter + exit` gas). Here the bound is the call's own:

    G call = iters call * perIter + exit

with `perIter = perIterGas c B` and `exit = exitGas c E X` the loop checker's per-iteration and exit
gas, from the certificate of the exact bytes and the final EVM IR's block counts
(`gasBoundL_iters`, the loop checker's bound at the fuel `E + n * B + X` of `n` iterations, for every
`n`).

* `total_per_call`: totality of the final EVM IR from that bridge, call by call.
* `resources_per_call`: from a `Loops` bridge whose measure bound is the call's own iteration count
  (the bridge's run of `n` steps ends within `n * B + X` blocks, by recursion on the measure,
  `Bridge.runs`), `Shapes.Resources` at `G`, on the valid calls whose `G` is below `2 ^ 64`. No
  iteration bound over all calls.
* `certified_per_call`: from a family of tiers (each `K` with its gas below `2 ^ 64`, the whole
  `Shapes.Certified` on the calls of tier `K` at `K * perIter + exit`), one `Shapes.Certified` on
  every call whose own gas `G call` is below `2 ^ 64`, at `G`. The valid calls are `Fits`: the
  call is in the tier of its own iteration count, and its gas fits.
* `equiv_past`, `not_resources_past`, `not_certified_past`: a call whose own gas is at least
  `2 ^ 64` (`Past`) gets equivalence only (every result of the bytes is the source's or an inert
  failure); no resources and no strongest status hold there at `G`.
* `fits_iff`: `G call < 2 ^ 64` exactly when `iters call ≤ (2 ^ 64 - 1 - exit) / perIter`, the
  largest tier (`Kmax`) whose gas fits.

Nothing here names a contract, a program or a file.
-/

namespace Verify.Gas.Loop

open SolarTV
open SolidCore.Refinement.Solar.Assemble SolarTV.Assembly
open SolidCore.Refinement.Solar.AssembleLoop
open Verify.Gas.FixedFuel Verify.LoopSource.Interface

/-- The gas of a call that runs `n` iterations: `n` per-iteration costs and the exit. -/
def callGas (perIter exit n : Nat) : Nat := n * perIter + exit

/-- **Per-iteration accounting**: the loop checker's bound at the fuel of `n` iterations is `n`
per-iteration costs plus the exit, for every `n`. -/
theorem gasBoundL_iters (c : Cert) (E B X n : Nat) :
    gasBoundL c (E + n * B + X) = callGas (perIterGas c B) (exitGas c E X) n :=
  gasBoundL_eq c E B X n

/-- **One more iteration costs one per-iteration gas.** -/
theorem callGas_succ (perIter exit n : Nat) :
    callGas perIter exit (n + 1) = callGas perIter exit n + perIter := by
  unfold callGas; rw [Nat.succ_mul]; omega

/-- **More iterations never cost less.** -/
theorem callGas_mono {perIter exit n m : Nat} (h : n ≤ m) :
    callGas perIter exit n ≤ callGas perIter exit m :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

/-- **The fit is a tier bound**: the gas of `n` iterations is below `2 ^ 64` exactly when `n` is at
most the largest tier whose gas fits. -/
theorem fits_iff {perIter exit n : Nat} (hp : 0 < perIter) (he : exit < 2 ^ 64) :
    callGas perIter exit n < 2 ^ 64 ↔ n ≤ (2 ^ 64 - 1 - exit) / perIter := by
  rw [Nat.le_div_iff_mul_le hp]
  unfold callGas
  omega

/-- The valid calls at their own gas: in the tier of the call's own iteration count, with that
count's gas below `2 ^ 64`. -/
def Fits (V : Nat → Call → Prop) (iters : Call → Nat) (perIter exit : Nat) (call : Call) : Prop :=
  V (iters call) call ∧ callGas perIter exit (iters call) < 2 ^ 64

/-- The calls past the fit: in the tier of their own iteration count, with its gas at least
`2 ^ 64`. -/
def Past (V : Nat → Call → Prop) (iters : Call → Nat) (perIter exit : Nat) (call : Call) : Prop :=
  V (iters call) call ∧ 2 ^ 64 ≤ callGas perIter exit (iters call)

/-- **Totality at the call's own iteration count**: a bridge whose measure bound is the call's own
gives every valid call a result of the final EVM IR. -/
theorem total_per_call {o : SolarTV.Machine.Oracle} {p : SolarTV.EVM.Program.Program}
    {Valid : Call → Prop} {L : LoopRecord} {E B X : Nat} {iters : Call → Nat}
    (loops : ∀ call, Valid call → Loops (SolarTV.EVM.Program.block o call p)
      (0, [], SolarTV.Machine.State.initial call) L E B X (iters call)) :
    ∀ call, Valid call → ∃ obs, (SolarTV.evmirSem o).run p call = some obs :=
  fun call hv => Counted.total_of_loops (Valid := (· = call)) (M := iters call)
    (fun c hc => by subst hc; exact loops c hv) call rfl

/-- **Resources at the call's own gas**, from a bridge whose measure bound is the call's own
iteration count: from `iters call * perIter + exit` gas on, the bytecode gives the source's result. -/
theorem resources_per_call {S : SolarTV.Sem} {ps : S.Prog}
    {p : SolidCore.Refinement.Solar.Assemble.Program} {code : ByteArray} {c : Cert} {mx : List Nat}
    {Valid : Call → Prop} {L : LoopRecord} {E B X : Nat} {iters : Call → Nat}
    (hc : checkL p code c mx = true) (o : SolarTV.Machine.Oracle) (ho : c.env = true → OracleOk o)
    (he : c.reads = true → EnvOk o)
    (total : ∀ call, Valid call → ∃ obs, S.run ps call = some obs)
    (stage : SolarTV.Stage S (SolarTV.evmirSem o) ps p Valid)
    (loops : ∀ call, Valid call → Loops (SolarTV.EVM.Program.block o call p)
      (0, [], SolarTV.Machine.State.initial call) L E B X (iters call))
    (fit : ∀ call, Valid call → callGas (perIterGas c B) (exitGas c E X) (iters call) < 2 ^ 64) :
    SolidCore.Refinement.Shapes.Resources S ps code Valid
      (fun call => callGas (perIterGas c B) (exitGas c E X) (iters call)) :=
  SolidCore.Refinement.Shapes.resources_of_forward total stage fun call hv =>
    ⟨fit call hv, fun _ hg _ obs hrun => forward_of_loops hc o ho he call (loops call hv) hg obs hrun⟩

/-- **The strongest status at the call's own gas**, from its tiers: when every tier `K` whose gas fits
is certified at `K * perIter + exit`, and a call of a tier is in the tier of its own iteration count,
which is at most the tier's, the calls whose own gas fits are certified at their own gas. -/
theorem certified_per_call {S : SolarTV.Sem} {ps : S.Prog} {code : ByteArray}
    {V : Nat → Call → Prop} {Allowed Post : Call → Observable → Prop} {iters : Call → Nat}
    {perIter exit : Nat}
    (tier : ∀ K, callGas perIter exit K < 2 ^ 64 →
      SolidCore.Refinement.Shapes.Certified S ps code (V K) Allowed Post
        (fun _ => callGas perIter exit K))
    (own : ∀ K call, V K call → V (iters call) call)
    (le : ∀ K call, V K call → iters call ≤ K)
    (hex : exit < 2 ^ 64) :
    SolidCore.Refinement.Shapes.Certified S ps code (Fits V iters perIter exit) Allowed Post
      (fun call => callGas perIter exit (iters call)) where
  inhabited := by
    have h0 : callGas perIter exit 0 < 2 ^ 64 := by unfold callGas; simpa using hex
    obtain ⟨call, hv⟩ := (tier 0 h0).inhabited
    have hz : iters call = 0 := Nat.le_zero.mp (le 0 call hv)
    exact ⟨call, own 0 call hv, by rw [hz]; exact h0⟩
  equiv := fun gas hg call hv => (tier _ hv.2).equiv gas hg call hv.1
  terminates := fun call hv => (tier _ hv.2).terminates call hv.1
  meets := fun call hv => (tier _ hv.2).meets call hv.1
  resources := fun call hv => (tier _ hv.2).resources call hv.1

/-- **Past the fit, equivalence only**: an equivalence over every call of the function gives it on
the calls whose own gas is at least `2 ^ 64`. -/
theorem equiv_past {S : SolarTV.Sem} {ps : S.Prog} {code : ByteArray} {W : Call → Prop}
    {V : Nat → Call → Prop} {iters : Call → Nat} {perIter exit : Nat}
    (eq : SolidCore.Refinement.Shapes.Equiv S ps code W) (sub : ∀ call, V (iters call) call → W call) :
    SolidCore.Refinement.Shapes.Equiv S ps code (Past V iters perIter exit) :=
  fun gas hg call hv => eq gas hg call (sub call hv.1)

/-- **No resources at the call's own gas on a call past the fit.** -/
theorem not_resources_past {S : SolarTV.Sem} {ps : S.Prog} {code : ByteArray}
    {Valid : Call → Prop} {V : Nat → Call → Prop} {iters : Call → Nat} {perIter exit : Nat}
    {call : Call} (hv : Valid call) (hp : Past V iters perIter exit call) :
    ¬SolidCore.Refinement.Shapes.Resources S ps code Valid
      (fun call => callGas perIter exit (iters call)) :=
  SolidCore.Refinement.Shapes.not_resources_of_bound hv hp.2

/-- **No strongest status at the call's own gas on a set holding a call past the fit.** -/
theorem not_certified_past {S : SolarTV.Sem} {ps : S.Prog} {code : ByteArray}
    {Valid : Call → Prop} {Allowed Post : Call → Observable → Prop} {V : Nat → Call → Prop}
    {iters : Call → Nat} {perIter exit : Nat} {call : Call} (hv : Valid call)
    (hp : Past V iters perIter exit call) :
    ¬SolidCore.Refinement.Shapes.Certified S ps code Valid Allowed Post
      (fun call => callGas perIter exit (iters call)) :=
  fun h => not_resources_past hv hp h.resources

end Verify.Gas.Loop

/-- info: 'Verify.Gas.Loop.gasBoundL_iters' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.Gas.Loop.gasBoundL_iters
