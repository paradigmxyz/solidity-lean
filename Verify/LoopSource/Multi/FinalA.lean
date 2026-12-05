import Verify.LoopSource.Multi.GenA
import Verify.LoopSource.Multi.CertA
import Verify.LoopSource.Invariant.Final

/-!
# The published theorem of a `while` loop on the abstract-exit route

`GenA.emit` writes a module whose sequents, checked by the kernel, give the source loop's `OblA` and the
coupled MIR leaves' `CoupledValid` (`allSeqsOf_sound`), and whose kernel equations give the body's shape and
`factsB` (`srcShows_of_data`). `final_of_abs` adds the MIR side's decidable facts (`mirB`: the arity, the
header's argument base and the environment's facts below it, and the statement fuel) and joins both sides
with the backend stage, the loop checker and the fixed-fuel premises through `certified_of_srcShows_loops`,
in the hypotheses `final_of_whileW` takes them, so the driver's join module swaps one lemma for the other.

The allowed statuses and the postcondition are stated on the source's tree at the loop's own exit (`OnF`);
the driver's join passes `True` for both.

Nothing here names a contract, a selector or a file. Every theorem is proved; no axiom is added.
-/

namespace Verify.LoopSource.Multi.GenA
open SolarTV SolarTV.Machine SolarTV.MIR.Lowered SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Solidity.Source Verify.LoopSource.Interface Verify.LoopSource.Generic
open SolidCore.Refinement.Generic.Loop SolidCore.Refinement.Solar Verify.LoopSource.Equiv
open Verify.LoopSource.Invariant
open Verify.LoopSource.Equiv.Inv (F Seq)
open Verify.LoopSource.Multi

/-- **The MIR side's decidable facts** on the run's data: the function takes `cfg.nargs` words, the loop's
header words start right above them, the environment's facts name only words below the header, and the
function runs at the configuration's statement fuel. -/
def mirB (cfg : GenObl.Config) (d : DataA) : Bool :=
  decide (d.fn.params.length = cfg.nargs) && decide (d.wd.base d.E = cfg.nargs) &&
    factsBelow (d.wd.base d.E) d.E.facts && decide (d.n + 3 = cfg.fuel)

/-- The environment's facts and a clean store hold of every valid call's valuation. -/
theorem argsA {cfg : GenObl.Config} {d : DataA} (hd : dataA cfg = .ok d) :
    ∀ σ args, ArgsOk d.fn d.ws args →
      d.E.facts.Hold ⟨args, slotValue σ, solHash, callerWord⟩ ∧
        Val.Ok ⟨args, slotValue σ, solHash, callerWord⟩ := by
  intro σ args ha
  obtain ⟨c, -, -, -, hE⟩ := dataA_spec hd
  rw [hE]
  exact ⟨argFacts_hold _ (fun a h => ha.2.1 a h) d.ws 0 (by simpa using ha.2.2),
    fun k => slotValue_store σ k⟩

/-- **The published theorem from the emitted sequents**: the source shows the data's tree at its loop's
own exit, the MIR leaves meet the coupled obligations, and the backend and the fixed-fuel premises give
the whole `Shapes.Certified` at the constant bound `M * pi + ex`. -/
theorem final_of_abs {cfg : GenObl.Config} {Is : List F} {μs : WExpr} {θs : List WExpr} {X : List F}
    {all : List Seq} (hall : allSeqsOf cfg Is μs θs X = some all) (hv : ∀ s ∈ all, s.Valid)
    (hsel : cfg.sel < 2 ^ 32) {d : DataA} (hd : dataA cfg = .ok d)
    (hbody : d.fn.body = rebuild d) (hf : factsB d = true) (hm : mirB cfg d = true)
    {q : Assemble.Program} {code : ByteArray} {scope : Call → Prop} {cert : Assemble.Cert}
    {mx : List Nat} (backend : Stage (mirSem Shapes.oracle) (evmirSem Shapes.oracle) cfg.stage0 q scope)
    (hscope : ∀ call, scope call)
    (asm : AssembleLoop.checkL q code cert mx = true)
    {Valid : Call → Prop} {Allowed Post : Call → Observable → Prop}
    (hsub : ∀ call, Valid call → SelCall cfg.sel d.fn d.ws call) (hinh : ∃ call, Valid call)
    (hAl : OnF cfg.sel d.fn d.ws (fun ρ => (d.T.eval (srcVal d.E d.wd (fun _ => True) ρ)).obs) Allowed)
    (hP : OnF cfg.sel d.fn d.ws (fun ρ => (d.T.eval (srcVal d.E d.wd (fun _ => True) ρ)).obs) Post)
    {R : LoopRecord} {E B Xs M pi ex : Nat}
    (loops : ∀ call, Valid call → Verify.Gas.FixedFuel.Loops (EVM.Program.block Shapes.oracle call q)
      (0, [], SolarTV.Machine.State.initial call) R E B Xs M)
    (hpi : Verify.Gas.FixedFuel.perIterGas cert B = pi)
    (hex : Verify.Gas.FixedFuel.exitGas cert E Xs = ex) (hfit : M * pi + ex < 2 ^ 64) :
    ∃ c, cfg.contract? = .ok c ∧
      Shapes.Certified (solidCoreRuntime cfg.fuel) c code Valid Allowed Post (fun _ => M * pi + ex) := by
  obtain ⟨d', hd', le, li, hc⟩ := exists_data hall
  rw [hd] at hd'
  obtain rfl := Except.ok.inj hd'
  obtain ⟨ho, cv⟩ := allSeqsOf_sound hall hv hd hc
  obtain ⟨c, hcc, hsrc⟩ := srcShows_of_data hsel hd hbody hf ho
  simp only [mirB, Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨⟨hlen, hb⟩, hK⟩, hfuel⟩ := hm
  have hobl := oblF_of_coupledValid ho hb hK cv
  rw [← hlen] at hobl hc
  have hgas : AssembleLoop.gasBoundL cert (Verify.Gas.FixedFuel.fixedFuel E B Xs M) = M * pi + ex := by
    rw [Verify.Gas.FixedFuel.gasBoundL_fixed, Verify.Gas.FixedFuel.fixedGas, hpi, hex]
  have h := certified_of_srcShows_loops hsel hsrc hc hobl (argsA hd) backend
    (fun call _ => hscope call) asm hsub hinh hAl hP loops (hgas ▸ hfit)
  rw [hgas, hfuel] at h
  exact ⟨c, hcc, h⟩

/-- **The published theorem in the driver's terms**: the kernel's equations on the run's data (`field_of_map`)
for the body, `factsB`, `mirB` and the widths `ws`, and the valid calls as `final_of_whileW` states
them (`n` clean words of widths `ws` at `cfg.sel`), with `True` for the allowed statuses and
postcondition. -/
theorem final_of_absV {cfg : GenObl.Config} {Is : List F} {μs : WExpr} {θs : List WExpr} {X : List F}
    {all : List Seq} (hall : allSeqsOf cfg Is μs θs X = some all) (hv : ∀ s ∈ all, s.Valid)
    (hsel : cfg.sel < 2 ^ 32) {body : Stmt} {ws : List Nat}
    (hbody : (dataA cfg).toOption.map (·.fn.body) = some body)
    (hreb : (dataA cfg).toOption.map rebuild = some body)
    (hf : (dataA cfg).toOption.map factsB = some true)
    (hm : (dataA cfg).toOption.map (mirB cfg) = some true)
    (hws : (dataA cfg).toOption.map (·.ws) = some ws)
    {q : Assemble.Program} {code : ByteArray} {scope : Call → Prop} {cert : Assemble.Cert}
    {mx : List Nat} (backend : Stage (mirSem Shapes.oracle) (evmirSem Shapes.oracle) cfg.stage0 q scope)
    (hscope : ∀ call, scope call)
    (asm : AssembleLoop.checkL q code cert mx = true)
    {Valid : Call → Prop}
    (hsub : ∀ call, Valid call → ∃ σ args, args.length = cfg.nargs ∧ (∀ a ∈ args, a < 2 ^ 256) ∧
      argsClean ws args = true ∧ call = selCall cfg.sel σ args)
    (hinh : ∃ call, Valid call)
    {R : LoopRecord} {E B Xs M pi ex : Nat}
    (loops : ∀ call, Valid call → Verify.Gas.FixedFuel.Loops (EVM.Program.block Shapes.oracle call q)
      (0, [], SolarTV.Machine.State.initial call) R E B Xs M)
    (hpi : Verify.Gas.FixedFuel.perIterGas cert B = pi)
    (hex : Verify.Gas.FixedFuel.exitGas cert E Xs = ex) (hfit : M * pi + ex < 2 ^ 64) :
    ∃ c, cfg.contract? = .ok c ∧
      Shapes.Certified (solidCoreRuntime cfg.fuel) c code Valid (fun _ _ => True) (fun _ _ => True)
        (fun _ => M * pi + ex) := by
  obtain ⟨d, hd, -, -, -⟩ := exists_data hall
  have hm' := field_of_map hm hd
  have hlen : d.fn.params.length = cfg.nargs := by
    simp only [mirB, Bool.and_eq_true, decide_eq_true_eq] at hm'
    exact hm'.1.1.1
  have hw : d.ws = ws := field_of_map hws hd
  refine final_of_abs hall hv hsel hd ((field_of_map hbody hd).trans (field_of_map hreb hd).symm)
    (field_of_map hf hd) hm' backend hscope asm ?_ hinh (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    loops hpi hex hfit
  intro call hc
  obtain ⟨σ, args, hl, ha, hcl, rfl⟩ := hsub call hc
  exact ⟨σ, args, ⟨hl.trans hlen.symm, ha, hw ▸ hcl⟩, rfl⟩

end Verify.LoopSource.Multi.GenA

/-- info: 'Verify.LoopSource.Multi.GenA.final_of_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.LoopSource.Multi.GenA.final_of_abs

/-- info: 'Verify.LoopSource.Multi.GenA.final_of_absV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verify.LoopSource.Multi.GenA.final_of_absV
