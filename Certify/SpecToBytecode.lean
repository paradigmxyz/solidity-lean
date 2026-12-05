import Certify.SpecToBytecode.Backend
import Certify.SpecToBytecode.Holds
import Verify.AnyCaller.Theorem
import Verify.ShapeCall
import SolidCore.Refinement.Generic.Shape
import Verify.ShapeKnown
import Verify.ShapeGenericRuntime

/-! # The spec-to-bytecode theorem, once

What tools/certify/shape_gen.py's `Shape.lean` (`published`) and `AnyCaller.lean`
(`published_any`), and call_route.py's `CallProof.lean` (`claim`), assemble per contract as
generated text, proved once for every contract of the generic source stage. A contract's proof is
now one application of one theorem to:

* the Lowering module's kernel checks, unchanged: `shape_eq` (SolidCore's checked core and
  constructor storage are the literals `coreLit` and `storageLit`), `check_stage0` and
  `checkValue_stage0` (the generic source stage accepts solar's first lowered MIR);
* the backend chain as data with its run lemmas (`Chain`, `Chain.Runs`; Backend.lean), composed
  here in WP form;
* the loop checker on the exact bytecode (`check_ok`) and the gas bound (`gas_le`), unchanged;
* for a specification: the erasure table (`tableOk`, one kernel evaluation, for the plain or the
  unrolled erasure, `Erasure`) and one
  `TreeMeetsFixed` or `TreeMeets` per function (`VCs`; Holds.lean);
* for the driver's succeeds witness: one kernel evaluation of SolidCore on the witness call
  (`witOk`).

Everything else (deployment, the ghost step, the value revert, the dispatch of each spec to its
function, `Holds` over the bundle, `certified_of_holds` and the witness clause) is proved here.
Each conclusion is, after instantiation, exactly the proposition shape_gen's `published` states,
so a contract's `Shape.published` keeps its statement and `Final.final` its type.

## A contract's proof

With the driver's modules unchanged up to the Lowering module and the stage files' run lemmas,
Counter's `Shape.published` (statement unchanged, as shape_gen printed it) is:

```
def chain : Certify.SpecToBytecode.Chain :=
  { mir := stage0, mirFuel := 11, sched := sched, schedFuel := 11,
    passes := [(evm1, 6), (evm2, 6), (evm3, 6), (evm4, 6), (evm5, 4)] }

theorem runs (o : Oracle) : chain.Runs o :=
  ⟨stage0_ends o, fun _ => trivial, sched_run o,
    fun call => ⟨evm1_run o call, evm2_run o call, evm3_run o call, evm4_run o call,
      evm5_run o call, trivial⟩⟩

def entries : List Certify.SpecToBytecode.FnTree :=
  [⟨⟨2166751455, List.replicate 1 (.uint 256)⟩, inc_tree, true⟩]

theorem table_ok : tableOk .plain Lowering.coreLit Lowering.fuel Lowering.fns spec.spec.specs entries = true := by
  decide +kernel

theorem inc_meets : TreeMeetsFixed spec inc_spec ctx 1 inc_tree := by
  tree_meets_fixed [inc_tree, inc_spec, spec]

kernel_rfl wit_ok_eq wit_ok? true using Lowering.selector_eq SolidCore.Verify.VC.mkIdx_eq

theorem published : ∃ c, Lowering.contract? = .ok c ∧ Shapes.Certified … :=
  Certify.SpecToBytecode.certified_witnessed (q := evm5) (N := 4)
    Lowering.shape_eq chain rfl .plain Lowering.check_stage0 Lowering.checkValue_stage0 (runs _) rfl
    check_ok gas_le (by decide) table_ok ⟨inc_meets, trivial⟩
    (fun _ _ _ => exportStep_id (by decide)) wit_ok_eq
```

where `inc_tree` is the erased tree (data), `check_ok` and `gas_le` the loop checker's kernel
checks, and `inc_meets` the one verification condition. A contract with several functions lists
one entry and one condition per function; `compiled` drops the spec arguments; `anyCaller` takes
the same chain under every oracle with the checker with contexts.

## Variants

`compiled`/`certified`/`certified_witnessed` (plain or unrolled erasure, `Erasure`), `compiledK_of_refines`
(the checker with constants known across blocks), `compiledRuntime_of_refines` (the runtime tier),
`anyCaller`, `openFunctional`, and in `Certify.SpecToBytecode.Ctor` (not imported by the root, see
there) `compiledArgs_of_refines` for constructor arguments. Every `_of_refines` theorem takes the
backend as `SolarTV.WP.Refines`: a `Chain` of run equations (`Chain.Runs.refines`), or
`mir_to_evmir_refines` over a tuple mixing `refines_of_certified` (cut-point passes) and
`refines_of_runs` passes.

## Where the composition is WP refinement

The backend (first lowered MIR to final EVM IR) is composed in WP form: `Chain.Runs.refines` chains
`SolarTV.WP.Refines` facts with `mir_to_evmir_refines`; `stage_of_refines` (through
`refines_iff_certified`) reads the result as the `Stage` the source stage and the loop checker
compose with (`Shapes.compiled`). The source-to-bytecode spec transfer is `SolarTV.WP.Refines.spec`
in its `Sem` form (`SolarTV.WP.stage_iff_spec`): `Shapes.Compiled.certified_of_holds` carries the
spec proved of SolidCore (`Holds`) to every result of the bytecode through the equivalence, and
`Chain.Runs.spec` is `Refines.spec` itself across the backend. -/

namespace Certify.SpecToBytecode

open SolarTV SolidCore.Refinement SolidCore.Refinement.Abi SolidCore.Refinement.Solar
open SolidCore.Solidity
open SolidCore.Spec (Bundle GhostStep)

/-! ## The source: SolidCore's contract and its deployment, from the Lowering module's `shape_eq` -/

/-- SolidCore type checks the contract, its core is the literal one and the constructor leaves the
literal storage: what `Lowering.shape_eq` proves by the kernel's evaluation. -/
theorem source_of_shape {fuel : Nat}
    {contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract} {s : List (Nat × Nat)}
    {core : Source.Contract} (shape : Generic.shapeOf fuel contract? s = some (core, true)) :
    ∃ c, contract? = .ok c ∧ c.core = core ∧ ∃ d, Wide.DeployedAt fuel c d s := by
  cases hc : contract? with
  | error e => rw [hc] at shape; cases shape
  | ok c =>
    obtain ⟨hk, d, hd⟩ := Generic.deployed_of_shapeOf shape hc
    exact ⟨c, rfl, hk, d, hd⟩

/-! ## Translation without a specification -/

/-- The valid calls are inhabited when the stage has a function. -/
theorem inhabited_of {fns : List Fn} (hne : fns.isEmpty = false) (s : List (Nat × Nat)) :
    ∃ call, Shapes.genericValid fns s call := by
  cases fns with
  | nil => cases hne
  | cons f fs => exact Shapes.genericValid_inhabited f fs s

/-- **The compiled shape from a backend in WP form**: the source stage, any backend given as WP
refinement of the first lowered MIR by the final EVM IR (`SolarTV.WP.Refines`, from `Chain` or
from per-pass certificates through `refines_iff_certified`, cut-point passes included), the final
EVM IR's fuel and the loop checker. `compiled` is this for a `Chain`. -/
theorem compiled_of_refines {fuel mirFuel : Nat}
    {contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract} {s : List (Nat × Nat)}
    {core : Source.Contract} (shape : Generic.shapeOf fuel contract? s = some (core, true))
    {m : MIR.Lowered.Module} {fns : List Fn} {env : Generic.EnvFlags} (hne : fns.isEmpty = false)
    (er : Erasure) (hchk : er.check fuel mirFuel core m fns env = true)
    (hval : Generic.checkValue mirFuel core m fns env = true)
    {q : Assemble.Program} {N : Nat}
    (backend : WP.Refines MIR.Lowered.moduleLayer EVM.Program.layer Shapes.oracle m q
      (Shapes.genericValid fns s))
    (ends : ∀ call, (EVM.Program.run Shapes.oracle q call N).isSome = true)
    {code : ByteArray} {cert : Assemble.Cert} {mx : List Nat}
    (asm : AssembleLoop.checkL q code cert mx = true)
    {G : Nat} (hG : AssembleLoop.gasBoundL cert N ≤ G) (hG64 : G < 2 ^ 64) :
    ∃ c, contract? = .ok c ∧
      Shapes.Compiled (solidCore fuel) c code (Shapes.genericValid fns s) (fun _ => G) := by
  obtain ⟨c, hc, hk, d, hd⟩ := source_of_shape shape
  subst hk
  refine ⟨c, hc, Shapes.Compiled.mono_gas ?_ (fun _ => hG) (fun _ => hG64)⟩
  cases er with
  | plain =>
    exact Shapes.compiled hd hchk hval (inhabited_of hne s) (WP.stage_of_refines backend)
      (fun _ h => h) ends asm (Nat.lt_of_le_of_lt hG hG64)
  | unrolled =>
    exact Shapes.compiledL hd hchk hval (inhabited_of hne s) (WP.stage_of_refines backend)
      (fun _ h => h) ends asm (Nat.lt_of_le_of_lt hG hG64)

/-- **The compiled shape of a generic-stage contract** (shape_gen's `published` for kind
`compiled`): `∃ c, contract? = .ok c ∧ Shapes.Compiled (solidCore fuel) c code
(Shapes.genericValid fns s) (fun _ => G)`. -/
theorem compiled {fuel mirFuel : Nat}
    {contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract} {s : List (Nat × Nat)}
    {core : Source.Contract} (shape : Generic.shapeOf fuel contract? s = some (core, true))
    (ch : Chain) {fns : List Fn} {env : Generic.EnvFlags} (hne : fns.isEmpty = false)
    (er : Erasure) (hchk : er.check fuel mirFuel core ch.mir fns env = true)
    (hval : Generic.checkValue mirFuel core ch.mir fns env = true)
    (hruns : ch.Runs Shapes.oracle) {q : Assemble.Program} {N : Nat} (hfinal : ch.final = (q, N))
    {code : ByteArray} {cert : Assemble.Cert} {mx : List Nat}
    (asm : AssembleLoop.checkL q code cert mx = true)
    {G : Nat} (hG : AssembleLoop.gasBoundL cert N ≤ G) (hG64 : G < 2 ^ 64) :
    ∃ c, contract? = .ok c ∧
      Shapes.Compiled (solidCore fuel) c code (Shapes.genericValid fns s) (fun _ => G) := by
  have hst := hruns.refines (Shapes.genericValid fns s)
  have hends := hruns.final_ends
  rw [hfinal] at hst hends
  exact compiled_of_refines shape hne er hchk hval hst hends asm hG hG64

/-! ## With solar-verify's exported specification -/

/-- **The strongest shape from a backend in WP form**: `compiled_of_refines` with the exported
spec's allowed statuses and postcondition. -/
theorem certified_of_refines {fuel mirFuel : Nat}
    {contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract} {s : List (Nat × Nat)}
    {core : Source.Contract} (shape : Generic.shapeOf fuel contract? s = some (core, true))
    {m : MIR.Lowered.Module} {fns : List Fn} {env : Generic.EnvFlags} (hne : fns.isEmpty = false)
    (er : Erasure) (hchk : er.check fuel mirFuel core m fns env = true)
    (hval : Generic.checkValue mirFuel core m fns env = true)
    {q : Assemble.Program} {N : Nat}
    (backend : WP.Refines MIR.Lowered.moduleLayer EVM.Program.layer Shapes.oracle m q
      (Shapes.genericValid fns s))
    (ends : ∀ call, (EVM.Program.run Shapes.oracle q call N).isSome = true)
    {code : ByteArray} {cert : Assemble.Cert} {mx : List Nat}
    (asm : AssembleLoop.checkL q code cert mx = true)
    {G : Nat} (hG : AssembleLoop.gasBoundL cert N ≤ G) (hG64 : G < 2 ^ 64)
    {b : Bundle} {step : GhostStep} {entries : List FnTree}
    (htab : tableOk er core fuel fns b.spec.specs entries = true) (hvc : VCs b b.spec.specs entries)
    (hstep : ∀ e ∈ entries, e.fixed = true → ∀ call g, step call g = g) :
    ∃ c, contract? = .ok c ∧
      Shapes.Certified (solidCore fuel) c code (Shapes.genericValid fns s)
        (Shapes.bundleAllowed b Shapes.ctxOfCall) (Shapes.bundlePost b Shapes.ctxOfCall step)
        (fun _ => G) := by
  obtain ⟨c, hc, h⟩ := compiled_of_refines shape hne er hchk hval backend ends asm hG hG64
  obtain ⟨c', hc', hk, d, hd⟩ := source_of_shape shape
  rw [hc] at hc'
  cases hc'
  exact ⟨c, hc, h.certified_of_holds (fun _ h => h) (holds hk hd hchk hval htab hvc hstep)⟩

/-- **The strongest shape of a generic-stage contract** (shape_gen's `published` for kind
`certified` with `spec_connect`): the compiled shape, with the exported spec's allowed statuses
and postcondition (`Shapes.bundleAllowed`, `Shapes.bundlePost`) in the interface's frame. -/
theorem certified {fuel mirFuel : Nat}
    {contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract} {s : List (Nat × Nat)}
    {core : Source.Contract} (shape : Generic.shapeOf fuel contract? s = some (core, true))
    (ch : Chain) {fns : List Fn} {env : Generic.EnvFlags} (hne : fns.isEmpty = false)
    (er : Erasure) (hchk : er.check fuel mirFuel core ch.mir fns env = true)
    (hval : Generic.checkValue mirFuel core ch.mir fns env = true)
    (hruns : ch.Runs Shapes.oracle) {q : Assemble.Program} {N : Nat} (hfinal : ch.final = (q, N))
    {code : ByteArray} {cert : Assemble.Cert} {mx : List Nat}
    (asm : AssembleLoop.checkL q code cert mx = true)
    {G : Nat} (hG : AssembleLoop.gasBoundL cert N ≤ G) (hG64 : G < 2 ^ 64)
    {b : Bundle} {step : GhostStep} {entries : List FnTree}
    (htab : tableOk er core fuel fns b.spec.specs entries = true) (hvc : VCs b b.spec.specs entries)
    (hstep : ∀ e ∈ entries, e.fixed = true → ∀ call g, step call g = g) :
    ∃ c, contract? = .ok c ∧
      Shapes.Certified (solidCore fuel) c code (Shapes.genericValid fns s)
        (Shapes.bundleAllowed b Shapes.ctxOfCall) (Shapes.bundlePost b Shapes.ctxOfCall step)
        (fun _ => G) := by
  have hst := hruns.refines (Shapes.genericValid fns s)
  have hends := hruns.final_ends
  rw [hfinal] at hst hends
  exact certified_of_refines shape hne er hchk hval hst hends asm hG hG64 htab hvc hstep

/-! ## The driver's succeeds witness -/

/-- Whether SolidCore's run of the call `W` succeeds: one kernel evaluation per contract. -/
def witOk (contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract) (fuel : Nat)
    (W : Call) : Bool :=
  match contract? with
  | .ok c => (SolidCore.Refinement.Source.run fuel c W).any (·.success)
  | .error _ => false

theorem wit_run {contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract} {fuel : Nat}
    {W : Call} (h : witOk contract? fuel W = true) {c : TypeCheck.CheckedContract}
    (hc : contract? = .ok c) :
    ∃ obs, (solidCore fuel).run c W = some obs ∧ obs.success = true := by
  simp only [witOk, hc] at h
  cases hr : SolidCore.Refinement.Source.run fuel c W with
  | none => rw [hr] at h; simp [Option.any] at h
  | some o => rw [hr] at h; exact ⟨o, hr, h⟩

/-- A certified contract stays certified when its allowed statuses and postcondition both gain the
clause that a call `W` from a pre-state in `D` succeeds, given a successful source run of `W`
(shape_gen's `certified_witness`, once). -/
theorem certified_witness {S : Sem} {p : S.Prog} {code : ByteArray}
    {Valid : Call → Prop} {A P : Call → Observable → Prop}
    {G : Call → Nat} {W : Call} {D : Call → Prop}
    (h : Shapes.Certified S p code Valid A P G)
    (hw : ∃ obs, S.run p W = some obs ∧ obs.success = true) :
    Shapes.Certified S p code Valid
      (fun call obs => A call obs ∧ (call = W → D call → obs.success = true))
      (fun call obs => P call obs ∧ (call = W → D call → obs.success = true)) G := by
  have key : ∀ obs, S.run p W = some obs → obs.success = true := by
    intro obs hr
    obtain ⟨o, ho, hs⟩ := hw
    rw [ho] at hr
    exact Option.some.inj hr ▸ hs
  refine ⟨h.inhabited, h.equiv, fun call hc => ?_, fun call hc obs hr => ?_, h.resources⟩
  · obtain ⟨obs, hr, ha⟩ := h.terminates call hc
    exact ⟨obs, hr, ha, fun hW _ => key obs (hW ▸ hr)⟩
  · exact ⟨h.meets call hc obs hr, fun hW _ => key obs (hW ▸ hr)⟩

/-- **The strongest shape with the driver's succeeds witness** (shape_gen's `published` when no
function has succeeds-if conditions): `certified`, each of the allowed statuses and the
postcondition with the clause that the witness call `W`, from a pre-state meeting a function spec's
precondition, succeeds. -/
theorem certified_witnessed {fuel mirFuel : Nat}
    {contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract} {s : List (Nat × Nat)}
    {core : Source.Contract} (shape : Generic.shapeOf fuel contract? s = some (core, true))
    (ch : Chain) {fns : List Fn} {env : Generic.EnvFlags} (hne : fns.isEmpty = false)
    (er : Erasure) (hchk : er.check fuel mirFuel core ch.mir fns env = true)
    (hval : Generic.checkValue mirFuel core ch.mir fns env = true)
    (hruns : ch.Runs Shapes.oracle) {q : Assemble.Program} {N : Nat} (hfinal : ch.final = (q, N))
    {code : ByteArray} {cert : Assemble.Cert} {mx : List Nat}
    (asm : AssembleLoop.checkL q code cert mx = true)
    {G : Nat} (hG : AssembleLoop.gasBoundL cert N ≤ G) (hG64 : G < 2 ^ 64)
    {b : Bundle} {step : GhostStep} {entries : List FnTree}
    (htab : tableOk er core fuel fns b.spec.specs entries = true) (hvc : VCs b b.spec.specs entries)
    (hstep : ∀ e ∈ entries, e.fixed = true → ∀ call g, step call g = g)
    {W : Call} (hw : witOk contract? fuel W = true) :
    ∃ c, contract? = .ok c ∧
      Shapes.Certified (solidCore fuel) c code (Shapes.genericValid fns s)
        (fun call obs => Shapes.bundleAllowed b Shapes.ctxOfCall call obs ∧ (call = W →
          (∃ fs ∈ b.spec.specs, ∃ args pre, SolidCore.Spec.Pre b fs (Shapes.ctxOfCall call) pre call args) →
            obs.success = true))
        (fun call obs => Shapes.bundlePost b Shapes.ctxOfCall step call obs ∧ (call = W →
          (∃ fs ∈ b.spec.specs, ∃ args pre, SolidCore.Spec.Pre b fs (Shapes.ctxOfCall call) pre call args) →
            obs.success = true))
        (fun _ => G) := by
  obtain ⟨c, hc, h⟩ := certified shape ch hne er hchk hval hruns hfinal asm hG hG64 htab hvc hstep
  exact ⟨c, hc, certified_witness h (wit_run hw hc)⟩

/-! ## Every caller -/

/-- **Translation from every caller** (shape_gen's `published_any`): in every real context, every
valid call and every gas from the bound of the checker with contexts, the exact bytecode run from
the context's caller is SolidCore's run of the source sent by it. The backend is the same chain,
under every oracle. -/
theorem anyCaller {fuel mirFuel : Nat}
    {contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract} {s : List (Nat × Nat)}
    {core : Source.Contract} (shape : Generic.shapeOf fuel contract? s = some (core, true))
    (ch : Chain) {fns : List Fn}
    (hchk : Generic.checkSym fuel mirFuel core ch.mir fns = true)
    (hval : Generic.checkValue mirFuel core ch.mir fns .allSym = true)
    (hruns : ∀ o, ch.Runs o) {q : Assemble.Program} {N : Nat} (hfinal : ch.final = (q, N))
    {F : List Nat} {code : ByteArray} {cx : AssembleCtx.CtxCert}
    (hnorm : AssembleCtx.norm q = q) (hguard : AssembleCtxGas.guard F (AssembleCtx.norm q) = q)
    (asm : AssembleCtxGas.checkXL F (AssembleCtx.norm q) code cx = true)
    (hreads : cx.base.reads = false)
    {G : Nat} (hG : AssembleLoop.gasBoundL cx.base N ≤ G) :
    ∀ ctx : SolidCore.Verify.Generic.Context, ctx.Ok →
      ∃ c, contract? = .ok c ∧ ∀ call, Shapes.genericValid fns s call →
        ∀ gas, (fun _ => G) call ≤ gas →
          SolidCore.Verify.Generic.runAt ctx gas code call = (solidCoreFrom ctx.caller fuel).run c call := by
  intro ctx hctx
  obtain ⟨c, hc, hk, d, hd⟩ := source_of_shape shape
  subst hk
  have backend : ∀ o, Stage (MIR.Lowered.moduleSem o) (evmirSem o) ch.mir (AssembleCtx.norm q)
      (SolidCore.Verify.AnyCaller.scope s fns) := fun o => by
    have := (hruns o).stage (SolidCore.Verify.AnyCaller.scope s fns)
    rw [hfinal] at this
    rw [hnorm]
    exact this
  have ends : ∀ o call, SolidCore.Verify.AnyCaller.scope s fns call →
      (EVM.Program.run o (AssembleCtxGas.guard F (AssembleCtx.norm q)) call N).isSome = true :=
    fun o call _ => by
      have := (hruns o).final_ends call
      rw [hfinal] at this
      rw [hguard]
      exact this
  have guard_run : ∀ o call, SolidCore.Verify.AnyCaller.scope s fns call →
      EVM.Program.run o (AssembleCtx.norm q) call N =
        EVM.Program.run o (AssembleCtxGas.guard F (AssembleCtx.norm q)) call N :=
    fun o call _ => by rw [hguard, hnorm]
  refine ⟨c, hc, fun call hv gas hg => ?_⟩
  exact SolidCore.Verify.AnyCaller.bytes_eq_source_from hd hchk hval backend asm hreads ends
    guard_run ctx.caller hctx.1 hctx.2 call hv gas (Nat.le_trans hG hg)

/-! ## The call route -/

/-- **The open functional shape on the call route** (call_route.py's `claim`):
`Shapes.openFunctional_of_check` with the backend as the chain under every oracle. -/
theorem openFunctional
    {contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract}
    {fuel mirFuel : Nat} (ch : Chain) {f : Generic.CFn} {fns : List Generic.CFn}
    (hchk : Shapes.callCheck contract? fuel mirFuel ch.mir (f :: fns) = true)
    (hruns : ∀ o, ch.Runs o) {q : Assemble.Program} {N : Nat} (hfinal : ch.final = (q, N))
    {code : ByteArray} {P : SolarTV.Machine.Oracle → Prop}
    (bytes : ∀ env : Shapes.TargetEnv, env.WF → ∀ gas, gas < 2 ^ 256 → ∀ call, Generic.CValid (f :: fns) call →
      AssembleCallOpen.CalleesRunOpen env gas code call →
      ∃ (o : SolarTV.Machine.Oracle) (W : World), W.Open ∧ AssembleCallOpen.Fits W ∧
        AssembleCallOpen.RunWorld gas W ∧ SolidCore.Refinement.CallsAgree o W ∧ P o ∧
        Final.Within (evmirSem o) (AssembleCallOpen.ethLibIn env gas) q code (· = call)) :
    ∃ c, contract? = .ok c ∧
      Shapes.OpenFunctional fuel c code (Shapes.CallEnvOk (f :: fns) code) Shapes.CallWorldOk
        Shapes.CallWorldOk (Generic.CValid (f :: fns)) (fun _ _ _ => True) (fun _ _ _ => True) :=
  Shapes.openFunctional_of_check hchk (fun o => by
    have := (hruns o).stage (Generic.CValid (f :: fns))
    rw [hfinal] at this
    exact this) bytes

/-- info: 'Certify.SpecToBytecode.certified_witnessed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certified_witnessed

/-- info: 'Certify.SpecToBytecode.anyCaller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anyCaller

/-- info: 'Certify.SpecToBytecode.openFunctional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms openFunctional

/-! ## The checker with constants known across blocks -/

/-- **The compiled shape through the checker with constants known across blocks**
(`AssembleLoop.checkK`, shape_gen's `generic.known`): `compiled_of_refines` with `Shapes.compiledK`. -/
theorem compiledK_of_refines {fuel mirFuel : Nat}
    {contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract} {s : List (Nat × Nat)}
    {core : Source.Contract} (shape : Generic.shapeOf fuel contract? s = some (core, true))
    {m : MIR.Lowered.Module} {fns : List Fn} {env : Generic.EnvFlags} (hne : fns.isEmpty = false)
    (hchk : Generic.check fuel mirFuel core m fns env = true)
    (hval : Generic.checkValue mirFuel core m fns env = true)
    {q : Assemble.Program} {N : Nat}
    (backend : WP.Refines MIR.Lowered.moduleLayer EVM.Program.layer Shapes.oracle m q
      (Shapes.genericValid fns s))
    (ends : ∀ call, (EVM.Program.run Shapes.oracle q call N).isSome = true)
    {code : ByteArray} {cert : Assemble.Cert} {mx : List Nat} {kn : List AssembleLoop.Known}
    (asm : AssembleLoop.checkK q code cert mx kn = true)
    {G : Nat} (hG : AssembleLoop.gasBoundL cert N ≤ G) (hG64 : G < 2 ^ 64) :
    ∃ c, contract? = .ok c ∧
      Shapes.Compiled (solidCore fuel) c code (Shapes.genericValid fns s) (fun _ => G) := by
  obtain ⟨c, hc, hk, d, hd⟩ := source_of_shape shape
  subst hk
  exact ⟨c, hc, (Shapes.compiledK hd hchk hval (inhabited_of hne s) (WP.stage_of_refines backend)
    (fun _ h => h) ends asm (Nat.lt_of_le_of_lt hG hG64)).mono_gas (fun _ => hG) (fun _ => hG64)⟩

/-! ## The runtime tier -/

/-- SolidCore's checked core, or none: what the runtime tier's Lowering module states (`shape?`). -/
def coreOf (contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract) : Option Source.Contract :=
  match contract? with
  | .ok c => some c.core
  | .error _ => none

/-- **The compiled shape of a contract's runtime code** (shape_gen's `generic.runtime`): the runtime
semantics `Generic.Loop.solidCoreRuntime` on `Shapes.runtimeValid`, with no constructor. -/
theorem compiledRuntime_of_refines {fuel mirFuel : Nat}
    {contract? : Except TypeCheck.TypeError TypeCheck.CheckedContract}
    {core : Source.Contract} (shape : coreOf contract? = some core)
    {m : MIR.Lowered.Module} {fns : List Fn} {env : Generic.EnvFlags} (hne : fns.isEmpty = false)
    (hchk : Generic.check fuel mirFuel core m fns env = true)
    (hval : Generic.checkValue mirFuel core m fns env = true)
    {q : Assemble.Program} {N : Nat}
    (backend : WP.Refines MIR.Lowered.moduleLayer EVM.Program.layer Shapes.oracle m q
      (Shapes.runtimeValid fns))
    (ends : ∀ call, (EVM.Program.run Shapes.oracle q call N).isSome = true)
    {code : ByteArray} {cert : Assemble.Cert} {mx : List Nat}
    (asm : AssembleLoop.checkL q code cert mx = true)
    {G : Nat} (hG : AssembleLoop.gasBoundL cert N ≤ G) (hG64 : G < 2 ^ 64) :
    ∃ c, contract? = .ok c ∧
      Shapes.Compiled (Generic.Loop.solidCoreRuntime fuel) c code (Shapes.runtimeValid fns) (fun _ => G) := by
  cases hc : contract? with
  | error e => rw [hc] at shape; cases shape
  | ok c =>
    rw [hc] at shape
    have hk : c.core = core := Option.some.inj shape
    subst hk
    have hinh : ∃ call, Shapes.runtimeValid fns call := by
      cases fns with
      | nil => cases hne
      | cons f fs => exact Shapes.runtimeValid_inhabited f fs
    exact ⟨c, rfl, (Shapes.compiledRuntime hchk hval hinh (WP.stage_of_refines backend)
      (fun _ h => h) ends asm (Nat.lt_of_le_of_lt hG hG64)).mono_gas (fun _ => hG) (fun _ => hG64)⟩

/-- info: 'Certify.SpecToBytecode.compiledK_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledK_of_refines

/-- info: 'Certify.SpecToBytecode.compiledRuntime_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledRuntime_of_refines

end Certify.SpecToBytecode
