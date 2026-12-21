import Verify.ShapeOpen
import SolidCore.Refinement.Solar.AssembleTraceCallee

/-!
# The open shape of a contract whose functions make external CALLs (slice 1)

A contract of the trace route is certified as `OpenTrace`: on the valid calls, the checked source
terminates under every lawful strategy (every way the rest of the chain may answer its CALLs), its results
meet the specification, and every result of the exact bytecode, in every admitted environment at every
gas below `2 ^ 256`, is the source's result under **some lawful strategy** from the environment's initial
world (a revert with its data among them), or the run aborted (`Abort`: an exceptional halt, such as running
out of gas) and changed nothing.

What it assumes is named in `EnvOk` (the environment's callee frames; slice 1's premise that a callee
which succeeds emits no log is one of them, design §11.9). The strategy that explains a run is the run's
own table (`AssembleTraceTable.tableStrategy`), so one run's answers explain it, not an arbitrary world
(design §11.5).
-/

namespace SolidCore.Refinement.Shapes
open SolarTV SolidCore.Refinement SolidCore.Refinement.Trace

/-- **Equivalence, termination and the specification under every lawful strategy.** `codeL` is the
contract's code as the reply laws read it (R5); `w0` the initial world an environment gives the source. -/
structure OpenTrace (fuel : Nat) (c : SolidCore.Solidity.TypeCheck.CheckedContract) (code : ByteArray)
    (codeL : List SolidCore.Solidity.Byte) (EnvOk : TargetEnv → Prop) (w0 : TargetEnv → W0)
    (Abort : TargetEnv → Nat → Call → Prop) (Valid : Call → Prop)
    (Allowed Post : W0 → Strategy → Call → Observable → Prop) : Prop where
  inhabited : ∃ call, Valid call
  equiv : ∀ env, EnvOk env → ∀ gas, gas < 2 ^ 256 → ∀ call, Valid call → ∀ obs,
    Target.runWithIn env gas code call = some obs →
      (∃ σ, Lawful codeL σ ∧ Source.runS (w0 env) σ fuel c call = some obs) ∨
        (Abort env gas call ∧ Inert call obs)
  terminates : ∀ w σ, Lawful codeL σ → ∀ call, Valid call →
    ∃ obs, Source.runS w σ fuel c call = some obs ∧ Allowed w σ call obs
  meets : ∀ w σ, Lawful codeL σ → ∀ call, Valid call → ∀ obs,
    Source.runS w σ fuel c call = some obs → Post w σ call obs

/-- **What the bytecode does in every admitted environment**: every result, at any gas below
`2 ^ 256`, is allowed and meets the specification under some lawful strategy, or the run aborted and
changed nothing. -/
theorem OpenTrace.bytecode_any {fuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    {code : ByteArray} {codeL : List SolidCore.Solidity.Byte} {EnvOk : TargetEnv → Prop}
    {w0 : TargetEnv → W0} {Abort : TargetEnv → Nat → Call → Prop} {Valid : Call → Prop}
    {Allowed Post : W0 → Strategy → Call → Observable → Prop}
    (h : OpenTrace fuel c code codeL EnvOk w0 Abort Valid Allowed Post) (env : TargetEnv) (he : EnvOk env)
    (gas : Nat) (hg : gas < 2 ^ 256) (call : Call) (hc : Valid call) (obs : Observable)
    (hrun : Target.runWithIn env gas code call = some obs) :
    (∃ σ, Lawful codeL σ ∧ Allowed (w0 env) σ call obs ∧ Post (w0 env) σ call obs) ∨
      (Abort env gas call ∧ Inert call obs) := by
  rcases h.equiv env he gas hg call hc obs hrun with ⟨σ, hL, hs⟩ | e
  · obtain ⟨obs', hs', ha⟩ := h.terminates (w0 env) σ hL call hc
    obtain rfl : obs' = obs := Option.some.inj (hs'.symm.trans hs)
    exact Or.inl ⟨σ, hL, ha, h.meets (w0 env) σ hL call hc obs' hs'⟩
  · exact Or.inr e

/-- info: 'SolidCore.Refinement.Shapes.OpenTrace.bytecode_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OpenTrace.bytecode_any

/-- An `OpenTrace` for some environments is one for every smaller set of environments. -/
theorem OpenTrace.mono_env {fuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    {code : ByteArray} {codeL : List SolidCore.Solidity.Byte} {EnvOk EnvOk' : TargetEnv → Prop}
    {w0 : TargetEnv → W0} {Abort : TargetEnv → Nat → Call → Prop} {Valid : Call → Prop}
    {Allowed Post : W0 → Strategy → Call → Observable → Prop}
    (h : OpenTrace fuel c code codeL EnvOk w0 Abort Valid Allowed Post)
    (hle : ∀ env, EnvOk' env → EnvOk env) :
    OpenTrace fuel c code codeL EnvOk' w0 Abort Valid Allowed Post where
  inhabited := h.inhabited
  equiv env he := h.equiv env (hle env he)
  terminates := h.terminates
  meets := h.meets

open SolidCore.Refinement.Generic SolidCore.Refinement.Solar SolidCore.Refinement.Solar.AssembleTraceRunIn
open SolidCore.Refinement.Solar.AssembleTraceCompose SolidCore.Refinement.Solar.AssembleCreateRun
open SolidCore.Refinement.Solar.AssembleTraceTable SolidCore.Refinement.Solar.AssembleCut in
/-- **Slice 1's open trace shape from the kernel's checks, for a program that ends at `E`**:
`openTrace_of_check` with the checker's walk of the program ending at `E ≤ bc.size`
(`AssembleTraceSimE.checkCFE`), the code past it (such as a child's init code, which `CODECOPY`
reads) being data, in every environment that is well formed and whose callee frames meet
`SitesRunRInN` (which `SitesRunRIn` gives). -/
theorem openTrace_of_checkE {fuel mirFuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    {d : SolidCore.Solidity.Source.State} {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s)
    (hsw : ∀ p ∈ s, p.1 < 2 ^ 256 ∧ p.2 < 2 ^ 256) {m : SolarTV.MIR.Lowered.Module} {abi : List Nat}
    {fns : List TFn} {envF : EnvFlags} (hchk1 : checkT1 fuel mirFuel c.core m abi fns envF = true)
    {p : Assemble.Program} {bc : ByteArray} {cert : SolidCore.Refinement.Solar.Assemble.Cert} {mx : List Nat}
    {E : Nat} (hc : AssembleTraceSimE.checkCFE p bc cert mx E = true) (hcr : cert.creates = true)
    {S : Call → Prop}
    (back : ∀ o, SolarTV.Machine.Certified SolarTV.EVM.Program.layer SolarTV.MIR.Lowered.moduleLayer o p m S)
    (henv : ∀ T, SourceAsk envF (callOracle (baseF bc) T)) (codeL : List SolidCore.Solidity.Byte)
    (w0 : TargetEnv → W0) (hin : ∃ call, TValid fns s call ∧ S call)
    {Post : W0 → Strategy → Call → Observable → Prop}
    (hmeets : ∀ w σ, Lawful codeL σ → ∀ call, TValid fns s call ∧ S call → ∀ obs,
      Source.runS w σ fuel c call = some obs → Post w σ call obs) :
    OpenTrace fuel c bc codeL (fun env => env.WF ∧ ∀ gas, gas < 2 ^ 256 → ∀ call,
        TValid fns s call ∧ S call → SitesRunRInN env gas bc call) w0
      (fun env gas call => HaltsExceptionallyIn env gas bc call) (fun call => TValid fns s call ∧ S call)
      (fun _ _ _ _ => True) Post where
  inhabited := hin
  equiv env he gas hg call hc' obs hrun := by
    rcases trace_source_bytes_inE hd hsw hchk1 hc hcr back henv (w0 env) codeL he.1 gas hg call hc'.1 hc'.2
        (he.2 gas hg call hc') obs hrun with h | ⟨hh, hs, hst, hl⟩
    · exact Or.inl h
    · exact Or.inr ⟨hh, hs, hst, hl⟩
  terminates w σ hL call hc' := by
    obtain ⟨-, obs, hrun, -⟩ := stageT hL hd hsw (checkT1_parts hchk1).1 w call hc'.1
    exact ⟨obs, hrun, trivial⟩
  meets := hmeets

/-- info: 'SolidCore.Refinement.Shapes.openTrace_of_checkE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms openTrace_of_checkE

open SolidCore.Refinement.Generic SolidCore.Refinement.Solar SolidCore.Refinement.Solar.AssembleTraceRunIn
open SolidCore.Refinement.Solar.AssembleTraceCompose SolidCore.Refinement.Solar.AssembleCreateRun
open SolidCore.Refinement.Solar.AssembleTraceTable SolidCore.Refinement.Solar.AssembleCut in
/-- **Slice 1's open trace shape from the kernel's checks.** A contract SolidCore's trace check and the
no-creation check of its MIR accept (`checkT1`), whose MIR the backend stages certify to an EVM IR program the
checker with calls accepts on its exact bytecode, is `OpenTrace` on the calls `TValid` within the backend's scope,
in every environment that is well formed and whose callee frames meet `SitesRunRIn` (for slice 1: a callee
that succeeds emits no log and keeps the contract's account; design §11.9), with the exceptional halts as
the aborts. `Post` is the specification, given of the source under every lawful strategy.
`openTrace_of_checkE` at `E = bc.size`. -/
theorem openTrace_of_check {fuel mirFuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    {d : SolidCore.Solidity.Source.State} {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s)
    (hsw : ∀ p ∈ s, p.1 < 2 ^ 256 ∧ p.2 < 2 ^ 256) {m : SolarTV.MIR.Lowered.Module} {abi : List Nat}
    {fns : List TFn} {envF : EnvFlags} (hchk1 : checkT1 fuel mirFuel c.core m abi fns envF = true)
    {p : Assemble.Program} {bc : ByteArray} {cert : SolidCore.Refinement.Solar.Assemble.Cert} {mx : List Nat}
    (hc : checkCF p bc cert mx = true) (hcr : cert.creates = true) {S : Call → Prop}
    (back : ∀ o, SolarTV.Machine.Certified SolarTV.EVM.Program.layer SolarTV.MIR.Lowered.moduleLayer o p m S)
    (henv : ∀ T, SourceAsk envF (callOracle (baseF bc) T)) (codeL : List SolidCore.Solidity.Byte)
    (w0 : TargetEnv → W0) (hin : ∃ call, TValid fns s call ∧ S call)
    {Post : W0 → Strategy → Call → Observable → Prop}
    (hmeets : ∀ w σ, Lawful codeL σ → ∀ call, TValid fns s call ∧ S call → ∀ obs,
      Source.runS w σ fuel c call = some obs → Post w σ call obs) :
    OpenTrace fuel c bc codeL (fun env => env.WF ∧ ∀ gas, gas < 2 ^ 256 → ∀ call,
        TValid fns s call ∧ S call → SitesRunRIn env gas bc call) w0
      (fun env gas call => HaltsExceptionallyIn env gas bc call) (fun call => TValid fns s call ∧ S call)
      (fun _ _ _ _ => True) Post :=
  (openTrace_of_checkE hd hsw hchk1 (E := bc.size) (by rw [AssembleTraceSimE.checkCFE_size]; exact hc) hcr
    back henv codeL w0 hin hmeets).mono_env fun _ he =>
      ⟨he.1, fun gas hg call hc' => sitesRunRInN_of (he.2 gas hg call hc')⟩

/-- info: 'SolidCore.Refinement.Shapes.openTrace_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms openTrace_of_check

open SolidCore.Refinement.Generic SolidCore.Refinement.Solar SolidCore.Refinement.Solar.AssembleTraceRunIn
open SolidCore.Refinement.Solar.AssembleTraceCompose SolidCore.Refinement.Solar.AssembleCreateRun
open SolidCore.Refinement.Solar.AssembleTraceTable SolidCore.Refinement.Solar.AssembleCut
open SolidCore.Refinement.Solar.AssembleTraceCallee in
/-- **Slice 1's open trace shape, assuming only that callees log nothing**: `openTrace_of_checkE` in
every environment that is well formed and whose callee frames log nothing when they succeed
(`AssembleTraceCallee.NoCalleeLogsRunIn`, design §11.9's premise (b)); that the contract keeps its
account across a callee and that a callee's output fits a word are proved, not assumed. -/
theorem openTrace_of_check_callee {fuel mirFuel : Nat}
    {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    {d : SolidCore.Solidity.Source.State} {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s)
    (hsw : ∀ p ∈ s, p.1 < 2 ^ 256 ∧ p.2 < 2 ^ 256) {m : SolarTV.MIR.Lowered.Module} {abi : List Nat}
    {fns : List TFn} {envF : EnvFlags} (hchk1 : checkT1 fuel mirFuel c.core m abi fns envF = true)
    {p : Assemble.Program} {bc : ByteArray} {cert : SolidCore.Refinement.Solar.Assemble.Cert} {mx : List Nat}
    {E : Nat} (hc : AssembleTraceSimE.checkCFE p bc cert mx E = true) (hcr : cert.creates = true)
    {S : Call → Prop}
    (back : ∀ o, SolarTV.Machine.Certified SolarTV.EVM.Program.layer SolarTV.MIR.Lowered.moduleLayer o p m S)
    (henv : ∀ T, SourceAsk envF (callOracle (baseF bc) T)) (codeL : List SolidCore.Solidity.Byte)
    (w0 : TargetEnv → W0) (hin : ∃ call, TValid fns s call ∧ S call)
    {Post : W0 → Strategy → Call → Observable → Prop}
    (hmeets : ∀ w σ, Lawful codeL σ → ∀ call, TValid fns s call ∧ S call → ∀ obs,
      Source.runS w σ fuel c call = some obs → Post w σ call obs) :
    OpenTrace fuel c bc codeL (fun env => env.WF ∧ ∀ gas, gas < 2 ^ 256 → ∀ call,
        TValid fns s call ∧ S call → NoCalleeLogsRunIn env gas bc call) w0
      (fun env gas call => HaltsExceptionallyIn env gas bc call) (fun call => TValid fns s call ∧ S call)
      (fun _ _ _ _ => True) Post :=
  (openTrace_of_checkE hd hsw hchk1 hc hcr back henv codeL w0 hin hmeets).mono_env fun _ he =>
    ⟨he.1, fun gas hg call hc' => sitesRunRInN_of_noCalleeLogs (he.2 gas hg call hc')⟩

/-- info: 'SolidCore.Refinement.Shapes.openTrace_of_check_callee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms openTrace_of_check_callee

open SolidCore.Refinement.Generic SolidCore.Refinement.Solar SolidCore.Refinement.Solar.AssembleTraceRunIn
open SolidCore.Refinement.Solar.AssembleTraceCompose SolidCore.Refinement.Solar.AssembleCreateRun
open SolidCore.Refinement.Solar.AssembleTraceTable SolidCore.Refinement.Solar.AssembleCut
open SolidCore.Refinement.Solar.AssembleTraceCallee in
/-- **Slice 1's open trace shape in the environments whose runs log nothing**: `openTrace_of_checkE` with
`AssembleTraceCallee.RunLogsNoneIn`, a fact of each run's end, for the premise on callee frames. Every
CALL of the program sends the `0` a PUSH put right before it (`AssembleTraceValue.patOk`) and the code
has no CREATE2 byte. This is observable refinement of each run (a result of the bytes is SolidCore's
under some lawful strategy, or an abort that changed nothing), not an equivalence of call traces. -/
theorem openTrace_of_check_logs {fuel mirFuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    {d : SolidCore.Solidity.Source.State} {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s)
    (hsw : ∀ p ∈ s, p.1 < 2 ^ 256 ∧ p.2 < 2 ^ 256) {m : SolarTV.MIR.Lowered.Module} {abi : List Nat}
    {fns : List TFn} {envF : EnvFlags} (hchk1 : checkT1 fuel mirFuel c.core m abi fns envF = true)
    {p : Assemble.Program} {bc : ByteArray} {cert : SolidCore.Refinement.Solar.Assemble.Cert} {mx : List Nat}
    {E : Nat} (hc : AssembleTraceSimE.checkCFE p bc cert mx E = true)
    (hpo : AssembleTraceValue.patOk p = true) (hc2 : NoCreate2Byte bc) (hcr : cert.creates = true)
    {S : Call → Prop}
    (back : ∀ o, SolarTV.Machine.Certified SolarTV.EVM.Program.layer SolarTV.MIR.Lowered.moduleLayer o p m S)
    (henv : ∀ T, SourceAsk envF (callOracle (baseF bc) T)) (codeL : List SolidCore.Solidity.Byte)
    (w0 : TargetEnv → W0) (hin : ∃ call, TValid fns s call ∧ S call)
    {Post : W0 → Strategy → Call → Observable → Prop}
    (hmeets : ∀ w σ, Lawful codeL σ → ∀ call, TValid fns s call ∧ S call → ∀ obs,
      Source.runS w σ fuel c call = some obs → Post w σ call obs) :
    OpenTrace fuel c bc codeL (fun env => env.WF ∧ ∀ gas, gas < 2 ^ 256 → ∀ call,
        TValid fns s call ∧ S call → RunLogsNoneIn env gas bc call) w0
      (fun env gas call => HaltsExceptionallyIn env gas bc call) (fun call => TValid fns s call ∧ S call)
      (fun _ _ _ _ => True) Post where
  inhabited := hin
  equiv env he gas hg call hc' obs hrun := by
    rcases trace_source_bytes_in_logsE hd hsw hchk1 hc hpo hc2 hcr back henv (w0 env) codeL he.1 gas hg call
        hc'.1 hc'.2
        (he.2 gas hg call hc') obs hrun with h | ⟨hh, hs, hst, hl⟩
    · exact Or.inl h
    · exact Or.inr ⟨hh, hs, hst, hl⟩
  terminates w σ hL call hc' := by
    obtain ⟨-, obs, hrun, -⟩ := stageT hL hd hsw (checkT1_parts hchk1).1 w call hc'.1
    exact ⟨obs, hrun, trivial⟩
  meets := hmeets

/-- info: 'SolidCore.Refinement.Shapes.openTrace_of_check_logs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms openTrace_of_check_logs

end SolidCore.Refinement.Shapes
