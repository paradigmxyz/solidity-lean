import Certified.c3_trace.Proofs.Stages
import Certified.c3_trace.gen.StrategyVault.Bytecode
import SolidCore.Refinement.Solar.AssembleTraceCompose
import SolidCore.Refinement.Solar.AssembleCtxCall

/-!
# StrategyVault: slice 1's target, its bytes edge inputs and the backend premise

`StrategyVault` (Certified/c3_trace/pipeline/c3_trace.sol) is a Yearn-style vault's bookkeeping around
one strategy held in storage: `withdrawFromStrategy(uint256)` makes one CALL (`IStrategy.withdraw`) and
`harvestAndWithdraw()` two on one path (`IStrategy.harvest`, then `IStrategy.withdraw` of the profit),
each a zero-value CALL of a non-view interface function on the storage word `strategy`, with word
arguments and one word returned, no gas option and no `try`; `setStrategy(address)` and three
getters make none. It meets slice 1's limits (CALL_TRACE_DESIGN.md §5).

This module states, from the artifacts solar's `-Zemit-lean-stages` exported and certify.py's
cut-point proofs (`--cut`, `Certified/c3_trace/Proofs`), what `AssembleTraceCompose.trace_source_bytes`
needs of the compiler's side:

- the first lowered MIR module `stage0` creates nothing (`modNoCreate_stage0`);
- the final EVM IR in the checker's effect form `prog` (`AssembleCtx.norm evm7`, AssembleCtxCall.lean: RETURNDATASIZE as
  the effect) and the runtime bytecode `code`, accepted by the checker of code with calls
  (`AssembleCut.checkCF`) on an inferred certificate `cert` that says the program calls
  (`check_ok`, `cert_creates`), with mutant bytes refused (a nonzero CALL value operand, CALL turned
  into DELEGATECALL) and the certificate claiming no CALL refused;
- the backend premise `back`: every end of `prog` is matched by an agreeing end of `stage0` under every
  oracle (from certify.py's `c3_trace_certified_back` and `AssembleCtx.run_norm`), with its
  non-vacuity `prog_ends` (the program ends on every call under every oracle).

`source_bytes` is `trace_source_bytes` for these artifacts: what remains are the source side's
premises (a SolidCore checked contract `c` deployed at `s` whose trace check `Generic.checkT` accepts
`stage0`), `SourceAsk` and the run premise `SitesRunR`. It has no non-vacuity companion here: one needs
SolidCore's checked contract of StrategyVault and `checkT`'s acceptance of it, which this module does not
have.
-/

namespace SolarTV.Export.c3_trace.StrategyVault.Slice1

open SolarTV SolarTV.Machine SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Refinement.Solar SolidCore.Refinement.Solar.RunOracle SolidCore.Refinement.Solar.AssembleCut
open SolidCore.Refinement.Solar.AssembleCreateRun SolidCore.Refinement.Solar.AssembleCreateRunF
open SolidCore.Refinement.Solar.AssembleTraceSegR SolidCore.Refinement.Solar.AssembleTraceRunR
open SolidCore.Refinement.Solar.AssembleTraceTable SolidCore.Refinement.Solar.AssembleTraceBridge
open SolidCore.Refinement.Solar.AssembleLoop

set_option maxRecDepth 100000

/-- The runtime bytecode solar emitted, as bytes. -/
def code : ByteArray := ⟨(bytecode.map UInt8.ofNat).toArray⟩

/-- The final EVM IR `evm7` with RETURNDATASIZE in its effect form, the form the checkers lower. -/
def prog : Assemble.Program := AssembleCtx.norm evm7

/-- The checker's certificate, inferred by pipeline/cf_cert.py (asm_cert.py's inference
with CALL, RETURNDATASIZE and RETURNDATACOPY); untrusted, the kernel's evaluation of `checkCF` re-derives
every claim. -/
def cert : Assemble.Cert :=
  { offsets := [0x0, 0x45, 0x49, 0x51, 0x63, 0x72, 0x7c, 0x86, 0x9b, 0xe4],
    needs := [0, 0, 2, 4, 1, 1, 1, 1, 1, 1],
    top := 2 ^ 140,
    turned := [],
    costs := [37, 3, 7, 9, 11, 7, 7, 15, 52, 73],
    types := [[],
      [],
      [some false, some false],
      [some false, some false, some false, some false],
      [some false],
      [some false],
      [some false],
      [some false],
      [some false],
      [some false]],
    rets := [],
    env := false,
    reads := false,
    calls := true,
    creates := true }

/-- The highest stack each block is entered with. -/
def maxs : List Nat := [0, 3, 4, 4, 1, 1, 1, 1, 1, 1]

/-- **The first lowered MIR creates nothing**: no CREATE or CREATE2 effect in `stage0`. -/
theorem modNoCreate_stage0 : modNoCreate stage0 = true := by decide +kernel

/-- The bytecode has the length solar reports (330 bytes). -/
theorem code_size : code.size = 330 := by decide +kernel

/-- **The checker of code with calls accepts the bytecode for the final EVM IR.** -/
theorem check_ok : checkCF prog code cert maxs = true := by decide +kernel

/-- The certificate says the program makes CALLs (the gate of `trace_source_bytes`). -/
theorem cert_creates : cert.creates = true := rfl

/-- The bytecode with byte `i` replaced by `v`. -/
def codeWith (i : Nat) (v : UInt8) : ByteArray := ⟨code.data.set! i v⟩

/-- Control: the first CALL's value operand (byte 190, `PUSH0`) replaced by `ADDRESS`, a nonzero word,
is refused. -/
theorem value_mutant_fails : checkCF prog (codeWith 190 0x30) cert maxs = false := by decide +kernel

/-- Control: the first CALL (byte 193, `0xf1`) turned into DELEGATECALL (`0xf4`) is refused. -/
theorem delegatecall_mutant_fails : checkCF prog (codeWith 193 0xf4) cert maxs = false := by
  decide +kernel

/-- Control: a certificate that says the program makes no CALL is refused. -/
theorem nocalls_fails : checkCF prog code { cert with calls := false } maxs = false := by decide +kernel

/-- `norm` runs as the program does, in the layer's form. -/
theorem layer_run_prog (o : Oracle) :
    EVM.Program.layer.run o prog = EVM.Program.layer.run o evm7 :=
  AssembleCtx.run_norm o evm7

/-- **The backend premise**: every end of the final EVM IR (in the checker's form) on any call is matched
by an agreeing end of the first lowered MIR, under every oracle. -/
theorem back (o : Oracle) :
    Certified EVM.Program.layer MIR.Lowered.moduleLayer o prog stage0 SolarTV.Milestone.W1.anyCall := by
  intro call hs r hr
  obtain ⟨n, hn⟩ := hr
  rw [layer_run_prog] at hn
  exact SolarTV.Milestone.C3Trace.c3_trace_certified_back o call hs r ⟨n, hn⟩

/-- Non-vacuity of `back`: the program ends on every call under every oracle (certify.py's
`evm7_ends_within`, 160 blocks), so `back`'s premise holds of every call. -/
theorem prog_ends (o : Oracle) (call : Call) : ∃ r, EVM.Program.layer.Ends o prog call r := by
  have h := SolarTV.Milestone.C3Trace.evm7_ends_within o call trivial
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
  exact ⟨r, 160, by rw [layer_run_prog]; exact hr⟩

/-- **Slice 1 for StrategyVault, source to bytecode, on one run**: `trace_source_bytes` with the compiler's
side discharged (the module creates nothing, the checker accepts the bytes, the backend stages). For a
SolidCore checked contract `c` deployed at `s` whose trace check accepts `stage0`: every result of the
exact bytecode on a call of `TValid`, at any gas below `2 ^ 256`, whose run meets `SitesRunR`, is
SolidCore's result under a lawful strategy, or the run halted exceptionally and failed with nothing
changed. -/
theorem source_bytes {fuel mirFuel : Nat} {c : SolidCore.Solidity.TypeCheck.CheckedContract}
    {d : SolidCore.Solidity.Source.State} {s : List (Nat × Nat)} (hd : Wide.DeployedAt fuel c d s)
    (hsw : ∀ p ∈ s, p.1 < 2 ^ 256 ∧ p.2 < 2 ^ 256) {abi : List Nat} {fns : List TFn} {env : EnvFlags}
    (hchk : checkT fuel mirFuel c.core stage0 abi fns env = true)
    (henv : ∀ T, SourceAsk env (callOracle (baseF code) T)) (w : Trace.W0)
    (codeS : List SolidCore.Solidity.Byte) (gas : Nat) (hgas : gas < 2 ^ 256) (call : Call)
    (hv : TValid fns s call) (hQ : SitesRunR gas code call) (obs : Observable)
    (hrun : Final.Target.runWith gas code call = some obs) :
    (∃ σS : Trace.Strategy, Trace.Lawful codeS σS ∧ Trace.Source.runS w σS fuel c call = some obs) ∨
      (HaltsExceptionally gas code call ∧ obs.success = false ∧ obs.storage = slotValue call.storage ∧
        obs.logs = []) :=
  AssembleTraceCompose.trace_source_bytes hd hsw
    (show AssembleTraceCompose.checkT1 fuel mirFuel c.core stage0 abi fns env = true by
      simp [AssembleTraceCompose.checkT1, hchk, modNoCreate_stage0])
    check_ok cert_creates back henv w codeS gas hgas call hv trivial hQ obs hrun

/-- info: 'SolarTV.Export.c3_trace.StrategyVault.Slice1.check_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_ok

/-- info: 'SolarTV.Export.c3_trace.StrategyVault.Slice1.back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms back

/-- info: 'SolarTV.Export.c3_trace.StrategyVault.Slice1.source_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_bytes

end SolarTV.Export.c3_trace.StrategyVault.Slice1
