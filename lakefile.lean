import Lake
open Lake DSL

-- The EVM semantics the refinement theorems run solar's bytecode on.
require EthLib from git
  "https://github.com/ethereum/EthLib.git" @ "2cd5d14a6a2f6fd22ef6b68423e45cfa3a21001a"

-- evmyul and evm-interaction are vendored with the changes Lean 4.35 needs; see
-- vendor/README.md.
require evmyul from "vendor" / "evmyul"

-- The shared "language of composition": the interaction monad, Query/Answer,
-- OpenWorld, and ForwardRel, extracted verbatim from evm-compiler.
require «evm-interaction» from "vendor" / "evm-interaction"

-- Mathlib at the release EthLib builds against. Listed last, so its pins of
-- Batteries, Aesop and the rest win over older ones further up.
require "leanprover-community" / "mathlib" @ git "v4.35.0"

package «solidity-lean» where
  -- `lake build -KleanMemory=4500` caps each Lean process's memory in MB. The cap is part of
  -- every root module's build trace: Lake 4.35 hashes a module's moreLeanArgs (its package's,
  -- then its library's) into the trace as `Module.leanArgs`, and not its weakLeanArgs, so a
  -- module built under one cap is rebuilt, never reused, by a build under another or none
  -- (scripts/refinement/lean-cap-check.py reads the recorded cap back). A library's own cap
  -- follows this one on the command line, and Lean keeps the last.
  moreLeanArgs := match get_config? leanMemory with
    | some mb => #["-M", mb]
    | none => #[]
  leanOptions := #[
    ⟨`maxHeartbeats, 1000000⟩,
    -- Lean 4.35's new `do` elaborator drops the `match` hypotheses that the
    -- automatic termination proofs of the checker and interpreter rely on.
    ⟨`backward.do.legacy, true⟩
  ]

-- The default root retains every proof and witness in the full build.
@[default_target]
lean_lib SolidCore where
  -- Outside SolidCore.lean's closure: the lemmas generated modules (solar's tools/certify) use.
  roots := #[`SolidCore, `SolidCore.Refinement.KernelTable, `SolidCore.Refinement.Generic.Shape,
    `SolidCore.Refinement.AbiStatic, `SolidCore.Refinement.Generic.CallStage,
    `SolidCore.Refinement.Generic.BytesWords,
    -- Kernel checks of the generic stage that nothing imports: built here so they run.
    `SolidCore.Refinement.Generic.CanonCmpTests, `SolidCore.Refinement.Generic.CleanHighTests,
    `SolidCore.Refinement.Generic.CommTests, `SolidCore.Refinement.Generic.FieldTests,
    `SolidCore.Refinement.Generic.ModTests]

-- c1's hand-written refinement evaluates SolidCore with `native_decide`, which trusts Lean's
-- compiler, so it stays out of the default library: `lake build SolidCoreNative`.
lean_lib SolidCoreNative where
  roots := #[`SolidCore.Refinement.C1.Spec]

-- The giant statement-lowering mutual block takes much longer to optimize in
-- C than to execute once per prepared fixture. Keep its development build cheap;
-- opt into -O3 with `lake -KspecHuntLoweringO3=true build` for throughput profiling.
lean_lib SolidCoreStatementLowering where
  roots := #[`SolidCore.Solidity.Interface.Statements]
  moreLeancArgs := if get_config? specHuntLoweringO3 == some "true" then #[] else #["-O0"]

-- w4's stages against solar's own (solar-tv/milestone/w4), outside the default root: w4's
-- exported stages share their names (SolarTV.Export.Main) with w1's, which the root imports.
lean_lib SolidCoreSolarW4 where
  roots := #[`SolidCore.Refinement.Solar.W4.Milestone]

-- c4's source stage against solar's first lowered MIR (solar-tv/milestone/c4's export), composed
-- with solar-tv's backend stages and the assembly stage into one theorem from SolidCore to the
-- bytecode (Solar/C4/Certified.lean), outside the default root for the same reason.
lean_lib SolidCoreSolarC4 where
  roots := #[`SolidCore.Refinement.Solar.C4.Lowering, `SolidCore.Refinement.Solar.C4.LoweringGeneric,
    `SolidCore.Refinement.Solar.C4.Assembly, `SolidCore.Refinement.Solar.C4.Certified]

-- The generic source stage against solar's first lowered MIR of a narrow-mul test contract
-- (scripts/refinement/mulx/mul.sol; solar-tv/milestone/mulx, solar's export at a8179dfc),
-- composed with solar-tv's backend stages and the assembly stage into one theorem from
-- SolidCore to the bytecode (Solar/MulX/Certified.lean), outside the default root for the same
-- reason. Lowering.lean and Certified.lean need -KleanMemory=6000 (peaks of 5.4 and 4.3 GB).
lean_lib SolidCoreSolarMulX where
  roots := #[`SolidCore.Refinement.Solar.MulX.Lowering, `SolidCore.Refinement.Solar.MulX.Certified]

-- Contract creation: the reply laws of creations, SolidCore's creation statement under a
-- strategy, and the Factory fixtures (CREATE2 of a child) from the pinned source through MIR to
-- EthLib's run of the bytes, outside the default root like the other per-fixture proofs.
lean_lib SolidCoreCreate where
  roots := #[`SolidCore.Refinement.Trace.Create, `SolidCore.Refinement.Generic.TraceCreate,
    `SolidCore.Refinement.Generic.TraceCreateRun, `SolidCore.Refinement.Solar.AssembleTraceCreate,
    `SolidCore.Refinement.Solar.AssembleTraceCreateMsg, `SolidCore.Refinement.Solar.AssembleTraceCreateFactory,
    `SolidCore.Refinement.Solar.AssembleTraceCreateMir, `SolidCore.Refinement.Solar.AssembleTraceCreateAgree,
    `SolidCore.Refinement.Solar.AssembleTraceCreateMir2, `SolidCore.Refinement.Solar.AssembleTraceCreateBytes,
    `SolidCore.Refinement.Solar.AssembleTraceCreateCompose, `SolidCore.Refinement.Solar.AssembleTraceCreateEnd,
    `SolidCore.Refinement.Solar.AssembleTraceCreateConcrete, `SolidCore.Refinement.Solar.AssembleTraceCreateWitness,
    `SolidCore.Refinement.Solar.AssembleTraceCreateSource]

/-- Compile precisely the observable helper's semantic import closure. Using
individual module objects avoids building every library root in evmyul/Mathlib
(the pinned evmyul package has no Conform.lean root). -/
target specHuntNative pkg : Dynlib := do
  let some root := pkg.findModule? `SolidCore.Contest.Observable
    | error "missing SolidCore.Contest.Observable"
  let imports ← (← root.transImports.fetch).await
  let mods := imports.push root
  let objects ← mods.flatMapM fun mod =>
    (mod.nativeFacets true).mapM (·.fetch mod)
  let (_, libraries) ← mods.foldlM (init := (({} : Lean.NameSet), #[])) fun (seen, jobs) mod => do
    if seen.contains mod.pkg.keyName then return (seen, jobs)
    let libs ← mod.pkg.externLibs.mapM (·.static.fetch)
    return (seen.insert mod.pkg.keyName, jobs ++ libs)
  -- Mathlib's import closure reaches ImportGraph, which links Lake, so the
  -- plugin needs the toolchain's shared libraries at load time.
  let rpath := s!"-Wl,-rpath,{(← getLeanLibDir)}"
  buildLeanSharedLib "specHuntNative"
    (pkg.sharedLibDir / nameToSharedLib "specHuntNative")
    (objects ++ libraries) #[] #[rpath] #[] (plugin := true)

-- Only witnesses load the native semantic plugin. Proofs and the semantic
-- modules still elaborate normally; this introduces no alternative evaluator.
lean_lib SolidCoreWitness where
  roots := #[`SolidCore.Witness]
  globs := #[.submodules `SolidCore.Witness]
  dynlibs := if get_config? specHuntNative == some "false" then #[]
             else #[{ key := .packageTarget .anonymous `specHuntNative }]

/-- Byte-parity witness for the repo-owned pure Keccak vs the pinned FFI hash.
    `supportInterpreter` + the transitively-linked `libleanffi` let the native
    pinned `keccak256` be compared against the pure implementation. -/
lean_exe keccakParity where
  root := `KeccakParity
  supportInterpreter := true

/-- Byte-parity witness for the in-semantics precompile implementations
    (`Precompile.execute?` / `Shared.Crypto`): sha256 and blake2f against the
    pinned NATIVE FFI, the rest against published known-answer vectors. -/
lean_exe precompileParity where
  root := `PrecompileParity
  supportInterpreter := true

/-- Native execution of harness-generated input using the same checked semantics.
    Proof elaboration remains part of the normal library build. -/
lean_exe specHuntRunner where
  root := `SpecHuntRunner
  supportInterpreter := true

/-- Loom's monad algebras and weakest preconditions, ported to Lean 4.35 (Loom/README.md). Only
the ported modules are kept; every one builds. -/
lean_lib Loom where
  roots := #[`Loom]
  globs := #[.andSubmodules `Loom]

/-- Verification on top of SolidCore: the Loom-based VC generator and the specs it proves
(Verify/*.lean), solar-verify's spec language with ghost erasure and its trusted base
(Verify/Spec), solar-verify's VCs checked against Loom models (Verify/VC) and the composition
of a source triple with the refinement to bytecode (Verify/Final.lean). `lake build Verify`
builds the root's closure; the libraries below hold the heavier, generated-input parts. -/
lean_lib Verify where
  roots := #[`Verify, `Verify.AnyCaller.Tests, `Verify.AnyCaller.Spec, `Verify.Lifecycle.Life, `Verify.Gas.FixedFuel.Counted,
    `Verify.ShapeGenericRuntime, `Verify.Generic.Unroll, `Verify.Generic.UnrollSpec, `Verify.Generic.HeadlineTests,
    `Verify.ShapeSpecExportTac, `Verify.Spec.TreeSucceedsTry, `Verify.ShapeCall, `Verify.Spec.TreeLoopArgs,
    `Verify.Spec.Ctor, `Verify.Gas.Loop.Test.Nonvacuous, `Verify.Gas.Path.Nonvacuous,
    `Verify.Gas.Path.W4Paths, `Verify.Gas.Path.PriceCheck, `Verify.Gas.Mem.Bound,
    `Verify.Gas.Mem.Copy, `Verify.Gas.Mem.CopyIndex, `Verify.Gas.Mem.Json]

-- bank's and events' assembly stages against solar's exports (solar-tv/milestone/bank and
-- solar-tv/milestone/events at 0a455fda): the generic assembler check with mapping hashes,
-- CALLER, LOG2 and LOG3 and internal calls through pushed return labels, under an oracle whose
-- caller and hash are EthLib's, and bank's composition from its first lowered MIR. Outside the
-- default root: the exports share solar-tv's milestone libraries. Each module fits in
-- -KleanMemory=3000 (peaks of 2.6 GB, 2.3 GB of them the imports' mapped oleans): the kernel
-- evaluates the check's one-pass form (Solar/AssembleFast.lean).
lean_lib SolidCoreSolarBank where
  roots := #[`SolidCore.Refinement.Solar.Bank.Assembly, `SolidCore.Refinement.Solar.Bank.Mutants,
    `SolidCore.Refinement.Solar.Events.Assembly]

-- The generic source stages of bank and events (SolidCore to solar's first lowered MIR) and
-- their composition with solar-tv's backend stages and the assembly stage, outside the default
-- root for the same reason. Bank/Lowering.lean needs -KleanMemory=3500 (a peak of 3.4 GB); the rest
-- fit in 3000, and Bank/Certified.lean and Events/Certified.lean bind the theorems to the exports'
-- manifests (Solar/Hex.lean decodes the manifest's hex).
lean_lib SolidCoreSolarBankSource where
  roots := #[`SolidCore.Refinement.Solar.Bank.Lowering, `SolidCore.Refinement.Solar.Events.Lowering,
    `SolidCore.Refinement.Solar.Bank.Certified, `SolidCore.Refinement.Solar.Events.Certified,
    `SolidCore.Refinement.Solar.Total]

-- SolidCore ends on bank's, events' and mulx's certified scopes (within fuel 4096), so their
-- certified stages are total refinements (Solar/Totality.lean). Outside the default root: it
-- imports the three certified theorems. Fits in -KleanMemory=3000.
lean_lib SolidCoreSolarTotality where
  roots := #[`SolidCore.Refinement.Solar.Totality]

-- The assembly checker for code with loops on reads of the block and the transaction, ADDRESS
-- and SLT: an accepted program and its kernel-checked execution theorem, and a mutant of an
-- environment read that the checker rejects by evaluation (Solar/AssembleLoopEnv.lean).
lean_lib SolidCoreSolarAssemblyEnv where
  roots := #[`SolidCore.Refinement.Solar.AssembleLoopEnv]

-- The assembly theorem in its per-run oracle form (Solar/RunOracle.lean), and what GAS,
-- RETURNDATASIZE, RETURNDATACOPY, CALLDATACOPY and STATICCALL do in SolarTV and EthLib, one
-- instruction at a time, under the oracle of a run (Solar/AssembleEffects.lean), and the
-- refinement at the gas a run has from a block simulation under the runner of messages
-- (Solar/AssembleRun.lean), met by every program the loop checker accepts
-- (Solar/AssembleRunLoop.lean), and by every program the checker with contexts accepts, which
-- types an internal function once per call site (Solar/AssembleCtx.lean), also with a gas bound and
-- constants known across blocks (Solar/AssembleCtxKnown.lean), at every gas
-- (Solar/AssembleCtxKnownWithin.lean).
lean_lib SolidCoreSolarRunOracle where
  roots := #[`SolidCore.Refinement.Solar.RunOracle, `SolidCore.Refinement.Solar.AssembleEffects,
    `SolidCore.Refinement.Solar.AssembleRun, `SolidCore.Refinement.Solar.AssembleRunLoop,
    `SolidCore.Refinement.Solar.RunOracleSource,
    `SolidCore.Refinement.Solar.AssembleCut, `SolidCore.Refinement.Solar.AssembleDyn,
    `SolidCore.Refinement.Solar.AssembleMem, `SolidCore.Refinement.Solar.AssembleDynCopy,
    `SolidCore.Refinement.Solar.AssembleDynExample, `SolidCore.Refinement.Solar.AssembleCall,
    `SolidCore.Refinement.Solar.AssembleCallWorld, `SolidCore.Refinement.Solar.AssembleCallCut,
    `SolidCore.Refinement.Solar.AssembleCallSeg, `SolidCore.Refinement.Solar.AssembleCallExample,
    `SolidCore.Refinement.Solar.AssembleCallPre, `SolidCore.Refinement.Solar.AssembleCallStatic,
    `SolidCore.Refinement.Solar.AssembleCallStaticRunner, `SolidCore.Refinement.Solar.AssembleCtxTrack,
    `SolidCore.Refinement.Solar.AssembleCtx, `SolidCore.Refinement.Solar.AssembleCtxExample,
    `SolidCore.Refinement.Solar.AssembleCtxCall, `SolidCore.Refinement.Solar.AssembleCallOutput,
    `SolidCore.Refinement.Solar.AssembleCallIn, `SolidCore.Refinement.Solar.AssembleCallOpen,
    `SolidCore.Refinement.Solar.AssembleNoCall, `SolidCore.Refinement.Solar.AssembleNoCallExample,
    `SolidCore.Refinement.Solar.AssembleCtxGas, `SolidCore.Refinement.Solar.AssembleCtxGasFrom,
    `SolidCore.Refinement.Solar.AssembleCheckFast, `SolidCore.Refinement.Solar.AssembleCutCheckFast,
    `SolidCore.Refinement.Solar.AssembleCtxKnown, `SolidCore.Refinement.Solar.AssembleCtxKnownExample,
    `SolidCore.Refinement.Solar.AssembleCtxKnownWithin,
    `SolidCore.Refinement.Solar.AssembleCtxMem, `SolidCore.Refinement.Solar.AssembleCtxMemSim,
    `SolidCore.Refinement.Solar.AssembleCtxMemExample]

-- Runs that revert: no step of EthLib throws a revert and only REVERT ends a frame with it
-- (Solar/EthLibErr.lean), so a run with less gas that reverts follows the run with more
-- (Solar/EthLibErrLow.lean), and the loop checker's theorem relates revert data
-- (Solar/AssembleRevert.lean), and so does the checker with GAS and memory at any offset
-- (Solar/AssembleRevertCut.lean), each with an example and mutants (Solar/AssembleRevert*Example.lean).
lean_lib SolidCoreSolarRevert where
  roots := #[`SolidCore.Refinement.Solar.EthLibErr, `SolidCore.Refinement.Solar.EthLibErrLow,
    `SolidCore.Refinement.Solar.AssembleRevert, `SolidCore.Refinement.Solar.AssembleRevertExample,
    `SolidCore.Refinement.Solar.AssembleRevertCut, `SolidCore.Refinement.Solar.AssembleRevertCutExample,
    `SolidCore.Refinement.Solar.AssembleRevertCall]

-- CODECOPY, CALL with value and CREATE2 at the frame's own gas, from a run that succeeds, and what
-- they do in SolarTV (Solar/AssembleCodeCopy.lean, Solar/AssembleCallValue.lean,
-- Solar/AssembleCreate.lean).
lean_lib SolidCoreSolarCreate where
  roots := #[`SolidCore.Refinement.Solar.AssembleCodeCopy, `SolidCore.Refinement.Solar.AssembleCreate,
    `SolidCore.Refinement.Solar.AssembleCallValue, `SolidCore.Refinement.Solar.AssembleCreateBack,
    `SolidCore.Refinement.Solar.AssembleCallValueEffect, `SolidCore.Refinement.Solar.AssembleCallValueZero,
    `SolidCore.Refinement.Solar.AssembleCreateSeg, `SolidCore.Refinement.Solar.AssembleCallValueSeg,
    `SolidCore.Refinement.Solar.AssembleCallValueZeroSeg,
    `SolidCore.Refinement.Solar.AssembleCreateSegOracle, `SolidCore.Refinement.Solar.AssembleCreateExample,
    `SolidCore.Refinement.Solar.AssembleCreateCut,
    `SolidCore.Refinement.Solar.AssembleCreateRun, `SolidCore.Refinement.Solar.AssembleCreateCutQ,
    `SolidCore.Refinement.Solar.AssembleCreateSegF, `SolidCore.Refinement.Solar.AssembleCreateRunF]

/-! solar's translation validation (formerly solar's `solar-tv` Lean package, moved here so that
every Lean source of the certified translation lives in this repository; solar keeps only the
stage exporter and the drivers that generate Lean against a pinned commit of this repository).
These libraries keep Lean's default options (as their own package had), not the ones above. -/

/-- The option defaults of solar's former `solar_tv` package. -/
def solarTVOptions : Array LeanOption := #[
  ⟨`maxHeartbeats, (200000 : Nat)⟩,
  ⟨`backward.do.legacy, false⟩
]

/-- solar's word semantics and rewrite-rule lemmas (`EvmRules`), vendored from solar's
scripts/evm-rules/lean at the commit vendor/evm-rules/README.md names. -/
lean_lib EvmRules where
  srcDir := "vendor/evm-rules"
  globs := #[.andSubmodules `EvmRules]
  leanOptions := solarTVOptions

/-- MIR and EVM IR semantics, the stages and their refinement, assembly walk, cut points and
symbolic memory laws. -/
lean_lib SolarTV where
  srcDir := "tv"
  globs := #[.andSubmodules `SolarTV]
  leanOptions := solarTVOptions

/-- The symbolic-execution procedures and assembly items that the generated per-contract proofs
use, and w1's own stage proofs. Symbolic execution is heavy: fail on running out of memory rather
than exhaust the machine. -/
lean_lib W1Proofs where
  srcDir := "tv"
  globs := #[.andSubmodules `W1Proofs]
  leanOptions := solarTVOptions
  moreLeanArgs := #["-M", "3000"]

/-! Generated per-contract stages and proofs that the headline theorems import, as solar's
exporter and certify driver write them (Certified/<name>/gen and Certified/<name>/Proofs, module
names without a `Certified` prefix). Regenerate with solar's certify driver; see
Certified/README.md. -/

/-- w1's exported stages and their checks. -/
lean_lib W1 where
  srcDir := "Certified/w1"
  roots := #[`W1]
  globs := #[.andSubmodules `W1, .submodules `gen]
  leanOptions := solarTVOptions

lean_lib counter where
  srcDir := "Certified"
  roots := #[`counter.Proofs]
  globs := #[.submodules `counter]
  leanOptions := solarTVOptions
  moreLeanArgs := #["-M", "3000"]

lean_lib w4 where
  srcDir := "Certified"
  roots := #[`w4.Proofs]
  globs := #[.submodules `w4]
  leanOptions := solarTVOptions
  moreLeanArgs := #["-M", "3000"]

lean_lib masks where
  srcDir := "Certified"
  roots := #[`masks.Proofs]
  globs := #[.submodules `masks]
  leanOptions := solarTVOptions
  moreLeanArgs := #["-M", "3000"]

lean_lib bank where
  srcDir := "Certified"
  roots := #[`bank.Proofs]
  globs := #[.submodules `bank]
  leanOptions := solarTVOptions
  moreLeanArgs := #["-M", "3000"]

lean_lib c4 where
  srcDir := "Certified"
  roots := #[`c4.Proofs]
  globs := #[.submodules `c4]
  leanOptions := solarTVOptions
  moreLeanArgs := #["-M", "3000"]

lean_lib mulx where
  srcDir := "Certified"
  roots := #[`mulx.Proofs]
  globs := #[.submodules `mulx]
  leanOptions := solarTVOptions
  moreLeanArgs := #["-M", "3000"]

lean_lib events where
  srcDir := "Certified"
  roots := #[`events.Proofs]
  globs := #[.submodules `events]
  leanOptions := solarTVOptions
  moreLeanArgs := #["-M", "3000"]

lean_lib reader where
  srcDir := "Certified"
  roots := #[`reader.Proofs]
  globs := #[.submodules `reader]
  leanOptions := solarTVOptions
  moreLeanArgs := #["-M", "3000"]

/-- solar-verify's Token (Contracts/Token/VC's source): its exported stages and backend proofs. -/
lean_lib verify_token where
  srcDir := "Certified"
  roots := #[`verify_token.Proofs]
  globs := #[.submodules `verify_token]
  leanOptions := solarTVOptions
  -- Shape.lean peaks at 2.9 GB with LEAN_NUM_THREADS=2 (CI's setting), above a 3000 MB cap.
  moreLeanArgs := #["-M", "4500"]

-- solar-verify's spec language: its meaning over SolidCore's and EthLib's calls and observables,
-- ghost erasure, the trusted base as named hypotheses, and the specs solar-verify exports
-- (Verify/Spec, scripts/refinement/spec/check.sh).
lean_lib VerifySpec where
  roots := #[`Verify.Spec.Syntax, `Verify.Spec.Semantics, `Verify.Spec.Contract,
    `Verify.Spec.Ghost, `Verify.Spec.GhostFree, `Verify.Spec.TrustedBase,
    `Verify.Spec.TrustedBase.Hypotheses, `Verify.Spec.TrustedBase.Interface,
    `Verify.Spec.TreeMapNested, `Verify.Spec.HashScopeCheck, `Verify.Spec.HashScopeFinite,
    `Verify.Spec.TreeReturnCheck, `Verify.Spec.TreeSucceedsTry, `Verify.Spec.MulFactsCheck,
    `Verify.Spec.TreeArgs, `Verify.Spec.PackedFacts,
    `Verify.Spec.GhostStep]

-- The trusted base discharged for c4 and Counter on their checked-in source ASTs, and its axiom
-- audit. Separate from VerifySpec because the ASTs import the type checker.
lean_lib VerifySpecTrustedBase where
  roots := #[`Verify.Spec.TrustedBase.Instances, `Verify.Spec.TrustedBase.Axioms]

-- c4's exported spec (solar-verify --emit-lean-spec, scripts/refinement/spec/check.sh) proved of
-- SolidCore and of solar's bytecode, and the axiom audit. Needs the generated corpus
-- (scripts/refinement/gen.sh), so it is outside the default root.
lean_lib ContractsC4Spec where
  roots := #[`Contracts.C4.Spec.Export, `Contracts.C4.Spec.ExportWrong, `Contracts.C4.Spec.Bytecode,
    `Contracts.C4.Spec.Axioms]

-- solar-verify's verification conditions checked against SolidCore through the Loom generator
-- (Verify/VC.lean), the generic theorem from an erased function to its obligations
-- (Verify/VC/Obligations.lean) and its fuel uniformity (Verify/FuelStable.lean), outside the default
-- root: it builds on the generic source stage.
lean_lib VerifyVC where
  roots := #[`Verify.VC, `Verify.FuelStable, `Verify.Spec.Tree, `Verify.Spec.Hash, `Verify.Spec.TreeMap,
    `Verify.Spec.TreeIn, `Verify.Spec.TreeSplit]

-- solar-verify's transcripts of scripts/verify/{Counter,Token}.sol (scripts/verify/check.sh) bound
-- to their scripts, Token.burn and Token.transfer proved from the checked VCs, and the mutants.
lean_lib ContractsVC where
  roots := #[`Contracts.Counter.VC.Bind, `Contracts.Token.VC.Bind, `Contracts.Token.VC.Burn,
    `Contracts.Token.VC.Transfer, `Contracts.Token.VC.Mutants, `Contracts.Counter.VC.Inc, `Contracts.Counter.VC.Get,
    `Contracts.Counter.VC.Mutants, `Contracts.Counter.VC.Generic, `Contracts.Counter.VC.Discharged,
    `Contracts.Token.VC.Discharged, `Contracts.Token.VC.FromScript,
    `Contracts.Counter.VC.MilestoneDischarged, `Contracts.Counter.VC.ScriptEndToEnd]
  -- The exports, sources and mutants the roots import are under the same directories.
  globs := #[.submodules `Contracts.Counter.VC, .submodules `Contracts.Token.VC]

-- SolidCore's checked Uniswap V2 port: Contracts/UniswapV2/<contract>/{Source,Core}.lean, which
-- scripts/verify/uniswap_v2_gen.sh generates before the build (they are not committed: v2-core is
-- GPL-3.0), so run it first: scripts/verify/uniswap_v2_gen.sh && lake build ContractsUniswapV2.
-- Each Core is the kernel's type check and translation of its contract (contract_ok).
lean_lib ContractsUniswapV2 where
  roots := #[`Contracts.UniswapV2.ERC20.Core]
  -- The generated sources the roots import belong to this library too, or Lake looks for their
  -- object files elsewhere instead of building them.
  globs := #[.one `Contracts.UniswapV2.ERC20.Source, .one `Contracts.UniswapV2.ERC20.Core]

-- UniswapV2Factory's translation, createPair included, is checked in stages as the Pair's is (one
-- module each, each within 6 GB; checked in one declaration it peaks at the 6 GB cap), with the
-- CREATE2 address lemmas (Create2) and createPair's execution tests (Create2Run).
lean_lib ContractsUniswapV2Factory where
  roots := #[`Contracts.UniswapV2.Factory.Contract, `Contracts.UniswapV2.Factory.Create2,
    `Contracts.UniswapV2.Factory.Create2Run]
  globs := #[.submodules `Contracts.UniswapV2.Factory]

-- Inline assembly create2 (Stmt.assemblyCreate2): Contracts/Create2/Deployer.sol's translation
-- (scripts/verify/create2_sources.py) and its execution tests, with the view negative control,
-- and the create node of the source semantics (SolidCore/Refinement/Generic/CreateNode.lean).
lean_lib ContractsCreate2 where
  roots := #[`Contracts.Create2.Run, `SolidCore.Refinement.Generic.CreateNode]
  globs := #[.submodules `Contracts.Create2, .one `SolidCore.Refinement.Generic.CreateNode]

-- solar-verify's ERC20 specs connected to SolidCore's checked UniswapV2ERC20 (Meets: approve and
-- transfer meet their exported specs and the mutated spec is refused; SpecTree: the specs hold in
-- every world). scripts/verify/uniswap_v2_spec.sh generates Spec, SpecMut and Connect (derived from
-- the GPL-3.0 port, so not committed) after scripts/verify/uniswap_v2_gen.sh.
lean_lib ContractsUniswapV2ERC20Spec where
  roots := #[`Contracts.UniswapV2.ERC20.Meets, `Contracts.UniswapV2.ERC20.SpecTree]
  globs := #[.one `Contracts.UniswapV2.ERC20.Spec, .one `Contracts.UniswapV2.ERC20.SpecMut,
    .one `Contracts.UniswapV2.ERC20.Connect, .one `Contracts.UniswapV2.ERC20.SpecTreeKeccak,
    .one `Contracts.UniswapV2.ERC20.Meets, .one `Contracts.UniswapV2.ERC20.SpecTree]

-- UniswapV2ERC20's approve and transferFrom (Contracts/UniswapV2/ERC20/Nested): the generic source
-- stage's trees and check against solar's stage0, slot-level sequential posts, and key-level
-- corollaries under keccak256 separation scoped to each call's footprint
-- (Verify/Spec/HashScopeNested.lean). Generated first, not committed (GPL-3.0 port): stage0 by
-- scripts/verify/uniswap_v2_erc20_stages.sh (lib uv2_erc20), its mutants by
-- scripts/verify/uniswap_v2_stage0_mutants.py, then, after
-- lake build Contracts.UniswapV2.ERC20.Core Contracts.UniswapV2.ERC20.SpecTreeKeccak, the trees by
-- scripts/verify/uniswap_v2_trees.py. Every module is checked within 6 GB.
lean_lib ContractsUniswapV2ERC20Nested where
  roots := #[`Contracts.UniswapV2.ERC20.Nested.All]
  globs := #[.submodules `Contracts.UniswapV2.ERC20.Nested, .one `Verify.Spec.HashScopeNested]

-- UniswapV2ERC20.transfer's certified slice, E7 (docs/CERTIFICATION_TARGET.md): solar-verify's
-- transfer-slice.spec exported, its VC discharged over SolidCore's runs with no global hash premise,
-- the observable's postcondition, non-vacuity, the required concrete runs, the source mutants refused
-- by execution and the transfer of Meets to the bytes through Equiv (Contracts/UniswapV2/ERC20/Slice).
-- scripts/verify/uniswap_v2_transfer_slice.sh generates Slice/Gen (derived from the GPL-3.0 port, so
-- not committed) after scripts/verify/uniswap_v2_gen.sh.
lean_lib ContractsUniswapV2TransferSlice where
  roots := #[`Contracts.UniswapV2.ERC20.Slice.All]
  globs := #[.submodules `Contracts.UniswapV2.ERC20.Slice, .one `Contracts.UniswapV2.ERC20.SpecTreeKeccak]

-- The function specifications of the Uniswap V2 port (Contracts/UniswapV2/Specs,
-- docs/specs/UNISWAPV2_SPECS.md): statements only, every external function of UniswapV2ERC20,
-- UniswapV2Pair and UniswapV2Factory as a sequential model and a target postcondition with its
-- premises. Written from the port's behaviour, not generated from it, so committed and built with
-- no generated source: lake build ContractsUniswapV2Specs.
lean_lib ContractsUniswapV2Specs where
  roots := #[`Contracts.UniswapV2.Specs.All]
  globs := #[.submodules `Contracts.UniswapV2.Specs]

-- UniswapV2ERC20's exact runtime bytes against AssembleNoCall's call-free check (NoCall*: refused at
-- the counters NoCallAt lists; NoCallControl: the bytes with those instructions scrubbed pass; NoCallNeg:
-- scrubbing all but the STATICCALL fails). One kernel evaluation per module, each under 6 GB: build the
-- modules one at a time (each needs up to 5.8 GB). scripts/verify/uniswap_v2_runtime.sh writes
-- Runtime.lean from solar's output (derived from the GPL-3.0 port, so not committed) before the build.
lean_lib ContractsUniswapV2ERC20NoCall where
  roots := #[`Contracts.UniswapV2.ERC20.NoCallFa, `Contracts.UniswapV2.ERC20.NoCallDecode, `Contracts.UniswapV2.ERC20.NoCallOnly, `Contracts.UniswapV2.ERC20.NoCallAt, `Contracts.UniswapV2.ERC20.NoCallControl, `Contracts.UniswapV2.ERC20.NoCallNeg]
  globs := #[.one `Contracts.UniswapV2.ERC20.Runtime, .one `Contracts.UniswapV2.ERC20.NoCall, .one `Contracts.UniswapV2.ERC20.NoCallFa, .one `Contracts.UniswapV2.ERC20.NoCallDecode, .one `Contracts.UniswapV2.ERC20.NoCallOnly, .one `Contracts.UniswapV2.ERC20.NoCallAt, .one `Contracts.UniswapV2.ERC20.NoCallControl, .one `Contracts.UniswapV2.ERC20.NoCallNeg]

-- UniswapV2Pair's translation is checked in stages, one module each, each within 6 GB:
-- Pair/Contract.lean composes contract_ok from Check, Ctx, Clones, one Fn module per run of
-- functions (mint and swap in three each: Fn/<fn>_pre, Fn/<fn>_lower, Fn/<fn>), Groups and Asm.
-- Not in CI yet: 22 modules, the largest (swap's lowering) at 5.98 GB under -M 6000.
lean_lib ContractsUniswapV2Pair where
  roots := #[`Contracts.UniswapV2.Pair.Contract]
  globs := #[.submodules `Contracts.UniswapV2.Pair]

-- Loom's axiom audit and the check that the certified Loom path stays off Loom's unported
-- layers (Verify/LoomAxioms.lean, Verify/LoomImports.lean).
lean_lib VerifyLoom where
  roots := #[`Verify.LoomAxioms, `Verify.LoomImports]

-- Counter end to end: its source triple carried through the refinement to solar's bytecode
-- (Verify.Final) and solar-verify's verdict as named hypotheses; the headline
-- (Contracts/Counter/Headline.lean) discharges the verdict for solar-verify's exported spec of
-- scripts/verify/CounterMilestone.sol and states it of solar's bytecode.
lean_lib ContractsCounter where
  roots := #[`Contracts.Counter.Final, `Contracts.Counter.Verdict, `Contracts.Counter.EndToEnd,
    `Contracts.Counter.Headline, `Contracts.Counter.SpecTree, `Contracts.Counter.Exports]
  -- The roots themselves (explicit globs replace the default of one glob per root), and the
  -- spec exports, deploy proof and source binding they import.
  globs := #[.one `Contracts.Counter.Final, .one `Contracts.Counter.Verdict,
    .one `Contracts.Counter.EndToEnd, .one `Contracts.Counter.Headline,
    .one `Contracts.Counter.Verify, .one `Contracts.Counter.Deploy,
    .one `Contracts.Counter.SpecTree, .one `Contracts.Counter.Exports, .one `SolidCore.Refinement.Deploy,
    .submodules `Contracts.Counter.Spec]

-- The published shape of a certificate (Verify/Shapes.lean: equivalence, termination, spec and
-- resources, apart), the forward assembly stage from a gas bound on (AssembleGas, and
-- AssembleGasLoop for code with loops) and Counter's
-- instance: its bytecode run by the checker with GAS
-- (Contracts/Counter/Execution.lean), the statement's inputs (ShapeSpec), the proof (Shape) and the
-- negative controls (ShapeNeg). Certified/counter/Final.lean, which solar's certify driver writes,
-- states the published theorem over them. Verify/ShapeCtx.lean: the same shape, without resources,
-- through the context checker (AssembleCtxCall).
lean_lib ContractsShapes where
  roots := #[`Verify.Shapes, `Verify.ShapeGeneric, `SolidCore.Refinement.Solar.AssembleGas,
    `SolidCore.Refinement.Solar.AssembleGasLoop, `Contracts.Counter.Execution, `Contracts.Counter.ShapeSpec,
    `Contracts.Counter.Shape, `Contracts.Counter.ShapeNeg, `Verify.ShapeBundle,
    `Contracts.Counter.ShapeExport, `Verify.ShapeCtx, `Verify.ShapeCtxGas, `Verify.ShapeKnown,
    `SolidCore.Refinement.Solar.AssembleKnown, `Verify.ShapeCleanHigh,
    `Verify.ShapeCleanHighLibrary]
  globs := #[.one `Verify.Shapes, .one `Verify.ShapeGeneric, .one `SolidCore.Refinement.Solar.AssembleGas,
    .one `SolidCore.Refinement.Solar.AssembleGasLoop,
    .one `Contracts.Counter.Execution, .one `Contracts.Counter.ShapeSpec,
    .one `Contracts.Counter.Shape, .one `Contracts.Counter.ShapeNeg, .one `Verify.ShapeBundle,
    .one `Contracts.Counter.ShapeExport, .one `Verify.ShapeCtx, .one `Verify.ShapeCtxGas,
    .one `Verify.ShapeKnown, .one `SolidCore.Refinement.Solar.AssembleKnown,
    .one `Verify.ShapeCleanHigh, .one `Verify.ShapeCleanHighLibrary]

-- solar-verify's Token end to end: the generic source stage from SolidCore's checked Token to
-- Certified/verify_token's stage0, the assembly stage of its evm12, and solar-verify's Token
-- triples carried to solar's bytecode.
lean_lib ContractsToken where
  roots := #[`Contracts.Token.Lowering, `Contracts.Token.Assembly, `Contracts.Token.Discharge,
    `Contracts.Token.EndToEnd, `Contracts.Token.Exports, `Contracts.Token.LoweringIn,
    `Contracts.Token.TransferMeets, `Contracts.Token.SpecTree, `Contracts.Token.WorldSpec,
    `Contracts.Token.HashScope]
  globs := #[.one `Contracts.Token.Lowering, .one `Contracts.Token.LoweringIn, .one `Contracts.Token.WorldSpec, .one `Contracts.Token.Assembly,
    .one `Contracts.Token.Discharge, .one `Contracts.Token.EndToEnd,
    .one `Contracts.Token.Exports, .one `Contracts.Token.TransferMeets, .one `Contracts.Token.SpecTree,
    .one `Contracts.Token.HashScope,
    .submodules `Contracts.Token.Spec]

/-! solar-verify's verification conditions and their kernel-checked discharge (formerly solar's
crates/verify/lean). An exported VC module imports `Verify.Obligation`; `Verify.Discharge` holds the
certificate checkers a VC is accepted by (Verify/Discharge/README.md). Lean's default options, as
solar's `solar_verify` package had. -/
lean_lib VerifyDischarge where
  roots := #[`Verify.Obligation, `Verify.Discharge]
  leanOptions := #[⟨`maxHeartbeats, (200000 : Nat)⟩, ⟨`backward.do.legacy, false⟩]

-- ArrayMax and Vault: solar-verify's exported VCs of their specs (Contracts/{ArrayMax,Vault}/Vc),
-- every required obligation proved in the kernel (Proofs/), Vault's vacuous obligations shown
-- vacuous (Contracts/Vault/Proofs/Vacuous.lean), and the axiom audits.
lean_lib ContractsArrayMaxVault where
  roots := #[`Contracts.ArrayMax.Audit, `Contracts.Vault.Audit]
  globs := #[.submodules `Contracts.ArrayMax, .submodules `Contracts.Vault]
  leanOptions := #[⟨`maxHeartbeats, (200000 : Nat)⟩, ⟨`backward.do.legacy, false⟩]

-- verify_counter: the stages of solar's crates/verify/examples/Counter.sol (the counter with
-- bump's loop) that solar-tv/milestone/verify_counter exports; for now its first lowered MIR.
lean_lib verify_counter where
  srcDir := "Certified"
  roots := #[`verify_counter.Proofs]
  globs := #[.submodules `verify_counter]
  leanOptions := solarTVOptions
  moreLeanArgs := #["-M", "3000"]

-- solar-verify's spec of that Counter (Contracts/Counter/Verify.lean) on solar's first lowered
-- MIR, every function and every call, bump's loop through cut points (Bump.lean), and carried
-- along any backend proved back to it (Holds.lean).
lean_lib ContractsVerifyCounter where
  roots := #[`Contracts.VerifyCounter.Holds]
  globs := #[.submodules `Contracts.VerifyCounter]
  leanOptions := solarTVOptions
  -- Source's unit checks run in the interpreter and need more than 3000 MB when built cold.
  moreLeanArgs := #["-M", "6000"]

-- Math.sqrt's Newton loop inside CallSqrt's internal call: its generated ranking certificate
-- (Contracts/CallSqrt/Inferred.lean), sqrt's total contract under any caller, every call ending on
-- the first lowered MIR and the final EVM IR, and the exact bytecode (Final.lean).
lean_lib ContractsCallSqrt where
  roots := #[`Contracts.CallSqrt.Final]
  globs := #[.submodules `Contracts.CallSqrt]
  leanOptions := solarTVOptions
  moreLeanArgs := #["-M", "3000"]

-- callsqrt: the stages of Certified/callsqrt/callsqrt.sol's CallSqrt and their kernel proofs, which
-- solar's scripts/certify writes.
lean_lib «callsqrt» where
  srcDir := "Certified"
  roots := #[`callsqrt.Proofs]
  globs := #[.submodules `callsqrt]

-- Non-vacuity of the source semantics under a call oracle (SolidCore/Refinement/SourceOracle.lean):
-- one contract per external-call family of a constant-product pair (Contracts/CallFamilies/Calls.sol),
-- each function kernel-evaluated to a normal return in an open world and to no normal return in the
-- closed world of Source.run. The kernel_rfl selector table needs more than 3000 MB.
lean_lib ContractsCallFamilies where
  roots := #[`Contracts.CallFamilies.NonVacuity]
  globs := #[.submodules `Contracts.CallFamilies]
  moreLeanArgs := #["-M", "6000"]

-- Reader (Certified/reader/reader.sol): SolidCore's checked contract from its solc AST and its source
-- stage in every open world that fits, the source side of reader.Open.Final.
lean_lib ContractsReader where
  roots := #[`Contracts.Reader.Stage]
  globs := #[.submodules `Contracts.Reader]
  moreLeanArgs := #["-M", "6000"]

-- arraymax: the stages of Certified/arraymax/arraymax.sol's ArrayMaxEntry, which solar's
-- scripts/certify writes, and the kernel proofs of its EVM IR stages (evm1 to evm15). The MIR stages
-- (Runs.Mir1-3, Runs.Sched) and the composition (Proofs.Stages) do not check yet: the first fails
-- sym_seg on the ABI decoder's checks; they are left out of the library until they do.
lean_lib «arraymax» where
  srcDir := "Certified"
  roots := #[`arraymax.Proofs.Runs.Evm1, `arraymax.Proofs.Runs.Evm2, `arraymax.Proofs.Runs.Evm3, `arraymax.Proofs.Runs.Evm4, `arraymax.Proofs.Runs.Evm5, `arraymax.Proofs.Runs.Evm6, `arraymax.Proofs.Runs.Evm7, `arraymax.Proofs.Runs.Evm8, `arraymax.Proofs.Runs.Evm9, `arraymax.Proofs.Runs.Evm10, `arraymax.Proofs.Runs.Evm11, `arraymax.Proofs.Runs.Evm12, `arraymax.Proofs.Runs.Evm13, `arraymax.Proofs.Runs.Evm14, `arraymax.Proofs.Runs.Evm15]
  globs := #[.submodules `arraymax.gen]

-- UniswapV2Pair's published statement of swap, skim and sync (Contracts/UniswapV2/PairSpec): the
-- statement over an open world (Verify/ShapeOpen.lean), the stage theorems it composes as named
-- Props, the composition wrapper and the negative controls. scripts/verify/uniswap_v2_pair_spec.sh
-- generates its inputs (Spec, SpecWrongK, Bytecode, Runtime; derived from the GPL-3.0 port, so not
-- committed) after scripts/verify/uniswap_v2_gen.sh.
lean_lib ContractsUniswapV2PairSpec where
  roots := #[`Contracts.UniswapV2.PairSpec.Published, `Contracts.UniswapV2.PairSpec.Negative, `Contracts.UniswapV2.PairSpec.Axioms]
  globs := #[.submodules `Contracts.UniswapV2.PairSpec]

-- uv2_erc20: UniswapV2ERC20's exported stages (Certified/uv2_erc20/gen, solar -Zemit-lean-stages of the
-- port, with the stage0 mutants of uniswap_v2_erc20_mutants.py; scripts/verify/uniswap_v2_erc20_stages.sh,
-- after scripts/verify/uniswap_v2_gen.sh), the certificate of the checker with contexts and gas
-- (CtxGas.lean, scripts/verify/uniswap_v2_gas.sh with solar's tools/certify/gen_ctxgas.py) and the
-- transfer slice's gas bound (Gas.lean, GasGuard.lean), and the backend stages' proofs for transfer's
-- calls (ProofsT/) with the bytes certificates (Ctx.lean, CtxNeg.lean), all written by
-- scripts/verify/uniswap_v2_stages.sh. The generated files come from the GPL-3.0 v2-core port, so
-- none is committed. Every module is checked within 6 GB.
lean_lib «uv2_erc20» where
  srcDir := "Certified"
  roots := #[`uv2_erc20.Gas, `uv2_erc20.AnyCaller, `uv2_erc20.gen.UniswapV2ERC20.Stage0, `uv2_erc20.ProofsT.Stages,
    `uv2_erc20.ProofsT.Assembly, `uv2_erc20.Ctx, `uv2_erc20.CtxNeg]
  globs := #[.submodules `uv2_erc20]
  leanOptions := solarTVOptions

-- E3 of docs/CERTIFICATION_TARGET.md's first slice: the generic source stage of UniswapV2ERC20.transfer
-- against the exported stage0 (Contracts/UniswapV2/ERC20/SourceMir.lean) and its refused mutants.
lean_lib ContractsUniswapV2ERC20SourceMir where
  roots := #[`Contracts.UniswapV2.ERC20.SourceMir, `Contracts.UniswapV2.ERC20.SourceMirNeg,
    `Contracts.UniswapV2.ERC20.SourceMirFrom, `Contracts.UniswapV2.ERC20.SourceMirFromNeg, `Contracts.UniswapV2.ERC20.SourceMirPinned]
  globs := #[.one `Contracts.UniswapV2.ERC20.SourceMirDefs, .one `Contracts.UniswapV2.ERC20.SourceMirCheck,
    .one `Contracts.UniswapV2.ERC20.SourceMirDeploy, .one `Contracts.UniswapV2.ERC20.SourceMir,
    .one `Contracts.UniswapV2.ERC20.SourceMirNeg,
    .one `Contracts.UniswapV2.ERC20.SourceMirFromDefs, .one `Contracts.UniswapV2.ERC20.SourceMirFromCheck,
    .one `Contracts.UniswapV2.ERC20.SourceMirFrom, .one `Contracts.UniswapV2.ERC20.SourceMirFromNeg,
    .one `Contracts.UniswapV2.ERC20.SourceMirPinned]

-- event_words: the stages of Certified/event_words/event_words.sol's EventWords and their kernel proofs, which
-- solar's scripts/certify writes.
lean_lib «event_words» where
  srcDir := "Certified"
  roots := #[`event_words.Proofs]
  globs := #[.submodules `event_words]

-- abi_hash: the stages of Certified/abi_hash/abi_hash.sol's AbiHash and their kernel proofs, which
-- solar's scripts/certify writes.
lean_lib «abi_hash» where
  srcDir := "Certified"
  roots := #[`abi_hash.Proofs]
  globs := #[.submodules `abi_hash]

-- UniswapV2ERC20.transfer certified at the caller 0x2000 (Contracts/UniswapV2/ERC20/Certified): E3, E4,
-- E5 + E8 and E7 composed into one Shapes.Certified statement, with the two self-transfer cases on the
-- exact bytes. Needs the generated modules of uv2_erc20, ContractsUniswapV2ERC20SourceMir and
-- ContractsUniswapV2TransferSlice (scripts/verify/uniswap_v2_stages.sh, uniswap_v2_transfer_slice.sh).
lean_lib ContractsUniswapV2ERC20Certified where
  roots := #[`Contracts.UniswapV2.ERC20.Certified.Transfer, `Contracts.UniswapV2.ERC20.Certified.TransferFrom,
    `Contracts.UniswapV2.ERC20.Certified.TransferExpected]

-- UniswapV2Pair's backend stages on the calls of one external function, from solar's first lowered
-- MIR to the final EVM IR, and the decoding of the exact runtime bytecode (not its execution).
-- scripts/verify/uniswap_v2_pair_stages.sh generates Certified/uv2_*/ from the GPL-3.0 port (not
-- committed) and builds them one module at a time; uv2_gr is getReserves(). Its peak is 2.5 GB.
lean_lib «uv2_gr» where
  srcDir := "Certified"
  roots := #[`uv2_gr.Proofs.Stages, `uv2_gr.Proofs.Assembly]
  globs := #[.submodules `uv2_gr]
  leanOptions := solarTVOptions

-- Negative controls of uv2_gr that the same script writes (scripts/verify/uniswap_v2_pair_mutants.py):
-- getReserves' timestamp mask altered in mir1 and evm26 (uv2_grneg), and in the bytecode's PUSH4
-- (uv2_grnegb). Each mutated proof must fail with a mismatch; never part of a passing build.
lean_lib «uv2_grneg» where
  srcDir := "Certified"
  roots := #[`uv2_grneg.Proofs.Stages]
  globs := #[.submodules `uv2_grneg]
  leanOptions := solarTVOptions

lean_lib «uv2_grnegb» where
  srcDir := "Certified"
  roots := #[`uv2_grnegb.Proofs.Assembly]
  globs := #[.submodules `uv2_grnegb]
  leanOptions := solarTVOptions

-- uv2_sy: the same stages on sync()'s calls (scripts/verify/uniswap_v2_pair_stages.sh uv2_gr=getReserves()
-- uv2_sy=sync()), over uv2_gr's generated stages.
lean_lib «uv2_sy» where
  srcDir := "Certified"
  roots := #[`uv2_sy.Proofs.Stages]
  globs := #[.submodules `uv2_sy]
  leanOptions := solarTVOptions

-- The one expected theorem of a certified contract (Verify/Generic: Expected, the certificate a
-- contract's proof supplies, the specification from discharged VCs) and Counter restated as its
-- instance. docs/GENERIC_INTERFACE.md, docs/SUPPORTED_ENVELOPE.md.
lean_lib VerifyGeneric where
  roots := #[`Verify.Generic.Expected, `Verify.Generic.Certificate, `Verify.Generic.Compose, `Verify.Generic.VC,
    `Verify.Generic.Instances.Counter, `Verify.Generic.ExpectedArgs]
  globs := #[.one `Verify.Generic.Expected, .one `Verify.Generic.Certificate, .one `Verify.Generic.Compose, .one `Verify.Generic.VC,
    .one `Verify.Generic.Instances.Counter, .one `Verify.Generic.ExpectedArgs]


-- UniswapV2ERC20.transfer restated as an instance of the generic expected theorem. Needs the
-- generated modules of ContractsUniswapV2ERC20Certified (scripts/verify/uniswap_v2_stages.sh,
-- uniswap_v2_transfer_slice.sh).
lean_lib VerifyGenericTransfer where
  roots := #[`Verify.Generic.Instances.Transfer]

-- flag_4ce5cf9a: the stages of Certified/flag_4ce5cf9a/flag_4ce5cf9a.sol's Flag and their kernel proofs, which
-- solar's scripts/certify writes.
lean_lib «flag_4ce5cf9a» where
  srcDir := "Certified"
  roots := #[`flag_4ce5cf9a.Proofs]
  globs := #[.submodules `flag_4ce5cf9a]

-- The G0 and word-language readers of a source file's bytes, the
-- G0 bridge to the generic expected theorem, and its tests.
lean_lib VerifySourceText where
  roots := #[`Verify.SourceText.Grammar, `Verify.SourceText.Members, `Verify.SourceText.Bridge,
    `Verify.SourceText.Tests, `Verify.SourceText.TestRuns]

-- Flag (rc2-acc5-flag) through G0. Needs the record's generated flag_4ce5cf9a modules.
lean_lib VerifySourceTextFlag where
  roots := #[`Verify.SourceText.Instances.Flag]

-- Verify.Spec.TreeFrom: a function's spec of SolidCore's run from every caller, from its
-- symbolic-caller tree (holdsFn_of_tree_from_zero, holdsFn_of_tree_from).
lean_lib VerifySpecTreeFrom where
  roots := #[`Verify.Spec.TreeFrom]

-- UniswapV2ERC20.transfer from every caller over this run's bytes (solar tools/certify/erc20_any).
lean_lib «erc20_any» where
  srcDir := "Certified"
  roots := #[`erc20_any.Statement, `erc20_any.Proof, `erc20_any.Final]
  globs := #[.submodules `erc20_any]

-- The loop-source and runtime proof cones, which no library above reaches: the loop link from
-- SolidCore to solar's first lowered MIR and its Counter instance (Verify/LoopSource), runtime
-- partial correctness from every caller (Verify/Partial), the all-value statements
-- (Verify/AllValue), the constructor and value stages (SolidCore/Refinement/Generic/CtorAll.lean,
-- StageFromValue.lean), the symbolic lifecycle and constructors (Verify/Lifecycle/Symbolic.lean,
-- Verify/Lifecycle/Deploy/CtorsAll.lean) and the VC certificate (Verify/VC/Cert.lean). The globs
-- take every file under these directories, so a new module there is built too. The roots are the
-- cone's leaves. The *Challenge modules are statement files closed with `sorry` that nothing
-- imports (audits restate them with `example`): they build with warnings, and no root or
-- audited theorem rests on them. The options are the package's, as for `Verify` and
-- `SolidCore`, which own these modules when another library imports them.
lean_lib VerifyLoopSource where
  roots := #[`Verify.LoopSource.Equiv.Checked, `Verify.LoopSource.Equiv.Counter.Check,
    `Verify.LoopSource.Equiv.Counter.Neg, `Verify.LoopSource.Equiv.Counter.Proofs,
    `Verify.LoopSource.Equiv.Counter.gen.Counter.Manifest, `Verify.LoopSource.Equiv.CounterAllAudit,
    `Verify.LoopSource.Equiv.CounterClosedCtx, `Verify.LoopSource.Equiv.CounterCreated,
    `Verify.LoopSource.Equiv.CounterExact, `Verify.LoopSource.Equiv.EraseLoopCounterShape,
    `Verify.LoopSource.Equiv.EraseLoopResources, `Verify.LoopSource.MirLink.Check,
    `Verify.LoopSource.RC.HeadlineCheck, `Verify.Partial.CounterVariant,
    `Verify.AllValue.CounterValue, `Verify.AllValue.CounterValueBytes,
    `Verify.Lifecycle.Deploy.CtorsAll, `Verify.VC.Cert,
    -- `while` loops through an invariant: the source join, its published theorem and generator.
    `Verify.LoopSource.Invariant.Join, `Verify.LoopSource.Invariant.Final,
    `Verify.LoopSource.Invariant.GenWhile, `Verify.LoopSource.Invariant.HornStage,
    `Verify.LoopSource.Invariant.Control]
  globs := #[.submodules `Verify.LoopSource, .submodules `Verify.Partial, .submodules `Verify.AllValue,
    .one `SolidCore.Refinement.Generic.CtorAll, .one `SolidCore.Refinement.Generic.StageFromValue,
    .one `Verify.Lifecycle.Symbolic, .one `Verify.Lifecycle.Deploy.CtorsAll, .one `Verify.VC.Cert,
    -- constructors that read storage, log and revert (SLOAD, LOGn and REVERT on the creation frame)
    .one `Verify.Lifecycle.Deploy.OwnableCtor,
    -- Built on the cone: the spec tree through loops (Verify/Spec/TreeLoop*.lean) and the
    -- caller and value contexts (Verify/Phase2).
    .one `Verify.Spec.TreeLoop, .one `Verify.Spec.TreeLoopCheck, .one `Verify.Spec.TreeLoopCounter,
    .one `Verify.Spec.TreeLoopFrame, .submodules `Verify.Phase2,
    -- Fixed-fuel gas from the compiled IR's measured loop costs and its generated instances
    -- (Verify/Gas/FixedFuel/Measured.lean, Gen/), and the constructor's argument words
    -- (Verify/Generic/CtorWords.lean; with counted loops, CtorLoop.lean).
    .one `Verify.Gas.FixedFuel.Measured, .one `Verify.Gas.FixedFuel.MeasuredDec, .submodules `Verify.Gas.FixedFuel.Gen,
    .one `Verify.Generic.CtorWords, .one `Verify.Generic.CtorLoop,
    -- Recursion's cut points and invariant discovery (Verify/Phase3), and the assembly checker's
    -- entry heights from the run at a recursive function's cut points.
    .submodules `Verify.Phase3, .one `SolidCore.Refinement.Solar.AssembleRec]

-- Counter's loop contract, the published statement over the run's own bytes and its proof through
-- the eraseLoop route (solar tools/certify; Certified/counter_loop).
lean_lib «counter_loop» where
  srcDir := "Certified"
  roots := #[`counter_loop.Statement, `counter_loop.Final]
  globs := #[.submodules `counter_loop]

/-- The simplification oracle's allow-list corollaries (OracleAccepted/*.lean, for the oracle's
ACCEPTED.md): each base statement a simplification changed or removed, restated verbatim and
proved from its replacement. Nothing imports them. -/
lean_lib OracleAccepted where
  roots := #[`OracleAccepted.Bump, `OracleAccepted.VCCounter, `OracleAccepted.VCToken,
    `OracleAccepted.Assemble]

/-- The certification library that solar's certify driver runs in place of generated proof text:
WP refinement over SolarTV's layers (`Certify/WP`), the interchange documents (`Certify/Schema`),
the `#certify` command, the rule set verification conditions close with (`Certify/Rules`), and
the kernel replay and axiom audit of a published theorem (`Certify/Audit`). See
Certify/README.md. -/
lean_lib Certify where
  globs := #[.andSubmodules `Certify]

/-- `lake exe certify <command>`: the commands the certify driver runs on built modules
(Certify/README.md). -/
lean_exe certify where
  root := `Certify.Main
  supportInterpreter := true

/-- The tests of certify's audit commands (tests/certify/CertifyTest.lean): `lake exe certifyTest`.
They compile fixture modules with the toolchain's lean and run each command as certify runs it. -/
lean_exe certifyTest where
  root := `CertifyTest
  srcDir := "tests/certify"
  supportInterpreter := true

/-- C3 (external CALLs, slice 1): the trace route's statement, the StrategyVault instance, its
witness and the erasure tests. -/
lean_lib C3Trace where
  roots := #[`Verify.ShapeTrace, `Certified.c3_trace.Open, `Certified.c3_trace.Witness.Vault,
    `SolidCore.Refinement.Generic.TraceEraseWidenTest, `SolidCore.Refinement.Solar.AssembleTraceCallee,
    `Certified.c3_keeper.Source.Open]
  globs := #[.submodules `Certified.c3_trace, .submodules `Certified.c3_keeper,
    .one `Verify.ShapeTrace, .one `SolidCore.Refinement.Generic.TraceEraseWidenTest,
    .one `SolidCore.Refinement.Solar.AssembleTraceCallee]

/-- Opt-in reference compiler and byte-pair checker for explicit source
profiles. Separate from the release checker in Certify. -/
lean_lib VerifiedCompiler where
  globs := #[.andSubmodules `VerifiedCompiler]
  moreLeanArgs := #["-s65536"]
  leanOptions := #[⟨`maxHeartbeats, 8000000⟩]
