# Harvester: inputs of the second C3 slice-1 target

- c3_keeper.sol: the contract (a Yearn-style keeper around one constant IStrategy): `harvestStrategy()` and
  `tendStrategy()` each make one zero-value CALL with no argument words (`IStrategy.harvest()`,
  `IStrategy.tend()`), `harvestAndTend()` both on one path; four getters make none. No constructor.
- regen.sh: from a solar checkout (`SOLAR_DIR`, built at the commit `gen/Harvester/Manifest.lean` names;
  debug build, -Ogas --evm-version osaka), solar exports the stages (namespace
  SolarTV.Export.c3_keeper.Harvester), certify.py --cut --heartbeats 8000000 writes the backend proofs
  (namespace SolarTV.Milestone.C3Keeper; stages stage0, sched, evm1..evm5: the final EVM IR is evm5),
  cf_cert.py infers the checkCF certificate, and the Lean files are copied to
  Certified/c3_keeper/{gen/Harvester,Proofs}. The bytecode with and without -Zemit-lean-stages is the same
  (478 bytes).
- gen_ast.sh: Source/Ast.lean from solc 0.8.35's AST (scripts/solc_ast_to_lean_source.py; `SOLC` names
  the solc binary).

The strategy is a constant and the source declares its locals first (`uint256 p; p = STRATEGY.harvest();`):
the forms the trace erasure (Generic/TraceErase.lean) was first checked on. Solar's EVM IR and bytecode are
the same for `uint256 p = STRATEGY.harvest();`; only stage0's value numbering differs. `IStrategy(msg.sender).f()` has no MIR trace tree
(`symTreeT .off` is none), and a call whose result is discarded (`s.tend();`) is refused by the type
checker.

Build the Lean side with `lake build C3Trace`.
