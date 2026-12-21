# StrategyVault: inputs of the C3 slice-1 target

- c3_trace.sol: the contract (Yearn-style vault around one IStrategy in storage).
- regen.sh: the whole pipeline again, from a solar checkout (`SOLAR_DIR`, built at the commit
  `gen/StrategyVault/Manifest.lean` names; debug build, -Ogas --evm-version osaka). solar exports the
  stages (namespace SolarTV.Export.c3_trace.StrategyVault), certify.py --cut writes the backend proofs
  (modules Certified.c3_trace.*; they prove c3_trace_certified_back, the backend premise
  trace_source_bytes takes), cf_cert.py infers the checkCF certificate, and the Lean files are copied to
  Certified/c3_trace/{gen/StrategyVault,Proofs}, overwriting them. The bytecode with and without
  -Zemit-lean-stages is the same.
- cf_cert.py: the checkCF certificate inference (asm_cert.py's, plus CALL/RETURNDATASIZE/RETURNDATACOPY).
  Untrusted: the kernel's evaluation of checkCF re-derives every claim.

Build the Lean side with `lake build C3Trace`.
