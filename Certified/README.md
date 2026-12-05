# Certified: generated per-contract stages and proofs

Each contract directory is one contract that solar's certify driver exported and proved, laid out
as the driver writes it: `<name>/<name>.sol` (the source), `options` (the compiler options),
`bytecode.hex`, `gen/<Contract>/*.lean` (the exported stages, modules `<name>.gen.<Contract>.*`)
and `Proofs.lean`, `Proofs/**` (the backend proofs, modules `<name>.Proofs.*`). Depending on the
run, a directory also holds `record.json` (the run's record) and the published theorem's
`shape.json`, `Shape.lean`, `Statement.lean` and `Final.lean`. `w1/` also holds the `W1`
checks of w1's stages. `lakefile.lean` declares one `lean_lib` per contract directory, with
`srcDir` `Certified` (w1's is `Certified/w1`), so module names carry no `Certified` prefix, as
the solidity-lean refinement proofs import them.

`uv2_erc20/` holds UniswapV2ERC20's options and its gas and any-caller proof scripts. Its stages
and certificates are generated from the GPL-3.0 v2-core port by `scripts/verify/uniswap_v2_*.sh`
and are not committed (`.gitignore`). `record/` holds archived driver records, not libraries.

Regenerate a contract with solar's certify driver against this commit (solar's
`tools/certify/solidity-lean.rev` names it); it rewrites the directory in place. Do not hand-edit
the generated files.
