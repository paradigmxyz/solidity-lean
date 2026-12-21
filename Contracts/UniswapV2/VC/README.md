# Uniswap V2: solar-verify's verification conditions in the kernel

v2-core is GPL-3.0, so this directory keeps no port, export or proof of it: `discharge.sh` writes
them under an output directory at build time from solar's `solar-tv/uniswap-v2/port.py` (at the
commit in `scripts/verify/uniswap-v2/solar-rev`) and `crates/verify/uniswap-v2/` (specs and
`apply_specs.py`), and runs [Verify/Discharge/discharge.sh](../../../Verify/Discharge/discharge.sh)
on each contract's export:

```text
Contracts/UniswapV2/VC/discharge.sh SOLAR_ROOT SOLAR_VERIFY OUT [Math|Factory|ERC20|Pair...]
```

Each export is `solar-verify --emit-lean` (manifest version 2) of the spec-applied port. Every
required obligation is accepted only by a kernel-checked proof of `<ob>.Valid` whose axioms are
`propext`, `Classical.choice` and `Quot.sound`: cvc5's refutation rebuilt by lean-smt
(`vc_smt`) first, then `vc_valid`. `OUT/vcs/<C>/discharge/results.tsv` has one row per obligation
and backend with its axioms, `summary.tsv` the verdict per obligation and the vacuity column
(`yes`: the kernel also proves the obligation with goal `false`, so its path is unreachable).
Math.sqrt's loop invariants are solar-verify's inferred ones, re-proved here like any obligation.

Two leaves of `vc_valid` exist for these exports (Verify/Discharge/Leaf.lean): `omega` after
reading SMT-LIB's `div` and `mod` as `/` and `%` (Math's `y / 2`), and `omega` with the facts of
Verify/Discharge/Nonlinear.lean: square bounds, division bounds and the two Newton-step facts of
the integer square root, `y < ((y / x + x) / 2 + 1)²` for `1 ≤ x` (the arithmetic-geometric
mean step, `newton_lt`) and `x ≤ (y / x + x) / 2 → x * x ≤ y` (`newton_le`), each a theorem.
Verify/Discharge/IteApply.lean makes a store into a nested mapping (an ERC20 allowance)
readable by both backends.

`vc_valid` tries `vc_lite` (Verify/Discharge/Lite.lean) before its search: after `vc_valid_prep`
it substitutes the equations that define the obligation's symbols, reads SMT-LIB's Boolean
connectives and `div`/`mod` as Lean's, adds Nonlinear.lean's facts (among them `div_cmp`, which
compares `y / x` with `2`, `x`, `x + 1`, `x + 2` and `x + 3` over the atom `x * x`) and calls
`omega`; failing that, it first settles the remaining `if`s from the hypotheses (`simp_all`). It
fails at once where it does not apply, leaving the goal to the search. Quantifiers over two to
four integers are evaluated as Lean binders (`eval_forall_int2` to `eval_forall_int4`,
Verify/Discharge/Valid.lean). These proofs are of solar-verify's exported obligations only; tying
them to the source semantics and the bytecode is the spec connection's work (Verify/Spec).
