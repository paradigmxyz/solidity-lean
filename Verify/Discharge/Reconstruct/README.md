# Reconstructing cvc5 proofs of exported VCs

This package proves the obligations `solar-verify --emit-lean` exports from cvc5's proofs,
reconstructed in Lean by [lean-smt](https://github.com/ufmg-smite/lean-smt) at 6b26285 (with
lean-cvc5 d19a134, Lean v4.35.0; see lake-manifest.json). It is a package of its own so that
building solidity-lean fetches no solver: it compiles Verify/Obligation and Verify/Discharge from
this repository's sources (`srcDir := "../../.."`) beside its tactic, and
Verify/Discharge/discharge.sh runs every backend, `vc_smt` and `vc_valid`, against this one build.

```bash
(cd Verify/Discharge/Reconstruct && lake build -KleanMemory=3000)   # fetches lean-smt, lean-auto, lean-cvc5
DISCHARGE_LOCK=Verify/Discharge/frozen/v2/Counter.sha256 DISCHARGE_SOURCE_ROOT=<solar at 7f4e94e> \
  Verify/Discharge/discharge.sh <export of Counter> 120
```

## How a proof is built

`vc_smt` (Tactic.lean):

1. `vc_valid_prep` (Verify/Discharge) evaluates `Obligation.Valid ob` symbolically into a
   shallow goal: `False` under the script's assertions and the guard, over `Int`, `Bool` and
   functions (arrays).
2. `vc_smt_norm` substitutes away local definitions and turns Booleans into propositions,
   conditions of `if` included, so that the quantifiers the export evaluates classically
   (`qdec (∀ x, …)`) reach cvc5 as quantified formulas.
3. lean-smt's `smt` translates the goal to SMT-LIB, runs cvc5 in-process (lean-cvc5's plugin,
   which discharge.sh passes to `lean --plugin`) with proofs on, and replays cvc5's CPC proof
   rule by rule as Lean tactics and lemma applications. cvc5 gets 60 s; `sat` or `unknown`
   fails the proof.

The result is an ordinary Lean proof term that the kernel checks. cvc5, lean-smt's tactic code
and the plugin are untrusted: they can only make a proof fail. lean-smt's own sources contain
`sorry` (such as its `eq_eq_beq` lemma), so no check reads them; a proof that reaches one, or
a step lean-smt cannot replay, has `sorryAx` among its axioms, and discharge.sh accepts a row
only when Lean exits cleanly and `collectAxioms` reports nothing beyond `propext`,
`Classical.choice` and `Quot.sound`.

## What cvc5's proofs use

One ArrayMax query (`max`, a quantified loop invariant) is `unknown` to cvc5 alone; after
`vc_smt_norm` the corresponding obligation is proved.

The CPC proofs of the four examples stay in QF_UFLIA plus quantifiers over `Int` and
`Int → Int` arrays: congruence and equality reasoning, `arith_poly_norm`/`arith_poly_norm_rel`
(polynomial normalisation), Farkas-style `arith_sum_ub`/`arith_mult_*`/`int_tight_*`, the RARE
rewrites (`arith-elim-*`, `bool-*`), CNF and resolution, `skolemize`/`skolem_intro`/`exists-elim`
and `instantiate` for the quantifiers, and `array-read-over-write(-split)`. lean-smt replays
all of them. The arrays reach cvc5 as functions after `vc_valid_prep` beta-reduces `store`,
so the theory of arrays is used only where the export keeps an array equality.

Alethe proofs of the same queries are not usable as certificates: cvc5 1.4.2 writes 2,889
`hole` steps across them (the steps it cannot express in Alethe, mostly normalisation and
rewrites), which a checker would have to trust. CPC has none.

## Bit-vectors: not covered yet

None of the four examples has a bit-vector; `bvlower` emits them only for bitwise operations
and casts (`tests/cases/rewrites.sol`, `speclang.sol`). On these
lean-smt does not yet produce clean proofs:

- bit-blasting steps (`bv_bitblast_step`) are left as unsolved goals even at width 8, and
  lean-smt's `eq_eq_beq`, which the bit-blasting replay uses, is itself a `sorry`;
- mixed terms `(bv2nat x)` fail translation (`BitVec w has variable width`), and `2^256`
  written as a power fails (`incorrect number of universe levels instPowNat`);
- cvc5's default bit-blasting proof of a 256-bit `bv2nat (bvand x c)` query does not finish in
  120 s. With `--solve-bv-as-int=sum` it is `unsat` at once with a 32 KB arithmetic proof,
  but that proof has 2 `trust INT_BLASTER` steps (the translation of each bit-vector term into
  integers), which would need reconstructing.

So bit-vector VCs need either a reconstruction of the int-blaster's steps (lemmas such as
`(x &&& c).toNat = …` for constant masks, provable in the kernel), or VCs that keep such
terms in `Int` before they reach a solver. Pure bit-vector identities (`f &&& g = g &&& f` at
width 256) already reconstruct cleanly through cvc5's rewrite rules.

## Scaling

Per obligation the cost is Lean start-up and the import of lean-smt (about 1.3 s), cvc5
(milliseconds), and the replay, which grows with the proof: the largest CPC proof among the
examples is 65 KB (ArrayMax) and replays in about 1.5 s. Obligations are independent, so they
run in parallel. What does not scale today is the bit-vector fragment above, and replay of
`arith_poly_norm` on wide nonlinear terms, which lean-smt does by normalising in Lean.
