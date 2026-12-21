# ArrayMax: solar-verify's obligations in the Lean kernel

`Vc/` holds the frozen v1 export of `crates/verify/examples/ArrayMax.sol` (paradigmxyz/solar
7f4e94e, `solar-verify --emit-lean`, z3 4.13.4, cvc5 1.3.1). Each module is the exporter's output
with one change: its first line `import SolarVerify` reads `import Verify.Obligation`, where the
same library now lives (the `VerifyDischarge` library). `Vc/frozen.sha256` is the lock of the unchanged export, which
`Vc/manifest.json` and the modules match before that rewrite.

The loop of `ArrayMax.max` carries no written invariant: solar-verify infers it, and the inferred
clauses reach Lean only as the ordinary loop obligations (on entry, preserved, and the
postconditions they imply), which are proved here like any other.

`Bounded.lean` is the search that closes the obligations the default `vc_valid` cannot
(`max`'s preserved quantified invariants, and Vault's reentrancy-lock obligations); it builds
proof terms only, and every theorem's axioms are checked to be `propext`, `Classical.choice` and
`Quot.sound`.

## Building

`lake build ContractsArrayMaxVault` builds the exports, the proofs and `Audit.lean`, which fails
unless every theorem uses no axiom but `propext`, `Classical.choice` and `Quot.sound`.

## ArrayMaxEntry.max on solar's code

`Entry.lean` (with `Entry/{Basic,Loop,Start,Total}.lean`) proves `ArrayMaxEntry.max`'s ensures clauses (every
element of the calldata array is at most the result, and one equals it) of solar's first lowered
MIR of this file (Certified/arraymax), on every call of `max(uint256[])`, whatever the array's
length: one cut point at the loop's header, where `Inferred.lean` is the invariant solar-verify
inferred for `ArrayMax.max`'s loop (its `forall` and `exists` clauses over `xs` included), carried to the
header by solar's `solar-tv/milestone/inferred.py`; it is generated, never written here, and
every conjunct is checked on every segment. One named hypothesis, `CalldataFits`: the calldata
is shorter than 2^64 bytes, without which the decoder's word arithmetic could wrap.
`Entry/Total.lean` checks the loop's ranking certificate (`Inferred.rank`): every such call ends
within `(xs.length + 2) * 40` MIR blocks and meets the ensures clauses (`stage0_ends_within`).
`Wrong.lean`: the kernel runs the code on `max([1, 7, 3])` to a return of 7, which refutes the mutant
spec "returns the first element".

`Execution.lean`: the bytecode runs as the final EVM IR (`AssembleCut.checkC`, memory at any offset).
Not covered here: carrying the spec from the first lowered MIR through Certified/arraymax's stages
to the bytes, and the link from the VCs in `Vc/` (about solar-verify's model of the source) to
this code: the spec here is restated on the code.
