# Record and independently replay one translation

```text
scripts/translation/certify.py SOURCE --out NEW_DIR [--contract NAME]
    [--from-source | --policy JSON | --source-policy JSON]
    [--creation WORDS | --emit-deployed WORDS | --translate] [-- SOLAR_OPTIONS...]
scripts/translation/certify.py verify STORE INPUTS_SHA256
```

Use Linux, Python 3.10+ (standard library only) and this trusted checkout.
Build the pinned checker once from the repository root:

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake build -KleanMemory=9000 Certify.Translation.Main Certify.Translation.Entry
```

The default command is `lake env lean` with no ambient `LEAN_PATH`. For a prebuilt
checker, set **both** `LEAN=/absolute/path/to/lean` and `LEAN_PATH` to the matching,
trusted absolute library paths. `LEAN_MEMORY_MB` defaults to 13600. Keep the
checker, libraries and executable search path separate from untrusted inputs.

## New translation

Use a clean, provenance-enabled build of solar, solar-certify with
`--prepare-translation`, and the exporter's pinned solc. Keep the solar checkout
where the driver was built. With the isolated exporter, leave `SOLIDITY_LEAN_DIR`
unset; if needed, set it to an absolute, disposable, separately pinned exporter
workspace, **not** the checker checkout. Keep the workspace and inputs immutable
to other processes during the run.

```sh
export SOLAR_CERTIFY=/absolute/path/to/solar-certify
export SOLAR=/absolute/path/to/solar
export SOLC=/absolute/path/to/solc-0.8.35
scripts/translation/certify.py Vault.sol --contract Vault --from-source --out proof
```

- Default: compile a file or frozen import closure (a directory with
  `closure.json` and `closure/`) against the independent solc AST. No policy is
  checked by default. Compiler options after `--` replace `-Ogas --evm-version osaka`.
- `--from-source` also checks the literal file and its supported annotations;
  `--policy spec.json` adds an explicit spec_export policy to AST mode;
  `--source-policy spec.json` requires the file and external policy to agree.
  Literal modes require a single file. Unsupported inputs never retry a weaker mode.
  Loop annotations are syntax- and scope-checked hints, not proven clauses
  or assumed invariants. The checker establishes its own loop obligations.
  A positive policy requires nonempty ensures on every selected method.
  An invariant applies only to histories whose successful calls are covered
  by the listed methods and their required preconditions. These preconditions
  do not restrict the underlying translation theorem.
- Compile requires a representable uniform gas bound. Use `--translate` for
  per-call preservation without returning code. Use `--creation -` for a
  no-argument creation check, or e.g. `--creation 3,8` for unsigned decimal
  constructor words. This proves one creation frame, not all deployments.
  A runtime-only proof does not certify initialization.
- `--emit-deployed WORDS` checks the same deployment and also requires a
  uniform runtime bound. Only after independent replay does it write the
  returned bytes. It does not submit a transaction or write init code.

### Constructor-dependent examples

Use the original files in the matching compiler checkout. Run from this
Lean checkout with the environment above and new output directories:

```sh
examples=/absolute/path/to/solar/tools/certify/examples/lifecycle
scripts/translation/certify.py "$examples/ImmutableCtor.sol" --from-source \
  --contract ImmutableCtor --emit-deployed 37 --out immutable-37
scripts/translation/certify.py "$examples/LoopRuntime.sol" --from-source \
  --contract LoopRuntime --creation 8 --out loop-8
```

For the first example the compiler emits a zero-filled runtime template.
The checker compares the source constructor's immutable map to a proposed
write list, checks each original stage under that map, verifies the sites of
the full-word relocations and checks the exact returned code against the
linked program. Only the deployed runtime belongs in `runtime.bin`. A
different argument needs a new check. This route supports direct word
reads (including getters) with ordinary supported methods, not arbitrary
immutable expressions, solver hints or linked policies. Missing bindings
are not zero. Without explicit creation arguments the template is rejected.

For the second example, `8` initializes the limit. It does **not** bound
the argument to `bump`. The loop proof checks successful calls as well as
the data and rollback of guard failures and checked arithmetic failures.
The sufficient gas threshold may depend on the call. Use `--creation` to
check installation and subsequent calls or `--translate` for runtime only.
Neither returns a standalone binary. Do not treat either as an unconditional
gas guarantee or as evidence for a whole deployment transaction.

## Result and independent replay

`NEW_DIR` must not exist. The runner records a fresh `store/`, then starts a
new checker process with the recorder's in-memory `inputs_sha256`, never a
digest read back from the store. It compares verdicts, replay, bindings,
manifest and final-module digests. The Lean verifier checks proof data, not
a producer-supplied executable. **Never import the store's Final.olean, run code
from a store, or add a received proof directory to LEAN_PATH.**

| Exit | Meaning |
| --- | --- |
| 0 | `translation_replayed`; requested translation and any selected policy passed. Only compile and `--emit-deployed` write `runtime.bin`, after matching length and SHA-256 against the replayed subject. |
| 3 | `policy_refuted`; a checked counterexample replayed. No runtime output. |
| Other | Blocked, unsupported or failed. No conclusion. Discard any partial output. |

Both replayed outcomes print a receipt and save `receipt.json`, `record.json`
and `verify.json` beside the store. Save the receipt's **inputs_sha256 outside
the store**, with the source and options you intended. For independent replay
of that single request, obtain the pin from a trusted channel, not the
received artifacts. Only the checker is needed:

```sh
scripts/translation/certify.py verify proof/store "$TRUSTED_INPUTS_SHA256"
```

Replay prints a receipt but never exports runtime bytes. The receipt records
the checker scope; it is not a release certificate or a proof of all compiler
behavior. Run the wrapper-only tests with `python3 scripts/translation/test_certify.py`.

## Lock the checker before accepting other workers' inputs

A proof store and a checker are **different trust domains**. Build and
review the checker independently of worker output. Run the following on
a quiescent Linux x86-64 build, not a directory from a proof producer:

```sh
export LEAN="$(lake env lean --print-prefix)/bin/lean"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
scripts/translation/checker_lock.py freeze /absolute/new/checker
```

Use a fresh directory. Review and keep the entire directory read-only, not
just the index: native Lean, its shared libraries, Main, every transitive
Entry import, and the corresponding server/private and interpreter parts
(including IR signatures). Roll a new pin on any change. Get the digest from
the reviewer of **that** build, never from a received directory, candidate
store, or equality of two unknown environments. On the verification machine:

```sh
export TRANSLATION_CHECKER=/absolute/trusted/checker
export TRANSLATION_CHECKER_SHA256=...  # externally approved checker index
scripts/translation/checker_lock.py check "$TRANSLATION_CHECKER" "$TRANSLATION_CHECKER_SHA256"
scripts/translation/certify.py verify /absolute/received/store "$TRUSTED_INPUTS_SHA256"
```

When either lock variable is set there is no fallback to an ambient Lean.
This mode re-derives the actual inventory before and after execution, rejects
extra directories, links and shadowing, and fixes both executable and sysroot.
The launcher, host OS, system libraries, file isolation and build provenance
remain trusted. Inventory checking is not an OS sandbox or a signature.
Do not give a worker write access to the lock, its ancestors or the checker.
For a **new** translation, also authenticate the producer binaries and
check the source closure, selected options and requested policy independently.

## Split proof search from acceptance

The coordinator, not the worker, prepares and authenticates each complete
compiler request before dispatch. Record the exact source and closure, compiler
binary and clean revision, arguments, selected mode, solc AST, interface
(including return types), policy, stages and runtime. The authenticated request
digest transitively fixes these documents. Comparing *two supplied documents*
cannot prove that solc generated them: AST mode requires a trusted exporter,
and externally supplied wire policies require a trusted ABI. Prefer
`sourceText:true` for supported single files. Never let a worker refresh the
expected request or checker pin. Supply each worker a fresh directory and
a manifest of those pinned requests. An entry is a JSON object with `file` and `sha256` from the
exporter's `prepared-input:` line. Include `"sourceText":true` in the
object to require the literal reader. The manifest is a nonempty JSON array;
hash the exact file bytes, including the final newline if present.

```sh
# In the trusted checkout, all arguments are absolute paths.
locked() {
  scripts/translation/checker_lock.py run "$TRANSLATION_CHECKER" "$TRANSLATION_CHECKER_SHA256" "$@"
}
locked propose "$DRAFT" "$BATCH" "$BATCH_SHA256"  # exit 4, not a proof
locked resume "$DRAFT" "$INPUTS_SHA256" "$PROOF_SHA256" "$FRESH_STORE"
locked verify "$FRESH_STORE" "$INPUTS_SHA256"
```

A proposal is transportable *data*. It contains the pinned inputs and a
canonical declaration tape, not Final.olean or an acceptance manifest. Exit
4 and `proposal_only` never count as proof. Before accepting a handoff, fix
the request list outside the proposal: check the selected source, closure,
compiler, flags, stage and runtime digest chain, order, reading mode, and any
solver hints or counterexample against the intended claim. Keep the approved
inputs digest independently. The separate tape digest identifies the exact
worker submission; a correct tape hash is not evidence that the terms typecheck.

Resume accepts additional groups of four arguments, verify additional pairs.
The coordinator can receive several workers and recheck common declarations
once in a new kernel. No worker kernel state, executable module or cached
acceptance marker is reused. A new store still needs a separate verify for
serialized-artifact credit. Compare every store's ordered input, proof,
manifest and Final.olean digests with the corresponding resume output and
require `verified_store=true`. An inputs pin alone intentionally allows a
different valid proof of the exact same claim. A group containing a proved
refutation exits 3; inspect each store and each request's counterexample,
not just the aggregate result. A failure to complete a group is not partial
approval. Keep proposal and store paths disjoint and do not reuse an output.

See [adversarial controls](controls/README.md) for rehashed substitution tests.
The checker handles a restricted input language. Source-to-lowered-MIR is one
semantic edge, followed by ordered exported rows and assembly. This is not a
separate certificate for unexported passes, unrestricted Solidity, a proof
of transaction inclusion, gas equality or a blanket guarantee about future
compiler output.

Use read-only, size-bounded inputs and separate private output parents for
each worker. Cap memory, file count, wall time and aggregate size outside
the checker when handling untrusted workers. The kernel is not a sandbox.
Keep the source revision and launcher digest beside each checker pin; a
verified older binary does not inherit later checks.

## Collect and verify a proposal pool

Use `scripts/translation/swarm.py PLAN PIN INBOX NEW_DIR` with the two locked
checker environment variables set as above. The input is a quiescent inbox
of independent single-request proposals, not executable worker programs.
The coordinator must own NEW_DIR's parent, the plan and the checkout. Build
a JSON plan outside the worker directories:

```json
{
  "format": "translation-pool/1",
  "checker_sha256": "<approved inventory SHA-256>",
  "jobs": [
    {
      "request": "<the coordinator's original exporter request SHA-256>",
      "sourceText": true,
      "proof_sha256": "<worker's Proof.json SHA-256>"
    }
  ]
}
```

Fix the order, reading modes and **request hashes before dispatch**. Each
worker writes a fresh proposal to its own isolated directory using
`propose`. Return the data and tape digest, never a cached kernel. Review
any proposed `violation` or `hints` as additional JSON fields on that job;
the default job permits neither. The proof search may suggest a witness,
but only independent replay can establish it. Accept the exact submissions
by pinning the complete plan in a trusted channel. PIN is the SHA-256 of
the plan's raw bytes. Copy the data to INBOX/0, INBOX/1, ... (no links)
in plan order. Do not grant workers writes during collection. Enforce CPU,
memory, wall time and file size limits in the host sandbox. The coordinator
also refuses more than 64 jobs, 16384 directory entries or 512 MiB of data.

The collector reconstructs every inputs digest from the plan. It starts
one fresh kernel for the entire group's `resume`, then another for
`verify`, allowing each to check common proof dependencies once. Child
stores are numbered by job. It requires the planned verdict and identical
receipt bindings, proofs and final-module bytes. The last marker is
`result.json`. Exit 0 means every job passed. Exit 3 means at least one
requested policy is **false**, with a replayed counterexample; inspect
the individual receipts. Any other exit or absent marker is a failed
cohort, even if some files already exist. Do not approve a partial cohort.
Pool acceptance does not release bytecode or substitute for compile mode.
Run all wrapper tests with:

```sh
python3 -B -m unittest discover -s scripts/translation -p 'test_*.py'
```
