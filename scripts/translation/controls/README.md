# Adversarial replay controls

Python 3.10+, standard library only. This is a test harness for the portable
`translation-replay-v1` format, **not a verifier or a release gate**. Only the
trusted translation checker can establish a result. Never import a store's
`.olean`, add a store to an import path, or run a program from a store.

## Use

Start with two private, immutable, independently verified stores and trusted
SHA-256 pins for their exact `inputs.json` bytes. Use a positive store with a
symbolically checked selector and a real interior program (MIR or EVM). If it
has creation code, the runtime should be embedded as its suffix. The second
store must have a verified call or deployment refutation. A nonempty storage
witness is preferable. Single requests and batches both work.

Run from the trusted checker environment, outside the stores. Set `SUITE` to
the directory containing these scripts, `CHECKER` to a **trusted executable**
that accepts `verify ABSOLUTE_STORE INPUTS_SHA256`, prints only the checker's
JSON on stdout, and preserves its exit code. Use a wrapper for a fixed launcher
with pre-set flags or environment. Nothing from a plan chooses the executable.

```bash
work=$(mktemp -d /var/tmp/replay-controls.XXXXXXXX)
python3 -B "$SUITE/controls.py" prepare \
  --store "$CLEAN" --pin "$CLEAN_INPUTS_PIN" \
  --refutation "$REFUTED" --refutation-pin "$REFUTED_INPUTS_PIN" \
  --out "$work/controls"
python3 -B "$SUITE/controls.py" run "$work/controls/plan.json" \
  --checker "$CHECKER" --logs "$work/results"
```

Both destinations must be new sibling directories. Preparation invokes **no
checker**. It rejects links, mismatched pins and unsupported mutations; it
copies six positive stores and two refutation stores, without hard links to
the originals. `plan.json` is written last. Keep it with its copies: paths
are absolute. Each `cases[]` has an `id`, `store`, caller `inputs_sha256`,
`actual_inputs_sha256`, `argv` (starting at `verify`), `expected_exit`,
`expected`, mutation details and artifact hashes. For an external runner,
pass the argv **array** directly, never as shell code. Keep cases separate:
combined verification would stop at the first refusal.

`run` invokes one process at a time. It first demands both clean replays,
including verified store and matching artifact pins. A checked policy
refutation is **exit 3**, not a refusal. It saves separate stdout/stderr files
and a compact `results.json`. Success requires all nine cases to match.
Timeout, crash, usage error, malformed output, unexpected acceptance, checked
refutation in place of rejection or refusal at the wrong boundary fails.
An aborted or incomplete run is not evidence.

## What changes and where it must fail

| Case | Required observation |
| --- | --- |
| clean | Exit 0, `translation_replayed`. |
| refutation | Exit 3, `policy_refuted`. |
| pin | Original caller pin against the storage mutation: exit 1, input digest mismatch **only**. |
| runtime | Replace one real opcode, skipping PUSH data. Update runtime, assembler target, any bound policy and matching init suffix, init and constructor frame digests. Require assembly refusal. |
| stage | Change one interior program's selector literal or operation, not an annotation. Keep first and final programs and runtime unchanged. Require a pass mismatch naming that row. |
| storage | Change one raw witness slot value (insert a nonzero slot if empty), not a displayed result. Update counterexample inventory and pass the new caller pin. Require the specific leaf's literal claim mismatch. |
| statement | Change a leaf's defined value from P to the tautology P → P. Keep its name, Prop type, batch conjunction and all theorem bodies. Recompute the leaf's canonical statement digest. Require that leaf's literal claim mismatch. |
| proof | Keep all claims, theorem types and dependencies. Replace the batch proof p with the closed, ill-typed application p p. Require the kernel to reject the batch final declaration, not merely malformed JSON. |
| olean | Flip a bit in Final.olean without changing its length. Re-pin its digest. Require the direct byte comparison to fail after replay. |

The last six cases require exit 1 for their stated reason, never a generic
nonzero status. For runtime and stage, preparation rehashes affected documents,
request, object directory address, inputs and inventory. All cases refresh
artifact and binding hashes, then reread the store to check links. The
original proof and replay record stay in input-only attacks: these challenge
reuse of a proof against *different* inputs. The two proof-graph edits insert
one node at canonical first use and shift only later term indices; they do not
regenerate Final.olean. Conversely the module edit leaves Proof.json alone.

Assembly/pass refusals are diagnostic checks in `Translation.Probe`, not kernel
proofs of inequivalence. Literal refusals happen at `Binding.checkStatements`
before replay. Only the proof and module controls demand reaching the kernel
and the post-replay comparison, respectively. If a different contract reaches
a weaker refusal, investigate it rather than counting it as a pass.

An operator-provided wrapper's SHA-256 identifies only its script, not
the executing kernel or its imports. To record and enforce the checker pin
as well, replace `--checker "$CHECKER"` with
`--capsule "$TRANSLATION_CHECKER" --capsule-sha256 "$TRANSLATION_CHECKER_SHA256"`.
The harness reports the two digests separately. Never infer a checker pin
from a proof producer or a directory under test.
