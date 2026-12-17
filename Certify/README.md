# Certify

The certification library solar's certify driver runs. A run's Lean modules are not written as
proof text by the driver: each is its imports plus one `#certify <part> "<request>"` command,
which reads the driver's `certify_request` and the documents it names (the `solar-certify`
interchange), builds the run's declarations as terms, and writes a `lean_report` beside the
request. The kernel checks everything; nothing a part computes is trusted.

## Check a fresh translation

For a new file or import closure, see the [one-command driver](../scripts/translation/README.md).
It asks the compiler for data only, proves the literal claim, and reopens the
saved terms with a fresh kernel before returning bytes. With `--from-source`
the checker reads the actual Solidity and NatSpec bytes for a restricted
single-file language. The ordinary path starts from the bound solc AST.
Neither path accepts generated Lean source or imports a submitted module.

The [source-file consequence](Translation/SourceFile.lean) and
[pass composition](Translation/Passes.lean) give the exact domains.
Unsupported and inconclusive cases are refusals. A verified policy violation
is a distinct negative verdict, not a successful compilation. Workers can
hand off [unverified data](Translation/ProofStore.lean); only the receiving
checker can make a store, which must then pass independent verification.

## How a run goes

1. The driver compiles the source, exports its documents and writes a `certify_request` naming
   each document with its SHA-256 (`Certify/Schema`). Lean checks every digest before it reads a
   document and applies its [version and form checks](Schema/Document.lean).
   A duplicate key, unknown or missing required field, or unsupported version
   is refused.
2. The driver writes the run's modules, each `#certify <part> "<request>"`, and builds them with
   lake. Each part writes `<module>.report.json`: every theorem with its status (`checked`,
   `failed`, `refused`, `refuted`), axioms, statement and, on failure, its class and position.
3. `lake exe certify check-final <request> <proof module>` checks that the published theorem's
   type is exactly the statement module's `Statement`, that the statement module imports no proof
   module, and the axioms; `lake exe certify replay <request>` replays the theorem's whole closure
   in the kernel from an empty environment and writes the `replay_receipt`.

## Modules

| Path | What it holds |
|---|---|
| `WP/` | Weakest preconditions over SolarTV's deterministic layers (`Wp`), WP refinement up to `Agree` (`Refines`, equivalent to `Certified`: `refines_iff_certified`), `Refines.spec` (a source property carried to every refining program), `mir_to_evmir_refines`, and the gas-indexed judgment (`Gas.Costs`, `Gas.threshold`, `Gas.loop`). |
| `Schema/` | The interchange: envelope, versions, strict field reading, duplicate keys (`Duplicate.lean`: keys decoded by Lean's own JSON string parser, so two spellings of one key are refused), the forms of the documents read through JSON (`Form.lean`: `certify_request`, `spec_export`, each integer of the width the Rust type gives it), `certify_request`, `lean_report`, `replay_receipt`, the schema's canonical text, and SHA-256. |
| `Command.lean` | `#certify` and the part runner (`runPart`, `PartM`), with the request's Lean budgets. Parts register themselves with `macro_rules`; a part nobody registered is an error. |
| `Rules/` | One rule set for the verification conditions about a function's spec: simp sets (`certify_unfold`, `certify_tree`, `certify_spec`, `certify_arith`), Aesop rule sets (`certify`, `certify_leaf`) and the entry tactic `certify_vc`, which picks a generator by the goal's head, closes leaves by explicit priorities, enforces its budget and fails with the unsolved goal. The header of `Rules.lean` explains its design. |
| `SpecToBytecode/` | The spec-to-bytecode theorem, proved once: from the source stage's kernel checks, a backend given as WP refinement, the loop checker and the gas bound, the erasure table and one tree verification condition per function, it gives the shape a contract's statement asks for (`compiled`, `certified`, `certified_witnessed`, `anyCaller`, `openFunctional`, `compiledK`, `compiledRuntime`, `Ctor.compiledArgs`). |
| `SpecConnect/` | The spec connection, `#certify spec_connect "<request>"` (`Part.lean`): the request's `spec_export` document read strictly (`SpecExport.lean`; `C_ghostSets` from its `ghost_sets`; its contract named, never its first by default; before anything is proved, the environment must state exactly the document's bundle and the constants beside it, those it states and those it says are absent, whether the spec module is imported or the part defines them), the probe of a contract against its exported spec evaluated in the interpreter, its trees stated by kernel checks, each function's spec proved of its tree by `certify_vc`, counterexample search (`Search.lean`) and kernel refutations (on no axiom but the three, each reported under its declaration with its statement and axioms). Every proof runs within the request's `lean` limits: a proof's own budget lowers them, never raises them. A loop or while route also needs the exporter's provenance inputs, which a request does not carry: such a request is refused. |
| `Audit/` | `replay`, `check-final`, `axioms`; the replay's accounting (`replay-account`, the test executable's). |
| `Cli.lean`, `Main.lean` | `lake exe certify`: the command registry. |

## Design

The library follows the pattern of Lean-embedded verifiers such as
[Veil](https://github.com/verse-lab/veil): data enters as typed values (`FromJson`),
declarations are built as terms, verification conditions are discharged by a proven simp and
Aesop rule set, and untrusted search runs as Lean functions whose answers the kernel re-checks.
No SMT solver is used.

Every theorem a run publishes depends only on `propext`, `Classical.choice` and `Quot.sound`;
`certify axioms` refuses any declaration of a run that is an axiom, unsafe, `@[extern]` or
`@[implemented_by]`, or uses `sorryAx`, `native_decide` or `bv_decide`.

## Commands

`lake exe certify help` lists them. Every command prints one JSON object and exits 0 when what it
checks holds, 1 when it does not, and 2 on a usage or input error.

| Command | What it does |
|---|---|
| `replay REQUEST --memory MB` (or `replay MODULE THEOREM STATEMENT PREFIX ... --memory MB`) | Replays the theorem's constant closure in the kernel from an empty environment, each shard a worker process in its own capped cgroup (below), and writes the receipt and the `replay_receipt` document. |
| `check-final REQUEST PROOF_MODULE [HEX]` | Checks the published theorem against the statement module, its imports, its axioms and, given the runtime bytecode, the fresh-byte gate; writes a `lean_report`. `--closure` lists a closure's modules. |
| `axioms ROOT MODULE...` | The module-wide guard: refuses axioms, unsafe, `@[extern]` and `@[implemented_by]` declarations and `sorryAx`, `native_decide`, `bv_decide` in the run's modules. |

## What `certify replay` requires of its cgroup

`certify replay ... --memory MB [--shards N]` runs each of its N shards as a worker process (this
executable, re-invoked as `certify replay-shard`) in a cgroup v2 of its own capped at MB MiB with no swap
(`Certify/Audit/Cgroup.lean`). It refuses (exit 1, `"error": "memory admission: ..."`) before it imports
any module unless all of these hold, and a worker refuses before it imports any module unless the
last one holds:

1. Its own cgroup C (the `0::C` line of /proc/self/cgroup) is not the root cgroup.
2. C/memory.max is a byte count (not `max`) of at least N × MB × 1048576.
3. C/memory.swap.max is `0`.
4. C is delegated to the replay's user: it may create cgroups under C and write C/cgroup.procs and
   C/cgroup.subtree_control, and the memory controller is available to C (its parent enables
   memory in its cgroup.subtree_control). C's subtree_control must not yet enable memory, since C
   then could hold no process; the replay enables it itself.
5. The replay then moves every process of C (the replay and whatever started it in C, such as
   `lake env` or `lake exe`) into the new leaf C/certify-replay-PID-coordinator, writes `+memory` to
   C/cgroup.subtree_control, and creates C/certify-replay-PID-shard-K for K < N with memory.max
   MB × 1048576 and memory.swap.max 0, reading each value back exactly.
6. Each worker writes its own pid to its C/certify-replay-PID-shard-K/cgroup.procs, then requires
   /proc/self/cgroup to name that cgroup and its memory.max and memory.swap.max to read back as
   MB × 1048576 and 0; its record starts with
   `ADMITTED shard K of N in CGROUP: memory.max BYTES bytes, memory.swap.max 0`, and the accounting
   refuses a shard record without exactly one such line.

However the replay ends once it has delegated (all workers exited, a refusal, or an exception from a
spawn, a wait or a record), it first kills (SIGKILL) and reaps every worker it started and has not
reaped, then removes the shard cgroups it made, killing anything still in one through its
`cgroup.kill` (the result's `admission.workers_killed` counts the workers it killed and
`admission.unreleased` lists any cgroup it could not remove), and reports each shard's memory.peak and oom_kill count under
`admission.shards`; the coordinator leaf stays in C (with the processes it moved) until whoever made C
removes it. A driver therefore starts the replay inside a fresh step cgroup C of a delegated
parent, with C/memory.max = N × MB MiB (or more), C/memory.swap.max = 0, reads both back, and puts
only the replay's process (and its launcher) in C; solar's `tools/certify/admit.sh replay` does
exactly this under `CERTIFY_CGROUP_PARENT`.

`certify` reads only the system's /sys/fs/cgroup and /proc, and refuses every command (exit 1, before
it reads or removes anything) while `CERTIFY_TEST_CGROUP_ROOT` or `CERTIFY_TEST_PROC_ROOT` is set.
Only the test executable, `certifyTest`, runs the commands with the test runtime
(Certify/Audit/Runtime.lean), which reads fixture trees from those variables (the replay then runs
every check and refuses, so a fixture never replays anything) and injects the faults its cleanup
cases need.

Options are read strictly by every command: an option that is not exactly one the command knows,
one given twice, or one missing any of its values (including a value that is itself an option) is a
usage error (exit 2). `check-final` always takes the proof module (a module NAME.Final imports, other
than NAME.Statement and NAME.Final) and refuses without it.

## Tests

`lake build Certify certify certifyTest` builds the library and its `#guard_msgs` tests
(`Certify/Tests/`), and `lake exe certifyTest` runs the audit commands on fixture modules; its replay cases need a
delegated cgroup (run it under `systemd-run --scope -p Delegate=yes` or the like). CI runs
both (`.github/workflows/refinement.yml`).
