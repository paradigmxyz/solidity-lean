# Certify

The certification library solar's certify driver runs. A run's Lean modules are not written as
proof text by the driver: each is its imports plus one `#certify <part> "<request>"` command,
which reads the driver's `certify_request` and the documents it names (the `solar-certify`
interchange), builds the run's declarations as terms, and writes a `lean_report` beside the
request. The kernel checks everything; nothing a part computes is trusted.

## How a run goes

1. The driver compiles the source, exports its documents and writes a `certify_request` naming
   each document with its SHA-256 (`Certify/Schema`). Lean checks every digest before it reads a
   document, and rejects unknown fields and newer minor versions.
2. The driver writes the run's modules, each `#certify <part> "<request>"`, and builds them with
   lake. Each part writes `<module>.report.json`: every theorem with its status (`checked`,
   `failed`, `refused`, `refuted`), axioms, statement and, on failure, its class and position.
3. `lake exe certify check-final <request>` checks that the published theorem's type is exactly the
   statement module's `Statement`, that the statement module imports no proof module, and the
   axioms; `lake exe certify replay <request>` replays the theorem's whole closure in the kernel
   from an empty environment and writes the `replay_receipt`.

## Modules

| Path | What it holds |
|---|---|
| `WP/` | Weakest preconditions over SolarTV's deterministic layers (`Wp`), WP refinement up to `Agree` (`Refines`, equivalent to `Certified`: `refines_iff_certified`), `Refines.spec` (a source property carried to every refining program), `mir_to_evmir_refines`, and the gas-indexed judgment (`Gas.Costs`, `Gas.threshold`, `Gas.loop`). |
| `Schema/` | The interchange: envelope, versions, strict field reading, `certify_request`, `lean_report`, `replay_receipt`, and SHA-256. |
| `Command.lean` | `#certify` and the part runner (`runPart`, `PartM`), with the request's Lean budgets. Parts register themselves with `macro_rules`; a part nobody registered is an error. |
| `Rules/` | One rule set for the verification conditions about a function's spec: simp sets (`certify_unfold`, `certify_tree`, `certify_spec`, `certify_arith`), Aesop rule sets (`certify`, `certify_leaf`) and the entry tactic `certify_vc`, which picks a generator by the goal's head, closes leaves by explicit priorities, enforces its budget and fails with the unsolved goal. `Rules/README.md` maps the tactic cascades it replaces to its rules. |
| `Audit/` | `replay`, `replay-account`, `check-final`, `axioms`. |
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
| `replay REQUEST` (or `replay MODULE THEOREM STATEMENT PREFIX`) | Replays the theorem's constant closure in the kernel from an empty environment, sharded over Lean tasks, and writes the receipt and the `replay_receipt` document. |
| `replay-account` | Accounts shard records into a receipt (what `replay` runs on its records). |
| `check-final REQUEST [PROOF_MODULE [HEX]]` | Checks the published theorem against the statement module, its imports, its axioms and, given the runtime bytecode, the fresh-byte gate; writes a `lean_report`. `--closure` lists a closure's modules. |
| `axioms ROOT MODULE...` | The module-wide guard: refuses axioms, unsafe, `@[extern]` and `@[implemented_by]` declarations and `sorryAx`, `native_decide`, `bv_decide` in the run's modules. |

## Tests

`lake build Certify certify certifyTest` builds the library and its `#guard_msgs` tests
(`Certify/Tests/`), and `lake exe certifyTest` runs the audit commands on fixture modules. CI runs
both (`.github/workflows/refinement.yml`).
