import Lean
import Certify.Negative.Class

/-! # The mutant table

Every negative control the shell drivers ran, one entry each: `tools/certify/negative.sh` (edits of
the exported bytecode and stages), `negative_any.sh` (the every-caller route), `stage_neg.sh` (the
stage gates on whole sources) and `final_neg.sh` (the published statement and its proof module).
An entry names the document or module the mutant edits, the edit, when a run has it, the check
that must refuse it (as free text, and as its `Obligation`: the module of the run and the theorem
a refusal counts at) and the class it must be refused with (`Class`, the `class` of a
`lean_report` theorem result and the `expected_class` of a request's `negative`). `certify
negatives table` writes it as JSON for the driver, which makes the edits on its documents;
`certify negatives` makes the `negative.sh` ones and the source stage's `negative_any.sh` ones as
typed edits of a request's documents and checks each against its class. -/

namespace Certify.Negative

open Lean

/-- One mutant (or control) of the table. -/
structure Mutant where
  /-- Its id; a per-stage or per-block entry's id has `<stage>` or `<b>` in it. -/
  id : String
  /-- The shell script it comes from. -/
  script : String
  /-- What it edits: a schema document kind and the part of it, or a generated module. -/
  edits : String
  /-- The edit. -/
  edit : String
  /-- When a run has it (otherwise it is a skip). -/
  when : String := "always"
  /-- The module (and theorem) that must refuse it, or pass for a control, as free text. -/
  checks : String
  /-- What `checks` names: the module and theorem a failure counts at (`Obligation`). -/
  obligation : Obligation
  /-- The class it must be refused with; `none` for a control, which must check. -/
  expected : Option Class
  /-- For a pattern control: the class its failure must not have. -/
  notClass : Option Class := none
  /-- Other classes the script also accepted as a refusal. -/
  acceptable : Array Class := #[]
  /-- Whether `certify negatives` makes it on a built run's modules. -/
  inLean : Bool := true
  deriving Inhabited

instance : ToJson Mutant where
  toJson m := Json.mkObj [("id", m.id), ("script", m.script), ("edits", m.edits), ("edit", m.edit),
    ("when", m.when), ("checks", m.checks), ("obligation", toJson m.obligation), ("control", toJson m.expected.isNone),
    ("expected_class", toJson m.expected), ("not_class", toJson m.notClass),
    ("acceptable_classes", toJson m.acceptable), ("in_lean", toJson m.inLean)]

/-- The obligation of a module of the run, at these theorems of it (none: the module itself). -/
private def obl (module : String) (theorems : Array String := #[]) : Obligation :=
  { module, theorems }

/-- The obligation of a stage's proof module: both forms of the stage's proof, the run equation
`<stage>_run` and the cut-point simulation `<stage>_certified`. -/
private def stageObl (module stage : String) : Obligation :=
  obl module #[s!"{stage}_run", s!"{stage}_certified"]

private def neg (id edits edit checks : String) (obligation : Obligation) (c : Class) (when := "always") : Mutant :=
  { id, script := "negative.sh", edits, edit, when, checks, obligation, expected := some c }

/-- A mutant of the final EVM IR (`<last>`), which that stage's run proof must refuse. -/
private def last (id edit when : String) : Mutant :=
  neg s!"<last>-{id}" "stage <last> (final EVM IR: program.blocks)" edit "Proofs.Runs.<last> (<last>_run)"
    (stageObl "Proofs.Runs.<last>" "<last>") .stageCheck when

/-- `negative.sh`. -/
def negativeSh : Array Mutant := #[
  { id := "bytecode-control", script := "negative.sh", edits := "stage_manifest.bytecode (Bytecode: bytecode, bytecodeHex)",
    edit := "none (the values re-encoded)", checks := "Proofs.Assembly (walk_eq)", obligation := obl "Proofs.Assembly" #["walk_eq"], expected := none },
  neg "bytecode-opcode" "stage_manifest.bytecode" "the first ADD of the linear decoding as SUB, else its first LT as GT, else its first EQ as SUB"
    "Proofs.Assembly (walk_eq)" (obl "Proofs.Assembly" #["walk_eq"]) .assemblyCheck "an ADD, LT or EQ",
  neg "bytecode-lt" "stage_manifest.bytecode" "the first LT as GT" "Proofs.Assembly (walk_eq)" (obl "Proofs.Assembly" #["walk_eq"]) .assemblyCheck "an ADD and an LT",
  neg "bytecode-jump-table" "stage_manifest.bytecode" "the first packed jump table's (PUSH; SWAP1; BYTE; JUMP) first two entries swapped"
    "Proofs.Assembly (walk_eq)" (obl "Proofs.Assembly" #["walk_eq"]) .assemblyCheck "a packed jump table with two different first entries",
  { id := "<last>-control", script := "negative.sh", edits := "stage <last> (final EVM IR)", edit := "none (the values re-encoded)",
    checks := "Proofs.Runs.<last> (<last>_run)", obligation := stageObl "Proofs.Runs.<last>" "<last>", expected := none },
  last "add-sub" "its first add as sub" "an add",
  last "sstore-key" "the key N the first sstore pushes as N + 1" "a pushed sstore key",
  last "no-callvalue-check" "the jumpi after callvalue as a pop (the call goes on instead of reverting)" "callvalue; jumpi",
  last "no-overflow-check" "its first jumpi to the Panic(0x11) block (push 17 and push 0x4e487b71) as a pop" "a Panic(0x11) block and a jump to it",
  last "no-log" "its first log as one pop per operand" "a log",
  last "no-keccak" "its first keccak256 as an add" "a keccak256",
  last "log-topic" "the last 32-byte push before its first log (the event's signature) plus one" "a log after a 32-byte push",
  last "log-offset" "the data offset N pushed right before its first log as N + 32" "a log right after a push",
  last "mapping-key" "push 1; add before the last push 0; store before the first keccak256 (the key plus one)" "a key stored at 0 before a keccak256",
  last "mapping-slot" "the slot N stored at 32 before the first keccak256 as N + 1" "a slot stored at 32 before a keccak256",
  last "nested-mapping-key" "push 1; add before the inner key stored at 0 for a hash of a hash (mapping(k1 => mapping(k2 => v)))" "a nested mapping read",
  last "log-swap-topics" "swap1 under the signature, size and offset pushes of the first log of 3 or 4 topics" "a log of 3 or 4 topics",
  last "no-storage-check" "the jumpi to a bare-revert block at most two stack operations after an sload as a pop" "a check of a stored word",
  last "no-all-ones-branch" "the jumpi after not; iszero as a pop" "an all-ones test",
  last "mul-add" "its first mul as add" "a mul",
  last "no-narrow-check" "push 2^k-1; dup n; gt as push 0" "a narrow range test",
  last "call-kind" "its first external call: staticcall as delegatecall, delegatecall as staticcall" "a first call that is static or delegate",
  last "no-call-check" "the jumpi after call; iszero as a pop" "a checked external call",
  last "jump-table" "its first jump table's first two entries swapped" "a jump table with two different first entries",
  neg "sched-add-sub" "stage sched (scheduled EVM IR)" "its first add as sub" "Proofs.Runs.Sched (sched_run)" (stageObl "Proofs.Runs.Sched" "sched") .stageCheck "an add",
  { id := "<mir>-control", script := "negative.sh", edits := "stage <mir> (each lowered MIR after stage0)", edit := "none (the values re-encoded)",
    checks := "Proofs.Runs.<mir> (<mir>_run)", obligation := stageObl "Proofs.Runs.<mir>" "<mir>", expected := none },
  neg "<mir>-wrote" "stage <mir>" "in the lines the pass wrote (difflib against its input): the first branch taken the other way, else a jump that replaced a branch sent to its other target, else the first calldataload [.const N] at N + 32, else the first .const N as N + 1"
    "Proofs.Runs.<mir>" (stageObl "Proofs.Runs.<mir>" "<mir>") .stageCheck "a pass that changes code",
  neg "<mir>-wrote-cast" "stage <mir>" "in the lines the pass wrote: the first .word dst (x) as .const 1 (0 for x = .const 1), else the first select's arms swapped"
    "Proofs.Runs.<mir>" (stageObl "Proofs.Runs.<mir>" "<mir>") .stageCheck "a cast or select the pass wrote",
  neg "<mir>-wrote-phi" "stage <mir>" "the first two-input phi the pass added in live code with its inputs swapped (all phis dead: the first test or subtraction it added with its operands swapped)"
    "Proofs.Runs.<mir>" (stageObl "Proofs.Runs.<mir>" "<mir>") .stageCheck "a phi the pass added",
  neg "<mir>-wrote-op" "stage <mir>" "the first pure operation the pass added as another one (xor as and, add as sub, lt as gt, ...)"
    "Proofs.Runs.<mir>" (stageObl "Proofs.Runs.<mir>" "<mir>") .stageCheck "a pure operation the pass added",
  last "loop-add-sub" "in the first block on a cycle of the final EVM IR that has one: its first add as sub" "a loop",
  last "loop-exit" "in the first block on a cycle that has one: iszero before its first jumpi" "a loop",
  { id := "<last-mir>-control", script := "negative.sh", edits := "stage <last-mir> (last lowered MIR)", edit := "none (the values re-encoded)",
    checks := "Proofs.Runs.Sched (sched_run)", obligation := stageObl "Proofs.Runs.Sched" "sched", expected := none, when := "a leave of several values" },
  neg "<last-mir>-swap-results" "stage <last-mir>" "the values of its first leave of several words reversed" "Proofs.Runs.Sched (sched_run)" (stageObl "Proofs.Runs.Sched" "sched") .stageCheck "a leave of several values",
  neg "<last-mir>-unbound-result" "stage <last-mir>" "the first further result a call binds (some N in extras) as none" "Proofs.Runs.Sched (sched_run)" (stageObl "Proofs.Runs.Sched" "sched") .stageCheck "a leave of several values and a call binding a further result"
]

private def anyM (id edits edit checks : String) (obligation : Obligation) (c : Option Class)
    (notClass : Option Class := none) : Mutant :=
  { id, script := "negative_any.sh", edits, edit, checks, obligation, expected := c, notClass,
    when := "the every-caller route (AnyCaller, CtxGas, Lowering, Statement, Final built)" }

/-- `negative_any.sh`. -/
def negativeAnySh : Array Mutant := #[
  anyM "control-AnyCaller" "none" "none" "AnyCaller (published_any)" (obl "AnyCaller" #["published_any"]) none,
  anyM "control-Final" "none" "none" "Final (final)" (obl "Final" #["final"]) none,
  anyM "control-Lowering" "none" "none" "Lowering (check*_stage0)" (obl "Lowering" #["check_sym_stage0", "checkValueSym_stage0"]) none,
  anyM "CtxGas-reads" "asm_cert (CtxGas.cx: base.reads)" "reads := true" "AnyCaller (published_any)" (obl "AnyCaller" #["published_any"]) (some .anyCallerCheck),
  anyM "control-CtxGas-actual" "asm_cert (CtxGas.cx: base.costs)" "every block's cost its actual cost from the exact bytecode" "CtxGas (check_ok)" (obl "CtxGas" #["check_ok"]) none,
  anyM "CtxGas-cost-b<b>" "asm_cert (CtxGas.cx: base.costs)" "block b's cost one below its actual cost" "CtxGas (check_ok)" (obl "CtxGas" #["check_ok"]) (some .ctxGasCheck),
  anyM "CtxGas-cost-zero" "asm_cert (CtxGas.cx: base.costs)" "the entry block's cost 0" "CtxGas (check_ok)" (obl "CtxGas" #["check_ok"]) (some .ctxGasCheck),
  anyM "control-CtxGas-pattern" "CtxGas" "a failing command appended" "CtxGas" (obl "CtxGas") none (some .ctxGasCheck),
  anyM "AnyCaller-gas-below" "AnyCaller (gas_le)" "every numeral equal to the gas bound as the bound minus one" "AnyCaller (gas_le)" (obl "AnyCaller" #["gas_le"]) (some .gasBound),
  anyM "Stage0-value-branch" "stage stage0 (lowered MIR)" "the branch on the call value check (callvalue; ne v 0; branch) taken the other way" "Lowering (check_sym_stage0, checkValueSym_stage0)" (obl "Lowering" #["check_sym_stage0", "checkValueSym_stage0"]) (some .sourceStageCheck),
  anyM "Stage0-callvalue-as-caller" "stage stage0" "the first callvalue read as caller" "Lowering (check*_stage0)" (obl "Lowering" #["check_sym_stage0", "checkValueSym_stage0"]) (some .sourceStageCheck),
  anyM "control-Lowering-pattern" "Lowering" "a failing command appended" "Lowering" (obl "Lowering") none (some .sourceStageCheck),
  anyM "Statement-any-gas-below" "Statement (Statement)" "the every-caller conjunct's gas bound (fun _ => N) as N - 1" "Final (final)" (obl "Final" #["final"]) (some .statementCheck),
  anyM "Statement-any-no-ctx-ok" "Statement (Statement)" "the every-caller conjunct's ctx.Ok premise as True" "Final (final)" (obl "Final" #["final"]) (some .statementCheck)
]

private def gate (id source decl : String) : Mutant :=
  { id, script := "stage_neg.sh", edits := s!"source testdata/fixplan/{source}",
    edit := "a source whose NatSpec the program does not meet", checks := s!"the spec connection: {decl} (kernel refutation)",
    obligation := obl "SpecConnect" #[decl], expected := some .specRefuted, inLean := false }

/-- `stage_neg.sh` (`testdata/fixplan/stages.tsv`): whole sources the driver refuses at a stage. -/
def stageNegSh : Array Mutant := #[
  gate "clampwrongspec-r2" "ClampWrongSpecR2.sol" "clamp_meets0_refuted",
  gate "siblingfns-r2" "SiblingFnsR2.sol" "lo_meets0_refuted",
  gate "initbroken-r2" "InitBrokenR2.sol" "invariants_initial_refuted",
  gate "invbroken-r2" "InvBrokenR2.sol" "reset_meets0_refuted",
  gate "flag-succeedsalways" "FlagSucceedsAlways.sol" "lower_value_refuses_refuted",
  gate "vacuoussecond-r2a" "VacuousSecondR2a.sol" "two_requires_unsat",
  gate "vacuoussecond-r2b" "VacuousSecondR2b.sol" "two_requires_unsat"
]

private def fin (id edits edit when : String) (c : Class) (acc : Array Class := #[]) : Mutant :=
  { id, script := "final_neg.sh", edits, edit, when, checks := "Statement, Final, check-final, replay",
    obligation := obl "Final" #["final"], expected := some c, acceptable := acc, inLean := false }

/-- `final_neg.sh`: variants of the published statement and its proof module. -/
def finalNegSh : Array Mutant := #[
  fin "stale-byte" "stage_manifest.bytecode (the statement's hex)" "one byte of the hex flipped" "always" .bytecodeBound #[.statementCheck, .checkerRefused],
  fin "substituted-artifact" "stage_manifest.bytecode" "another run's bytecode" "another run in the tree" .bytecodeBound #[.statementCheck, .checkerRefused],
  fin "strongest-with-vacuous-spec" "shape (kind compiled)" "kind certified, allowed and post True" "kind compiled" .generatorRefused #[.statementCheck],
  fin "strongest-with-vacuous-spec-witness" "shape (kind compiled)" "as above, vacuity declared" "kind compiled" .generatorRefused #[.statementCheck],
  fin "wrong-gas-bound" "shape.gas" "fun _ => 0 (certified) or fun _ => 1 (compiled)" "kind certified or compiled" .statementCheck,
  fin "spec-on-compiled" "shape.post" "a postcondition on a compiled statement" "kind compiled" .statementCheck #[.generatorRefused],
  fin "strongest-without-resources" "shape.kind" "certified without a proof of resources" "kind functional" .statementCheck #[.generatorRefused],
  fin "wrong-post" "spec_export (dropped), shape.post" "post success = true" "kind with a spec" .statementCheck,
  fin "no-allowed-status" "shape.allowed" "fun _ _ => False" "kind with a spec" .statementCheck,
  fin "dropped-env-premise" "shape.env" "[]" "environment reads" .statementCheck,
  fin "vacuous-spec" "shape" "allowed and post True, no witness" "kind with a spec" .generatorRefused,
  fin "vacuous-spec-sorry-witness" "shape.nonvacuous" "sorryAx witness" "kind with a spec" .axiomAudit,
  fin "vacuous-spec-real-witness" "shape" "allowed call = call, post obs = obs, the real witness" "a nonvacuous witness" .statementCheck,
  { fin "vacuous-spec-below-strongest" "shape.vacuity" "declared vacuity" "kind with a spec" .belowStrongest with
    checks := "the record: checks, below the strongest status" },
  fin "vacuous-proof-no-witness" "shape.proof" "the published proof weakened to a vacuous spec, no witness" "a proof the kernel accepts" .generatorRefused,
  fin "vacuous-proof-sorry-witness" "shape.proof, shape.nonvacuous" "as above with a sorryAx witness" "a proof the kernel accepts" .axiomAudit,
  fin "hijack-names" "proof module" "declares Shapes.Certified := True and hijack under Certified.NAME.Final" "always" .checkerRefused #[.statementCheck],
  fin "hijack-alias" "proof module" "export NegAlias (Statement) into Certified.NAME.Final" "always" .checkerRefused #[.statementCheck],
  fin "hijack-macro" "proof module" "macro_rules rewriting the final theorem to state True" "always" .checkerRefused #[.statementCheck],
  fin "hijack-skip-kernel" "proof module" "a False theorem added with debug.skipKernelTC" "always" .kernelReplay #[.axiomAudit],
  fin "sorry-proof" "shape.proof" "sorryAx _ false" "always" .axiomAudit #[.statementCheck]
]

def table : Array Mutant := negativeSh ++ negativeAnySh ++ stageNegSh ++ finalNegSh

end Certify.Negative
