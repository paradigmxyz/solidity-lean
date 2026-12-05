import Certify.Tests.Statement.FinalNegInfra
import Certify.Negative.Mutants

/-! # The final-neg test credits a refusal only from the record of the run that refused

`statement-final-neg` counted a variant as refused when `lean` reported an import it could not load
in the variant's file, then any error of a variant's module wherever it was, then a refusal bound to
a stage and a class. Each negative now names its sites (`intents`: a stage, the check there and the
declaration it fails on). The round before this one read which check refused a module from a
second elaboration of it (a probe), so a final that failed on an unrelated theorem was credited the
wrong gas bound by the probe's own proof check; and its kernel replay read only a one-line kernel
error, which the toolchain's `leanchecker` does not write. A refusal now counts only when the run
that refused shows it: the record that stage's own run logged (`Certify.Statement.Refusal`,
`stageSites`), the refusal record of check-final's result, `leanchecker`'s whole refusal
(`kernelRefusal?`).

* the verdicts: `lean`'s import failures, a timeout on a continuation line and an error only in
  another file are errors of the test; any other error in the file is `lean` refusing the module,
  whose check only its run's record says; check-final's result is read into a check and a
  declaration from its record (one Lean prints escaped read back), and a crash, two results, a
  refusal without a record, a record of a check it does not have or of a class not its check's
  are errors; `leanchecker`'s refusal is read whole, the toolchain's own transcript (a fixture
  captured from Lean 4.35) into its module, the declaration being replayed and the kernel's
  message, and a transcript of another form (the one-line form, a truncated one, one with no kernel
  line or an unquoted declaration), another module, or the kernel's deep recursion are errors; a
  stage's record is decoded into sites, and none (a corrupt import), two, another stage's, another
  file's, a check it does not have, or a record beside an error it does not account for (an
  unrelated theorem's) shows none;
* the statement's errors classified on real elaboration as `certify_statement` classifies them
  (`Certify.Statement.statementErrors`): a false `decide` in `bound` is `bytecode_decide` on
  `bound`, credited for the stale byte; in another declaration it is `other` on that declaration, as
  is an unrelated type mismatch, and a type mismatch in `bound` whose proposition holds; an unknown
  name is `unknown_name`;
* the expectations: every negative of a certified, a compiled and a functional run names a site,
  each a check's class on a declaration of the run's namespace (or the hostile module's
  `NegProof.fake`), the class the mutant table gives it among them; those that must check name none;
* every variant of a certified run through `mainWith` with stand-in tools: an import a module could
  not load fails the run, every variant an error of the test; the controls, each failing the run
  with no negative credited: a type mismatch in the statement (its record: `other` on `t`), an
  unrelated type mismatch in the final (no record: `certify_final` refused nothing), an unrelated
  theorem failing in the final while a probe would have reported the proof refused (no record, and
  no probe is compiled), an unrelated theorem failing beside the final's own refusal, a corrupt
  imported olean in the final (no run, no record), an unrelated false `decide` in the statement,
  the binding's check on another declaration, an unknown identifier in the final, memory running
  out; and the final's proof refused (its record: `proof` on `final`) credits exactly the seven
  negatives made for it;
* `cases`, which `lake exe certifyTest check-final` runs, on the toolchain's `lean` and
  `leanchecker`: a module importing a missing module is an error of the test; a type mismatch and a
  corrupt imported olean are `lean` refusing the module; the real `certify_statement` of the test
  run logs its own record, the generator's refusal of `Statement`; a real final importing that
  corrupt olean logs none; a real final whose unrelated theorem fails beside `certify_final`'s own
  record shows no site; the real `leanchecker` on the module that adds `NegProof.fake` with the
  kernel check off refuses it, read into the kernel replay of `NegProof.fake`, which credits the
  one negative made for it. -/

open Lean Certify.Statement Certify.Statement.FinalNeg Certify.Tests.Statement.FinalNegGates
open Certify.Tests.Statement.FinalNegInfra

namespace Certify.Tests.Statement.FinalNegDiag

def show_ : CheckerVerdict → String
  | .passed => "passed"
  | .refused sites why => s!"refused at {describeSites sites} ({headLine why})"
  | .broken why => s!"broken ({why})"

def showLean : LeanVerdict → String
  | .passed => "passed"
  | .refused why => s!"refused ({why})"
  | .broken why => s!"broken ({why})"

def showSites : Except String (Array Site) → String
  | .ok s => s!"sites [{", ".intercalate (s.toList.map (·.describe))}]"
  | .error e => s!"no site ({String.ofList (e.toList.take 120)})"

/-- The toolchain's message for `import Missing` (Lean 4.35), whole. -/
def missingPrefix (file : String) : String :=
  s!"{file}:1:0: error: unknown module prefix 'Missing'\n\nNo directory 'Missing' or file " ++
  "'Missing.olean' in the search path entries:\n\n/x/toolchain/lib/lean"

/-- Lean 4.35's message for a name the module does not know. -/
def unknownId (file : String) : String :=
  s!"{file}:1:20: error(lean.unknownIdentifier): Unknown identifier `Certified.fnx.Final.hijack`"

/-- The elaborator's message when memory runs out. -/
def outOfMemory (file : String) : String :=
  s!"{file}:1:0: error: (deterministic) excessive memory consumption detected at 'whnf' (limit: 8000)"

/-- Lean 4.35's message for an import whose olean is corrupt. -/
def corruptOlean (file : String) : String :=
  s!"{file}:1:0: error: failed to read file '/x/olean/fnx/Proofs.olean', invalid header"

/-- A false `decide` in a declaration of the statement other than the bytecode binding. -/
def unrelatedDecide (file : String) : String :=
  s!"{file}:3:0: error: Tactic `decide` proved that the proposition\n  Certified.fnx.Final.other = 0\nis false"

def fnx : Name := finalNs "fnx"

/-- The toolchain's `leanchecker` (Lean 4.35) on a module `fnx.Final` that adds `NegProof.fake : False`
with the kernel check switched off (the hostile proof module's declaration), exit 1, its output as
captured, byte for byte. -/
def realReplayTranscript : String :=
  "leanchecker found a problem in fnx.Final\n" ++
  "uncaught exception: while replaying declaration 'NegProof.fake':\n" ++
  "(kernel) declaration type mismatch, 'NegProof.fake' has type\n" ++
  "  True\n" ++
  "but it is expected to have type\n" ++
  "  False\n"

/-- check-final's result as JSON, with FIELDS. -/
def result (fields : List (String × Json)) : String := (Json.mkObj fields).compress

/-- info: unknown module prefix: broken (an import it could not load in v.lean: v.lean:1:0: error: unknown module prefix 'Missing')
unknown module prefix, whole: broken (an import it could not load in v.lean: v.lean:1:0: error: unknown module prefix 'Missing')
unknown package: broken (an import it could not load in v.lean: v.lean:1:0: error: unknown package 'Missing')
missing object file: broken (an import it could not load in v.lean: v.lean:1:0: error: object file '/x/olean/fnx/Proofs.olean' of module fnx.Proofs does not exist)
bad import: broken (an import it could not load in v.lean: v.lean:2:0: error: bad import 'fnx.Proofs')
timeout on a continuation line: broken (a resource limit in v.lean: v.lean:3:2: error: failed to synthesize)
a type mismatch over several lines: refused (v.lean:3:0: error: type mismatch)
a corrupt imported olean: refused (v.lean:1:0: error: failed to read file '/x/olean/fnx/Proofs.olean', invalid header)
an error only in another file: broken (exit 1 with no error in v.lean: w.lean:1:0: error: type mismatch)
checker, a crash with no result: broken (exit 1, 0 check-final results, not one: uncaught exception: (kernel) deep recursion detected)
checker, two results: broken (exit 1, 2 check-final results, not one: {"class":"checker_refused","command":"check-final","error":"the type of Certified.fnx.Final.final is not exactly Certified.fnx.Final.Statement: True","ok":false,"refusal":{"check":"final_type","class":"checker_refused","cls":null,"col":0,"d)
checker, a refusal without its record: broken (exit 1 with no refusal record: fresh-byte gate: x)
checker, a record of a check it does not have: broken (exit 1 with a refusal record it cannot read (the record names a check it does not have: decide): x)
checker, a record of a class not its check's: broken (exit 1 with a refusal record it cannot read (the record gives axiom_audit the class kernel_replay, not axiom_audit): x)
checker, exit 0 with a refusal: broken (exit 0 with a result whose ok is false: the type of Certified.fnx.Final.final is not exactly Certified.fnx.Final.Statement: True)
checker, the kernel's memory limit: broken (exit 1 at a resource limit, which is no refusal: the kernel stopped at a resource limit (memory) checking NegProof.fake again, which says nothing of it: (kernel) excessive memory consumption detected)
checker, the same stop recorded as round 8 recorded it: refused at kernel_replay on NegProof.fake (the kernel refuses NegProof.fake again: (kernel) excessive memory consumption detected)
checker, a pass: passed, listing [fnx.Statement, fnx.Final]
checker, fresh_byte_gate: refused at fresh_byte_gate on Certified.fnx.Final.runtimeBytes (fresh-byte gate: Certified.fnx.Final.runtimeBytes (4 bytes) is not the 4 bytes this run emitted); read back true
checker, statement_form: refused at statement_form on Certified.fnx.Final.Statement (statement form: the statement's first conjunct is not an equality of a List Nat with Certified.fnx.Final.runtimeBytes); read back true
checker, axiom_audit: refused at axiom_audit on Certified.fnx.Final.final (Certified.fnx.Final.final depends on axioms beyond propext, Classical.choice and Quot.sound: [sorryAx]); read back true
checker, kernel_replay: refused at kernel_replay on NegProof.fake (the kernel refuses NegProof.fake again: (kernel) declaration type mismatch, 'NegProof.fake' has type); read back true
checker, nonvacuity: refused at nonvacuity nonvacuity_missing on Certified.fnx.Final.satisfiable (nonvacuity: no theorem Certified.fnx.Final.satisfiable proves Certified.fnx.Final.Satisfiable: the headline is refused without its companion); read back true
checker, nonvacuity: refused at nonvacuity nonvacuity_failed on Certified.fnx.Final.satisfiable (nonvacuity: Certified.fnx.Final.satisfiable depends on axioms beyond propext, Classical.choice and Quot.sound: [sorryAx]); read back true
checker, foreign_name: refused at foreign_name on Certified.fnx.Final.hijack (Certified.fnx.Final.hijack is declared under the statement's namespace by a module other than the statement's and the final theorem's); read back true
checker, final_type: refused at final_type on Certified.fnx.Final.final (the type of Certified.fnx.Final.final is not exactly Certified.fnx.Final.Statement: True); read back true
checker, an escaped declaration: refused at axiom_audit on Certified.«acc4-flag».Final.final (x); read back true
replay, the real transcript: refused at kernel_replay on NegProof.fake (leanchecker found a problem in fnx.Final)
replay, the real transcript read whole: true
replay, the one-line form: broken (exit 1 without leanchecker's refusal (no declaration being replayed: uncaught exception: (kernel) declaration type mismatch, 'NegProof.fake' has type): leanchecker found a problem in fnx.Final)
replay, truncated after its first line: broken (exit 1 without leanchecker's refusal (1 line(s), not leanchecker's refusal): leanchecker found a problem in fnx.Final)
replay, no kernel line: broken (exit 1 without leanchecker's refusal (no kernel error: something else): leanchecker found a problem in fnx.Final)
replay, an unquoted declaration: broken (exit 1 without leanchecker's refusal (no declaration being replayed: uncaught exception: while replaying declaration NegProof.fake:): leanchecker found a problem in fnx.Final)
replay, another module: broken (exit 1 naming none of the variant's modules: leanchecker found a problem in fnx.Other)
replay, the kernel's deep recursion: broken (a resource limit in the kernel replay: deep recursion detected)
replay, the kernel's memory limit: broken (a resource limit in the kernel replay: excessive memory consumption detected)
replay, the memory limit under round 8's prefixes: false; now: true
stage, the run's error and its record: sites [statement bytecode_decide on Certified.fnx.Final.bound]
stage, no record (a corrupt import): no site (the statement's run logged 0 refusal records, not one)
stage, two records: no site (the statement's run logged 2 refusal records, not one)
stage, another stage's record: no site (the record is of the stage statement, not final)
stage, another file's record: no site (the statement's run logged 0 refusal records, not one)
stage, a check it does not have: no site (the record names a check it does not have: decide)
stage, an unrelated theorem's errors beside the record: no site (the module has 3 error(s) besides the record, the final's run 1: an error outside the stage's run) -/
#guard_msgs in
#eval show IO Unit from do
  let c (name : String) (s : String) : IO Unit := IO.println s!"{name}: {s}"
  c "unknown module prefix" (showLean (compileVerdict "v.lean" 1 "v.lean:1:0: error: unknown module prefix 'Missing'"))
  c "unknown module prefix, whole" (showLean (compileVerdict "v.lean" 1 (missingPrefix "v.lean")))
  c "unknown package" (showLean (compileVerdict "v.lean" 1 "v.lean:1:0: error: unknown package 'Missing'"))
  c "missing object file" (showLean (compileVerdict "v.lean" 1
    "v.lean:1:0: error: object file '/x/olean/fnx/Proofs.olean' of module fnx.Proofs does not exist"))
  c "bad import" (showLean (compileVerdict "v.lean" 1 "v.lean:2:0: error: bad import 'fnx.Proofs'"))
  c "timeout on a continuation line" (showLean (compileVerdict "v.lean" 1
    ("v.lean:3:2: error: failed to synthesize\n  Decidable p\n" ++ timeoutMsg)))
  c "a type mismatch over several lines" (showLean (compileVerdict "v.lean" 1
    "v.lean:3:0: error: type mismatch\n  rfl\nhas type\n  1 = 1 : Prop\nbut is expected to have type\n  1 = 2 : Prop"))
  c "a corrupt imported olean" (showLean (compileVerdict "v.lean" 1 (corruptOlean "v.lean")))
  c "an error only in another file" (showLean (compileVerdict "v.lean" 1 "w.lean:1:0: error: type mismatch"))
  let typeLine := checkerLine ⟨.checker, .finalType, fnx ++ `final⟩
  c "checker, a crash with no result" (show_ (checkerVerdict 1 "uncaught exception: (kernel) deep recursion detected"))
  c "checker, two results" (show_ (checkerVerdict 1 (typeLine ++ "\n" ++ typeLine)))
  c "checker, a refusal without its record" (show_ (checkerVerdict 1 (result [("ok", false), ("command", "check-final"),
    ("error", "fresh-byte gate: x"), ("class", "bytecode_bound")])))
  c "checker, a record of a check it does not have" (show_ (checkerVerdict 1 (result [("ok", false),
    ("command", "check-final"), ("error", "x"), ("refusal", Json.mkObj [("decl", toJson #["Certified", "fnx", "Final", "final"]), ("line", 0), ("col", 0),
      ("check", "decide"), ("class", "axiom_audit")])])))
  c "checker, a record of a class not its check's" (show_ (checkerVerdict 1 (result [("ok", false),
    ("command", "check-final"), ("error", "x"), ("refusal", Json.mkObj [("decl", toJson #["Certified", "fnx", "Final", "final"]), ("line", 0), ("col", 0),
      ("check", "axiom_audit"), ("class", "kernel_replay")])])))
  c "checker, exit 0 with a refusal" (show_ (checkerVerdict 0 typeLine))
  -- The checker's replay stopped by the kernel's memory limit: its record is the resource check,
  -- no refusal. Round 8 recorded the same stop as the kernel refusing the declaration, credited.
  c "checker, the kernel's memory limit" (show_ (checkerVerdict 1 (checkerResult .resource `NegProof.fake
    "the kernel stopped at a resource limit (memory) checking NegProof.fake again, which says nothing of it: (kernel) excessive memory consumption detected")))
  c "checker, the same stop recorded as round 8 recorded it" (show_ (checkerVerdict 1 (checkerResult .kernelReplay `NegProof.fake
    "the kernel refuses NegProof.fake again: (kernel) excessive memory consumption detected")))
  c "checker, a pass" s!"{show_ (checkerVerdict 0 (listed "/ov"))}, listing {overlayModules (listed "/ov") "/ov/"}"
  for s in [(⟨.checker, .freshByteGate, fnx ++ `runtimeBytes⟩ : Site), ⟨.checker, .statementForm, fnx ++ `Statement⟩,
      ⟨.checker, .axiomAudit, fnx ++ `final⟩,
      ⟨.checker, .kernelReplay, `NegProof.fake⟩, ⟨.checker, .nonvacuity .nonvacuityMissing, fnx ++ `satisfiable⟩,
      ⟨.checker, .nonvacuity .nonvacuityFailed, fnx ++ `satisfiable⟩, ⟨.checker, .foreignName, fnx ++ `hijack⟩,
      ⟨.checker, .finalType, fnx ++ `final⟩] do
    let v := checkerVerdict 1 (checkerLine s)
    c s!"checker, {s.check.id}" s!"{show_ v}; read back {v == .refused #[s] (String.ofList ((checkerMessage s).toList.take 240))}"
  let acc := finalNs "acc4-flag"
  let esc := checkerVerdict 1 (checkerResult .axiomAudit (acc ++ `final) "x")
  c "checker, an escaped declaration" s!"{show_ esc}; read back {esc == .refused #[⟨.checker, .axiomAudit, acc ++ `final⟩] "x"}"
  c "replay, the real transcript" (show_ (replayVerdict ["fnx.Final"] 1 realReplayTranscript))
  let kmsg := "declaration type mismatch, 'NegProof.fake' has type\n  True\nbut it is expected to have type\n  False"
  c "replay, the real transcript read whole" (toString (match kernelRefusal? realReplayTranscript with
    | .ok k => k == ({ module := "fnx.Final", decl := `NegProof.fake, kernel := kmsg } : KernelRefusal)
    | .error _ => false))
  c "replay, the one-line form" (show_ (replayVerdict ["fnx.Final"] 1
    "leanchecker found a problem in fnx.Final\nuncaught exception: (kernel) declaration type mismatch, 'NegProof.fake' has type\n  True"))
  c "replay, truncated after its first line" (show_ (replayVerdict ["fnx.Final"] 1 "leanchecker found a problem in fnx.Final\n"))
  c "replay, no kernel line" (show_ (replayVerdict ["fnx.Final"] 1
    "leanchecker found a problem in fnx.Final\nuncaught exception: while replaying declaration 'NegProof.fake':\nsomething else"))
  c "replay, an unquoted declaration" (show_ (replayVerdict ["fnx.Final"] 1
    "leanchecker found a problem in fnx.Final\nuncaught exception: while replaying declaration NegProof.fake:\n(kernel) declaration type mismatch"))
  c "replay, another module" (show_ (replayVerdict ["fnx.Final"] 1 (replayRefusal "fnx.Other" `NegProof.fake)))
  c "replay, the kernel's deep recursion" (show_ (replayVerdict ["fnx.Final"] 1
    "leanchecker found a problem in fnx.Final\nuncaught exception: while replaying declaration 'NegProof.fake':\n(kernel) deep recursion detected\n"))
  c "replay, the kernel's memory limit" (show_ (replayVerdict ["fnx.Final"] 1
    "leanchecker found a problem in fnx.Final\nuncaught exception: while replaying declaration 'NegProof.fake':\n(kernel) excessive memory consumption detected\n"))
  -- Fail first: the prefixes round 8 read as a resource limit do not match the kernel's memory limit.
  let mem := "excessive memory consumption detected"
  let r8 := ["deep recursion", "(deterministic) timeout", "deterministic timeout", "interrupted"].any (mem.startsWith ·)
  c "replay, the memory limit under round 8's prefixes" s!"{r8}; now: {kernelResource mem}"
  let bound : Site := ⟨.statement, .bytecodeDecide, fnx ++ `bound⟩
  let fin : Site := ⟨.final, .proof, fnx ++ `final⟩
  c "stage, the run's error and its record" (showSites (stageSites .statement "p.lean" (refusalText bound "p.lean")))
  c "stage, no record (a corrupt import)" (showSites (stageSites .statement "p.lean" (corruptOlean "p.lean")))
  c "stage, two records" (showSites (stageSites .statement "p.lean"
    (refusalText bound "p.lean" ++ "\n" ++ stageRecord .statement #[(.bytecodeDecide, fnx ++ `bound)] "p.lean")))
  c "stage, another stage's record" (showSites (stageSites .final "p.lean" (refusalText bound "p.lean")))
  c "stage, another file's record" (showSites (stageSites .statement "p.lean" (refusalText bound "q.lean")))
  c "stage, a check it does not have" (showSites (stageSites .statement "p.lean"
    (stageError bound "p.lean" ++ "\n" ++ "p.lean:5:0: error: {\"stage_refusal\":\"statement\",\"errors\":[{\"decl\":[\"Certified\",\"fnx\",\"Final\",\"bound\"]," ++
      "\"check\":\"decide\",\"class\":\"bytecode_bound\",\"line\":0,\"col\":0}]}")))
  c "stage, an unrelated theorem's errors beside the record" (showSites (stageSites .final "p.lean"
    (mismatch "p.lean" ++ "\n" ++ refusalText fin "p.lean")))

/-- The labels of the test run's variants. -/
def labels : Array String := testVariants.map (·.label)

/-- The negatives of the run NAME a site is made for, of the test run's labels. -/
def credited (name : String) (s : Site) : Array String := labels.filter fun l => (intents name l).contains s

set_option hygiene false in
open Elab Command in
/-- DECLS elaborated in the namespace of the run NAME as `certify_statement` elaborates a plan's
declarations (`Certify.elabDeclCommand`), their errors classified as its record classifies them
(`Certify.Statement.statementErrors`), leaving no declaration or message behind: each error's site,
the negatives that site is made for. -/
def recordDecls (name : String) (decls : Array Syntax) : CommandElabM String :=
  synchronously <| withoutModifyingEnv do
    let ns := finalNs name
    let saved := (← get).messages
    let n0 ← Certify.messageCount
    Certify.declSpans.set #[]
    withNamespace ns do
      for d in decls do Certify.elabDeclCommand d
    let errs ← statementErrors ns decls n0
    modify fun s => { s with messages := saved }
    let sites := errs.filterMap fun e => (e.read.toOption).map fun (c, d) => (⟨.statement, c, d⟩ : Site)
    return s!"{describeSites sites}; credited {(sites.flatMap (credited name)).toList}"

end Certify.Tests.Statement.FinalNegDiag

open Certify.Tests.Statement.FinalNegDiag in
/-- info: bound, its decide false: bytecode_decide on Certified.fnx.Final.bound; credited [stale-byte]
another declaration, its decide false: other on Certified.fnx.Final.other; credited []
an unrelated type mismatch: other on Certified.fnx.Final.t, other on Certified.fnx.Final.t; credited []
bound, a type mismatch whose proposition holds: other on Certified.fnx.Final.bound; credited []
bound, an unknown name: unknown_name on Certified.fnx.Final.bound; credited [] -/
#guard_msgs in
set_option hygiene false in
run_cmd do
  let mut out : Array String := #[]
  out := out.push ("bound, its decide false: " ++ (← recordDecls "fnx"
    #[← `(command| theorem bound : ([96, 128] : List Nat) = [96, 129] := @of_decide_eq_true _ (instDecidableEqList _ _) (by decide +kernel))]))
  out := out.push ("another declaration, its decide false: " ++ (← recordDecls "fnx"
    #[← `(command| theorem other : ([96, 128] : List Nat) = [96, 129] := @of_decide_eq_true _ (instDecidableEqList _ _) (by decide +kernel))]))
  out := out.push ("an unrelated type mismatch: " ++ (← recordDecls "fnx" #[← `(command| theorem t : 1 = 2 := rfl)]))
  out := out.push ("bound, a type mismatch whose proposition holds: " ++ (← recordDecls "fnx"
    #[← `(command| theorem bound : ([96] : List Nat) = [96] := (rfl : 1 = 1))]))
  out := out.push ("bound, an unknown name: " ++ (← recordDecls "fnx" #[← `(command| theorem bound : ([96] : List Nat) = [96] := hijack)]))
  logInfo ("\n".intercalate out.toList)

namespace Certify.Tests.Statement.FinalNegDiag

/-- The test's run under each kind of statement: certified (`config`), compiled, and functional with
an environment premise and a non-vacuity witness. -/
def configs : List (String × String) :=
  let cfg (shape : String) : String := "{\"name\": \"fnx\", \"contract\": \"C\", \"hex\": \"60806040\", \"shape\": {" ++ shape ++ "}}"
  [("certified", config),
   ("compiled", cfg "\"kind\": \"compiled\", \"proof_module\": \"fnx.Proofs\", \"proof\": \"fnx_proof\", \"gas\": \"fun _ => 7\""),
   ("functional", cfg ("\"kind\": \"functional\", \"proof_module\": \"fnx.Proofs\", \"proof\": \"fnx_proof\", " ++
     "\"gas\": \"fun _ => 7\", \"env\": [\"e\"], \"nonvacuous\": \"nv\""))]

/-- info: certified: 15 variants, 13 negatives; each names a site true; each a check's class true; each on the run's declarations true; the table's class among them true; none for those that must check true
compiled: 13 variants, 12 negatives; each names a site true; each a check's class true; each on the run's declarations true; the table's class among them true; none for those that must check true
functional: 15 variants, 13 negatives; each names a site true; each a check's class true; each on the run's declarations true; the table's class among them true; none for those that must check true -/
#guard_msgs in
#eval show IO Unit from do
  for (k, j) in configs do
    let cfg ← IO.ofExcept (Json.parse j >>= fromJson? (α := Config))
    let vs := variants cfg (some "60806041")
    let neg := vs.filter (!mustCheck ·.label)
    let sites (v : Variant) := intents cfg.name v.label
    let named := neg.all fun v => !(sites v).isEmpty
    let checks := vs.all fun v => (sites v).all (·.check.cls.isCheck)
    let ns := finalNs cfg.name
    let decls := vs.all fun v => (sites v).all fun s => (ns.isPrefixOf s.decl && s.decl != ns) || s.decl == `NegProof.fake
    let table := neg.all fun v =>
      match (Certify.Negative.finalNegSh.find? (·.id == v.label)).bind (·.expected) with
      | some c => (sites v).any (·.check.cls == c)
      | none => false
    let must := (vs.filter (mustCheck ·.label)).all fun v => (sites v).isEmpty
    IO.println (s!"{k}: {vs.size} variants, {neg.size} negatives; each names a site {named}; " ++
      s!"each a check's class {checks}; each on the run's declarations {decls}; the table's class among them {table}; none for those that must check {must}")

/-- The report the probe of the round before this one gave for a final whose proof it refused (an
info message of `ProbeFinal.lean`): what credited the wrong gas bound while the final itself failed
on an unrelated theorem. The test answers it for any probe file, which the harness must never
compile. -/
def oldProbeReport (file : String) : String :=
  s!"{file}:1:0: info: " ++ "{\"probe\":\"final-neg\",\"stage\":\"final\",\"errors\":[{\"decl\":[\"Certified\",\"fnx\",\"Final\",\"final\"],\"check\":\"proof\",\"line\":0,\"col\":0}]}"

/-- `lean` failing the module STEM.lean of every variant but the two that must check with MESSAGE
(given the file), answering any probe file (`Probe*.lean`) with the old probe's refusal of the
proof, and compiling the rest. -/
def failing (stem : String) (message : String → String) : String → String → UInt32 × String :=
  fun label file =>
    if must label then (0, "")
    else if ((System.FilePath.mk file).fileName.getD "").startsWith "Probe" then (0, oldProbeReport file)
    else if file.endsWith s!"/{stem}.lean" then (1, message file)
    else (0, "")

/-- MESSAGE (given the file) followed by the record of STAGE's run with ERRORS. -/
def withRecord (message : String → String) (stage : Stage) (errors : Array (Check × Name)) : String → String :=
  fun f => message f ++ "\n" ++ stageRecord stage errors f

def scenarios : List (String × Tools) := [
  ("missing-import-only final-neg", { compile := failing "Statement" missingPrefix }),
  ("unknown package in the final", { compile := failing "Final" fun f =>
      s!"{f}:1:0: error: unknown package 'fnx'" }),
  ("missing object file in the companion", { compile := failing "Companion" fun f =>
      s!"{f}:2:0: error: object file '/x/olean/fnx/Satisfiable.olean' of module fnx.Satisfiable does not exist" }),
  ("bad import in the statement", { compile := failing "Statement" fun f =>
      s!"{f}:1:0: error: bad import 'fnx.Proofs'" }),
  ("control: a type mismatch in the statement",
    { compile := failing "Statement" (withRecord mismatch .statement #[(.other, fnx ++ `t), (.other, fnx ++ `t)]) }),
  ("control: an unrelated type mismatch in the final", { compile := failing "Final" mismatch }),
  ("control: an unrelated theorem fails in the final, a probe refusing the proof", { compile := failing "Final" mismatch }),
  ("control: an unrelated theorem fails beside the final's refusal",
    { compile := failing "Final" (fun f => mismatch f ++ "\n" ++ refusalText ⟨.final, .proof, fnx ++ `final⟩ f) }),
  ("control: a corrupt imported olean in the final", { compile := failing "Final" corruptOlean }),
  ("control: an unrelated false decide in the statement",
    { compile := failing "Statement" (withRecord unrelatedDecide .statement #[(.other, fnx ++ `other)]) }),
  ("control: the binding's decide on another declaration",
    { compile := failing "Statement" (withRecord unrelatedDecide .statement #[(.bytecodeDecide, fnx ++ `other)]) }),
  ("control: an unknown identifier in the final",
    { compile := failing "Final" (withRecord unknownId .final #[(.unknownName, fnx ++ `final)]) }),
  ("control: memory running out in the final", { compile := failing "Final" outOfMemory }),
  ("the final's proof refused", { compile := failing "Final" (refusalText ⟨.final, .proof, fnx ++ `final⟩) })]

/-- The files under DIR, recursively. -/
partial def files (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut out := #[]
  for e in ← dir.readDir do
    if ← e.path.isDir then out := out ++ (← files e.path) else out := out.push e.path
  return out

/-- info: missing-import-only final-neg: ok false, failed 12 of 14, credited [], probes compiled 0; stale-byte: error: the test could not compile the statement
unknown package in the final: ok false, failed 12 of 14, credited [], probes compiled 0; stale-byte: error: the test could not compile the final
missing object file in the companion: ok false, failed 12 of 14, credited [], probes compiled 0; stale-byte: error: the test could not compile the companion
bad import in the statement: ok false, failed 12 of 14, credited [], probes compiled 0; stale-byte: error: the test could not compile the statement
control: a type mismatch in the statement: ok false, failed 12 of 14, credited [], probes compiled 0; stale-byte: error: the statement refused it with other on Certified.fnx.Final.t, other on Certified.fnx.Final.t, not a refusal it is made for
control: an unrelated type mismatch in the final: ok false, failed 12 of 14, credited [], probes compiled 0; stale-byte: error: the final refused it, but its run's record shows no check: the final's run logged 0 refusal records, not one
control: an unrelated theorem fails in the final, a probe refusing the proof: ok false, failed 12 of 14, credited [], probes compiled 0; stale-byte: error: the final refused it, but its run's record shows no check: the final's run logged 0 refusal records, not one
control: an unrelated theorem fails beside the final's refusal: ok false, failed 12 of 14, credited [], probes compiled 0; stale-byte: error: the final refused it, but its run's record shows no check: the module has 3 error(s) besides the record, the final's run 1: an error outside the stage's run
control: a corrupt imported olean in the final: ok false, failed 12 of 14, credited [], probes compiled 0; stale-byte: error: the final refused it, but its run's record shows no check: the final's run logged 0 refusal records, not one
control: an unrelated false decide in the statement: ok false, failed 12 of 14, credited [], probes compiled 0; stale-byte: error: the statement refused it with other on Certified.fnx.Final.other, not a refusal it is made for
control: the binding's decide on another declaration: ok false, failed 12 of 14, credited [], probes compiled 0; stale-byte: error: the statement refused it with bytecode_decide on Certified.fnx.Final.other, not a refusal it is made for
control: an unknown identifier in the final: ok false, failed 12 of 14, credited [], probes compiled 0; stale-byte: error: the final refused it with unknown_name on Certified.fnx.Final.final, not a refusal it is made for
control: memory running out in the final: ok false, failed 12 of 14, credited [], probes compiled 0; stale-byte: error: the test could not compile the final
the final's proof refused: ok false, failed 5 of 14, credited [wrong-gas-bound, wrong-post, no-allowed-status, vacuous-spec-sorry-witness, hijack-names, hijack-alias, sorry-proof], probes compiled 0; stale-byte: error: the final refused it with proof on Certified.fnx.Final.final, not a refusal it is made for -/
#guard_msgs in
#eval show IO Unit from do
  let dir ← IO.FS.createTempDir
  try
    IO.FS.writeFile (dir / "config.json") config
    IO.FS.writeFile (dir / "s.imports") "import fnx.Proofs\n"
    IO.FS.writeFile (dir / "f.imports") "import fnx.Proofs\n"
    IO.FS.createDirAll (dir / "pkg" / "fnx")
    for (name, t) in scenarios do
      let work := dir / "work" / ((name.replace " " "-").replace ":" "").replace "," ""
      let (out, _) ← IO.FS.withIsolatedStreams (mainWith (harness (dir / "pkg") t)
        [(dir / "config.json").toString, (dir / "s.imports").toString, (dir / "f.imports").toString,
          "check_final.lean", work.toString])
      let probes := (← files work).filter fun p => (p.fileName.getD "").startsWith "Probe"
      match Json.parse out >>= fromJson? (α := RunResult) with
      | .error e => IO.println s!"{name}: no result: {e}"
      | .ok r =>
        let credited := (r.variants.filter fun v => !v.refused_by.startsWith "error" && !mustCheck v.variant).map (·.variant)
        IO.println s!"{name}: ok {r.ok}, failed {r.failed} of {r.variants.size}, credited {credited.toList}, probes compiled {probes.size}; stale-byte: {by_ r "stale-byte"}"
  finally
    IO.FS.removeDirAll dir

/-- The toolchain's `lean` (LEAN) and `leanchecker` (beside it) on modules in TMP: one importing a
module that does not exist must be an error of the test; a type mismatch and an import of a corrupt
olean are `lean` refusing the module; the real `certify_statement` of the test run must log its own
record, the generator's refusal of its `Statement`; a real final importing that corrupt olean
(the package's modules on the inherited `LEAN_PATH`) must log none, and a real final whose unrelated
theorem fails beside `certify_final`'s record must show no site, so that no negative is credited;
the real `leanchecker` on the module adding `NegProof.fake` with the kernel check off must refuse
it, read as the kernel replay of `NegProof.fake`, credited to exactly the negative made for it.
Each case is its name, whether it holds and the verdict. -/
def cases (lean : String) (tmp : System.FilePath) : IO (Array (String × Bool × String)) := do
  let d := tmp / "final-neg-diag"
  if ← d.pathExists then IO.FS.removeDirAll d
  IO.FS.createDirAll d
  let d ← IO.FS.realPath d
  let pkg := (← IO.getEnv "LEAN_PATH").getD ""
  let exec (file src lp : String) : IO (UInt32 × String) := do
    IO.FS.writeFile (d / file) src
    let env : Array (String × Option String) := #[("LEAN_PATH", some lp), (refusalRecordVar, some "1")]
    let o ← IO.Process.output { cmd := lean, args := #[file], cwd := d, env }
    return (o.exitCode, o.stdout ++ o.stderr)
  let one (file src : String) (lp : String := "") : IO LeanVerdict := do
    let (c, o) ← exec file src lp
    return compileVerdict file c o
  -- an olean whose header is not one
  IO.FS.writeFile (d / "Corrupt.olean") "olean"
  let v ← one "v.lean" "import Missing.Module\n"
  let w ← one "w.lean" "theorem t : 1 = 2 := rfl\n"
  let x ← one "x.lean" "import Corrupt\n" d.toString
  let (sc, so) ← exec "st.lean" ("import Certify.Statement.Command\n\ncertify_statement " ++ rawLit config ++ "\n") pkg
  let sv := compileVerdict "st.lean" sc so
  let ss := stageSites .statement "st.lean" so
  let (_, po) ← exec "pc.lean" ("import Corrupt\nimport Certify.Statement.Command\n\ncertify_final " ++
    rawLit config ++ "\n") s!"{d}:{pkg}"
  let ps := stageSites .final "pc.lean" po
  let (_, uo) ← exec "uf.lean" ("import Certify.Statement.Command\n\ntheorem unrelated : (1 : Nat) = 2 := rfl\n\ncertify_final " ++
    rawLit config ++ "\n") pkg
  let us := stageSites .final "uf.lean" uo
  let ur := ((fileErrors "uf.lean" uo).filterMap fun e => match leanHeader? ((e.splitOn "\n").headD "") with
    | some (_, _, msg) => (Json.parse msg >>= fromJson? (α := StageRefusal)).toOption
    | none => none).length
  -- the hostile module that adds NegProof.fake with the kernel check off, compiled, then the
  -- toolchain's leanchecker on it (with the toolchain first on PATH, as under `lake env`)
  IO.FS.createDirAll (d / "src" / "fnr"); IO.FS.createDirAll (d / "olean" / "fnr")
  IO.FS.writeFile (d / "src" / "fnr" / "Final.lean") ("import Lean\n" ++
    "open Lean Elab Command Term Meta in\nrun_cmd liftTermElabM do\n  let opt := Name.mkStr (Name.mkStr .anonymous \"debug\") \"skipKernelTC\"\n" ++
    "  withOptions (·.setBool opt true) do\n    addDecl (.thmDecl { name := `NegProof.fake, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })\n")
  let kargs := #["--root=src", "-o", "olean/fnr/Final.olean", "-i", "olean/fnr/Final.ilean", "src/fnr/Final.lean"]
  let k ← IO.Process.output { cmd := lean, cwd := d, args := kargs }
  let bin := ((System.FilePath.mk lean).parent.getD ".")
  let path := s!"{bin}:{(← IO.getEnv "PATH").getD ""}"
  let renv : Array (String × Option String) := #[("LEAN_PATH", some (d / "olean").toString), ("PATH", some path)]
  let rc ← IO.Process.output { cmd := (bin / "leanchecker").toString, args := #["fnr.Final"], cwd := d, env := renv }
  let rv := replayVerdict ["fnr.Final"] rc.exitCode (rc.stdout ++ rc.stderr)
  let site : Site := ⟨.replay, .kernelReplay, `NegProof.fake⟩
  let rlabels := labels.filter fun l => (intents "fnr" l).contains site
  let refused (v : LeanVerdict) : Bool := v matches .refused _
  return #[
    ("final-neg: the toolchain's lean on a missing import is an error of the test, not a refusal",
      (match v with | .broken why => Certify.mentions why "unknown module prefix" | _ => false), showLean v),
    ("final-neg: the toolchain's lean on a type mismatch refuses the module, its check the stage's record to say",
      refused w, showLean w),
    ("final-neg: the toolchain's lean on a corrupt imported olean refuses the module, its check the stage's record to say",
      refused x, showLean x),
    ("final-neg: the real certify_statement of the test run logs its own record, the generator's refusal of its Statement",
      refused sv && (match ss with | .ok s => s == #[⟨.statement, .generator, fnx ++ `Statement⟩] | .error _ => false),
      s!"{showLean sv}; {showSites ss}"),
    ("final-neg: a real final importing a corrupt olean logs no record, so no negative is credited",
      ps matches .error _, showSites ps),
    ("final-neg: a real final whose unrelated theorem fails beside certify_final's own record shows no site",
      ur == 1 && us matches .error _, s!"records {ur}; {showSites us}"),
    ("final-neg: the toolchain's leanchecker refuses NegProof.fake, read whole as its kernel replay, credited to hijack-skip-kernel alone",
      k.exitCode == 0 && rc.exitCode == 1 && (match rv with | .refused s _ => s == #[site] | _ => false) &&
        rlabels == #["hijack-skip-kernel"],
      s!"lean {k.exitCode}; leanchecker {rc.exitCode}: {show_ rv}; credited {rlabels.toList}")]

end Certify.Tests.Statement.FinalNegDiag
