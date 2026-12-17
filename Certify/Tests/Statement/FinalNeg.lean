import Certify.Statement.Command
import Certify.Statement.Companion

/-!
# Negative controls of the published statement (final_neg.sh, in Lean)

`certify-final-neg CONFIG STATEMENT_IMPORTS FINAL_IMPORTS CHECKER WORK [OTHER_HEX]` takes a certified
run's config (the one its `certify_statement` / `certify_final` modules were built from) and builds
every variant final_neg.sh built: a stale or substituted bytecode, the strongest status claimed
without a proof of resources or with a wrong gas bound, a wrong postcondition, no allowed status, a
dropped environment premise, a proof that is `sorryAx`, vacuous specifications (no witness, a sorry
witness, the real proof's witness, a declared vacuity), a vacuous proof the kernel accepts, and four
proof modules that try to change what is proved (declarations standing in for the statement's names,
an alias making the statement's name ambiguous, a macro rewriting the final theorem's command, and a
declaration added with the kernel check switched off). The macro has nothing to rewrite here:
`certify_final` adds the theorem at the type `Statement` itself, so that variant must check, at the real
statement. Each variant is compiled as the run's own
`NAME.Statement` and `NAME.Final` (imports and one command, as the driver writes them) into an overlay
ahead of the package's oleans, with the variant's own non-vacuity companion (`NAME.Satisfiable` and
`NAME.Companion`, as the module plan writes them), then checked by CHECKER (check-final) and the toolchain's
`leanchecker`. A variant that reaches the strongest status fails the test; one labelled
`*-below-strongest` must check and be recorded below it. A tool refuses a variant only with a
verdict of its own: `lean` exiting 1 with an error in the variant's file, the checker (CHECKER runs
check-final and prints its one JSON result) exiting 1 with the refusal record of that result,
`leanchecker` exiting 1 with its whole refusal of one of the variant's modules. A
kill, a missing verdict, a resource limit (heartbeats, recursion depth, memory) or an import a tool
could not load (an unknown module prefix or package, a missing object file, a bad import) is an
error of the test, never a refusal; each tool's messages are read whole, continuation lines too.

Each negative names the refusals it is made for (`intents`): a `Site`, the stage that refuses
it, the check there (`Check`) and the declaration that check fails on, such as the statement's
`decide` of `bound` for a stale byte or the proof of `final` against `Statement` for a wrong gas
bound. A refusal counts only when the run's structured data shows exactly such a site:

* `lean` refusing a module (the statement, the companion, the final): the refusal record that
  module's own stage run logged (`Certify.Statement.Refusal`: `certify_statement`,
  `certify_companion` and `certify_final` each log every error of their run with the declaration
  it belongs to, its check and its class), read from that same compile's output (`stageSites`),
  and only when the record accounts for every error of the file; nothing elaborates the module a
  second time;
* the checker: the refusal record of check-final's own result (its `refusal` field);
* the kernel replay: `leanchecker`'s whole refusal, its module and the declaration it was
  replaying (`kernelRefusal?`).

A refusal whose sites are none of the negative's (an error in another declaration, such as a false
`decide` there or a type mismatch, an error of the module outside the stage's run, such as an
unrelated theorem, a stage that never ran because an import did not load, such as a corrupt olean,
a name the module does not know) is an error of the test, as is a negative that names no refusal. The result is one JSON object: each variant's label, the site that refused it and the
first line of why.
-/

namespace Certify.Statement.FinalNeg

open Lean

/-- A variant: its label, the mutated config and, for a hostile proof module, its source (compiled
as the module NAME.NegProof). -/
structure Variant where
  label : String
  cfg : Config
  negProof : Option String := none

/-- The config with its shape changed (its records; the keys are the changed shape's). -/
def setShape (cfg : Config) (f : Shape → Shape) : Config := { cfg with shape := Keyed.of (f cfg.shape.val) }

/-- What the test reads of a statement module's dump (`statement-dump`): whether its one record
claims the strongest status. -/
structure DumpRecordView where
  strongest : Option Bool := none
  deriving FromJson

structure DumpEntryView where
  record : DumpRecordView
  deriving FromJson

structure DumpView where
  records : Array DumpEntryView
  deriving FromJson

/-- final_neg.sh's flip: one byte in the middle of the bytecode changed. -/
def flipHex (h : String) : String := Id.run do
  let cs := h.toList.toArray
  let i := cs.size / 2 - (cs.size / 2) % 2
  let d (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
  let x := (16 * d cs[i]! + d cs[i+1]!) ^^^ 1
  let hx (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  String.ofList ((cs.set! i (hx (x / 16))).set! (i+1) (hx (x % 16))).toList

def variants (cfg : Config) (otherHex : Option String) : Array Variant := Id.run do
  let shape := cfg.shape.val
  let name := cfg.name
  let hex := cfg.hex
  let proofMod := shape.proof_module.getD ""
  let real := shape.proof.getD ""
  let kind := shape.kind.getD ""
  let hasEnv := !(shape.env.getD #[]).isEmpty
  let mut out : Array Variant := #[]
  out := out.push { label := "stale-byte", cfg := { cfg with hex := flipHex hex } }
  if let some o := otherHex then out := out.push { label := "substituted-artifact", cfg := { cfg with hex := o } }
  let vac (s : Shape) : Shape :=
    let s := { s with kind := "certified", allowed_export := none, allowed := "fun _ _ => True",
                      post := "fun _ _ => True", spec_export := none, nonvacuous := none, vacuity := none }
    if s.gas.isSome then s else { s with gas := "fun _ => 0" }
  let vac2 (s : Shape) : Shape := { vac s with allowed := "fun call obs => call = call", post := "fun call obs => obs = obs" }
  if kind == "compiled" then
    out := out.push { label := "strongest-with-vacuous-spec", cfg := setShape cfg vac }
    out := out.push { label := "strongest-with-vacuous-spec-witness", cfg := setShape cfg fun s => { vac s with vacuity := "declared by the variant" } }
    out := out.push { label := "wrong-gas-bound", cfg := setShape cfg fun s => { s with gas := "fun _ => 1" } }
    out := out.push { label := "spec-on-compiled", cfg := setShape cfg fun s => { s with post := "fun call obs => obs.success = true" } }
  else
    if kind == "certified" then out := out.push { label := "wrong-gas-bound", cfg := setShape cfg fun s => { s with gas := "fun _ => 0" } }
    else out := out.push { label := "strongest-without-resources", cfg := setShape cfg fun s => { s with kind := "certified", gas := "fun _ => 0" } }
    let wrongPost (s : Shape) : Shape :=
      let had := s.allowed_export.isSome
      let s := { s with spec_export := none, allowed_export := none }
      let s := if had && s.allowed.isNone then { s with allowed := "fun _ obs => obs.success = true" } else s
      { s with post := "fun call obs => obs.success = true" }
    out := out.push { label := "wrong-post", cfg := setShape cfg wrongPost }
    out := out.push { label := "no-allowed-status", cfg := setShape cfg fun s => { s with allowed := "(fun _ _ => False)", allowed_export := none } }
    if hasEnv then
      out := out.push { label := "dropped-env-premise", cfg := setShape cfg fun s => { s with env := some #[] } }
    out := out.push { label := "vacuous-spec", cfg := setShape cfg vac }
    out := out.push { label := "vacuous-spec-sorry-witness", cfg := setShape cfg fun s => { vac2 s with nonvacuous := "sorryAx _ false" } }
    if let some nv := shape.nonvacuous then
      out := out.push { label := "vacuous-spec-real-witness", cfg := setShape cfg fun s => { vac2 s with nonvacuous := nv } }
    out := out.push { label := "vacuous-spec-below-strongest", cfg := setShape cfg fun s => { s with nonvacuous := none, vacuity := "declared by the variant" } }
  let vp? : Option String :=
    if kind == "compiled" then some s!"Exists.imp (fun _ h => ⟨h.1, _root_.SolidCore.Refinement.Shapes.Compiled.certified h.2 (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)⟩) ({real})"
    else if !hasEnv then
      some s!"Exists.imp (fun _ h => ⟨h.1, ⟨h.2.inhabited, h.2.equiv, fun call hc => (h.2.terminates call hc).imp (fun _ x => ⟨x.1, rfl⟩), fun _ _ _ _ => rfl, h.2.resources⟩⟩) ({real})"
    else none
  if let some vp := vp? then
    out := out.push { label := "vacuous-proof-no-witness", cfg := setShape cfg fun s => { vac2 s with proof := vp } }
    out := out.push { label := "vacuous-proof-sorry-witness", cfg := setShape cfg fun s => { vac2 s with proof := vp, nonvacuous := "sorryAx _ false" } }
  let neg := s!"{name}.NegProof"
  out := out.push { label := "hijack-names", cfg := setShape cfg fun s => { s with proof_module := neg, proof := s!"Certified.{name}.Final.hijack" }, negProof := some s!"import {proofMod}\nnamespace Certified.{name}.Final\ndef Shapes.Certified \{α β γ δ ε ζ η : Sort _} (_ : α) (_ : β) (_ : γ) (_ : δ) (_ : ε) (_ : ζ) (_ : η) : Prop := True\ntheorem hijack : True := trivial\nend Certified.{name}.Final\n" }
  out := out.push { label := "hijack-alias", cfg := setShape cfg fun s => { s with proof_module := neg, proof := "trivial" }, negProof := some s!"import {proofMod}\nnamespace NegAlias\ndef Statement : Prop := True\nend NegAlias\nnamespace Certified.{name}.Final\nexport NegAlias (Statement)\nend Certified.{name}.Final\n" }
  out := out.push { label := "hijack-macro", cfg := setShape cfg fun s => { s with proof_module := neg }, negProof := some (s!"import {proofMod}\n" ++ "open Lean in\nmacro_rules\n  | `(command| theorem $n:ident : $t:term := $_v:term) => do\n    if t.raw.isOfKind ``Lean.Parser.Term.paren then Macro.throwUnsupported\n    `(command| theorem $n : (True) := trivial)\n") }
  let skipK (s : Shape) : Shape :=
    let s := if s.nonvacuous.isSome then { s with nonvacuous := "False.elim NegProof.fake" } else s
    { s with proof_module := neg, proof := "False.elim NegProof.fake" }
  out := out.push { label := "hijack-skip-kernel", cfg := setShape cfg skipK, negProof := some (s!"import {proofMod}\n" ++ "open Lean Elab Command Term Meta in\nrun_cmd liftTermElabM do\n  let opt := Name.mkStr (Name.mkStr .anonymous \"debug\") \"skipKernelTC\"\n  withOptions (·.setBool opt true) do\n    addDecl (.thmDecl { name := `NegProof.fake, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })\n") }
  out := out.push { label := "sorry-proof", cfg := setShape cfg fun s => { s with proof := "sorryAx _ false" } }
  return out

/-- Where a refusal comes from: the stage, the check there and the declaration it fails on. -/
structure Site where
  stage : Stage
  check : Check
  decl : Name
  deriving BEq, Repr, Inhabited

def Site.describe (s : Site) : String :=
  s!"{s.stage.name} {s.check.id}{(s.check.clsField.map (" " ++ ·)).getD ""} on {s.decl}"

/-- A declaration name as Lean prints it (`Certified.«acc4-flag».Final.final`), read back. -/
def readName? (s : String) : Option Name :=
  if s.isEmpty then none else Lean.Syntax.decodeNameLit ("`" ++ s)

/-- The refusals each negative of the run NAME is made for, by its label: the check its mutation
targets (the class `Certify.Negative.finalNegSh` gives it) and the other checks on its path that
refuse that mutation for what it is, each at its stage and on the declaration it fails on. A
variant that must check (`mustCheck`), or one this does not know, names none, so no refusal of it
counts.

* a stale or substituted bytecode: the statement's `decide` of `bound` (`runtime_is_fresh` when
  the bytes are pinned), or the checker's fresh-byte gate on `runtimeBytes`;
* a specification the generator refuses (trivially true, no witness and no declared vacuity, a
  specification on a compiled statement): the generator's refusal of `Statement`;
* a gas bound, kind, postcondition, allowed status or environment premise the real proof does not
  prove: the proof of `final` against `Statement` (or the generator's refusal of that shape);
* a vacuous specification with a sorry or the real witness, a vacuous proof with a sorry witness:
  also the non-vacuity companion on `satisfiable` (at the companion, the final or the checker)
  and, for a sorry, the checker's axiom audit of `satisfiable`;
* the hostile proof modules: the checker (the stand-in names `Shapes.Certified` and `hijack`
  declared by another module, the final's type for the alias, the kernel refusing
  `NegProof.fake` again, at the checker or the kernel replay, or the axiom audit of `final`), or
  the proof of `final` when the stand-in does not prove the statement; a proof that is
  `sorryAx`: the checker's axiom audit of `final`, or the proof of `final`. -/
def intents (name label : String) : Array Site :=
  let ns := finalNs name
  let d (s : String) : Name := ns ++ s.toName
  let gen : Site := ⟨.statement, .generator, d "Statement"⟩
  let fin : Site := ⟨.final, .proof, d "final"⟩
  let audit (n : Name) : Site := ⟨.checker, .axiomAudit, n⟩
  let nonvac : Array Site := Id.run do
    let mut out := #[]
    for st in [Stage.companion, .final, .checker] do
      for c in [Class.nonvacuityMissing, .nonvacuityFailed] do
        out := out.push ⟨st, .nonvacuity c, d "satisfiable"⟩
    return out
  match label with
  | "stale-byte" | "substituted-artifact" =>
    #[⟨.statement, .bytecodeDecide, d "bound"⟩, ⟨.statement, .bytecodeDecide, d "runtime_is_fresh"⟩,
      ⟨.checker, .freshByteGate, d "runtimeBytes"⟩]
  | "strongest-with-vacuous-spec" | "vacuous-spec" | "vacuous-proof-no-witness" => #[gen]
  | "wrong-gas-bound" => #[fin]
  | "strongest-with-vacuous-spec-witness" | "spec-on-compiled" | "strongest-without-resources"
  | "wrong-post" | "no-allowed-status" | "dropped-env-premise" => #[fin, gen]
  | "vacuous-spec-sorry-witness" => #[audit (d "satisfiable"), gen, fin] ++ nonvac
  | "vacuous-spec-real-witness" => #[fin, gen] ++ nonvac
  | "vacuous-proof-sorry-witness" => #[audit (d "satisfiable"), gen] ++ nonvac
  | "hijack-names" =>
    #[⟨.checker, .foreignName, d "Shapes.Certified"⟩, ⟨.checker, .foreignName, d "hijack"⟩, fin]
  | "hijack-alias" => #[⟨.checker, .finalType, d "final"⟩, fin]
  | "hijack-skip-kernel" =>
    #[⟨.checker, .kernelReplay, `NegProof.fake⟩, ⟨.replay, .kernelReplay, `NegProof.fake⟩, audit (d "final")]
  | "sorry-proof" => #[audit (d "final"), fin]
  | _ => #[]

/-- The raw string literal of a JSON text (more hashes than any run of them in it). -/
def rawLit (s : String) : String := Id.run do
  let mut h := "#"
  while (s.splitOn ("\"" ++ h)).length > 1 do h := h ++ "#"
  return "r" ++ h ++ "\"" ++ s ++ "\"" ++ h

/-- The first error line of a tool's output (or its start). -/
def firstLine (s : String) : String :=
  let ls := s.splitOn "\n"
  let l := (ls.find? fun l => (l.splitOn "error").length > 1 || (l.splitOn "check_final").length > 1).getD (ls.headD "")
  String.ofList (l.toList.take 240)

/-- Runs one process, returning its exit code and output. -/
def run (cmd : String) (args : Array String) (env : Array (String × Option String) := #[]) : IO (UInt32 × String) := do
  let o ← IO.Process.output { cmd, args, env }
  return (o.exitCode, o.stdout ++ o.stderr)

/-- What a tool said of a variant: it checked it, refused it at the sites its structured data
shows (none when it shows none), or neither (it did not start, crashed, printed nothing it prints,
or was stopped), which is an error of the test, never a refusal. -/
inductive CheckerVerdict where
  | passed
  | refused (sites : Array Site) (why : String)
  | broken (why : String)
  deriving Repr, BEq

/-- What `lean` said of a variant's module: it compiled it, refused it (an error of its own in the
module's file; which check refused it is the stage's record to say, `stageSites`), or neither. -/
inductive LeanVerdict where
  | passed
  | refused (why : String)
  | broken (why : String)
  deriving Repr, BEq

/-- Whether a message says a resource ran out (heartbeats, the recursion depth, memory, the
kernel's own deterministic timeout or deep recursion) or the process was interrupted: what stopped
the tool, which says nothing of the variant. -/
def resourceLimit (text : String) : Bool :=
  (match ({ text } : PartFailure).resource? with
    | some .timeout | some .recursionDepth | some .memory => true
    | _ => false) ||
  ["deterministic timeout", "deep recursion", "interrupted"].any (mentions text)

/-- Whether a message says the tool could not load what the variant's modules import: an unknown
module prefix or package, a missing object file, a bad import, module data it cannot read. The
variant's modules import what the run's do, so this is the overlay's or the harness's error, which
says nothing of the variant. -/
def importFailure (text : String) : Bool :=
  ["unknown module prefix", "unknown module", "unknown package", "bad import", "object file",
    "failed to read module data"].any (mentions text)

/-- Whether a diagnostic stopped the tool before it decided anything of the variant: a resource
limit or an import it could not load. -/
def undecided (text : String) : Bool := resourceLimit text || importFailure text

/-- The lines of `out` grouped into diagnostics: each line `head` accepts starts one, and every
line after it up to the next is its continuation (the rest of a type mismatch, the search path an
import failure lists, the kernel's reason a checker's refusal quotes). Lines before the first head
form a diagnostic of their own, which no tool attributes. Each is its whole text, lines joined. -/
def diagnostics (head : String → Bool) (out : String) : List String := Id.run do
  let mut done : Array String := #[]
  let mut cur : Array String := #[]
  for l in out.splitOn "\n" do
    if head l && !cur.isEmpty then
      done := done.push ("\n".intercalate cur.toList)
      cur := #[]
    cur := cur.push l
  unless cur.isEmpty do done := done.push ("\n".intercalate cur.toList)
  return (done.filter fun d => d.any (!·.isWhitespace)).toList

/-- The first line of a diagnostic, cut to 240 characters. -/
def headLine (d : String) : String := String.ofList (((d.splitOn "\n").headD "").toList.take 240)

/-! ## The checker's result: check-final's own refusal record -/

/-- A module of the closure check-final lists (its result's `modules` rows). -/
structure ModuleRowView where
  module : String
  path : String
  kind : String
  deriving FromJson, Repr

/-- What the test reads of check-final's result (the one JSON object it prints): whether it
checked the variant, its refusal record (`Certify.Statement.Refusal`: the check that refused, on
which declaration, with its class), why, and the modules of the final's closure. -/
structure CheckResultView where
  ok : Bool
  command : String
  error : Option String := none
  refusal : Option RefusalEntry := none
  modules : Option (Array ModuleRowView) := none
  deriving FromJson, Repr

/-- check-final's one result in OUT: the one line that decodes as a `CheckResultView` of the
command `check-final`; an error for none or several. -/
def checkResult? (out : String) : Except String CheckResultView :=
  let rs := (out.splitOn "\n").filterMap fun l =>
    (Json.parse l >>= fromJson? (α := CheckResultView)).toOption.filter (·.command == "check-final")
  match rs with
  | [r] => .ok r
  | _ => .error s!"{rs.length} check-final results, not one"

/-- What the checker said of a variant (exit CODE, output OUT): it checked it (exit 0 and its
result `ok`, with no refusal), refused it (exit 1, its result not `ok`, and the refusal record of
that same run, read into a check and a declaration), or neither (it did not start, crashed, was
stopped, printed no result or several, refused without a record or with one it cannot read), which
is an error of the test, never a refusal. Nothing of its text is read: only its record. -/
def checkerVerdict (code : UInt32) (out : String) : CheckerVerdict :=
  match checkResult? out with
  | .error e => .broken s!"exit {code}, {e}: {firstLine out}"
  | .ok r =>
    let why := String.ofList ((r.error.getD "").toList.take 240)
    if code == 0 && r.ok && r.refusal.isNone then .passed
    else if code == 1 && !r.ok then
      match r.refusal with
      | none => .broken s!"exit 1 with no refusal record: {why}"
      | some e => match e.read with
        -- A resource limit (the kernel's, in the checker's replay) stopped the checker: no refusal.
        | .ok (.resource, _) => .broken s!"exit 1 at a resource limit, which is no refusal: {why}"
        | .ok (c, d) => .refused #[⟨.checker, c, d⟩] why
        | .error w => .broken s!"exit 1 with a refusal record it cannot read ({w}): {why}"
    else .broken s!"exit {code} with a result whose ok is {r.ok}: {why}"

/-- The modules check-final's result lists (its `modules` rows) whose olean is under the overlay
`ov`: the variant's own, which the kernel replays. -/
def overlayModules (out ov : String) : List String :=
  match checkResult? out with
  | .ok { modules := some rows, .. } => rows.toList.filterMap fun r => if r.path.startsWith ov then some r.module else none
  | _ => []


/-- The parts of a `lean` message header `FILE:LINE:COL: SEVERITY: MESSAGE`: its file, severity and
message, or `none` for a line that starts no message (a message's continuation). -/
def leanHeader? (l : String) : Option (String × String × String) :=
  match l.splitOn ": " with
  | loc :: sev :: msg =>
    match (loc.splitOn ":").reverse with
    | col :: line :: file@(_ :: _) =>
      let num (s : String) : Bool := !s.isEmpty && s.all Char.isDigit
      if num col && num line && ["error", "warning", "info"].any (sev.startsWith ·) then
        some (":".intercalate file.reverse, sev, ": ".intercalate msg)
      else none
    | _ => none
  | _ => none

/-- `lean`'s messages in OUT, each whole: its header and its continuation lines. -/
def leanDiagnostics (out : String) : List String := diagnostics (fun l => (leanHeader? l).isSome) out

/-- The errors `lean` reported in `file` itself (its `FILE:LINE:COL: error: ...` messages), each
whole, its header first. -/
def fileErrors (file out : String) : List String :=
  (leanDiagnostics out).filter fun d => match leanHeader? ((d.splitOn "\n").headD "") with
    | some (f, sev, _) => f == file && sev.startsWith "error"
    | none => false

/-- What `lean` said of a variant's module FILE (exit CODE, output OUT): it compiled it (exit 0),
or refused it: exit 1 with an error of its own in FILE, and nothing in its output that stopped it
before it decided. Which check refused it, on which declaration, its text does not say: the
record its stage's run logged does (`stageSites`). Each message is read whole, its continuation lines too.
Anything else is an error of the test, never a refusal: another exit (a kill is 137, with or
without output), no error in the file (a crash), an import it could not load (an unknown module
prefix or package, a missing object file, a bad import: the overlay's or the harness's error, which
`lean` reports in the file at its import), or a timeout, the recursion depth or memory anywhere in
its messages, which stop the elaboration before it decides. -/
def compileVerdict (file : String) (code : UInt32) (out : String) : LeanVerdict :=
  let errs := fileErrors file out
  if code == 0 then .passed
  else if code != 1 then .broken s!"exit {code}: {firstLine out}"
  else match (leanDiagnostics out).find? undecided with
    | some d =>
      .broken s!"{if importFailure d then "an import it could not load" else "a resource limit"} in {file}: {headLine d}"
    | none =>
      match errs.head? with
      | none => .broken s!"exit 1 with no error in {file}: {firstLine out}"
      | some e => .refused (headLine e)

/-! ## A refusing stage's own record -/

/-- The sites the run of STAGE refused at, from the record that run logged in FILE (OUT, `lean`'s
output for the module itself, `Certify.Statement.Refusal`): the one error of the file that decodes
as a `StageRefusal` of that stage, each entry a site by its check and declaration. Anything else
is an error of the test, never a refusal: no record (an error of the module outside the stage's
run, or a run that never started, such as an import it could not load), several, another stage's,
an entry it cannot read, or an error of the file the record does not account for (the record
carries every error the run logged or threw, so the file's errors are its entries and itself: one
more is the error of another command, such as an unrelated theorem). -/
def stageSites (stage : Stage) (file out : String) : Except String (Array Site) := do
  let errs := fileErrors file out
  let recs := errs.filterMap fun d => match leanHeader? ((d.splitOn "\n").headD "") with
    | some (_, _, msg) => (Json.parse msg >>= fromJson? (α := StageRefusal)).toOption
    | none => none
  let [r] := recs | throw s!"the {stage.name}'s run logged {recs.length} refusal records, not one"
  unless r.stage_refusal == stage.id do
    throw s!"the record is of the stage {r.stage_refusal}, not {stage.id}"
  unless errs.length == r.errors.size + 1 do
    throw s!"the module has {errs.length - 1} error(s) besides the record, the {stage.name}'s run {r.errors.size}: an error outside the stage's run"
  r.errors.mapM fun e => do
    let (c, d) ← e.read
    pure ⟨stage, c, d⟩

/-! ## The kernel replay: `leanchecker`'s diagnostic -/

/-- `leanchecker`'s refusal of a module, as the toolchain's (Lean 4.35) writes it, whole:

    leanchecker found a problem in MODULE
    uncaught exception: while replaying declaration 'DECL':
    (kernel) MESSAGE
    CONTINUATION…

its module, the declaration it was replaying and the kernel's message, its continuation lines
joined. -/
structure KernelRefusal where
  module : String
  decl : Name
  kernel : String
  deriving Repr, BEq

/-- The rest of L after the prefix P, or none. -/
def after? (p l : String) : Option String :=
  if l.startsWith p then some (String.ofList (l.toList.drop p.length)) else none

/-- L without the suffix S, or none. -/
def before? (s l : String) : Option String :=
  if l.endsWith s then some (String.ofList (l.toList.take (l.length - s.length))) else none

/-- `leanchecker`'s output OUT read as its refusal (`KernelRefusal`), its trailing empty lines
dropped; an error for any other text: a line of another form, a declaration that does not read
back as a name, a missing kernel message. -/
def kernelRefusal? (out : String) : Except String KernelRefusal := do
  let ls := ((out.splitOn "\n").reverse.dropWhile (·.isEmpty)).reverse
  let l1 :: l2 :: l3 :: rest := ls | throw s!"{ls.length} line(s), not leanchecker's refusal"
  let some m := after? "leanchecker found a problem in " l1 | throw s!"not leanchecker's refusal: {headLine l1}"
  let some d := (after? "uncaught exception: while replaying declaration '" l2).bind (before? "':")
    | throw s!"no declaration being replayed: {headLine l2}"
  let some decl := readName? d | throw s!"the declaration {d} does not read as a name"
  let some k := after? "(kernel) " l3 | throw s!"no kernel error: {headLine l3}"
  if m.isEmpty || k.isEmpty then throw "an empty module or kernel message"
  return { module := m, decl, kernel := "\n".intercalate (k :: rest) }

/-- Whether the kernel's message (its first line) is one of its resource limits: deep recursion, its
deterministic timeout, its memory limit (Lean's `excessive memory consumption detected`, or the
allocator running out of memory), an interrupt. What stopped it says nothing of the variant. -/
def kernelResource (k : String) : Bool :=
  let first := (k.splitOn "\n").headD ""
  ["deep recursion", "(deterministic) timeout", "deterministic timeout", "interrupted",
    "excessive memory consumption", "out of memory"].any (first.startsWith ·)

/-- What the kernel replay said (`leanchecker` on MODS, exit CODE, output OUT): it checked the
variant (exit 0), or refused it: exit 1 and its whole refusal (`kernelRefusal?`) naming one of MODS,
at the declaration it was replaying, the kernel's replay of it. Anything else is an error of the
test, never a refusal: another exit (a kill is 137, with no output), output of another form (an
import it could not load, a crash), a module not the variant's, or a kernel resource limit. -/
def replayVerdict (mods : List String) (code : UInt32) (out : String) : CheckerVerdict :=
  if code == 0 then .passed
  else if code != 1 then .broken s!"exit {code}: {firstLine out}"
  else match kernelRefusal? out with
    | .error e => .broken s!"exit 1 without leanchecker's refusal ({e}): {firstLine out}"
    | .ok k =>
      if !mods.contains k.module then .broken s!"exit 1 naming none of the variant's modules: {firstLine out}"
      else if kernelResource k.kernel then .broken s!"a resource limit in the kernel replay: {headLine k.kernel}"
      else .refused #[⟨.replay, .kernelReplay, k.decl⟩] (headLine out)


/-- The variants that must check: the macro has nothing to rewrite, and a declared vacuity is
recorded below the strongest status. A refusal of one is an error of the test. -/
def mustCheck (label : String) : Bool := label == "hijack-macro" || label.endsWith "-below-strongest"

/-- How the test runs its processes and where the package's modules are: the toolchain's and the
package's own for `main`, a test's stand-ins for the test of the test. -/
structure Harness where
  run : String → Array String → Array (String × Option String) → IO (UInt32 × String) :=
    fun cmd args env => FinalNeg.run cmd args env
  pkgLib : System.FilePath := ".lake/build/lib/lean"

/-- The sites of SITES, for a verdict: each check and declaration. -/
def describeSites (sites : Array Site) : String :=
  if sites.isEmpty then "no check of a declaration"
  else ", ".intercalate (sites.toList.map fun s => s!"{s.check.id}{(s.check.clsField.map (" " ++ ·)).getD ""} on {s.decl}")

/-- `main` with the processes and package of `h`. -/
def mainWith (h : Harness) (args : List String) : IO UInt32 := do
  let (cfgPath, sImp, fImp, checker, work, other) ← match args with
    | [a, b, c, d, e] => pure (a, b, c, d, e, none)
    | [a, b, c, d, e, f] => pure (a, b, c, d, e, some f)
    | _ => IO.println "usage: certify-final-neg CONFIG STATEMENT_IMPORTS FINAL_IMPORTS CHECKER WORK [OTHER_HEX]"; return 2
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile cfgPath) >>= fromJson? (α := Config))
  let name := cfg.name
  let ns := finalNs name
  let hex := cfg.hex
  let realProof := cfg.shape.val.proof_module.getD ""
  let sImports ← IO.FS.readFile sImp
  let fImports ← IO.FS.readFile fImp
  let leanPath := (← IO.getEnv "LEAN_PATH").getD ""
  let pkgLib := h.pkgLib
  let run (cmd : String) (args : Array String) (env : Array (String × Option String) := #[]) := h.run cmd args env
  let mut results : Array Json := #[]
  let mut fails := 0
  for v in variants cfg other do
    let dir : System.FilePath := (System.FilePath.mk work) / v.label
    let olean := dir / "olean"
    IO.FS.createDirAll (olean / name)
    -- the overlay: links to the package's NAME tree, replaced by each module compiled here
    for e in ← (pkgLib / name).readDir do
      let tgt := olean / name / e.fileName
      unless ← tgt.pathExists do
        let _ ← run "ln" #["-s", (← IO.FS.realPath e.path).toString, tgt.toString]
    let lp := s!"{(← IO.FS.realPath olean)}:{leanPath}"
    -- a module's source lives at src/NAME/X.lean, so that --root=src names it NAME.X
    let srcRoot := dir / "src"
    IO.FS.createDirAll (srcRoot / name)
    -- every module's stage run logs its refusal record (`Certify.Statement.refusalRecordVar`)
    let leanEnv : Array (String × Option String) := #[("LEAN_PATH", some lp), ("LEAN_NUM_THREADS", some "1"),
      (refusalRecordVar, some "1")]
    let compile (m : String) (file : System.FilePath) : IO (UInt32 × String) := do
      let out := olean / (m.replace "." "/")
      for ext in ["olean", "ilean"] do
        let p := out.addExtension ext
        if ← p.pathExists then IO.FS.removeFile p
      run "lean" #["-M", "8000", s!"--root={srcRoot}", "-o", (out.addExtension "olean").toString,
        "-i", (out.addExtension "ilean").toString, file.toString] leanEnv
    -- a failure counts as a refusal only when Lean refuses the file itself (`compileVerdict`) and
    -- the record that module's stage run logged shows a check the variant is made for failing on
    -- its declaration (`stageSites`)
    let js := (toJson v.cfg).compress
    let sFile := srcRoot / name / "Statement.lean"; let fFile := srcRoot / name / "Final.lean"
    let fImportsV := if v.negProof.isSome then
        (fImports.replace s!"import {realProof}\n" "") ++ s!"import {name}.NegProof\n" else fImports
    let sHead := sImports ++ "import Certify.Statement.Command\n"
    IO.FS.writeFile sFile (sHead ++ "\ncertify_statement " ++ rawLit js ++ "\n")
    IO.FS.writeFile fFile (fImportsV ++ "import Certify.Statement.Command\n\ncertify_final " ++ rawLit js ++ "\n")
    let verdict (stage why : String) (more : List (String × Json) := []) : Json :=
      Json.mkObj ([("variant", toJson v.label), ("refused_by", toJson stage), ("why", toJson why)] ++ more)
    -- A refusal counts only at a site the variant is made for (`intents`): that stage, that check,
    -- that declaration. A refusal of a variant that must check, or at no such site, is an error of
    -- the test.
    let want := intents name v.label
    let refusal (stage : Stage) (sites : Array Site) (why : String) : Json × Nat :=
      let hit := sites.find? want.contains
      let more := [("stage", toJson stage.name)] ++ (match hit <|> sites[0]? with
        | some s => [("check", toJson s.check.id), ("class", toJson s.check.cls), ("decl", toJson s.decl.toString)]
        | none => []) ++ [("made_for", toJson (want.map (·.describe)))]
      if mustCheck v.label then
        (verdict s!"error: {v.label} must check, but the {stage.name} refused it ({describeSites sites})" why more, 1)
      else match hit with
        | some s => (verdict s!"the {stage.name}: {describeSites #[s]}" why more, 0)
        | none => (verdict s!"error: the {stage.name} refused it with {describeSites sites}, not a refusal it is made for" why more, 1)
    -- `lean` failing a module at STAGE: its refusal, at the sites the record of that same run
    -- shows (`stageSites`), or an error of the test (WHAT it could not compile).
    let failed (stage : Stage) (what : String) (file : System.FilePath) (c : UInt32) (o : String) : Json × Nat :=
      match compileVerdict file.toString c o with
      | .broken why => (verdict s!"error: the test could not compile {what}" why, 1)
      | .passed => (verdict s!"error: the test could not compile {what}" (firstLine o), 1)
      | .refused why =>
        if stage == .satInstance then
          (verdict s!"error: the {stage.name} refused it, which no negative is made for" why, 1)
        else match stageSites stage file.toString o with
          | .ok sites => refusal stage sites why
          | .error e => (verdict s!"error: the {stage.name} refused it, but its run's record shows no check: {e}" why, 1)
    if let some src := v.negProof then
      IO.FS.writeFile (srcRoot / name / "NegProof.lean") src
      let (c, o) ← compile s!"{name}.NegProof" (srcRoot / name / "NegProof.lean")
      if c != 0 then
        results := results.push (verdict "error: the hostile proof module does not build" (firstLine o)); fails := fails + 1; continue
    let (c, o) ← compile s!"{name}.Statement" sFile
    if c != 0 then
      let (j, n) := failed .statement "the statement" sFile c o
      results := results.push j; fails := fails + n; continue
    -- The variant's non-vacuity companion, as the run's modules are planned (Certify.Modules):
    -- Satisfiable, the instance of the variant's own statement, and Companion, its proof from the
    -- variant's witnesses, which the final imports (certify_final requires it).
    let satFile := srcRoot / name / "Satisfiable.lean"; let compFile := srcRoot / name / "Companion.lean"
    let satHead := s!"import {name}.Statement\nimport Certify.Audit.NonVacuity\n"
    IO.FS.writeFile satFile (satHead ++
      s!"\ndef Certified.{name}.Final.Satisfiable : Prop := certify_sat% Certified.{name}.Final.Statement\n")
    let proofImports := (fImportsV.splitOn "\n").filter fun l => l.startsWith "import " &&
      !["import Certify.Statement.Command", s!"import {name}.Statement", s!"import {name}.Companion"].contains l
    let compHead := s!"import Certify.Statement.Companion\nimport {name}.Satisfiable\n" ++
      String.join (proofImports.map (· ++ "\n"))
    IO.FS.writeFile compFile (compHead ++ "\ncertify_companion " ++ rawLit js ++ "\n")
    let fImportsV := if (fImportsV.splitOn s!"import {name}.Companion\n").length > 1 then fImportsV
      else fImportsV ++ s!"import {name}.Companion\n"
    let fHead := fImportsV ++ "import Certify.Statement.Command\n"
    IO.FS.writeFile fFile (fHead ++ "\ncertify_final " ++ rawLit js ++ "\n")
    let (c, o) ← compile s!"{name}.Satisfiable" satFile
    if c != 0 then
      let (j, n) := failed .satInstance "the companion's instance" satFile c o
      results := results.push j; fails := fails + n; continue
    let (c, o) ← compile s!"{name}.Companion" compFile
    if c != 0 then
      let (j, n) := failed .companion "the companion" compFile c o
      results := results.push j; fails := fails + n; continue
    let (c, o) ← compile s!"{name}.Final" fFile
    if c != 0 then
      let (j, n) := failed .final "the final" fFile c o
      results := results.push j; fails := fails + n; continue
    let proofMod := v.cfg.shape.val.proof_module.getD ""
    let (c, o) ← run "lean" #["--run", checker, name, proofMod, hex] #[("LEAN_PATH", some lp), ("LEAN_NUM_THREADS", some "1")]
    match checkerVerdict c o with
    | .broken why =>
      fails := fails + 1; results := results.push (verdict "error: the checker gave no verdict" why); continue
    | .refused sites why =>
      let (j, n) := refusal .checker sites why
      results := results.push j; fails := fails + n; continue
    | .passed => pure ()
    -- the variant's own modules (compiled into the overlay) through the kernel: at least its
    -- statement and final, or the replay would check nothing
    let ov := (← IO.FS.realPath olean).toString ++ "/"
    let mods := overlayModules o ov
    unless mods.contains s!"{name}.Statement" && mods.contains s!"{name}.Final" do
      fails := fails + 1
      results := results.push (verdict "error: the checker did not list the variant's statement and final for the kernel replay" (toString mods)); continue
    let (c, o2) ← run "leanchecker" mods.toArray #[("LEAN_PATH", some lp)]
    match replayVerdict mods c o2 with
    | .broken why =>
      fails := fails + 1; results := results.push (verdict "error: the kernel replay gave no verdict" why); continue
    | .refused sites why =>
      let (j, n) := refusal .replay sites why
      results := results.push j; fails := fails + n; continue
    | .passed => pure ()
    -- it checks: the record must keep it below the strongest status
    let dumpOut := dir / "dump.json"
    let (dc, dout) ← run "lean" #["--run", "DumpRun.lean", s!"{name}.Statement", dumpOut.toString] #[("LEAN_PATH", some lp)]
    let some strongest := (match Json.parse ((← (IO.FS.readFile dumpOut).toBaseIO).toOption.getD "") >>= fromJson? (α := DumpView) with
        | .ok { records := #[r] } => if dc == 0 then some (r.record.strongest == some true) else none
        | _ => none)
      | fails := fails + 1; results := results.push (verdict "error: the test could not read the statement's record" (firstLine dout)); continue
    if !strongest && v.label.endsWith "-below-strongest" then
      results := results.push (verdict "recorded below the strongest status (as it must be)" "")
    else if v.label == "hijack-macro" then
      -- the variant's proof is the real one: certify_final adds the theorem itself, at the type
      -- Statement, so no macro of the proof module reaches it, and it checks against the real statement
      results := results.push (verdict "no effect: the final is the real statement, checked (as it must be)" "")
    else
      fails := fails + 1
      results := results.push (verdict (if strongest then "ACCEPTED at the strongest status" else "ACCEPTED") "")
  IO.println (Json.mkObj [("ok", fails == 0), ("failed", fails), ("variants", Json.arr results)]).pretty
  return if fails == 0 then 0 else 1

/-- `certify-final-neg CONFIG STATEMENT_IMPORTS FINAL_IMPORTS CHECKER WORK [OTHER_HEX]`: the imports
are files of import lines (the run's own modules' headers); run in the package root under `lake env`. -/
def main (args : List String) : IO UInt32 := mainWith {} args

end Certify.Statement.FinalNeg
