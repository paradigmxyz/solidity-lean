import Certify.Tests.Statement.FinalNegGates

/-! # The final-neg test credits no resource limit, kill or missing verdict

`statement-final-neg` counted a variant as refused when `lean` exited nonzero with any message in
the variant's own file, a heartbeat timeout among them, and when `leanchecker` exited nonzero at all,
a process killed with no output (exit 137) among them. Neither says anything of the variant. Here
every variant of a certified run is driven through `mainWith` with stand-in tools: the checker
passes each variant with its statement and final listed, the statement's record is below the
strongest status, and one tool does one of these:

* `lean` stops the statement with a heartbeat timeout in the file (exit 1), or the final with the
  recursion depth: every variant is an error of the test;
* `lean` is killed (exit 137) on the statement, with no output or after an error of the file: an
  error of every variant;
* `leanchecker` is killed with no output, names a missing object file, stops with the kernel's
  deep recursion, or writes a refusal of another form than its own (a kernel error that names no
  declaration being replayed): an error of every variant;
* `leanchecker` refuses every variant but the two that must check with a kernel error in the
  variant's final on `NegProof.fake`: only the variant made for the kernel replay of that
  declaration (the one added with the kernel check off) counts, every other is an error of the test;
* the controls: every variant but the two that must check refused at each site it is made for
  (`intents`), the stage there answering as its tool does (`refusalText`: for a `lean` stage,
  the run's error and the record it logs of that site), its K-th for every K up to the
  longest list (a shorter list's last for the rest). Every run passes, so each site a negative
  names is one the test credits. -/

open Lean Certify.Statement Certify.Statement.FinalNeg Certify.Tests.Statement.FinalNegGates

namespace Certify.Tests.Statement.FinalNegInfra

/-- What the stand-in `lean` (compiling a module) and `leanchecker` answer for a variant, by its
label (and the module file, for `lean`). -/
structure Tools where
  compile : String → String → UInt32 × String := fun _ _ => (0, "")
  replay : String → UInt32 × String := fun _ => (0, "")
  /-- The checker's answer, by the variant's label and overlay: it passes the variant with its
  statement and final listed unless told otherwise. -/
  check : String → String → UInt32 × String := fun _ olean => (0, listed olean)

/-- Stand-in processes: `t`'s `lean`, checker and `leanchecker`; the statement's record is below
the strongest status. -/
def harness (pkg : System.FilePath) (t : Tools) : Harness where
  pkgLib := pkg
  run cmd args env := do
    let lp := ((env.find? (·.1 == "LEAN_PATH")).bind (·.2)).getD ""
    let olean := (lp.splitOn ":").headD ""
    let label := ((System.FilePath.mk olean).parent.bind (·.fileName)).getD ""
    if cmd == "lean" && args[0]? == some "--run" then
      if args[1]? == some "DumpRun.lean" then
        IO.FS.writeFile args[3]! "{\"records\": [{\"record\": {\"strongest\": false}}]}"
        return (0, "")
      return t.check label olean
    if cmd == "lean" then return t.compile label (args.back?.getD "")
    if cmd == "leanchecker" then return t.replay label
    return (0, "")

def must (label : String) : Bool := label == "hijack-macro" || label.endsWith "-below-strongest"

/-- `lean` answering ANSWER (given the file) for the module file ending in SUFFIX, compiling the rest. -/
def on (suffix : String) (answer : String → UInt32 × String) : String → String → UInt32 × String :=
  fun _ file => if file.endsWith suffix then answer file else (0, "")

def timeoutMsg : String :=
  "(deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached"

/-- Whether FILE is the module `lean` compiles at STAGE (`/STEM.lean`). -/
def isModule (stage : Stage) (file : String) : Bool := stage.stem?.any fun s => file.endsWith s!"/{s}.lean"

/-- The K-th site LABEL is made for (its last when it names fewer). -/
def pick (label : String) (k : Nat) : Option Site :=
  let es := intents "fnx" label
  es[k]? <|> es.back?

/-- Every variant refused at its K-th site, by the tool of its stage as that tool writes it (for a
`lean` stage, the run's error and the record it logs of that site); every other stage passes it. -/
def refuseAt (k : Nat) : Tools where
  compile label file := match pick label k with
    | some s =>
      if isModule s.stage file then (1, refusalText s file) else (0, "")
    | none => (0, "")
  check label olean := match pick label k with
    | some s => if s.stage == .checker then (1, refusalText s "") else (0, listed olean)
    | none => (0, listed olean)
  replay label := match pick label k with
    | some s => if s.stage == .replay then (1, refusalText s "") else (0, "")
    | none => (0, "")

/-- The variants of the test's run (`config`). -/
def testVariants : Array Variant :=
  match Json.parse config >>= fromJson? (α := Config) with
  | .ok c => variants c none
  | .error _ => #[]

/-- The longest list of sites a variant of the test's run is made for. -/
def longest : Nat := testVariants.foldl (fun m v => max m (intents "fnx" v.label).size) 0

#guard testVariants.size == 14 && longest == 9

/-- The replay's `leanchecker`: a kernel error on `NegProof.fake` in the final of every variant but
the two that must check. -/
def refuseReplay (label : String) : UInt32 × String :=
  if must label then (0, "")
  else (1, replayRefusal "fnx.Final" `NegProof.fake)

def scenarios : List (String × Tools) := [
  ("statement timeout", { compile := on "Statement.lean" fun f =>
      (1, s!"{f}:3:0: error: {timeoutMsg}\nUse `set_option maxHeartbeats <num>` to set the limit.") }),
  ("final recursion depth", { compile := on "Final.lean" fun f =>
      (1, s!"{f}:3:0: error: maximum recursion depth has been reached") }),
  ("statement killed", { compile := on "Statement.lean" fun _ => (137, "") }),
  ("statement killed after an error", { compile := on "Statement.lean" fun f =>
      (137, s!"{f}:3:0: error: type mismatch") }),
  ("replay killed", { replay := fun _ => (137, "") }),
  ("replay without an object file", { replay := fun _ =>
      (1, "uncaught exception: object file '/x/fnx/Final.olean' of module fnx.Final does not exist") }),
  ("replay deep recursion", { replay := fun _ =>
      (1, "leanchecker found a problem in fnx.Final\nuncaught exception: while replaying declaration 'NegProof.fake':\n(kernel) deep recursion detected\n") }),
  ("replay naming no declaration", { replay := fun _ =>
      (1, "leanchecker found a problem in fnx.Final\nuncaught exception: (kernel) declaration type mismatch") }),
  ("the replay refuses every negative", { replay := refuseReplay })] ++
  (List.range longest).map fun k => (s!"control: refused as expected, refusal {k}", refuseAt k)

/-- info: statement timeout: ok false, failed 14 of 14; stale-byte: error: the test could not compile the statement
final recursion depth: ok false, failed 14 of 14; stale-byte: error: the test could not compile the final
statement killed: ok false, failed 14 of 14; stale-byte: error: the test could not compile the statement
statement killed after an error: ok false, failed 14 of 14; stale-byte: error: the test could not compile the statement
replay killed: ok false, failed 14 of 14; stale-byte: error: the kernel replay gave no verdict
replay without an object file: ok false, failed 14 of 14; stale-byte: error: the kernel replay gave no verdict
replay deep recursion: ok false, failed 14 of 14; stale-byte: error: the kernel replay gave no verdict
replay naming no declaration: ok false, failed 14 of 14; stale-byte: error: the kernel replay gave no verdict
the replay refuses every negative: ok false, failed 11 of 14; stale-byte: error: the kernel replay refused it with kernel_replay on NegProof.fake, not a refusal it is made for
control: refused as expected, refusal 0: ok true, failed 0 of 14; stale-byte: the statement: bytecode_decide on Certified.fnx.Final.bound; vacuous-spec-sorry-witness: the checker: axiom_audit on Certified.fnx.Final.satisfiable
control: refused as expected, refusal 1: ok true, failed 0 of 14; stale-byte: the statement: bytecode_decide on Certified.fnx.Final.runtime_is_fresh; vacuous-spec-sorry-witness: the statement: generator on Certified.fnx.Final.Statement
control: refused as expected, refusal 2: ok true, failed 0 of 14; stale-byte: the checker: fresh_byte_gate on Certified.fnx.Final.runtimeBytes; vacuous-spec-sorry-witness: the final: proof on Certified.fnx.Final.final
control: refused as expected, refusal 3: ok true, failed 0 of 14; stale-byte: the checker: fresh_byte_gate on Certified.fnx.Final.runtimeBytes; vacuous-spec-sorry-witness: the companion: nonvacuity nonvacuity_missing on Certified.fnx.Final.satisfiable
control: refused as expected, refusal 4: ok true, failed 0 of 14; stale-byte: the checker: fresh_byte_gate on Certified.fnx.Final.runtimeBytes; vacuous-spec-sorry-witness: the companion: nonvacuity nonvacuity_failed on Certified.fnx.Final.satisfiable
control: refused as expected, refusal 5: ok true, failed 0 of 14; stale-byte: the checker: fresh_byte_gate on Certified.fnx.Final.runtimeBytes; vacuous-spec-sorry-witness: the final: nonvacuity nonvacuity_missing on Certified.fnx.Final.satisfiable
control: refused as expected, refusal 6: ok true, failed 0 of 14; stale-byte: the checker: fresh_byte_gate on Certified.fnx.Final.runtimeBytes; vacuous-spec-sorry-witness: the final: nonvacuity nonvacuity_failed on Certified.fnx.Final.satisfiable
control: refused as expected, refusal 7: ok true, failed 0 of 14; stale-byte: the checker: fresh_byte_gate on Certified.fnx.Final.runtimeBytes; vacuous-spec-sorry-witness: the checker: nonvacuity nonvacuity_missing on Certified.fnx.Final.satisfiable
control: refused as expected, refusal 8: ok true, failed 0 of 14; stale-byte: the checker: fresh_byte_gate on Certified.fnx.Final.runtimeBytes; vacuous-spec-sorry-witness: the checker: nonvacuity nonvacuity_failed on Certified.fnx.Final.satisfiable -/
#guard_msgs in
#eval show IO Unit from do
  let dir ← IO.FS.createTempDir
  try
    IO.FS.writeFile (dir / "config.json") config
    IO.FS.writeFile (dir / "s.imports") "import fnx.Proofs\n"
    IO.FS.writeFile (dir / "f.imports") "import fnx.Proofs\n"
    IO.FS.createDirAll (dir / "pkg" / "fnx")
    for (name, t) in scenarios do
      let work := dir / "work" / (name.replace " " "-").replace ":" ""
      let (out, _) ← IO.FS.withIsolatedStreams (mainWith (harness (dir / "pkg") t)
        [(dir / "config.json").toString, (dir / "s.imports").toString, (dir / "f.imports").toString,
          "check_final.lean", work.toString])
      match Json.parse out >>= fromJson? (α := RunResult) with
      | .error e => IO.println s!"{name}: no result: {e}"
      | .ok r =>
        let more := if name.startsWith "control" then s!"; vacuous-spec-sorry-witness: {by_ r "vacuous-spec-sorry-witness"}" else ""
        IO.println s!"{name}: ok {r.ok}, failed {r.failed} of {r.variants.size}; stale-byte: {by_ r "stale-byte"}{more}"
  finally
    IO.FS.removeDirAll dir

end Certify.Tests.Statement.FinalNegInfra
