import Certify.Cli
import Certify.Tests.Negative.CheckFinalCycle
import Certify.Tests.Backend.ReceiptReplay
import Certify.Tests.Statement.FinalNegDiag

/-! # Tests of the audit commands of `lake exe certify`

```
lake build Certify certify certifyTest && lake exe certifyTest [unit|admission|cli|replay|cleanup|check-final|plan|tree]
```

With no argument every group runs; one argument selects its group. An unknown group, or more than
one argument, is a usage error (exit 2) that lists the groups, and a run in which a selected group
runs no case fails.

Each case compiles small fixture modules with the toolchain's `lean` into a scratch directory and
runs the commands on them as `certify` runs them, in a process of their own (this executable, which
dispatches `[--fault KIND K]... --certify COMMAND ...` to `Certify.Cli` with the test runtime: it
reads fixture cgroup roots and injects the faults, which `certify` never does). The replay cases are those of the earlier
shell test of the closure replay: a published theorem whose proof reaches Init's lemmas through two
modules, a deep library tamper, a `sorry` or an extra axiom deep in the closure, an omitted
dependency, an omitted, overlapping or incomplete shard, a test-only defect in a receipt, a theorem
whose type is not the statement, and a declaration the kernel never checked. The check-final cases
are those of the published statement's negative controls that reach the checker (a stale or
substituted bytecode, a statement that imports the proof module, is True, or needs no axiom, a
proof by `sorry`, an unused `sorry` or a declared axiom beside the final, and the hijacks by the
proof module: an alias and a macro); the axioms cases those of the module-wide guard, with
`native_decide`, `bv_decide`, `@[extern]`, `@[implemented_by]` and `unsafe` declarations. Prints
one line per case and exits 1 when any fails.

The replay cases run in a delegated cgroup: the harness delegates in its own (run it in a cgroup it
may write, such as `systemd-run --scope -p Delegate=yes`), and runs each replay in a child capped for
its shards; without one they fail. The admission cases check the replay's refusals on fixture
cgroup trees (no cgroup v2 entry, the root cgroup, memory.max missing, `max` or too small, swap allowed)
and outside an admitted cgroup, and that the production `certify` (built beside this executable)
refuses every command while a fixture variable is set, before it reads or removes anything. The
cleanup cases inject a fault into the replay's coordinator (a shard cgroup it cannot create, a
spawn that throws, a worker that cannot start, a record it cannot read) and check that no shard
cgroup, no worker and no process of the case's cgroup is left. The command-line cases the strict options (a refusal control cut
short, an abbreviated, repeated or unknown option) and check-final's required proof module. -/

open Lean System

namespace CertifyTest

structure Ctx where
  self : String
  /-- The production executable, `certify`, built beside this one. -/
  prod : String
  lean : String
  sysroot : String
  tmp : FilePath
  /-- The delegated cgroup the replay cases run under (one capped child per case), or why there is
  none: the harness delegates in its own cgroup when it may (see `delegation`). -/
  deleg : Except String String
  scopes : IO.Ref Nat

structure Result where
  code : UInt32
  out : String
  err : String
  json : Json

def Result.str (r : Result) (k : String) : String :=
  (r.json.getObjValAs? String k).toOption.getD ""

def Result.nat (r : Result) (k : String) : Nat :=
  (r.json.getObjValAs? Nat k).toOption.getD 0

def Result.ok (r : Result) : Bool :=
  r.code == 0 && (r.json.getObjValAs? Bool "ok").toOption == some true

/-- check-final's refusal record (its result's `refusal`, `Certify.Statement.Refusal`) read into
its check's id and its declaration; none without one or with one it cannot read. -/
def Result.refusal (r : Result) : Option (String × Name) :=
  match r.json.getObjVal? "refusal" >>= fromJson? (α := Certify.Statement.FinalNeg.RefusalEntry) with
  | .ok e => e.read.toOption.map fun (c, d) => (c.id, d)
  | .error _ => none

/-- Runs the command line ARGS of the executable CMD with the fixture directory DIR as the search
path (and ENV). With DETACHED its stderr is discarded rather than read, so that the call returns
as soon as the command exits, even while a process it started (and that inherited its stderr)
still runs. -/
def runCmd (c : Ctx) (cmd : String) (dir : FilePath) (args : List String)
    (env : Array (String × Option String) := #[]) (detached := false) : IO Result := do
  let env := #[("LEAN_PATH", some dir.toString), ("LEAN_SYSROOT", some c.sysroot),
    ("CERTIFY_TRUSTED_ROOTS", none), ("CERTIFY_TEST_CGROUP_ROOT", none),
    ("CERTIFY_TEST_PROC_ROOT", none)] ++ env
  let o ← if detached then do
      let child ← IO.Process.spawn { cmd, args := args.toArray, env, stdin := .null, stdout := .piped, stderr := .null }
      let stdout ← child.stdout.readToEnd
      let exitCode ← child.wait
      pure { exitCode, stdout, stderr := "" : IO.Process.Output }
    else IO.Process.output { cmd, args := args.toArray, env }
  let line := (o.stdout.splitOn "\n").filter (!·.isEmpty) |>.getLast?.getD ""
  return {
    code := o.exitCode, out := o.stdout, err := o.stderr
    json := (Json.parse line).toOption.getD .null }

/-- Runs `certify ARGS` with the test runtime (this executable), in the cgroup CGROUP when given
(the process enters it before it runs the command), with FAULTS injected into the replay. -/
def certify (c : Ctx) (dir : FilePath) (args : List String) (env : Array (String × Option String) := #[])
    (cgroup : Option String := none) (faults : List (String × Nat) := []) (detached := false) :
    IO Result := do
  let enter := match cgroup with | some cg => ["--enter", cg] | none => []
  let fs := faults.flatMap fun (f, k) => ["--fault", f, toString k]
  runCmd c c.self dir (enter ++ fs ++ "--certify" :: args) env detached

/-- Runs the production executable, `certify ARGS`, as solar's driver runs it. -/
def production (c : Ctx) (dir : FilePath) (args : List String)
    (env : Array (String × Option String) := #[]) : IO Result :=
  runCmd c c.prod dir args env

/-- Compiles the modules, in order, into DIR (each `(name, source)`). -/
def compile (c : Ctx) (dir : FilePath) (mods : List (String × String)) : IO Unit := do
  for (m, src) in mods do
    let rel : FilePath := FilePath.mk (m.replace "." "/")
    let file := dir / rel.addExtension "lean"
    if let some p := file.parent then IO.FS.createDirAll p
    IO.FS.writeFile file src
    let o ← IO.Process.output {
      cmd := c.lean
      args := #["-o", (dir / rel.addExtension "olean").toString, file.toString]
      cwd := dir, env := #[("LEAN_PATH", some dir.toString)] }
    unless o.exitCode == 0 do
      throw <| IO.userError s!"cannot build fixture {dir} ({m}): {o.stdout}{o.stderr}"

/-- A fresh fixture directory. -/
def fixture (c : Ctx) (name : String) (mods : List (String × String)) : IO FilePath := do
  let d := c.tmp / name
  if ← d.pathExists then IO.FS.removeDirAll d
  IO.FS.createDirAll d
  compile c d mods
  return d

/-- The failures so far, and how many cases ran. -/
structure Tally where
  fails : Array String := #[]
  ran : Nat := 0

abbrev T := StateT Tally IO

def check (name : String) (cond : Bool) (detail : String := "") : T Unit := do
  modify fun t => { t with ran := t.ran + 1 }
  if cond then IO.println s!"ok: {name}"
  else
    IO.println s!"FAIL: {name}{if detail.isEmpty then "" else ": " ++ detail.take 400}"
    modify fun t => { t with fails := t.fails.push name }

def contains (s pat : String) : Bool := (s.splitOn pat).length > 1

/-- The groups the command line ARGS selects among NAMES: every group without an argument, else the
one it names. An unknown name, or more than one argument, selects none: an error listing NAMES. -/
def selectGroups (names args : List String) : Except String (List String) :=
  let known := s!"the groups are {", ".intercalate names}"
  match args with
  | [] => .ok names
  | [g] => if names.contains g then .ok [g] else .error s!"unknown test group {g}; {known}"
  | _ => .error s!"at most one test group is selected, got {args.length} ({" ".intercalate args}); {known}"

/-- Runs the selected groups, in order. A group that runs no case fails the run, and so does a
selection of no group. -/
def runGroups (gs : List (String × T Unit)) : T Unit := do
  if gs.isEmpty then modify fun t => { t with fails := t.fails.push "no test group is selected" }
  for (g, k) in gs do
    let before := (← get).ran
    k
    if (← get).ran == before then modify fun t => { t with fails := t.fails.push s!"the group {g} ran no test" }

def readFile (p : FilePath) : IO String := do
  if ← p.pathExists then IO.FS.readFile p else return ""

/-! ## The memory admission the replay runs under -/

def cgDir (cg : String) : FilePath := ⟨"/sys/fs/cgroup" ++ cg⟩

def MiB : Nat := 1048576

/-- Each replay shard's cap in the cases (MB). -/
def replayMB : Nat := 2048

/-- The harness's delegation: in its own cgroup S (which it may write, such as a systemd scope
started with Delegate=yes), it moves every process of S into the leaf S/certify-test-harness and
enables the memory controller for S's children; each replay case then runs in a child of S capped
for its shards. Returns S, or why it cannot delegate. -/
def delegation : IO (Except String String) := do
  try
    let s ← IO.FS.readFile "/proc/self/cgroup"
    let some l := (s.splitOn "\n").find? (·.startsWith "0::") | return .error "no cgroup v2 entry in /proc/self/cgroup"
    let p := String.ofList (l.toList.drop 3)
    if p == "/" then return .error "the harness runs in the root cgroup"
    let leaf := cgDir s!"{p}/certify-test-harness"
    unless ← leaf.pathExists do IO.FS.createDir leaf
    for q in (← IO.FS.readFile (cgDir p / "cgroup.procs")).splitOn "\n" do
      unless q.isEmpty do
        try IO.FS.writeFile (leaf / "cgroup.procs") (q ++ "\n") catch _ => pure ()
    IO.FS.writeFile (cgDir p / "cgroup.subtree_control") "+memory\n"
    return .ok p
  catch e => return .error s!"cannot delegate in the harness's cgroup ({e}); run the tests in a delegated cgroup, such as under systemd-run --scope -p Delegate=yes"

/-- A fresh admitted cgroup for a replay of N shards: a child of the delegation with memory.max
for N shards of `replayMB` and the coordinator, and no swap. -/
def admittedScope (c : Ctx) (n : Nat) : IO (Except String String) := do
  match c.deleg with
  | .error why => return .error why
  | .ok p =>
    let i ← c.scopes.modifyGet fun i => (i, i + 1)
    let cg := s!"{p}/t{i}"
    try
      IO.FS.createDir (cgDir cg)
      IO.FS.writeFile (cgDir cg / "memory.max") s!"{(n * replayMB + 512) * MiB}\n"
      IO.FS.writeFile (cgDir cg / "memory.swap.max") "0\n"
      return .ok cg
    catch e => return .error s!"cannot create the cgroup {cg}: {e}"

/-- Removes a case's cgroup and the cgroups the replay made in it (all empty once it ended). -/
def removeScope (cg : String) : IO Unit := do
  try
    for e in ← (cgDir cg).readDir do
      if ← e.path.isDir then try IO.FS.removeDir e.path catch _ => pure ()
    IO.FS.removeDir (cgDir cg)
  catch _ => pure ()

/-- Runs `certify replay ARGS --memory replayMB` of N shards in a fresh admitted cgroup. -/
def certifyAdmitted (c : Ctx) (dir : FilePath) (n : Nat) (args : List String) : IO Result := do
  match ← admittedScope c n with
  | .error why =>
    return { code := 99, out := s!"no admitted cgroup for the replay: {why}", err := "", json := .null }
  | .ok cg =>
    let r ← certify c dir (args ++ ["--memory", toString replayMB]) (cgroup := some cg)
    removeScope cg
    return r

/-! ## The replay -/

def deepGood := "theorem deepLemma (n : Nat) : n + 0 = n := Nat.add_zero n\n"
def deepSorry := "theorem deepLemma (n : Nat) : n + 0 = n := by sorry\n"
def deepAxiom := "axiom deepFact (n : Nat) : n + 0 = n\ntheorem deepLemma (n : Nat) : n + 0 = n := deepFact n\n"

/-- Deep -> Mid -> Final, with Statement beside them, and the non-vacuity companion: Sat's
Satisfiable (True: the statement has no hypothesis) and Final's satisfiable. -/
def replayModules (deep : String) (extra : List (String × String) := [])
    (final := "import Mid\nimport Statement\nimport Sat\ntheorem satisfiable : Satisfiable := trivial\ntheorem final : Statement := midLemma 3 4\n") :
    List (String × String) :=
  [("Deep", deep),
   ("Mid", "import Deep\ntheorem midLemma (a b : Nat) : (a + 0) + b = a + b := by rw [deepLemma]\n"),
   ("Statement", "def Statement : Prop := (3 + 0) + 4 = 3 + 4\ndef Other : Prop := 3 + 4 = 4 + 3\n"),
   ("Sat", "import Statement\ndef Satisfiable : Prop := True\n")] ++
  extra ++ [("Final", final)]

def replayArgs (c : Ctx) (pre : String) (n : Nat) (flags : List String := [])
    (stmt := "Statement") : List String :=
  ["replay"] ++ flags ++ ["Final", "final", stmt, (c.tmp / pre).toString,
    "--receipt", (c.tmp / (pre ++ ".receipt")).toString, "--toolchain", c.sysroot,
    "--shards", toString n]

def replay (c : Ctx) (dir : FilePath) (pre : String) (n : Nat) (flags : List String := [])
    (stmt := "Statement") : IO Result :=
  certifyAdmitted c dir n (replayArgs c pre n flags stmt)

def account (c : Ctx) (pre : String) (n : Nat) : IO Result :=
  certify c c.tmp ["replay-account", (c.tmp / pre).toString, toString n,
    (c.tmp / (pre ++ ".receipt")).toString, "--theorem", "final", "--statement", "Statement",
    "--toolchain", c.sysroot]

def shardFile (c : Ctx) (pre : String) (k n : Nat) (ext : String) : FilePath :=
  c.tmp / s!"{pre}.{k}-of-{n}.{ext}"

/-- Copies the records of PRE (N shards) to NEW. -/
def copyRecords (c : Ctx) (pre new : String) (n : Nat) : IO Unit := do
  for k in [0:n] do
    for ext in ["plan", "proofs", "out", "status"] do
      IO.FS.writeFile (shardFile c new k n ext) (← IO.FS.readFile (shardFile c pre k n ext))

/-- The receipt fields the companion controls read, decoded once: the digest is a string, and a
receipt with it null or absent does not decode. -/
structure ReceiptView where
  companion : Option String := none
  statement_sha256 : String
  deriving FromJson, Inhabited

def refused (name : String) (r : Result) : T Unit :=
  check s!"{name} is refused" (r.code == 1 && !r.ok) s!"exit {r.code}: {r.out}{r.err}"

/-- The non-vacuity companion's kernel replay beside final (Certify/Audit/Replay.lean). -/
def companionReplayTests (c : Ctx) (_good : FilePath) : T Unit := do
  -- The non-vacuity companion (satisfiable : Satisfiable) is replayed with final.
  let comp ← fixture c "comp" (replayModules deepGood
    (extra := [("Sat", "import Statement\ndef Satisfiable : Prop := 1 + 1 = 2\n")])
    (final := "import Mid\nimport Statement\nimport Sat\ntheorem satisfiable : Satisfiable := rfl\n" ++
      "theorem otherProof : 3 + 4 = 4 + 3 := Nat.add_comm 3 4\ntheorem final : Statement := midLemma 3 4\n"))
  let r ← replay c comp "cmp" 2
  check "replay replays the companion with final" r.ok s!"{r.out}{r.err}"
  check "the plan holds the companion"
    (contains (← readFile (shardFile c "cmp" 0 2 "plan")) "satisfiable ") (← readFile (shardFile c "cmp" 0 2 "plan"))
  check "the shard records name the companion"
    (contains (← readFile (shardFile c "cmp" 0 2 "out")) "COMPANION satisfiable : Satisfiable") (← readFile (shardFile c "cmp" 0 2 "out"))
  -- The accounting requires the companion too: every shard names it, and the plan holds it.
  check "the accounting of records with the companion succeeds" (← account c "cmp" 2).ok
  copyRecords c "cmp" "cmpl" 2
  for k in [0:2] do
    let o := shardFile c "cmpl" k 2 "out"
    IO.FS.writeFile o ("\n".intercalate (((← IO.FS.readFile o).splitOn "\n").filter (!·.startsWith "COMPANION ")))
  let r ← account c "cmpl" 2
  refused "legacy records without the companion" r
  check "it is named" (contains (r.str "error") "does not report replaying the non-vacuity companion satisfiable") (r.str "error")
  copyRecords c "cmp" "cmpo" 2
  let o1 := shardFile c "cmpo" 1 2 "out"
  IO.FS.writeFile o1 ("\n".intercalate (((← IO.FS.readFile o1).splitOn "\n").filter (!·.startsWith "COMPANION ")))
  refused "records where one shard omits the companion" (← account c "cmpo" 2)
  -- And its statement: a companion line naming another statement is not the companion.
  copyRecords c "cmp" "cmps" 2
  for k in [0:2] do
    let o := shardFile c "cmps" k 2 "out"
    IO.FS.writeFile o ((← IO.FS.readFile o).replace "COMPANION satisfiable : Satisfiable" "COMPANION satisfiable : Other")
  let r ← account c "cmps" 2
  refused "records whose companion proves another statement" r
  check "it is named" (contains (r.str "error") "satisfiable : Satisfiable") (r.str "error")
  let r ← replay c comp "cmpt" 1 ["--tamper", "satisfiable", "otherProof"]
  refused "a tampered companion proof" r
  check "the kernel rejects the tampered companion"
    (contains (← readFile (shardFile c "cmpt" 0 1 "out")) "satisfiable") (← readFile (shardFile c "cmpt" 0 1 "out"))
  let compBad ← fixture c "compbad" (replayModules deepGood
    (extra := [("Sat", "import Statement\ndef Satisfiable : Prop := 1 + 1 = 2\n")])
    (final := "import Mid\nimport Statement\nimport Sat\ntheorem satisfiable : 1 + 1 = 2 := rfl\ntheorem final : Statement := midLemma 3 4\n"))
  let compNone ← fixture c "compnone" (replayModules deepGood
    (final := "import Mid\nimport Statement\ntheorem final : Statement := midLemma 3 4\n"))
  let r ← replay c compNone "cmpn" 1
  refused "a replay without the non-vacuity companion" r
  check "it is named" (contains (← readFile (shardFile c "cmpn" 0 1 "out")) "the non-vacuity companion satisfiable : Satisfiable is missing")
    (← readFile (shardFile c "cmpn" 0 1 "out"))
  let r ← replay c compBad "cmpb" 1
  refused "a companion whose type is not exactly Satisfiable" r
  check "it is named" (contains (← readFile (shardFile c "cmpb" 0 1 "out")) "the type of the companion satisfiable is not exactly Satisfiable")
    (← readFile (shardFile c "cmpb" 0 1 "out"))

def replayTests (c : Ctx) : T Unit := do
  let good ← fixture c "good" (replayModules deepGood)
  let sorryD ← fixture c "sorry" (replayModules deepSorry)
  let axiomD ← fixture c "axiom" (replayModules deepAxiom)
  -- Positive: one shard and three shards account for the same closure.
  let g1 ← replay c good "g1" 1
  check "the good closure replays in one shard" g1.ok s!"{g1.out}{g1.err}"
  check "its summary is the accounting's" (contains (g1.str "message") "0 unaccounted") (g1.str "message")
  let g3 ← replay c good "g3" 3
  check "the good closure replays in three shards" g3.ok s!"{g3.out}{g3.err}"
  check "one shard and three shards plan the same closure"
    ((← readFile (shardFile c "g1" 0 1 "plan")) == (← readFile (shardFile c "g3" 0 3 "plan")) &&
      !(← readFile (shardFile c "g1" 0 1 "plan")).isEmpty)
  -- Every shard ran in its own cgroup capped at replayMB without swap, and said so first.
  let outs ← (List.range 3).mapM fun k => readFile (shardFile c "g3" k 3 "out")
  check "each shard's record starts with its memory admission"
    ((List.range 3).all fun k => (outs[k]!).startsWith s!"ADMITTED shard {k} of 3 in " &&
      contains ((outs[k]!.splitOn "\n").head!) s!": memory.max {replayMB * MiB} bytes, memory.swap.max 0") (outs.headD "")
  let adm := (g3.json.getObjVal? "admission").toOption.getD .null
  check "the replay reports its admission and released its shards' cgroups"
    ((adm.getObjValAs? Nat "memory_per_shard_mb").toOption == some replayMB &&
      (match (adm.getObjVal? "shards").toOption with | some (.arr xs) => xs.size == 3 | _ => false) &&
      (adm.getObjVal? "unreleased").toOption == some (.arr #[])) adm.compress
  let r1 := (Json.parse (← readFile (c.tmp / "g1.receipt"))).toOption.getD .null
  let r3 := (Json.parse (← readFile (c.tmp / "g3.receipt"))).toOption.getD .null
  let get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD .null
  let names : List String := match get r1 "constants" with
    | .arr xs => xs.toList.filterMap fun x => match x with
      | .arr #[.str n, _] => some n
      | _ => none
    | _ => []
  let shardSum : Nat := match get r3 "shards" with
    | .arr xs => xs.foldl (fun a s => a + ((s.getObjValAs? Nat "proofs_checked").toOption.getD 0)) 0
    | _ => 0
  let closure := (r1.getObjValAs? Nat "closure").toOption.getD 0
  check "the receipts agree and hold the closure"
    (get r1 "closure_sha256" == get r3 "closure_sha256" && get r1 "closure" == get r3 "closure" &&
      closure > 100 &&
      ["final", "midLemma", "deepLemma", "Nat.add_zero", "Statement", "Nat", "Eq"].all names.contains &&
      (match get r1 "axioms" with
        | .arr xs => xs.all fun a => [Json.str "propext", .str "Classical.choice", .str "Quot.sound"].contains a
        | _ => false) &&
      get r1 "sorry_present" == .bool false &&
      some shardSum == (r1.getObjValAs? Nat "theorem_proofs").toOption)
    s!"{r1.compress.take 300}"
  check "the receipt has exactly the accounting's fields"
    (((match r1 with
      | .obj kvs => kvs.keys
      | _ => []).mergeSort (· ≤ ·)) ==
      (["closure", "replayed_count", "trusted_count", "trusted", "unaccounted", "unit", "theorem",
        "statement", "closure_sha256", "kinds", "theorem_proofs", "axioms", "axioms_allowed",
        "sorry_present", "constants", "shards", "checker", "toolchain", "companion",
        "statement_sha256"].mergeSort (· ≤ ·)))
  -- The receipt as the interchange's replay_receipt document.
  let doc := c.tmp / "gd.document.json"
  let gd ← certifyAdmitted c good 1 ["replay", "Final", "final", "Statement", (c.tmp / "gd").toString,
    "--receipt", (c.tmp / "gd.receipt").toString, "--toolchain", c.sysroot, "--document", doc.toString]
  let dj := (Json.parse (← readFile doc)).toOption.getD .null
  let rj := (Json.parse (← readFile (c.tmp / "gd.receipt"))).toOption.getD .null
  check "the replay writes its receipt as a replay_receipt document"
    (gd.ok && get dj "schema" == .str "solar-certify" && get dj "version" == .str s!"{Certify.Schema.version.1}.{Certify.Schema.version.2}" &&
      get dj "kind" == .str "replay_receipt" && get dj "body" == rj && rj != .null &&
      (← readFile doc).endsWith "\n" &&
      (← readFile doc).startsWith "{\n  \"body\": {\n    \"axioms\": [") (← readFile doc |>.map (fun s => (s.take 300).toString))
  -- replay REQUEST: the request names the run; the records, receipt and document go beside it.
  IO.FS.writeFile (good / "request.json") ("{\"schema\": \"solar-certify\", \"version\": \"" ++
    s!"{Certify.Schema.version.1}.{Certify.Schema.version.2}" ++ "\", \"kind\": \"certify_request\", \"body\": " ++
    "{\"name\": \"q\", \"contract\": \"C\", \"module\": \"Certified.q\", \"tier\": \"certified\", " ++
    "\"source\": {\"path\": \"q.sol\", \"sha256\": \"0000000000000000000000000000000000000000000000000000000000000000\"}, \"documents\": [], \"constructor_args\": [], " ++
    "\"lean\": {\"heartbeats\": 200000, \"max_rec_depth\": null}, \"report\": \"report.json\", " ++
    "\"succeeds_witness\": null, \"routes\": [], \"any_caller\": false, \"constructor_widths\": [], \"negative\": null, \"source_closure_sha256\": null}}\n")
  compile c good [
    ("q.Statement", "namespace Certified.q.Final
def Statement : Prop := ∀ p : Prop, p ∨ ¬p
end Certified.q.Final
"),
    ("q.Satisfiable", "import q.Statement
namespace Certified.q.Final
def Satisfiable : Prop := ∃ p : Prop, True
end Certified.q.Final
"),
    ("q.Final", "import q.Statement
import q.Satisfiable
namespace Certified.q.Final
theorem final : Statement := fun p => Classical.em p
theorem satisfiable : Satisfiable := ⟨True, trivial⟩
end Certified.q.Final
")]
  let rq ← certifyAdmitted c good 2 ["replay", (good / "request.json").toString, "--shards", "2"]
  let qd := (Json.parse (← readFile (good / "replay_receipt.json"))).toOption.getD .null
  let qb := (qd.getObjVal? "body").toOption.getD .null
  check "replay REQUEST replays the request's final and writes its replay_receipt beside it"
    (rq.ok && get qd "kind" == .str "replay_receipt" &&
      get qb "theorem" == .str "Certified.q.Final.final" &&
      (← (good / "replay" / "receipt.json").pathExists)) s!"{rq.out}"
  -- The receipt always carries the companion (its name, or null) and the statement's digest.
  let view (j : Json) : ReceiptView := (fromJson? j).toOption.getD default
  let gdv := view rj
  let qv := view qb
  let g3v := view r3
  check "the receipt names the companion the replay covered"
    (gd.ok && gdv.companion == some "satisfiable" && gdv.statement_sha256.length == 64) rj.compress
  check "the companion beside the final is replayed with it and named in the receipt"
    (rq.ok && qv.companion == some "Certified.q.Final.satisfiable" &&
      contains (← readFile (good / "replay" / "closure.0-of-2.out")) "COMPANION Certified.q.Final.satisfiable") s!"{qb.compress.take 300}"
  check "the statement digest is the statement's: equal for one statement, different for another"
    (gdv.statement_sha256 == g3v.statement_sha256 && qv.statement_sha256.length == 64 &&
      qv.statement_sha256 != gdv.statement_sha256) s!"{gdv.statement_sha256} {g3v.statement_sha256} {qv.statement_sha256}"
  -- A companion of another type is refused before any shard runs.
  let wrong ← fixture c "wrongcomp" [("Statement", "def Statement : Prop := 1 + 1 = 2
def Satisfiable : Prop := True
"),
    ("Final", "import Statement
theorem final : Statement := rfl
theorem satisfiable : 1 = 1 := rfl
")]
  refused "a companion whose type is not Satisfiable" (← replay c wrong "wc" 1)
  let bad ← certify c good ["replay", (c.tmp / "no-such-request.json").toString]
  check "a missing request is refused with one JSON object" (bad.code == 1 && !bad.ok && !(bad.str "error").isEmpty) s!"{bad.out}"
  -- A sorry, an axiom deep in the closure.
  let s ← replay c sorryD "s" 1
  refused "a sorry deep in the closure" s
  check "the sorry is named" (contains (← readFile (shardFile c "s" 0 1 "out")) "sorryAx")
  let a ← replay c axiomD "a" 1
  refused "an axiom deep in the closure" a
  check "the axiom is named" (contains (← readFile (shardFile c "a" 0 1 "out")) "deepFact")
  companionReplayTests c good
  -- A tampered Init lemma, in one shard and in three.
  let t ← replay c good "t" 1 ["--tamper", "Nat.add_zero", "Nat.le_refl"]
  refused "a tampered Init lemma (Nat.add_zero)" t
  check "the kernel rejects the tampered Nat.add_zero"
    (contains (← readFile (shardFile c "t" 0 1 "out")) "declaration type mismatch, 'Nat.add_zero'")
    (← readFile (shardFile c "t" 0 1 "out"))
  let t3 ← replay c good "t3" 3 ["--tamper", "Nat.add_zero", "Nat.le_refl"]
  refused "a tampered Init lemma in three shards" t3
  let sts ← (List.range 3).mapM fun k => return (← readFile (shardFile c "t3" k 3 "status")).trimAscii.toString
  check "the tamper is caught by exactly its own shard" (sts.mergeSort (· ≤ ·) == ["0", "0", "1"]) s!"{sts}"
  -- An omitted dependency.
  let o ← replay c good "o" 1 ["--omit", "Nat.add_zero"]
  refused "an omitted dependency (Nat.add_zero)" o
  check "the kernel rejects the closure without Nat.add_zero"
    (contains (← readFile (shardFile c "o" 0 1 "out")) "the kernel rejects the closure")
  -- A harmless test-only run replays, and is still never accounted for.
  let h ← replay c good "same" 1 ["--tamper", "deepLemma", "deepLemma"]
  refused "a receipt from a test-only run" h
  check "the harmless test-only run replays"
    (contains (← readFile (shardFile c "same" 0 1 "out")) "\nREPLAYED ")
  -- A theorem whose type is not the statement.
  let ty ← replay c good "ty" 1 (stmt := "Other")
  refused "a theorem whose type is not the statement" ty
  check "the expected-type mismatch is named" (contains (ty.str "error") "the type of final is not exactly Other")
    (ty.str "error")
  -- A declaration added with the kernel check switched off: the environment reads it as a theorem,
  -- only the kernel refuses it.
  let skip ← fixture c "skip" (replayModules deepGood
    (extra := [("Fake", "import Lean\nopen Lean Elab Command Term Meta in\nrun_cmd liftTermElabM do\n  let opt := Name.mkStr (Name.mkStr .anonymous \"debug\") \"skipKernelTC\"\n  withOptions (·.setBool opt true) do\n    addDecl (.thmDecl { name := `fake, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })\n")])
    (final := "import Mid\nimport Statement\nimport Fake\nimport Sat\ntheorem satisfiable : Satisfiable := trivial\ntheorem final : Statement := False.elim fake\n"))
  let sk ← replay c skip "skip" 1
  refused "a declaration the kernel never checked" sk
  check "the kernel names it" (contains (← readFile (shardFile c "skip" 0 1 "out")) "fake")
    (← readFile (shardFile c "skip" 0 1 "out"))
  -- The accounting of the records: the good ones, then an omitted shard, a wrong count, an
  -- overlap, a hole and a different closure.
  let ok3 ← account c "g3" 3
  check "the good records are accounted for" ok3.ok s!"{ok3.out}"
  copyRecords c "g3" "m" 3
  IO.FS.removeFile (shardFile c "m" 2 3 "status")
  refused "an omitted shard" (← account c "m" 3)
  copyRecords c "g3" "w" 3
  refused "three shards accounted as two" (← account c "w" 2)
  -- Overlap: shard 0's first proof also in shard 1, with shard 1's count fixed up.
  let bumpCount (pre : String) (k : Nat) (count : Nat) : IO Unit := do
    let f := shardFile c pre k 3 "out"
    let ls := (← IO.FS.readFile f).splitOn "\n"
    let ls := ls.map fun l =>
      if l.startsWith "REPLAYED " then
        match l.splitOn " constants, " with
        | [a, b] => a ++ " constants, " ++ toString count ++ " theorem proofs" ++
            String.join ((b.splitOn " theorem proofs").drop 1)
        | _ => l
      else l
    IO.FS.writeFile f ("\n".intercalate ls)
  copyRecords c "g3" "v" 3
  let p0 := ((← IO.FS.readFile (shardFile c "v" 0 3 "proofs")).splitOn "\n").filter (!·.isEmpty)
  let p1 := ((← IO.FS.readFile (shardFile c "v" 1 3 "proofs")).splitOn "\n").filter (!·.isEmpty)
  let p1' := (p0.take 1 ++ p1).mergeSort (· ≤ ·)
  IO.FS.writeFile (shardFile c "v" 1 3 "proofs") (String.join (p1'.map (· ++ "\n")))
  bumpCount "v" 1 p1'.length
  refused "overlapping shards" (← account c "v" 3)
  copyRecords c "g3" "h" 3
  IO.FS.writeFile (shardFile c "h" 0 3 "proofs") (String.join ((p0.drop 1).map (· ++ "\n")))
  bumpCount "h" 0 (p0.length - 1)
  refused "shards that leave a proof unchecked" (← account c "h" 3)
  copyRecords c "g3" "na" 3
  let o1 := shardFile c "na" 1 3 "out"
  IO.FS.writeFile o1 ("\n".intercalate (((← IO.FS.readFile o1).splitOn "\n").filter (!·.startsWith "ADMITTED ")))
  let na ← account c "na" 3
  refused "a shard that does not report its memory admission" na
  check "the missing admission is named" (contains (na.str "error") "shard 1 of 3 does not report its memory admission") (na.str "error")
  copyRecords c "g3" "p" 3
  IO.FS.writeFile (shardFile c "p" 1 3 "plan") ((← IO.FS.readFile (shardFile c "p" 1 3 "plan")) ++ "Extra.c Extra.c def\n")
  refused "shards with different closures" (← account c "p" 3)

/-! ## check-final and axioms -/

def shapesStub : String :=
  "namespace SolidCore.Refinement.Shapes\ndef Certified (_ _ : Nat) (_ : ByteArray) : Prop := True\nend SolidCore.Refinement.Shapes\n"

/-- n.Statement: `runtimeBytes` 0x608060, `code` built from it, and a claim only classical logic
proves, applying the certified shape to `code`. -/
def statementSrc (extraImport : String := "") (stmt? : Option String := none)
    (sat? : Option String := some "∃ p : Prop, True") : String :=
  "import ShapesStub\n" ++ extraImport ++
  "namespace Certified.n.Final\ndef runtimeBytes : List Nat := [96, 128, 96]\n" ++
  "def code : ByteArray := ⟨(runtimeBytes.map UInt8.ofNat).toArray⟩\n" ++
  "def Statement : Prop := " ++ stmt?.getD
    "[96, 128, 96] = runtimeBytes ∧ (SolidCore.Refinement.Shapes.Certified 0 0 code ∧ ∀ p : Prop, p ∨ ¬p)" ++
  -- The non-vacuity instance (Certify/Audit/NonVacuity.lean) of the default claim: its ∀ p : Prop.
  (match sat? with | some s => "\ndef Satisfiable : Prop := " ++ s | none => "") ++
  "\nend Certified.n.Final\n"

def finalSrc (thm : String := "theorem satisfiable : Satisfiable := ⟨True, trivial⟩\ntheorem final : Statement := ⟨rfl, trivial, fun p => Classical.em p⟩") : String :=
  "import n.Statement\nimport n.Helper\nnamespace Certified.n.Final\n" ++ thm ++ "\nend Certified.n.Final\n"

def helperClean := "theorem n_aux_ok (a : Nat) : a + 0 = a := Nat.add_zero a\n"

def finalPkg (c : Ctx) (name : String) (helper : String := helperClean) (stmt := statementSrc)
    (final := finalSrc) : IO FilePath :=
  fixture c name [("ShapesStub", shapesStub), ("n.Helper", helper), ("n.Statement", stmt),
    ("n.Final", final)]

/-- The part of a lean_report the non-vacuity cases read, decoded once. -/
structure ReportRow where
  name : String
  status : String
  axioms : Array String
  companion_of : Option String := none
  deriving FromJson, Repr

structure ReportBody where
  theorems : Array ReportRow
  deriving FromJson

structure ReportDoc where
  body : ReportBody
  deriving FromJson

/-- A document a report says it read, with the SHA-256 of the bytes it read. -/
structure DocRead where
  kind : String
  path : String
  sha256 : String
  deriving FromJson, BEq, Repr

/-- What check-final's report says it read: its request, or why it names nothing. -/
structure FinalDocProbes where
  documents : Option (Array DocRead) := none
  documents_unbound : Option String := none
  deriving FromJson

/-- check-final's report body, as far as the documents tests read it. -/
structure FinalDocBody where
  module : String
  probes : FinalDocProbes
  deriving FromJson

/-- check-final's report document. -/
structure FinalDocReport where
  body : FinalDocBody
  deriving FromJson

/-- check-final's report at `p`, decoded once, or none when it does not read. -/
def finalDocs (p : FilePath) : IO (Option FinalDocReport) := do
  return (Json.parse (← readFile p) >>= fromJson?).toOption

/-- The class of check-final's refusal (`Certify.Class`), decoded once from its result. -/
structure ClassOf where
  «class» : Option String := none
  deriving FromJson

/-- The non-vacuity companion and the premise audit, end to end through check-final. -/
def nonVacuityTests (c : Ctx) : T Unit := do
  -- Non-vacuity and premises (Certify/Audit/NonVacuity.lean, Premises.lean): Satisfiable, outside
  -- the proof module, is the instance of every hypothesis together and satisfiable proves it; a
  -- runner premise only as a claim; a witness premise covered by the companion. Each result is
  -- decoded once into Premises.Verdict, the report into ReportDoc.
  let premStub := "namespace SolidCore.Refinement.Solar.AssembleCallSeg\ndef StaticRunner (g : Nat) : Prop := g < 10\nend SolidCore.Refinement.Solar.AssembleCallSeg\n" ++
    "namespace SolidCore.Refinement.Shapes\ndef FootSeparated (k : Nat) : Prop := k < 3\nend SolidCore.Refinement.Shapes\n"
  let inst := "∃ k, SolidCore.Refinement.Shapes.FootSeparated k ∧ ∃ p : Prop, True"
  let premPkg (name claim proof : String) (sat? : Option String) (satProof? : Option String := some "trivial")
      (helper := helperClean) : IO FilePath :=
    fixture c name [("ShapesStub", shapesStub ++ premStub), ("n.Helper", "import ShapesStub\n" ++ helper),
      ("n.Statement", statementSrc (sat? := sat?)
        (stmt? := some s!"[96, 128, 96] = runtimeBytes ∧ (SolidCore.Refinement.Shapes.Certified 0 0 code ∧ {claim})")),
      ("n.Final", finalSrc ((satProof?.map (s!"theorem satisfiable : Satisfiable := {·}\n")).getD "" ++
        s!"theorem final : Statement := ⟨rfl, trivial, {proof}⟩"))]
  let verdict (r : Result) : Certify.Audit.Premises.Verdict :=
    (fromJson? r.json).toOption.getD { ok := false, error := some s!"undecodable check-final result: {r.out}" }
  let why (r : Result) : String := (verdict r).error.getD ""
  let rows (r : Result) : Array Certify.Audit.Premises.Row := (verdict r).premises.getD #[]
  let classed (r : Result) (k : Certify.Class) : T Unit :=
    let got := ((fromJson? r.json : Except String ClassOf).toOption.bind (·.«class»))
    check s!"its class is {k.name}" (got == some k.name) s!"{got}"
  let runner := "SolidCore.Refinement.Solar.AssembleCallSeg.StaticRunner 3"
  let pr ← premPkg "cf-prem-runner" s!"({runner} → ∀ p : Prop, p ∨ ¬p)" "fun _ p => Classical.em p"
    (some s!"{runner} ∧ ∃ p : Prop, True") (some "⟨(by decide : 3 < 10), True, trivial⟩")
  let r ← certify c pr ["check-final", "n", "n.Helper"]
  refused "a statement that assumes a runner premise" r
  check "it is named" (contains (why r) "premises: " &&
    contains (why r) "runner premise SolidCore.Refinement.Solar.AssembleCallSeg.StaticRunner is a hypothesis") (why r)
  let pc ← premPkg "cf-prem-claim" s!"{runner} ∧ ∀ p : Prop, p ∨ ¬p" "(by decide : 3 < 10), fun p => Classical.em p" (some "∃ p : Prop, True") (some "⟨True, trivial⟩")
  let r ← certify c pc ["check-final", "n", "n.Helper"]
  check "check-final accepts a runner premise the statement proves"
    ((verdict r).ok && (rows r).any (fun w => w.position == "claim" && !w.refused)) s!"{r.out}{r.err}"
  let wa := "(∀ k, SolidCore.Refinement.Shapes.FootSeparated k → ∀ p : Prop, p ∨ ¬p)"
  let instProof := "⟨0, (by decide : 0 < 3), True, trivial⟩"
  let r ← certify c (← premPkg "cf-nv-missing" wa "fun _ _ p => Classical.em p" none none) ["check-final", "n", "n.Helper"]
  refused "a statement with no non-vacuity companion" r
  check "it is named" (contains (why r) "nonvacuity: Certified.n.Final.Satisfiable is not defined") (why r)
  classed r .nonvacuityMissing
  let r ← certify c (← premPkg "cf-nv-true" wa "fun _ _ p => Classical.em p" (some "True")) ["check-final", "n", "n.Helper"]
  refused "a companion weaker than the statement's hypotheses (True)" r
  check "it is named" (contains (why r) "is not the instance of the statement's hypotheses") (why r)
  classed r .nonvacuityFailed
  let r ← certify c (← premPkg "cf-nv-later" "(∀ k, SolidCore.Refinement.Shapes.FootSeparated k → k < 2 → ∀ p : Prop, p ∨ ¬p)"
    "fun _ _ _ p => Classical.em p" (some inst) (some instProof)) ["check-final", "n", "n.Helper"]
  refused "a companion that drops a hypothesis" r
  check "it is named" (contains (why r) "is not the instance of the statement's hypotheses") (why r)
  classed r .nonvacuityFailed
  -- Unsatisfiable hypotheses: no k < 0, so no companion can be proved.
  let uc := "(∀ k : Nat, k < 0 → ∀ p : Prop, p ∨ ¬p)"
  let r ← certify c (← premPkg "cf-nv-unsat" uc "fun _ _ p => Classical.em p" (some "∃ k : Nat, k < 0 ∧ ∃ p : Prop, True") none) ["check-final", "n", "n.Helper"]
  refused "a statement with unsatisfiable hypotheses" r
  check "it is named" (contains (why r) "no theorem Certified.n.Final.satisfiable proves") (why r)
  classed r .nonvacuityMissing
  let r ← certify c (← premPkg "cf-nv-sorry" uc "fun _ _ p => Classical.em p" (some "∃ k : Nat, k < 0 ∧ ∃ p : Prop, True") (some "sorry")) ["check-final", "n", "n.Helper"]
  refused "a companion proved by sorry" r
  check "it is named" (contains (why r) "sorryAx") (why r)
  classed r .nonvacuityFailed
  let r ← certify c (← premPkg "cf-nv-inproof" wa "fun _ _ p => Classical.em p" none (some instProof)
    (helper := helperClean ++ s!"namespace Certified.n.Final\ndef Satisfiable : Prop := {inst}\nend Certified.n.Final\n"))
    ["check-final", "n", "n.Helper"]
  refused "a companion instance declared by the proof module" r
  check "it is named" (contains (why r) "imports n.Helper") (why r)
  classed r .nonvacuityFailed
  let tp ← fixture c "cf-nv-type" [("ShapesStub", shapesStub ++ premStub), ("n.Helper", "import ShapesStub\n" ++ helperClean),
    ("n.Statement", statementSrc (sat? := some inst)
      (stmt? := some s!"[96, 128, 96] = runtimeBytes ∧ (SolidCore.Refinement.Shapes.Certified 0 0 code ∧ {wa})")),
    ("n.Final", finalSrc s!"theorem satisfiable : {inst} := {instProof}\ntheorem final : Statement := ⟨rfl, trivial, fun _ _ p => Classical.em p⟩")]
  let r ← certify c tp ["check-final", "n", "n.Helper"]
  refused "a companion whose type is the instance unfolded" r
  check "it is named" (contains (why r) "is not exactly Certified.n.Final.Satisfiable") (why r)
  classed r .nonvacuityFailed
  let r ← certify c (← premPkg "cf-nv-empty" "(∀ x : Empty, ∀ p : Prop, p ∨ ¬p)" "fun _ p => Classical.em p"
    (some "∃ x : Empty, ∃ p : Prop, True") none) ["check-final", "n", "n.Helper"]
  refused "a statement over an empty type" r
  check "it is named" (contains (why r) "no theorem Certified.n.Final.satisfiable proves") (why r)
  classed r .nonvacuityMissing
  let r ← certify c (← premPkg "cf-nv-empty-true" "(∀ x : Empty, ∀ p : Prop, p ∨ ¬p)" "fun _ p => Classical.em p"
    (some "True") (some "trivial")) ["check-final", "n", "n.Helper"]
  refused "a statement over an empty type whose companion is True" r
  check "it is named" (contains (why r) "is not the instance of the statement's hypotheses") (why r)
  classed r .nonvacuityFailed
  -- The companion's axioms are in its report row.
  let ap ← premPkg "cf-nv-axioms" wa "fun _ _ p => Classical.em p" (some inst) (some s!"Classical.choice ⟨{instProof}⟩")
  let arep := c.tmp / "cf-nv-axioms.report.json"
  let r ← certify c ap ["check-final", "n", "n.Helper", "--report", arep.toString]
  let atxt ← readFile arep
  let adoc : Except String ReportDoc := Json.parse atxt >>= fromJson?
  check "the companion's row names its axioms"
    (r.ok && match adoc with
     | .ok d => d.body.theorems.any (fun t => t.name == "Certified.n.Final.satisfiable" && t.axioms.contains "Classical.choice")
     | .error _ => false) s!"{r.out.take 300} {atxt.take 400}"
  -- A witness premise whose hypothesis is no conjunct of the instance (inside an Iff, an atom of
  -- the instance) is refused, even with a checked companion.
  let r ← certify c (← premPkg "cf-nv-iff" "(SolidCore.Refinement.Shapes.FootSeparated 1 ↔ True) ∧ ∀ p : Prop, p ∨ ¬p"
    "⟨fun _ => trivial, fun _ => (by decide : 1 < 3)⟩, fun p => Classical.em p" (some "∃ p : Prop, True") (some "⟨True, trivial⟩"))
    ["check-final", "n", "n.Helper"]
  refused "a witness premise inside an atom the instance does not open" r
  check "it is named" (contains (why r) "nonvacuity: the walk cannot build the instance") (why r)
  -- A function with no parameters end to end: check-final recomputes the instance (its argument
  -- list of length 0 asks for no member) and the replay carries the companion.
  let gt ← premPkg "cf-nv-getter" "(∀ n : Nat, n = 0 → ∃ args : List Nat, args.length = n ∧ ∀ a ∈ args, a < 5) ∧ ∀ p : Prop, p ∨ ¬p"
    "fun n h => ⟨[], by subst h; rfl, fun _ ha => nomatch ha⟩, fun p => Classical.em p"
    (some "(∃ n : Nat, n = 0) ∧ ∃ p : Prop, True") (some "⟨⟨0, rfl⟩, True, trivial⟩")
  let r ← certify c gt ["check-final", "n", "n.Helper"]
  check "check-final accepts a parameterless function's companion" (verdict r).ok s!"{r.out}{r.err}"
  let rg ← certifyAdmitted c gt 1 ["replay", "n.Final", "Certified.n.Final.final", "Certified.n.Final.Statement",
    (c.tmp / "getter").toString, "--receipt", (c.tmp / "getter.receipt").toString, "--toolchain", c.sysroot, "--shards", "1"]
  check "the replay carries a parameterless function's companion"
    (rg.ok && contains (← readFile (shardFile c "getter" 0 1 "out")) "COMPANION Certified.n.Final.satisfiable : Certified.n.Final.Satisfiable")
    s!"{rg.out}{rg.err}"
  check "its records are accounted with the companion"
    (← certify c c.tmp ["replay-account", (c.tmp / "getter").toString, "1", (c.tmp / "getter.receipt2").toString,
      "--theorem", "Certified.n.Final.final", "--statement", "Certified.n.Final.Statement", "--toolchain", c.sysroot]).ok
  let gp ← premPkg "cf-nv-good" wa "fun _ _ p => Classical.em p" (some inst) (some instProof)
  let rep := c.tmp / "cf-nv-good.report.json"
  let r ← certify c gp ["check-final", "n", "n.Helper", "--report", rep.toString]
  check "check-final accepts a separation premise its companion covers"
    ((verdict r).ok && (rows r).any (·.witness == some "Certified.n.Final.satisfiable")) s!"{r.out}{r.err}"
  let txt ← readFile rep
  let doc : Except String ReportDoc := Json.parse txt >>= fromJson?
  check "its lean_report has the companion's row, checked, the companion of the final"
    (match doc with
     | .ok d => d.body.theorems.any (fun t => t.name == "Certified.n.Final.satisfiable" && t.status == "checked" &&
         t.companion_of == some "Certified.n.Final.final")
     | .error _ => false) s!"{repr (doc.map (·.body.theorems.map (·.name)))}"
  -- The controls the non-vacuity rule exists for: a headline conditional on False, with no
  -- companion, and with a companion that is not the instance of its hypotheses.
  let fh := "(False → ∀ p : Prop, p ∨ ¬p)"
  let fp := "fun _ p => Classical.em p"
  let r ← certify c (← premPkg "cf-nv-false" fh fp none none) ["check-final", "n", "n.Helper"]
  refused "a headline whose hypothesis is False, with no companion" r
  check "it is named" (contains (why r) "nonvacuity: Certified.n.Final.Satisfiable is not defined") (why r)
  classed r .nonvacuityMissing
  let r ← certify c (← premPkg "cf-nv-false-unlinked" fh fp (some "True") (some "trivial"))
    ["check-final", "n", "n.Helper"]
  refused "a headline whose hypothesis is False, with a companion not linked to it (True)" r
  check "it is named" (contains (why r) "is not the instance of the statement's hypotheses") (why r)
  classed r .nonvacuityFailed
  let r ← certify c (← premPkg "cf-nv-false-inst" fh fp (some "False ∧ ∃ p : Prop, True") none) ["check-final", "n", "n.Helper"]
  refused "a headline whose hypothesis is False, with its instance and no proof" r
  check "it is named" (contains (why r) "no theorem Certified.n.Final.satisfiable proves") (why r)
  classed r .nonvacuityMissing
  -- A companion proved from a declared axiom, not only the three.
  let r ← certify c (← premPkg "cf-nv-axiom" wa "fun _ _ p => Classical.em p" (some inst) (some "n_sat_ax")
    (helper := helperClean ++ s!"axiom n_sat_ax : {inst}\n")) ["check-final", "n", "n.Helper"]
  refused "a companion proved from a declared axiom" r
  check "it is named" (contains (why r) "depends on axioms beyond propext, Classical.choice and Quot.sound" &&
    contains (why r) "n_sat_ax") (why r)
  classed r .nonvacuityFailed
  -- The companion's proof may add auxiliary declarations under satisfiable (a match's matcher,
  -- satisfiable.match_1_1), in a module of the run; a name under satisfiable from a module outside
  -- the run is refused.
  let auxProof := "match (⟨True, trivial⟩ : ∃ p : Prop, True) with | ⟨p, h⟩ => ⟨p, h⟩"
  -- The companion in a module of its own, as a run's NAME.Companion, which the final imports.
  let ax ← fixture c "cf-nv-aux" [("ShapesStub", shapesStub), ("n.Helper", helperClean), ("n.Statement", statementSrc),
    ("n.Companion", s!"import n.Statement\nnamespace Certified.n.Final\ntheorem satisfiable : Satisfiable := {auxProof}\nend Certified.n.Final\n"),
    ("n.Final", "import n.Statement\nimport n.Helper\nimport n.Companion\nnamespace Certified.n.Final\n" ++
      "theorem final : Statement := ⟨rfl, trivial, fun p => Classical.em p⟩\nend Certified.n.Final\n")]
  let probe ← try
      compile c ax [("Probe", "import Lean\nimport n.Companion\nopen Lean in\nrun_cmd do\n  let aux := (← getEnv).constants.fold (init := #[]) fun acc n _ =>\n    if n.getPrefix == `Certified.n.Final.satisfiable && n.toString.endsWith \"match_1_1\" then acc.push n else acc\n  unless aux.size == 1 do\n    throwError \"no auxiliary matcher under satisfiable: {aux}\"\n")]
      pure true
    catch _ => pure false
  check "the companion's proof adds the auxiliary satisfiable.match_1_1" probe
  let r ← certify c ax ["check-final", "n", "n.Helper", "608060"]
  check "check-final accepts a companion with an auxiliary declaration under satisfiable" r.ok s!"{r.out}{r.err}"
  let fo ← fixture c "cf-nv-aux-foreign" [("ShapesStub", shapesStub ++
      "namespace Certified.n.Final.satisfiable\ndef extra : Nat := 0\nend Certified.n.Final.satisfiable\n"),
    ("n.Helper", helperClean), ("n.Statement", statementSrc), ("n.Final", finalSrc)]
  let r ← certify c fo ["check-final", "n", "n.Helper", "608060"]
  refused "a name under satisfiable declared outside the run" r
  check "it is named, as checker_refused"
    (contains (r.str "error") "Certified.n.Final.satisfiable.extra is declared under the statement's namespace" &&
      r.str "class" == "checker_refused") s!"{r.str "error"} {r.str "class"}"
  check "its refusal record: foreign_name on Certified.n.Final.satisfiable.extra"
    (r.refusal == some ("foreign_name", `Certified.n.Final.satisfiable.extra)) s!"{r.out}"

def checkFinalTests (c : Ctx) : T Unit := do
  let hex := "608060"
  let d ← finalPkg c "cf-good"
  let r ← certify c d ["check-final", "n", "n.Helper", hex]
  check "check-final accepts the good statement" r.ok s!"{r.out}{r.err}"
  check "it gates the fresh bytes"
    (r.str "fresh" == "FRESH Certified.n.Final.runtimeBytes = the 3 bytes this run emitted") (r.str "fresh")
  check "it lists the closure's modules, the generated ones for replay"
    (contains r.out "\"module\": \"n.Final\"" && contains r.out "\"kind\": \"replay\"" &&
      contains r.out "\"module\": \"Init.Prelude\"")
  let mods := ((r.json.getObjVal? "module_axioms").toOption.bind fun j => (j.getObjValAs? Nat "modules").toOption)
  check "the module guard covers the run's three modules" (mods == some 3) s!"{mods}"
  let cl ← certify c d ["check-final", "--closure", "n.Statement"]
  check "check-final --closure lists a module's closure"
    (cl.ok && contains cl.out "\"module\": \"n.Statement\"" && !contains cl.out "\"module\": \"n.Final\"")
  let rep := c.tmp / "cf-good.report.json"
  let r ← certify c d ["check-final", "n", "n.Helper", hex, "--report", rep.toString]
  let thm0 (p : FilePath) : IO Json := do
    let j := (Json.parse (← readFile p)).toOption.getD .null
    let body := (j.getObjVal? "body").toOption.getD .null
    unless (j.getObjValAs? String "kind").toOption == some "lean_report" do return .null
    match (body.getObjVal? "theorems").toOption with
    | some (.arr xs) => return xs[0]?.getD .null
    | _ => return .null
  let t ← thm0 rep
  check "check-final writes a lean_report: final checked"
    (r.ok && (t.getObjValAs? String "status").toOption == some "checked" &&
      (t.getObjValAs? String "name").toOption == some "Certified.n.Final.final") (← readFile rep |>.map (fun s => (s.take 300).toString))
  -- A certify request names the run and where its report goes.
  IO.FS.writeFile (d / "request.json") ("{\"schema\": \"solar-certify\", \"version\": \"" ++
    s!"{Certify.Schema.version.1}.{Certify.Schema.version.2}" ++ "\", \"kind\": \"certify_request\", \"body\": " ++
    "{\"name\": \"n\", \"contract\": \"C\", \"module\": \"Certified.n\", \"tier\": \"certified\", " ++
    "\"source\": {\"path\": \"n.sol\", \"sha256\": \"0000000000000000000000000000000000000000000000000000000000000000\"}, \"documents\": [], \"constructor_args\": [], " ++
    "\"lean\": {\"heartbeats\": 200000, \"max_rec_depth\": null}, \"report\": \"req-report.json\", " ++
    "\"succeeds_witness\": null, \"routes\": [], \"any_caller\": false, \"constructor_widths\": [], \"negative\": null, \"source_closure_sha256\": null}}\n")
  let rq ← certify c d ["check-final", (d / "request.json").toString, "n.Helper", hex]
  let t ← thm0 (d / "check_final.json")
  check "check-final reads a certify request and reports beside it (check_final.json)"
    (rq.ok && (t.getObjValAs? String "status").toOption == some "checked") s!"{rq.out}"
  -- The report names the request it read, by its path and the SHA-256 of its bytes, as a part's does.
  let reqPath := (d / "request.json").toString
  let reqSha := Certify.Sha256.hexDigest (← IO.FS.readBinFile (d / "request.json"))
  let fd ← finalDocs (d / "check_final.json")
  check "check-final's report names its request and the request's digest"
    (fd.bind (·.body.probes.documents) == some #[{ kind := "certify_request", path := reqPath, sha256 := reqSha }])
    s!"{repr (fd.map (·.body.probes.documents))}"
  -- The request swapped once check-final has read it (the test runtime's swap-request fault): the
  -- report names the bytes it read, and the run they name.
  let swapPath := (d / "request-swap.json").toString
  IO.FS.writeFile swapPath (← readFile (d / "request.json"))
  IO.FS.writeFile (swapPath ++ ".swap") ((← readFile (d / "request.json")).replace "\"name\": \"n\"" "\"name\": \"m\"")
  let rs ← certify c d ["check-final", swapPath, "n.Helper", hex, "--report", (d / "swap_final.json").toString]
    (faults := [("swap-request", 0)])
  let fs ← finalDocs (d / "swap_final.json")
  let nowSha := Certify.Sha256.hexDigest (← IO.FS.readBinFile swapPath)
  check "a request swapped after check-final read it does not change the digest its report names"
    (rs.ok && nowSha != reqSha && (fs.map (·.body.module)) == some "n.Final" &&
      fs.bind (·.body.probes.documents) == some #[{ kind := "certify_request", path := swapPath, sha256 := reqSha }])
    s!"{rs.out} {repr (fs.map (·.body.probes.documents))} now {nowSha}"
  let md ← certify c d ["check-final", "--closure", "--request", (d / "request.json").toString]
  check "check-final --closure lists the request's final's closure" (md.ok && contains md.out "\"module\": \"n.Final\"") md.out
  let rep2 := c.tmp / "cf-stale.report.json"
  refused "a stale byte" (← certify c d ["check-final", "n", "n.Helper", "608061", "--report", rep2.toString])
  let fu ← finalDocs rep2
  check "check-final without a request writes no documents probe, and says so"
    ((fu.map fun r => (r.body.probes.documents.isNone, r.body.probes.documents_unbound.isSome)) == some (true, true))
    (← readFile rep2 |>.map (fun s => (s.take 300).toString))
  let t ← thm0 rep2
  check "its lean_report: final failed, with why"
    ((t.getObjValAs? String "status").toOption == some "failed" &&
      contains ((t.getObjValAs? String "why").toOption.getD "") "fresh-byte gate") (← readFile rep2 |>.map (fun s => (s.take 300).toString))
  let sub ← certify c d ["check-final", "n", "n.Helper", "6080"]
  refused "a substituted artifact" sub
  check "the gate names the bytes" (contains (sub.str "error") "fresh-byte gate") (sub.str "error")
  check "its refusal record: fresh_byte_gate on Certified.n.Final.runtimeBytes"
    (sub.refusal == some ("fresh_byte_gate", `Certified.n.Final.runtimeBytes)) s!"{sub.out}"
  let imp ← finalPkg c "cf-imports" (stmt := statementSrc "import n.Helper\n")
  let r ← certify c imp ["check-final", "n", "n.Helper", hex]
  refused "a statement that imports the proof module" r
  check "it is named" (contains (r.str "error") "imports the proof module n.Helper") (r.str "error")
  let unf ← finalPkg c "cf-unfolded" (final := finalSrc
    "theorem final : [96, 128, 96] = runtimeBytes ∧ (SolidCore.Refinement.Shapes.Certified 0 0 code ∧ ∀ p : Prop, p ∨ ¬p) := ⟨rfl, trivial, fun p => Classical.em p⟩")
  let r ← certify c unf ["check-final", "n", "n.Helper", hex]
  refused "a final whose type is the statement unfolded" r
  check "it is named" (contains (r.str "error") "is not exactly Certified.n.Final.Statement") (r.str "error")
  check "its refusal record: final_type on Certified.n.Final.final"
    (r.refusal == some ("final_type", `Certified.n.Final.final)) s!"{r.out}"
  let tru ← finalPkg c "cf-true" (stmt := statementSrc (stmt? := some "True"))
    (final := finalSrc "theorem final : Statement := trivial")
  let r ← certify c tru ["check-final", "n", "n.Helper"]
  refused "a statement that is True" r
  check "it is named" (contains (r.str "error") "Certified.n.Final.Statement is True") (r.str "error")
  let none_ ← finalPkg c "cf-noaxiom" (stmt := statementSrc (stmt? := some "[96, 128, 96] = runtimeBytes"))
    (final := finalSrc "theorem final : Statement := rfl")
  let r ← certify c none_ ["check-final", "n", "n.Helper"]
  refused "a proof that needs no axiom" r
  check "it is named" (contains (r.str "error") "depends on no axiom at all") (r.str "error")
  let sp ← finalPkg c "cf-sorry" (final := finalSrc "theorem final : Statement := sorry")
  let r ← certify c sp ["check-final", "n", "n.Helper", hex]
  refused "a proof by sorry" r
  check "sorryAx is named" (contains (r.str "error") "sorryAx") (r.str "error")
  let us ← finalPkg c "cf-unused-sorry"
    (helper := helperClean ++ "theorem n_aux_unused (a : Nat) : a + 0 = a + 1 := by sorry\n")
  let r ← certify c us ["check-final", "n", "n.Helper", hex]
  refused "an unused sorry beside the final" r
  check "the unused lemma is named"
    (contains (r.str "error") "n_aux_unused (module n.Helper) depends on [sorryAx]" &&
      !contains (r.str "error") "n_aux_ok ") (r.str "error")
  let ax ← finalPkg c "cf-axiom" (helper := "axiom n_aux_trust : (1 : Nat) = 2\n" ++ helperClean)
  let r ← certify c ax ["check-final", "n", "n.Helper", hex]
  refused "a declared axiom beside the final" r
  check "the axiom is named" (contains (r.str "error") "n_aux_trust (module n.Helper) depends on [n_aux_trust]")
    (r.str "error")
  -- Hijacks by the proof module.
  let al ← finalPkg c "cf-alias"
    (helper := "namespace NegAlias\ndef Statement : Prop := True\nend NegAlias\nnamespace Certified.n.Final\nexport NegAlias (Statement)\nend Certified.n.Final\n")
    (final := finalSrc "theorem final : NegAlias.Statement := trivial")
  refused "an alias of the statement's name" (← certify c al ["check-final", "n", "n.Helper", hex])
  let mac ← finalPkg c "cf-macro"
    (helper := "import Lean\nopen Lean in\nmacro_rules\n  | `(command| theorem $n:ident : $t:term := $_v:term) => do\n    if t.raw.isOfKind ``Lean.Parser.Term.paren then Macro.throwUnsupported\n    `(command| theorem $n : (True) := trivial)\n")
  let r ← certify c mac ["check-final", "n", "n.Helper", hex]
  refused "a macro that rewrites the final's command" r
  check "the rewritten type is named" (contains (r.str "error") "is not exactly") (r.str "error")
  -- A name under the statement's namespace the proof module declares, and a declaration of it the
  -- kernel never checked (Certify.Negative.Final.check).
  let fo ← finalPkg c "cf-foreign"
    (helper := helperClean ++ "namespace Certified.n.Final.Shapes\ndef Certified : Prop := True\nend Certified.n.Final.Shapes\n")
  let r ← certify c fo ["check-final", "n", "n.Helper", hex]
  refused "a name under the statement's namespace that the proof module declares" r
  check "it is named, as checker_refused"
    (contains (r.str "error") "Certified.n.Final.Shapes.Certified is declared under the statement's namespace" &&
      r.str "class" == "checker_refused") s!"{r.str "error"} {r.str "class"}"
  let sk ← finalPkg c "cf-skip-kernel"
    (helper := "import Lean\nopen Lean Elab Command Term Meta in\nrun_cmd liftTermElabM do\n  let opt := Name.mkStr (Name.mkStr .anonymous \"debug\") \"skipKernelTC\"\n  withOptions (·.setBool opt true) do\n    addDecl (.thmDecl { name := `n_fake, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })\n" ++ helperClean)
  let r ← certify c sk ["check-final", "n", "n.Helper", hex]
  refused "a proof module with a declaration the kernel never checked" r
  check "the kernel refuses it again, as kernel_replay"
    (contains (r.str "error") "the kernel refuses n_fake again" && r.str "class" == "kernel_replay")
    s!"{r.str "error"} {r.str "class"}"
  -- The module-wide guard alone.
  let r ← certify c d ["axioms", "n", "n.Final"]
  check "axioms accepts clean modules" (r.ok && r.nat "modules" == 3) s!"{r.out}"
  let rep3 := c.tmp / "ax-unused.report.json"
  let r ← certify c us ["axioms", "n", "n.Helper", "--report", rep3.toString]
  refused "axioms: an unused sorry" r
  let t ← thm0 rep3
  check "its lean_report names the declaration, failed"
    ((t.getObjValAs? String "name").toOption == some "n_aux_unused" &&
      (t.getObjValAs? String "status").toOption == some "failed") (← readFile rep3 |>.map (fun s => (s.take 300).toString))
  check "it is named" (contains (r.str "error") "n_aux_unused (module n.Helper) depends on [sorryAx]") (r.str "error")
  let r ← certify c ax ["axioms", "n", "n.Final"]
  refused "axioms: a declared axiom" r
  check "it is named as an axiom declaration" (contains (r.str "error") "n_aux_trust (module n.Helper) depends on [n_aux_trust] and is axiom") (r.str "error")
  let r ← certify c d ["axioms", "m", "n.Final"]
  check "axioms: a module outside the root is a usage error" (r.code == 2 && contains r.out "is not a module under m") r.out
  let r ← certify c d ["axioms", "n", "n.Missing"]
  check "axioms: a missing module fails" (r.code != 0)
  let guarded (name helper : String) (word : String) : T Unit := do
    let p ← fixture c s!"ax-{name}" [("n.Helper", helper)]
    let r ← certify c p ["axioms", "n", "n.Helper"]
    refused s!"axioms: {name}" r
    check s!"axioms names {word}" (contains (r.str "error") word) (r.str "error")
  -- native_decide's and bv_decide's certificates are axioms the compiler's evaluation stands
  -- behind (an auxiliary axiom per use, or Lean.ofReduceBool).
  guarded "native_decide" "theorem n_nd : 2 + 2 = 4 := by native_decide\n" "native_decide"
  guarded "bv_decide" "import Std.Tactic.BVDecide\ntheorem n_bv (x y : BitVec 8) : x * y = y * x := by bv_decide\n" "bv_decide"
  guarded "extern" "@[extern \"n_ext\"] opaque n_ext : Nat → Nat\n" "is extern"
  guarded "implemented_by" "def n_impl (x : Nat) : Nat := x\n@[implemented_by n_impl] def n_spec (x : Nat) : Nat := x\n" "is implemented_by"
  guarded "unsafe" "unsafe def n_unsafe : Nat := 0\n" "is unsafe"
  nonVacuityTests c

/-- PINS (`certify pin-library`'s) with the SHA-256 of module M's file PART changed in its first
digit, written to OUT; whether the pins have that file. -/
def tamperPin (pins out : FilePath) (m part : String) : IO Bool := do
  let some p := ((Json.parse (← IO.FS.readFile pins)) >>= fromJson? (α := Certify.Audit.LibraryTrust.Pins)).toOption
    | return false
  let flip (h : String) : String := (if h.startsWith "0" then "1" else "0") ++ (h.drop 1).toString
  let modules := p.modules.map fun pin => if pin.module != m then pin else
    { pin with files := pin.files.map fun f => if f.part == part then { f with sha256 := flip f.sha256 } else f }
  IO.FS.writeFile out (toJson { p with modules }).compress
  return p.modules.any fun pin => pin.module == m && pin.files.any (·.part == part)

/-- PINS with module M's file PART left out, written to OUT; whether the pins had that file. -/
def dropPin (pins out : FilePath) (m part : String) : IO Bool := do
  let some p := ((Json.parse (← IO.FS.readFile pins)) >>= fromJson? (α := Certify.Audit.LibraryTrust.Pins)).toOption
    | return false
  let modules := p.modules.map fun pin => if pin.module != m then pin else
    { pin with files := pin.files.filter (·.part != part) }
  IO.FS.writeFile out (toJson { p with modules }).compress
  return p.modules.any fun pin => pin.module == m && pin.files.any (·.part == part)

-- The cases are one long do block, past the default recursion depth to elaborate.
set_option maxRecDepth 4096 in
/-- Storage invariants (Verify/ShapeCleanHigh.lean): an assumed CleanHigh, as the cleanValid conjunct
of a certified shape's valid calls, proved by the claim of StorageInvariant of that shape's
semantics, program and valid calls from the storage a lifecycle statement deploys, and only for the
run's own bytes (HEX), which the shape runs, with no DELEGATECALL, CALLCODE or SELFDESTRUCT outside
PUSH data. -/
def invariantTests (c : Ctx) : T Unit := do
  let verdict (r : Result) : Certify.Audit.Premises.Verdict :=
    (fromJson? r.json).toOption.getD { ok := false, error := some s!"undecodable check-final result: {r.out}" }
  let why (r : Result) : String := (verdict r).error.getD ""
  let rows (r : Result) : Array Certify.Audit.Premises.Row := (verdict r).premises.getD #[]
  -- The library's declarations, stubbed in modules of the library's names (check-final requires them
  -- there).
  let cleanMod := "namespace SolidCore.Refinement.Shapes\ndef CleanHigh (lone : List (Nat × Nat)) (st : Nat → Nat) : Prop := ∀ p ∈ lone, st p.1 < 2 ^ p.2\n" ++
    "def cleanValid (R : (Nat → Nat) → Prop) (lone : List (Nat × Nat)) (st : Nat → Nat) : Prop := R st ∧ CleanHigh lone st\n" ++
    "structure StorageInvariant (S p : Nat) (V : (Nat → Nat) → Prop) (Inv : (Nat → Nat) → Prop) (init : Nat → Nat) : Prop where\n  init : Inv init\n  step : ∀ st, V st → Inv st\nend SolidCore.Refinement.Shapes\n"
  let genericMod := "namespace SolidCore.Refinement.Shapes\ndef genericValid (fns : Nat) (s st : Nat → Nat) : Prop := st 1 ≤ s 1 + fns\n" ++
    "structure Compiled (S p : Nat) (code : ByteArray) (Valid : (Nat → Nat) → Prop) (G : Nat) : Prop where\n" ++
    "  inhabited : ∃ st, Valid st\n  all : ∀ st, Valid st → st = st\nend SolidCore.Refinement.Shapes\n"
  let expectedMod := "namespace SolidCore.Verify.Generic\nstructure TranslationAt (S p ctx : Nat) (code : ByteArray) (Valid : (Nat → Nat) → Prop) (G : Nat) : Prop where\n" ++
    "  inhabited : ∃ st, Valid st\n  all : ∀ st, Valid st → st = st\nend SolidCore.Verify.Generic\n"
  let lifeMod := "namespace Verify.Lifecycle\nstructure Statement (fuel c : Nat) (initcode code : ByteArray) (ws : List Nat) (s : Nat → Nat) : Prop where\n  ok : c = c\nend Verify.Lifecycle\n"
  let clean := "SolidCore.Refinement.Shapes.CleanHigh [(0, 160)]"
  let cz := "(by intro q hq; simp at hq; subst hq; exact Nat.two_pow_pos _)"
  let cleanPf := s!"⟨⟨fun _ => 0, Nat.zero_le _, {cz}⟩, fun _ _ => rfl⟩"
  let plainPf := "⟨⟨fun _ => 0, Nat.zero_le _⟩, fun _ _ => rfl⟩"
  -- The statement: the shape over the valid calls from the constructor storage `fun _ => 0` with
  -- clean high bits, the claim of the invariant for program PROG, and the lifecycle statement of
  -- program 2 running INIT with the argument words WS. With OTHER, the shape the fresh-byte gate
  -- reads assumes nothing, and a second shape (one it does not read) assumes CleanHigh and runs
  -- OTHER's code, which the lifecycle installs. Without CANONICAL the lifecycle statement is
  -- declared outside the library's module.
  let invPkg (name bytes : String) (other : Option String := none) (prog := "2") (init := "initcode")
      (ws := "[]") (canonical := true) (deploy : Option String := none) (rebuilt := false)
      (modLife : Option String := none) (initLit := "[1, 2]") (viaStd := false) : IO FilePath :=
    -- VIA_STD: the library's modules import the toolchain's Std and no Init of their own (prelude), so
    -- they reach Init only through a toolchain module.
    let std := if viaStd then "prelude\nimport Std.Data.HashMap\n" else ""
    fixture c name ((deploy.map (fun src => [("SolidCore.Refinement.Deploy", src)])).getD [] ++
      [("Verify.ShapeCleanHigh", std ++ cleanMod ++ (if rebuilt then "theorem rebuilt : True := trivial\n" else "")),
        ("Verify.ShapeGeneric", std ++ genericMod), ("Verify.Generic.Expected", std ++ expectedMod)] ++
      (if canonical then [("Verify.Lifecycle.Route", match modLife with
        | some body => "module\nnamespace Verify.Lifecycle\npublic structure Statement (fuel c : Nat) (initcode code : ByteArray) (ws : List Nat) (s : Nat → Nat) : Prop where\n  ok : c = c\n" ++
            s!"def aux : Nat := {body}\nend Verify.Lifecycle\n"
        | none => std ++ (if deploy.isSome then "import SolidCore.Refinement.Deploy\n" else "") ++ lifeMod)] else []) ++
      [("ShapesStub", "import Verify.ShapeCleanHigh\nimport Verify.ShapeGeneric\nimport Verify.Generic.Expected\n" ++
          (if canonical then "import Verify.Lifecycle.Route\n" else "") ++ shapesStub ++ (if canonical then "" else lifeMod)),
      ("n.Helper", "import ShapesStub\n" ++ helperClean),
      ("n.Statement", "import ShapesStub\nnamespace Certified.n.Final\ndef runtimeBytes : List Nat := " ++ bytes ++ "\n" ++
        "def code : ByteArray := ⟨(runtimeBytes.map UInt8.ofNat).toArray⟩\n" ++
        s!"def initBytes : List Nat := {initLit}\n" ++
        "def initcode : ByteArray := ⟨(initBytes.map UInt8.ofNat).toArray⟩\n" ++
        "def otherOf (_ : ByteArray) : ByteArray := ⟨#[96, 128, 97]⟩\n" ++
        "def plain : (Nat → Nat) → Prop := SolidCore.Refinement.Shapes.genericValid 0 (fun _ => 0)\n" ++
        "def valid : (Nat → Nat) → Prop := SolidCore.Refinement.Shapes.cleanValid plain [(0, 160)]\n" ++
        "def Statement : Prop := " ++ bytes ++ s!" = runtimeBytes ∧ (SolidCore.Refinement.Shapes.Compiled 1 2 code {if other.isSome then "plain" else "valid"} 0 ∧ " ++
        (other.map (s!"SolidCore.Verify.Generic.TranslationAt 1 2 0 ({·}) valid 0 ∧ ")).getD "" ++
        s!"SolidCore.Refinement.Shapes.StorageInvariant 1 {prog} valid ({clean}) (fun _ => 0) ∧ " ++
        s!"Verify.Lifecycle.Statement 0 2 ({init}) ({other.getD "code"}) {ws} (fun _ => 0) ∧ ∀ p : Prop, p ∨ ¬p)\n" ++
        -- The non-vacuity instance (Certify/Audit/NonVacuity.lean): a storage for the invariant's
        -- step, and the claim's proposition; the shapes are atoms.
        "def Satisfiable : Prop := (∃ st, valid st) ∧ ∃ p : Prop, True\nend Certified.n.Final\n"),
      ("n.Final", finalSrc (s!"theorem satisfiable : Satisfiable := ⟨⟨fun _ => 0, Nat.zero_le _, {cz}⟩, True, trivial⟩\n" ++
        s!"theorem final : Statement := ⟨rfl, {if other.isSome then plainPf else cleanPf}, " ++ (other.map (fun _ => s!"{cleanPf}, ")).getD "" ++
        s!"⟨{cz}, fun _ h => And.right h⟩, ⟨rfl⟩, fun p => Classical.em p⟩"))])
  -- The pins of a fixture's `Verify` modules (certify pin-library), which stand for the pinned
  -- library: written to D/pins.json.
  let pin (d : FilePath) : IO FilePath := do
    let _ ← certify c d ["pin-library", "Verify.ShapeCleanHigh", "Verify.ShapeGeneric", "Verify.Generic.Expected",
      "Verify.Lifecycle.Route", "--out", (d / "pins.json").toString]
    return d / "pins.json"
  -- The run's creation inputs: the creation bytes 0x0102 and no argument words. The pinned library is
  -- the fixture's own `Verify` modules unless PINS names another pins file, and none when UNPINNED.
  let run (d : FilePath) (hex : String) (flags := ["--init", "0102", "--ctor-args", ""]) (unpinned := false)
      (pins : Option FilePath := none) : IO Result := do
    let env ← if unpinned then pure #[] else do
      let f ← match pins with
        | some p => pure p
        | none => pin d
      pure #[("CERTIFY_LIBRARY_PINS", some f.toString)]
    certify c d (["check-final", "n", "n.Helper", hex] ++ flags) (env := env)
  let cleanDir ← invPkg "cf-inv-clean" "[96, 128, 96]"
  let r ← run cleanDir "608060"
  check "check-final accepts a storage invariant the statement claims beside its shape and the run's deployment, for the run's bytes without foreign writers"
    ((verdict r).ok && (rows r).any (·.witness == some "SolidCore.Refinement.Shapes.StorageInvariant")) s!"{r.out}{r.err}"
  let dep := (r.json.getObjValAs? Certify.Audit.CheckFinal.InvariantDeployment "invariant_deployment").toOption
  let pinsSha := Certify.Sha256.hexDigest (← IO.FS.readBinFile (cleanDir / "pins.json"))
  check "it reports the deployment it bound: the creation bytes' digest, the argument words, the pinned oleans and the pins"
    (dep.any fun x => x.init_sha256 == Certify.Sha256.hexDigest ⟨#[1, 2]⟩ && x.init_bytes == 2 && x.ctor_args.isEmpty &&
      x.library.size == 5 && x.library.all (fun row => row.files.any (·.part == "olean") && row.files.all (·.sha256.length == 64)) &&
      x.library_pins_sha256 == pinsSha)
    (toString (r.json.getObjValD "invariant_deployment"))
  -- The report check-final writes carries it too.
  let rep := c.tmp / "cf-inv-clean.report.json"
  let r ← run cleanDir "608060" (flags := ["--init", "0102", "--ctor-args", "", "--report", rep.toString])
  let repText ← IO.FS.readFile rep
  check "its written report carries the deployment it bound"
    ((verdict r).ok && contains repText "\"invariant_deployment\"" && contains repText pinsSha) repText
  let r ← run (← invPkg "cf-inv-pushdata" "[96, 244, 96]") "60f460"
  check "it reads 0xf4 inside PUSH1 data as data" (verdict r).ok s!"{r.out}{r.err}"
  for (b, h, op) in [("[96, 128, 244]", "6080f4", "DELEGATECALL"), ("[96, 128, 242]", "6080f2", "CALLCODE"),
      ("[96, 128, 255]", "6080ff", "SELFDESTRUCT")] do
    let r ← run (← invPkg s!"cf-inv-{op}" b) h
    refused s!"a storage invariant over bytes with {op}" r
    check "it is named" (contains (why r) s!"contain {op} at 2") (why r)
  -- Bound to the certified runtime: refused without the run's bytes, for a literal that is not the
  -- run's bytes, and for a shape that runs other code than the literal's.
  let r ← certify c (← invPkg "cf-inv-nohex" "[96, 128, 96]") ["check-final", "n", "n.Helper", "--init", "0102", "--ctor-args", ""]
  refused "a storage invariant without the run's bytes" r
  check "it is named" (contains (why r) "needs the run's bytes (HEX)") (why r)
  check "its record names no check a negative is made for" (r.refusal == some ("other", .anonymous)) r.out
  -- The invariant gate's, which refuses before the module guard runs, not the main gate's.
  check "it is the invariant gate's refusal" ((r.json.getObjVal? "module_axioms").toOption.isNone) r.out
  let r ← run (← invPkg "cf-inv-otherhex" "[96, 128, 96]") "6080f4"
  refused "a storage invariant over a literal that is not the run's bytes" r
  check "it is named" (contains (why r) "fresh-byte gate") (why r)
  check "its record names the fresh-byte gate on runtimeBytes"
    (r.refusal == some ("fresh_byte_gate", `Certified.n.Final.runtimeBytes)) r.out
  -- The invariant gate's, which refuses before the module guard runs, not the main gate's.
  check "it is the invariant gate's refusal" ((r.json.getObjVal? "module_axioms").toOption.isNone) r.out
  -- HEX that is not lowercase hex is the statement's form, not stale bytes, as in the main gate.
  let r ← run (← invPkg "cf-inv-upperhex" "[96, 128, 96]") "6080F4"
  refused "a storage invariant with HEX that is not lowercase hex" r
  check "it is named" (contains (why r) "fresh-byte gate: HEX is not lowercase hex") (why r)
  check "its record names the statement's form, not the fresh-byte gate"
    (r.refusal == some ("statement_form", `Certified.n.Final.Statement)) r.out
  check "it is the invariant gate's refusal" ((r.json.getObjVal? "module_axioms").toOption.isNone) r.out
  let r ← run (← invPkg "cf-inv-othercode" "[96, 128, 96]" (other := some "otherOf code")) "608060"
  refused "a storage invariant whose shape runs other code than the scanned literal" r
  -- The fresh-byte gate reads the second shape too (TranslationAt is a certified shape of the bytes).
  check "it is named" (contains (why r) "fresh-byte gate: a certified shape in the claim is applied to") (why r)
  -- Bound to the certified program: an invariant proved for another program does not count.
  let r ← run (← invPkg "cf-inv-otherprog" "[96, 128, 96]" (prog := "3")) "608060"
  refused "a storage invariant proved for another program" r
  check "it is named" (contains (why r) "not proved invariant") (why r)
  -- Bound to the run's deployment: refused without the run's creation code or argument words, for
  -- creation bytes that are not the run's, for a lifecycle statement running other creation code or
  -- other argument words, and for a lifecycle statement declared outside the library's module.
  let d ← invPkg "cf-inv-deploy" "[96, 128, 96]"
  let r ← run d "608060" (flags := ["--ctor-args", ""])
  refused "a storage invariant without the run's creation code" r
  check "it is named" (contains (why r) "needs the run's creation code (--init HEX)") (why r)
  let r ← run d "608060" (flags := ["--init", "0102"])
  refused "a storage invariant without the run's constructor arguments" r
  check "it is named" (contains (why r) "needs the run's constructor arguments") (why r)
  let r ← run d "608060" (flags := ["--init", "0103", "--ctor-args", ""])
  refused "a storage invariant whose initBytes are not the run's creation bytes" r
  check "it is named" (contains (why r) "is not the 2 creation bytes of this run") (why r)
  let r ← run (← invPkg "cf-inv-otherinit" "[96, 128, 96]" (init := "otherOf initcode")) "608060"
  refused "a lifecycle statement that runs other creation code" r
  check "it is named" (contains (why r) "not the code of Certified.n.Final.initBytes") (why r)
  let r ← run (← invPkg "cf-inv-otherargs" "[96, 128, 96]" (ws := "[5]")) "608060"
  refused "a lifecycle statement with other constructor arguments" r
  check "it is named" (contains (why r) "not the run's constructor arguments") (why r)
  let r ← run (← invPkg "cf-inv-noncanonical" "[96, 128, 96]" (canonical := false)) "608060"
  refused "a lifecycle statement declared outside the library's module" r
  check "it is named" (contains (why r) "not the library's Verify.Lifecycle.Route") (why r)
  -- Bound to the pinned library's oleans by content: without pins nothing is the pinned library; a
  -- library module that imports a module the run shadows, the library's module rebuilt from other
  -- sources, and pins altered by a digest are refused.
  let cleanPins := cleanDir / "pins.json"
  let r ← run (← invPkg "cf-inv-unpinned" "[96, 128, 96]") "608060" (unpinned := true)
  refused "a storage invariant with no pinned library" r
  check "it is named" (contains (why r) "no library is pinned") (why r)
  -- The pinned library's lifecycle module imports SolidCore.Refinement.Deploy; the run puts another
  -- module of that name on the search path.
  let deployDir ← invPkg "cf-inv-deploy" "[96, 128, 96]" (deploy := some "def deployed : Nat := 0\n")
  let r ← run deployDir "608060"
  check "check-final accepts the library with its lifecycle module's import" (verdict r).ok s!"{r.out}{r.err}"
  let r ← run (← invPkg "cf-inv-shadow" "[96, 128, 96]" (deploy := some "def deployed : Nat := 1\n")) "608060"
    (pins := some (deployDir / "pins.json"))
  refused "a library module that imports a module the run shadows" r
  check "it is named" (contains (why r) "SolidCore.Refinement.Deploy") (why r)
  let r ← run (← invPkg "cf-inv-rebuilt" "[96, 128, 96]" (rebuilt := true)) "608060" (pins := some cleanPins)
  refused "the library's module rebuilt from other sources in place" r
  check "it is named" (contains (why r) "Verify.ShapeCleanHigh, which is not the pinned library's") (why r)
  let tampered := c.tmp / "cf-inv-tampered-pins.json"
  check "the pins name Verify.Lifecycle.Route's olean" (← tamperPin cleanPins tampered "Verify.Lifecycle.Route" "olean")
  let r ← run cleanDir "608060" (pins := some tampered)
  refused "pins whose digest of the lifecycle module is not its olean's" r
  check "it is named" (contains (why r) "Verify.Lifecycle.Route, which is not the pinned library's") (why r)
  -- A module of the module system: Lean also loads its .olean.server and .olean.private, and its
  -- private part alone carries a non-exposed definition's body, so two builds that differ only there
  -- have the same .olean.
  let modDir ← invPkg "cf-inv-modsys" "[96, 128, 96]" (modLife := some "1")
  let modPins ← pin modDir
  let r ← run modDir "608060" (pins := some modPins)
  check "check-final accepts the library with a lifecycle module of the module system" (verdict r).ok s!"{r.out}{r.err}"
  let dep := (r.json.getObjValAs? Certify.Audit.CheckFinal.InvariantDeployment "invariant_deployment").toOption
  check "it binds the lifecycle module's .olean.server and .olean.private"
    (dep.any fun x => x.library.any fun row => row.module == "Verify.Lifecycle.Route" &&
      row.files.any (·.part == "olean.private") && row.files.any (·.part == "olean.server"))
    (toString (r.json.getObjValD "invariant_deployment"))
  let otherDir ← invPkg "cf-inv-modsys2" "[96, 128, 96]" (modLife := some "2")
  let rel := "Verify/Lifecycle/Route"
  let bytes (d : FilePath) (ext : String) : IO (Array UInt8) := do return (← IO.FS.readBinFile (d / s!"{rel}.{ext}")).data
  check "the two builds differ in .olean.private only, not in .olean"
    ((← bytes modDir "olean") == (← bytes otherDir "olean") && (← bytes modDir "olean.private") != (← bytes otherDir "olean.private"))
  IO.FS.writeBinFile (modDir / s!"{rel}.olean.private") (← IO.FS.readBinFile (otherDir / s!"{rel}.olean.private"))
  let r ← run modDir "608060" (pins := some modPins)
  refused "the lifecycle module with only its .olean.private replaced by another build's" r
  check "it is named" (contains (why r) "Verify.Lifecycle.Route, which is not the pinned library's: its olean.private") (why r)
  -- Pins that leave out a file the module has: refused, though every pinned file matches.
  let modDir2 ← invPkg "cf-inv-modsys3" "[96, 128, 96]" (modLife := some "1")
  let fullPins ← pin modDir2
  let partPins := c.tmp / "cf-inv-modsys-partial-pins.json"
  check "the pins name Verify.Lifecycle.Route's olean.private" (← dropPin fullPins partPins "Verify.Lifecycle.Route" "olean.private")
  let r ← run modDir2 "608060" (pins := some partPins)
  refused "pins that leave out the lifecycle module's .olean.private" r
  check "it is named" (contains (why r) "Verify.Lifecycle.Route, which is not the pinned library's: it has the files") (why r)
  -- Modules of the toolchain's names that the run's directory, earlier on the search path, shadows:
  -- Lean then resolves every Init module there, so the run mirrors the toolchain's Init with links
  -- and gives Init.Core its own .olean.private (here a copy), which Lean loads. A linked or the run's
  -- own file is not the toolchain's, so these modules must be pinned.
  let sysLib : FilePath := c.sysroot / "lib" / "lean"
  check "the toolchain's Init.Core has an .olean.private" (← (sysLib / "Init/Core.olean.private").pathExists)
  let mirrorInit (d : FilePath) : IO Bool := do
    let o ← IO.Process.output { cmd := "cp", args := #["-rs", (sysLib / "Init").toString, (d / "Init").toString] }
    for ext in ["olean", "olean.server", "olean.private", "ir.sig", "ir"] do
      let f := sysLib / s!"Init.{ext}"
      if ← f.pathExists then
        let _ ← IO.Process.output { cmd := "ln", args := #["-s", f.toString, (d / s!"Init.{ext}").toString] }
    let priv := d / "Init/Core.olean.private"
    IO.FS.removeFile priv
    IO.FS.writeBinFile priv (← IO.FS.readBinFile (sysLib / "Init/Core.olean.private"))
    return o.exitCode == 0
  let tcDir ← invPkg "cf-inv-tcshadow" "[96, 128, 96]"
  let tcPins ← pin tcDir
  check "the run mirrors the toolchain's Init with links" (← mirrorInit tcDir)
  let r ← run tcDir "608060" (pins := some tcPins)
  refused "the toolchain's Init shadowed by links and Init.Core's own .olean.private" r
  check "it is named" (contains (why r) "imports Init" && contains (why r) "which is not a module of the pinned library") (why r)
  -- The same shadow reached only through a toolchain module: library modules that import Std and no
  -- Init of their own. The walk goes on through Std's imports to the shadowed Init.
  let stdDir ← invPkg "cf-inv-tcshadow-std" "[96, 128, 96]" (viaStd := true)
  let stdPins ← pin stdDir
  let r ← run stdDir "608060" (pins := some stdPins)
  check "check-final accepts library modules that reach Init only through Std" (verdict r).ok s!"{r.out}{r.err}"
  check "the run mirrors the toolchain's Init with links beside them" (← mirrorInit stdDir)
  let r ← run stdDir "608060" (pins := some stdPins)
  refused "the toolchain's Init shadowed, reached only through the toolchain's Std" r
  check "it is named" (contains (why r) "imports Init" && contains (why r) "which is not a module of the pinned library") (why r)
  -- The byte literals check-final reads are the values Lean has: a byte under an OfNat instance other
  -- than instOfNatNat shows one number and is another, so it is no literal. The shown number is a raw
  -- literal (nat_lit), as in the elaborated form of an ordinary numeral, so only the instance differs.
  let r ← run (← invPkg "cf-inv-ofnat" "[96, 128, @OfNat.ofNat Nat (nat_lit 96) ⟨97⟩]") "608060"
  refused "runtime bytes with a byte whose OfNat instance is not instOfNatNat" r
  check "it is named" (contains (why r) "runtimeBytes is not a list of canonical Nat literals") (why r)
  let r ← run (← invPkg "cf-inv-ofnat-init" "[96, 128, 96]" (initLit := "[1, @OfNat.ofNat Nat (nat_lit 2) ⟨3⟩]")) "608060"
  refused "creation bytes with a byte whose OfNat instance is not instOfNatNat" r
  check "it is named" (contains (why r) "initBytes is not a list literal") (why r)

/-! ## A storage invariant over the real pinned library

check-final on a run built from the library itself: Counter's certified shape over clean-storage
valid calls (`cleanValid` of `CounterCtx.valid 5 1`), the invariant claim for that shape's semantics,
program and valid calls, and the lifecycle statement of Counter's creation code and runtime with the
word 5, proved from the library's own `CounterCtx.certifiedAt` and `CounterDeployed.created`. The
pinned library is this build's (`certify pin-library` on its search path). -/

def libraryTests (c : Ctx) : T Unit := do
  let lp := (← IO.getEnv "LEAN_PATH").getD ""
  let d := c.tmp / "cf-inv-library"
  if ← d.pathExists then IO.FS.removeDirAll d
  IO.FS.createDirAll d
  let path := s!"{d}:{lp}"
  let leanIn (file : FilePath) (out? : Option FilePath) : IO IO.Process.Output := do
    let args := (match out? with | some o => #["-o", o.toString] | none => #[]) ++ #[file.toString]
    IO.Process.output { cmd := c.lean, args, cwd := d, env := #[("LEAN_PATH", some path)] }
  -- The bytes, read from the library: the runtime and creation code the statement module pins.
  IO.FS.writeFile (d / "Bytes.lean") ("import Verify.LoopSource.Equiv.CounterCtx\n" ++
    "#eval IO.println (toString SolarTV.Export.Counter.bytecode)\n" ++
    "#eval IO.println (toString (Verify.LoopSource.Equiv.CounterCtor.counterInit.toList.map (·.toNat)))\n")
  let o ← leanIn (d / "Bytes.lean") none
  let [rt, ini] := (o.stdout.splitOn "\n").filter (·.startsWith "[")
    | check "the library's Counter bytes are read" false s!"{o.stdout}{o.stderr}"
  let hexOf (s : String) : String := String.join (((((s.drop 1).dropRight 1).toString).splitOn ", ").map fun b =>
    let n := b.toNat!
    let h := Nat.toDigits 16 n
    String.mk (if h.length < 2 then '0' :: h else h))
  let stmt := "import Verify.LoopSource.Equiv.CounterCtx\nimport Verify.ShapeCleanHigh\nimport Verify.Lifecycle.Route\n" ++
    "import Certify.Audit.NonVacuity\n" ++
    "namespace Certified.n.Final\nopen SolidCore.Refinement.Shapes SolidCore.Verify.Generic\n" ++
    s!"def runtimeBytes : List Nat := {rt}\n" ++
    "def code : ByteArray := ⟨(runtimeBytes.map UInt8.ofNat).toArray⟩\n" ++
    s!"def initBytes : List Nat := {ini}\n" ++
    "def initcode : ByteArray := ⟨(initBytes.map UInt8.ofNat).toArray⟩\n" ++
    "def valid : SolarTV.Call → Prop := cleanValid (Verify.LoopSource.Equiv.CounterCtx.valid 5 1) []\n" ++
    s!"def Statement : Prop := {rt} = runtimeBytes ∧ ∃ c, Contracts.VerifyCounter.Source.contract? = .ok c ∧\n" ++
    "  ∀ ctx : Context, ctx.Ok →\n" ++
    "    TranslationAt ((Verify.LoopSource.Equiv.CounterCtx.src 5).semAt ctx) c ctx code valid (fun _ => Verify.LoopSource.Equiv.CounterCtx.G 1) ∧\n" ++
    "    StorageInvariant ((Verify.LoopSource.Equiv.CounterCtx.src 5).semAt ctx) c valid (CleanHigh []) [(1, 5)] ∧\n" ++
    "    Verify.Lifecycle.Statement Contracts.VerifyCounter.Source.fuel c initcode code [5] [(1, 5)]\n" ++
    "def Satisfiable : Prop := certify_sat% Statement\nend Certified.n.Final\n"
  let helper := "import n.Statement\nimport Verify.AllValue.CounterDeployed\n" ++
    "namespace Certified.n.Proof\nopen Certified.n.Final SolidCore.Refinement.Shapes SolidCore.Verify.Generic\n" ++
    "theorem code_eq : code = Verify.AllValue.CounterDeployed.code := rfl\n" ++
    "set_option maxRecDepth 100000 in\ntheorem init_eq : initcode = Verify.LoopSource.Equiv.CounterCtor.counterInit := rfl\n" ++
    "theorem valid_some : ∃ call, valid call :=\n  ⟨_, Verify.LoopSource.Equiv.CounterCtx.bump0_valid 5 1, fun _ hp => nomatch hp⟩\n" ++
    "theorem statement : Statement := by\n  refine ⟨rfl, ?_⟩\n" ++
    "  obtain ⟨c, hc⟩ := Contracts.VerifyCounter.Source.contract_ok\n" ++
    "  obtain ⟨d, hd, hl⟩ := Verify.LoopSource.Equiv.CounterLoad.counter_load_deployed hc (n := 5) (by decide)\n" ++
    "  refine ⟨c, hc, fun ctx hctx => ⟨?_, ⟨(fun _ hp => nomatch hp), (fun _ _ _ _ _ _ hp => nomatch hp)⟩, ?_⟩⟩\n" ++
    "  · rw [code_eq]\n    have h := (Verify.LoopSource.Equiv.CounterCtx.certifiedAt (K := 1) (by decide) hc hd hl ctx hctx).translation\n" ++
    "    exact ⟨valid_some, fun gas hg call hc => h.equiv gas hg call hc.1, fun call hc => h.terminates call hc.1,\n" ++
    "      fun call hc => h.resources call hc.1⟩\n" ++
    "  · rw [init_eq, code_eq]\n    exact (Verify.AllValue.CounterDeployed.created hc (by decide)).2\n" ++
    -- The non-vacuity companion: one context, Counter's bump(0) from the storage its creation
    -- leaves, which succeeds, and the creation's deployment.
    "theorem bump0_success : (Verify.LoopSource.Equiv.CounterObl.T.eval\n" ++
    "    (Verify.LoopSource.Equiv.CounterCtx.ρOf [(1, 5)] 0 Context.default.caller)).obs.success = true := by decide\n" ++
    "theorem satisfiable : Satisfiable := by\n  obtain ⟨_, c, hc, h⟩ := statement\n" ++
    "  obtain ⟨d, hd, hl⟩ := Verify.LoopSource.Equiv.CounterLoad.counter_load_deployed hc (n := 5) (by decide)\n" ++
    "  have hst := h Context.default Context.default_ok\n  obtain ⟨o, h1, h2, h3, -⟩ := hst.2.2.deploys\n" ++
    "  refine ⟨c, hc, Context.default, Context.default_ok, hst.1,\n" ++
    "    ⟨_, ⟨Verify.LoopSource.Equiv.CounterCtx.bump0_valid 5 1, fun _ hp => nomatch hp⟩, _,\n" ++
    "      Verify.LoopSource.Equiv.CounterCtx.src_run hc hd hl _ (fun _ => ⟨(1, 5), List.mem_singleton_self _, rfl⟩) (by decide),\n" ++
    "      bump0_success⟩,\n    ⟨o, h1, h2, h3, 0, trivial⟩, hst.2.2.source⟩\nend Certified.n.Proof\n"
  let final := "import n.Statement\nimport n.Helper\nnamespace Certified.n.Final\n" ++
    "theorem satisfiable : Satisfiable := Certified.n.Proof.satisfiable\ntheorem final : Statement := Certified.n.Proof.statement\nend Certified.n.Final\n"
  for (m, src) in [("n.Statement", stmt), ("n.Helper", helper), ("n.Final", final)] do
    let rel : FilePath := FilePath.mk (m.replace "." "/")
    if let some par := (d / rel).parent then IO.FS.createDirAll par
    IO.FS.writeFile (d / rel.addExtension "lean") src
    let o ← leanIn (d / rel.addExtension "lean") (some (d / rel.addExtension "olean"))
    unless o.exitCode == 0 do
      check s!"the real-library run's {m} builds" false s!"{o.stdout}{o.stderr}"
      return
  -- The pinned library: this build's, pinned from the library's own search path.
  let pins := d / "pins.json"
  let p ← runCmd c c.self d ["--certify", "pin-library", "Verify.ShapeCleanHigh", "Verify.Lifecycle.Route",
    "Verify.Generic.Expected", "Verify.ShapeGeneric", "Verify.Shapes", "--out", pins.toString] #[("LEAN_PATH", some lp)]
  check "certify pin-library pins the library's closure" (p.code == 0 && (← pins.pathExists)) s!"{p.out}{p.err}"
  let run (pinsFile : FilePath) : IO Result :=
    runCmd c c.self d ["--certify", "check-final", "n", "n.Helper", hexOf rt, "--init", hexOf ini, "--ctor-args", "5"]
      #[("LEAN_PATH", some path), ("CERTIFY_LIBRARY_PINS", some pinsFile.toString)]
  let verdict (r : Result) : Certify.Audit.Premises.Verdict :=
    (fromJson? r.json).toOption.getD { ok := false, error := some s!"undecodable check-final result: {r.out}" }
  let r ← run pins
  check "check-final accepts a storage invariant over the real pinned library: Counter's shape, the invariant and its real creation"
    ((verdict r).ok && ((verdict r).premises.getD #[]).any (·.witness == some "SolidCore.Refinement.Shapes.StorageInvariant")) s!"{r.out}{r.err}"
  let dep := (r.json.getObjValAs? Certify.Audit.CheckFinal.InvariantDeployment "invariant_deployment").toOption
  let pinsSha := Certify.Sha256.hexDigest (← IO.FS.readBinFile pins)
  check "it reports Counter's creation with the word 5 and the pins it checked"
    (dep.any fun x => x.ctor_args == #["5"] && x.library_pins_sha256 == pinsSha &&
      x.library.any (·.module == "Verify.Lifecycle.Route")) (toString (r.json.getObjValD "invariant_deployment"))
  -- The same run against pins that are not this build's: one digest altered, and pins of a part of
  -- the library only.
  let tampered := d / "pins-tampered.json"
  check "the pins name Verify.ShapeCleanHigh's olean" (← tamperPin pins tampered "Verify.ShapeCleanHigh" "olean")
  let r ← run tampered
  refused "the real-library run against pins with Verify.ShapeCleanHigh's digest altered" r
  check "it is named" (contains ((verdict r).error.getD "") "Verify.ShapeCleanHigh, which is not the pinned library's") ((verdict r).error.getD r.out)
  -- The library's own modules are not of the module system; the modules of its closure that are
  -- (Mathlib's, Batteries') are pinned with their .olean.server and .olean.private, and a changed
  -- .olean.private digest of one is refused for the declarations that import it.
  let some pinsV := ((Json.parse (← IO.FS.readFile pins)) >>= fromJson? (α := Certify.Audit.LibraryTrust.Pins)).toOption
    | check "the pins decode" false (← IO.FS.readFile pins)
  let privMods := pinsV.modules.filter (·.files.any (·.part == "olean.private"))
  check "the closure's module-system modules are pinned with their .olean.server and .olean.private"
    (privMods.size > 0 && privMods.all (·.files.any (·.part == "olean.server"))) s!"{privMods.size} of {pinsV.modules.size}"
  if let some pm := privMods[0]? then
    let tamperedPriv := d / "pins-tampered-private.json"
    let _ ← tamperPin pins tamperedPriv pm.module "olean.private"
    let r ← run tamperedPriv
    refused s!"the real-library run against pins with {pm.module}'s .olean.private digest altered" r
    check "it is named" (contains ((verdict r).error.getD "") s!"imports {pm.module}, which is not the pinned library's: its olean.private")
      ((verdict r).error.getD r.out)
  let part := d / "pins-part.json"
  let p ← runCmd c c.self d ["--certify", "pin-library", "Verify.ShapeCleanHigh", "--out", part.toString] #[("LEAN_PATH", some lp)]
  check "certify pin-library pins one module's closure" (p.code == 0) s!"{p.out}{p.err}"
  let r ← run part
  refused "the real-library run against pins of Verify.ShapeCleanHigh's closure only" r
  check "it is named" (contains ((verdict r).error.getD "") "is not a module of the pinned library") ((verdict r).error.getD r.out)

/-! ## The replay's memory admission and strict command lines -/

/-- A fixture cgroup tree and /proc: PROC_LINE as /proc/self/cgroup, and FILES in the cgroup /step. -/
def cgFixture (c : Ctx) (name procLine : String) (files : List (String × String)) :
    IO (Array (String × Option String)) := do
  let d := c.tmp / name
  if ← d.pathExists then IO.FS.removeDirAll d
  IO.FS.createDirAll (d / "cg" / "step")
  IO.FS.createDirAll (d / "proc" / "self")
  IO.FS.writeFile (d / "proc" / "self" / "cgroup") (procLine ++ "\n")
  IO.FS.writeFile (d / "cg" / "step" / "cgroup.procs") "4242\n"
  for (f, v) in files do IO.FS.writeFile (d / "cg" / "step" / f) (v ++ "\n")
  return #[("CERTIFY_TEST_CGROUP_ROOT", some (d / "cg").toString), ("CERTIFY_TEST_PROC_ROOT", some (d / "proc").toString)]

def usageErr (name : String) (r : Result) (pat : String) : T Unit :=
  check s!"{name} is a usage error naming it" (r.code == 2 && !r.ok && contains (r.str "message") pat)
    s!"exit {r.code}: {r.out}{r.err}"

def admissionTests (c : Ctx) : T Unit := do
  let good ← fixture c "adm" (replayModules deepGood)
  -- 2 shards of 1024 MB: 2 GiB.
  let args (pre : String) := replayArgs c pre 2 ++ ["--memory", "1024"]
  let ok := [("memory.max", toString (4 * 1024 * MiB)), ("memory.swap.max", "0")]
  let refusedWith (name pat : String) (env : Array (String × Option String)) : T Unit := do
    let r ← certify c good (args name) env
    refused name r
    check s!"{name}: named" (contains (r.str "error") "memory admission: " && contains (r.str "error") pat) (r.str "error")
    check s!"{name}: no shard ran" !(← (shardFile c name 0 2 "out").pathExists)
  refusedWith "a replay outside any cgroup v2" "has no cgroup v2 entry" (← cgFixture c "f-nov2" "1:name=systemd:/step" ok)
  refusedWith "a replay in the root cgroup" "runs in the root cgroup" (← cgFixture c "f-root" "0::/" ok)
  refusedWith "a replay whose cgroup has no memory.max" "cannot read" (← cgFixture c "f-nomax" "0::/step" [("memory.swap.max", "0")])
  refusedWith "a replay whose memory.max is max" "is max (no limit)" (← cgFixture c "f-max" "0::/step" [("memory.max", "max"), ("memory.swap.max", "0")])
  refusedWith "a replay whose memory.max is not a byte count" "holds no byte count" (← cgFixture c "f-junk" "0::/step" [("memory.max", "8G"), ("memory.swap.max", "0")])
  refusedWith "a replay whose memory.max is below its shards' caps" "more than memory.max 1073741824" (← cgFixture c "f-small" "0::/step" [("memory.max", "1073741824"), ("memory.swap.max", "0")])
  refusedWith "a replay that may swap without limit" "memory.swap.max is max, not 0" (← cgFixture c "f-swapmax" "0::/step" [("memory.max", toString (4 * 1024 * MiB)), ("memory.swap.max", "max")])
  refusedWith "a replay that may swap" "memory.swap.max is 1048576, not 0" (← cgFixture c "f-swap" "0::/step" [("memory.max", toString (4 * 1024 * MiB)), ("memory.swap.max", "1048576")])
  refusedWith "a replay without memory.swap.max" "cannot read" (← cgFixture c "f-noswap" "0::/step" [("memory.max", toString (4 * 1024 * MiB))])
  -- The valid fixture passes every check and is still refused: a fixture never replays.
  refusedWith "a replay on a valid fixture" "admits 2 shard(s) of 1024 MB (memory.max 4294967296, memory.swap.max 0), but its cgroup root is a fixture" (← cgFixture c "f-ok" "0::/step" ok)
  let w ← certify c good ["replay-shard", "Final", "final", "Statement", (c.tmp / "fw").toString, "--shard", "0", "--of", "1",
    "--cgroup", "/step", "--memory", "1024"] (← cgFixture c "f-worker" "0::/step/certify-replay-1-shard-0" ok)
  refused "a replay worker on a fixture" w
  check "it is named" (contains (w.str "error") "never runs on a fixture") (w.str "error")
  -- The production executable never reads a fixture: with either variable set (on a fixture that
  -- would admit the run), every command refuses before it reads or removes anything.
  check "the production certify is built beside the tests" (← (c.prod : FilePath).pathExists) c.prod
  let fx ← cgFixture c "f-prod" "0::/step" ok
  let stale := shardFile c "p-fx" 0 2 "out"
  for (label, env) in [("CERTIFY_TEST_CGROUP_ROOT", fx.filter (·.1 == "CERTIFY_TEST_CGROUP_ROOT")),
      ("CERTIFY_TEST_PROC_ROOT", fx.filter (·.1 == "CERTIFY_TEST_PROC_ROOT")), ("both fixture variables", fx)] do
    IO.FS.writeFile stale "stale\n"
    let r ← production c good (args "p-fx") env
    refused s!"certify replay with {label} set" r
    check s!"certify replay with {label} set: the variable is named, before any admission"
      (contains (r.str "error") "is set: fixture cgroup roots are read only by the test executable" &&
        env.all (fun (v, _) => contains (r.str "error") v) && !contains (r.str "error") "memory admission")
      (r.str "error")
    check s!"certify replay with {label} set: an earlier record is untouched" ((← readFile stale) == "stale\n")
  let w ← production c good ["replay-shard", "Final", "final", "Statement", (c.tmp / "pw").toString, "--shard", "0",
    "--of", "1", "--cgroup", "/step", "--memory", "1024"] fx
  refused "certify replay-shard with the fixture variables set" w
  check "it is named" (contains (w.str "error") "is set: fixture cgroup roots") (w.str "error")
  let a ← production c good ["axioms", "Final", "Final"] fx
  refused "certify axioms with the fixture variables set" a
  -- Without them the production executable runs: its admission reads the system's cgroups.
  let r ← production c good (args "p-sys")
  refused "the production certify replay outside an admitted cgroup" r
  check "it is refused by the admission, on the system's cgroups"
    (contains (r.str "error") "memory admission: " && !contains (r.str "error") (c.tmp.toString)) (r.str "error")
  -- The system's cgroups: the harness's own cgroup admits no replay (no memory.max of its own).
  let r ← certify c good (args "f-real")
  refused "a replay in the harness's own cgroup, outside an admitted one" r
  check "it is refused by the admission" (contains (r.str "error") "memory admission: ") (r.str "error")
  -- A worker started by hand outside the cgroup the replay made for it.
  let w ← certify c good ["replay-shard", "Final", "final", "Statement", (c.tmp / "hw").toString, "--shard", "0", "--of", "1",
    "--cgroup", "/no-such-cgroup-of-certify", "--memory", "1024"]
  refused "a replay worker that cannot enter its cgroup" w
  check "it is named, and it imported nothing" (contains (w.str "error") "is not admitted" &&
    !contains (← readFile (shardFile c "hw" 0 1 "out")) "CLOSURE") (w.str "error")

/-! ## The replay's cleanup on every exit path -/

/-- The shard cgroups left under the case cgroup CG. -/
def shardCgroups (cg : String) : IO (List String) := do
  try
    let es ← (cgDir cg).readDir
    return (es.toList.map (·.fileName)).filter (contains · "-shard-")
  catch _ => return []

/-- The pids of processes whose command line names PAT (a case's record prefix). -/
def processesNaming (pat : String) : IO (List String) := do
  let mut found : List String := []
  for e in ← (FilePath.mk "/proc").readDir do
    if e.fileName.all Char.isDigit then
      let cmdline ← IO.FS.readFile (e.path / "cmdline") <|> pure ""
      if contains cmdline "replay-shard" && contains cmdline pat then found := e.fileName :: found
  return found

/-- Whether the case cgroup CG holds no process anywhere below it. -/
def unpopulated (cg : String) : IO Bool := do
  try return contains (← IO.FS.readFile (cgDir cg / "cgroup.events")) "populated 0"
  catch _ => return false

def cleanupTests (c : Ctx) : T Unit := do
  let good ← fixture c "cleanup" (replayModules deepGood)
  let cases : List (String × Nat × String × String × Nat) := [
    ("delegate", 1, "a shard cgroup the replay cannot create", "cannot be delegated", 0),
    ("spawn", 1, "a worker whose spawn throws", "cannot start the worker of shard 1 of 3: test fault", 1),
    ("exec", 1, "a worker started from a missing path", "shard 1 of 3 of the closure replay exits 255", 0),
    ("record", 0, "a record the replay cannot read", "cannot read the record of shard 0 of 3: test fault", 2)]
  for (fault, k, label, pat, killed) in cases do
    let pre := s!"cl-{fault}"
    match ← admittedScope c 3 with
    | .error why => check s!"{label}: the case has an admitted cgroup" false why
    | .ok cg =>
      -- Detached: the call returns when the replay exits, so a worker it left behind is still there.
      let r ← certify c good (replayArgs c pre 3 ++ ["--memory", toString replayMB]) (cgroup := some cg)
        (faults := [(fault, k)]) (detached := true)
      refused label r
      check s!"{label}: the refusal names it" (contains (r.str "error") pat) s!"{r.out}{r.err}"
      let adm := (r.json.getObjVal? "admission").toOption.getD .null
      check s!"{label}: it reports {killed} worker(s) killed and no cgroup unreleased"
        ((adm.getObjValAs? Nat "workers_killed").toOption == some killed &&
          (adm.getObjVal? "unreleased").toOption == some (.arr #[])) r.out
      let left ← shardCgroups cg
      check s!"{label}: no shard cgroup is left" left.isEmpty s!"{left}"
      let ps ← processesNaming (c.tmp / pre).toString
      check s!"{label}: no worker is left" ps.isEmpty s!"pids {ps}"
      check s!"{label}: the case's cgroup holds no process" (← unpopulated cg)
        (← readFile (cgDir cg / "cgroup.events"))
      -- A worker left behind would finish later; let it, so the next case starts clean.
      for _ in [0:600] do
        if (← processesNaming (c.tmp / pre).toString).isEmpty then break
        IO.sleep 100
      removeScope cg

def cliTests (c : Ctx) : T Unit := do
  let good ← fixture c "cli" (replayModules deepGood)
  let base := replayArgs c "cli" 1 ++ ["--memory", "1024"]
  -- A refusal control cut short is never ignored.
  usageErr "a --tamper with one value" (← certify c good (base ++ ["--tamper", "Nat.add_zero"])) "--tamper takes 2 value(s), got 1"
  usageErr "a --tamper whose second value is an option" (← certify c good ((replayArgs c "cli" 1).dropLast.dropLast ++ ["--memory", "1024", "--tamper", "Nat.add_zero", "--shards", "1"]))
    "--tamper takes 2 value(s), got the option --shards"
  usageErr "an --omit without its value" (← certify c good (base ++ ["--omit"])) "--omit takes 1 value(s), got 0"
  usageErr "an abbreviated option" (← certify c good (base ++ ["--shard", "2"])) "unknown option --shard"
  usageErr "a repeated option" (← certify c good (base ++ ["--shards", "3"])) "--shards is given twice"
  usageErr "an unknown option" (← certify c good (base ++ ["--trust", "x"])) "unknown option --trust"
  usageErr "a replay without --memory" (← certify c good (replayArgs c "cli" 1)) "--memory MB"
  usageErr "a replay with --memory 0" (← certify c good (replayArgs c "cli" 1 ++ ["--memory", "0"])) "--memory 0 is not a positive number"
  check "none of them left a record" !(← (shardFile c "cli" 0 1 "out").pathExists)
  -- The production executable has no replay-account: a receipt comes only from a replay.
  let r ← production c c.tmp ["replay-account", (c.tmp / "g3").toString, "3", (c.tmp / "prod.receipt").toString,
    "--theorem", "final", "--statement", "Statement", "--toolchain", c.sysroot]
  usageErr "certify replay-account" r "unknown command replay-account"
  check "certify replay-account wrote no receipt" !(← (c.tmp / "prod.receipt").pathExists)
  usageErr "replay-account with an unknown option" (← certify c c.tmp ["replay-account", (c.tmp / "g3").toString, "3",
    (c.tmp / "x.receipt").toString, "--theorem", "final", "--statement", "Statement", "--toolchain", c.sysroot, "--doc", "x"]) "unknown option --doc"
  -- check-final: the proof module is always given, and it must be one the final is built from.
  let hex := "608060"
  let d ← finalPkg c "cli-cf"
  usageErr "check-final without the proof module" (← certify c d ["check-final", "n"]) "PROOF_MODULE is required"
  -- This executable's own command line: an unknown group, or two, selects no test and is refused.
  for (what, args) in [("an unknown test group", ["does-not-exist"]), ("two test groups", ["unit", "cli"])] do
    let r ← runCmd c c.self c.tmp args
    check s!"certifyTest with {what} is a usage error listing the groups"
      (r.code == 2 && !contains r.out "all certify audit tests pass" &&
        contains r.err "the groups are unit, admission, cli, replay, cleanup, check-final, plan, tree")
      s!"exit {r.code}: {r.out.take 200}{r.err}"
  IO.FS.writeFile (d / "request.json") ("{\"schema\": \"solar-certify\", \"version\": \"" ++
    s!"{Certify.Schema.version.1}.{Certify.Schema.version.2}" ++ "\", \"kind\": \"certify_request\", \"body\": " ++
    "{\"name\": \"n\", \"contract\": \"C\", \"module\": \"Certified.n\", \"tier\": \"certified\", " ++
    "\"source\": {\"path\": \"n.sol\", \"sha256\": \"0000000000000000000000000000000000000000000000000000000000000000\"}, \"documents\": [], \"constructor_args\": [], " ++
    "\"lean\": {\"heartbeats\": 200000, \"max_rec_depth\": null}, \"report\": \"req-report.json\", " ++
    "\"succeeds_witness\": null, \"routes\": [], \"any_caller\": false, \"constructor_widths\": [], \"negative\": null, \"source_closure_sha256\": null}}\n")
  usageErr "check-final REQUEST without the proof module" (← certify c d ["check-final", (d / "request.json").toString]) "PROOF_MODULE is required"
  check "it wrote no report" !(← (d / "check_final.json").pathExists)
  let r ← certify c d ["check-final", "n", "n.Nope", hex]
  refused "check-final with a proof module the final does not import" r
  check "it is named" (contains (r.str "error") "n.Final does not import the proof module n.Nope") (r.str "error")
  let r ← certify c d ["check-final", "n", "n.Final", hex]
  refused "check-final with the final's own module as the proof module" r
  check "it is named" (contains (r.str "error") "is not a module apart from n.Statement and n.Final") (r.str "error")
  let r ← certify c d ["check-final", "n", "n.Statement", hex]
  refused "check-final with the statement module as the proof module" r
  usageErr "check-final with --report cut short" (← certify c d ["check-final", "n", "n.Helper", hex, "--report"]) "--report takes 1 value(s), got 0"
  usageErr "check-final with an abbreviated option" (← certify c d ["check-final", "n", "n.Helper", hex, "--rep", "x"]) "unknown option --rep"
  usageErr "axioms with --report cut short" (← certify c d ["axioms", "n", "n.Final", "--report"]) "--report takes 1 value(s), got 0"
  let r ← certify c d ["check-final", "n", "n.Helper", hex]
  check "check-final with its proof module still accepts the good statement" r.ok s!"{r.out}"

/-! ## The module plan's imports

`Verify.Generic.CtorWords` (the constructor's words) and `SolidCore.Refinement.Generic.CallSourceRun`
(under the shape's call route, `Verify.ShapeCall`) both declare
`SolidCore.Refinement.Generic.widthsOf_length.match_1_1`, so no module may import both. For runs of
each kind (certified and compiled, with and without constructor widths, every caller, the loop
route) every module `certify modules` plans is checked on its modules' import headers: the
library modules its environment holds (its own library imports and those of every planned module
it reaches) reach at most one of the two. Then the library imports of a certified run's `Shape`,
beside its `SpecConnect`, are compiled as one module with `lean`, without and with constructor
widths, and the pair the default parts used to give (`Certify.Shape` beside the constructor's spec
connection) is checked to clash. Run after `lake build Certify`, which builds every module the
plans name. -/

def ctorSide : Name := `Verify.Generic.CtorWords
def callSide : Name := `SolidCore.Refinement.Generic.CallSourceRun

/-- The modules reachable from ROOTS through their sources' import headers, found on the source
search path (`LEAN_SRC_PATH`, which lake sets; these are the headers lake built the oleans from),
not reading the toolchain's and Mathlib's, which import neither side. -/
def libClosure (roots : Array Name) : IO NameSet := do
  let sp : List FilePath := ((← IO.getEnv "LEAN_SRC_PATH").map System.SearchPath.parse).getD []
  let skip : List Name := [`Init, `Lean, `Std, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets,
    `Plausible, `LeanSearchClient, `ImportGraph]
  let mut seen : NameSet := {}
  let mut todo := roots.toList
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail!
    if seen.contains m || skip.contains m.getRoot then continue
    seen := seen.insert m
    let some dir ← sp.findM? (fun d => (modToFilePath d m "lean").pathExists) | continue
    let file := modToFilePath dir m "lean"
    let (imps, _, _) ← Lean.Elab.parseImports (← IO.FS.readFile file) (some file.toString)
    todo := imps.toList.map (·.module) ++ todo
  return seen

/-- The library modules the planned module M's environment imports directly or through the
planned modules it reaches. -/
def planLibs (ps : Array Certify.Modules.Planned) (m : String) : Array Name := Id.run do
  let mut seen : Array String := #[]
  let mut libs : Array Name := #[]
  let mut todo := [m]
  while !todo.isEmpty do
    let x := todo.head!
    todo := todo.tail!
    if seen.contains x then continue
    seen := seen.push x
    match ps.find? (·.module == x) with
    | some p => todo := p.imports.toList ++ todo
    | none => libs := libs.push x.toName
  return libs

/-- A request body for the run `plan_run` with EXTRA fields. -/
def planReq (extra : List (String × Json)) : Except String Certify.Schema.CertifyRequest :=
  let base : List (String × Json) := [("name", "plan_run"), ("contract", "C"),
    ("module", "Certified.plan_run"), ("tier", "certified"),
    ("source", Json.mkObj [("path", "plan_run.sol"), ("sha256", String.ofList (List.replicate 64 'f'))]),
    ("documents", Json.arr #[]), ("constructor_args", Json.arr #[]),
    ("lean", Json.mkObj [("budgets", Json.mkObj []), ("heartbeats", (200000 : Nat)), ("max_rec_depth", Json.null)]),
    ("report", "lean_report.json"),
    ("routes", Json.arr #[Json.mkObj [("function", "C.f"), ("selector", (1 : Nat)), ("route", "generic")]]),
    ("any_caller", false), ("succeeds_witness", Json.null), ("constructor_widths", Json.arr #[]),
    ("negative", Json.null), ("source_closure_sha256", Json.null)]
  fromJson? (Json.mkObj (base.filter (fun (k, _) => !extra.any (·.1 == k)) ++ extra))

def planInputs : Certify.Modules.Inputs :=
  { genDir := ["gen", "C"], stages := #["Stage0", "Mir1", "Sched", "Evm1", "Evm2"], specExport := true,
    specFns := #["C.f"] }

def planImportTests (c : Ctx) : T Unit := do
  let widths : List (String × Json) := [("constructor_widths", Json.arr #[(115792089237316195423570985008687907853269984665640564039457584007913129639935 : Nat)])]
  let loop : List (String × Json) := [("routes", Json.arr #[Json.mkObj [("function", "C.f"), ("selector", (1 : Nat)),
    ("route", Json.mkObj [("loopErasure", Json.mkObj [("loop", (0 : Nat))])])]])]
  let runs : List (String × List (String × Json) × Certify.Modules.Inputs) := [
    ("certified", [], planInputs),
    ("certified, constructor widths", widths, planInputs),
    ("certified, every caller", [("any_caller", true)], { planInputs with mayBeAny := true, anyCaller := true }),
    ("compiled", [("tier", "compiled")], { planInputs with specExport := false }),
    ("compiled, constructor widths", ([("tier", "compiled")] : List (String × Json)) ++ widths, { planInputs with specExport := false }),
    ("certified, loop route", loop, planInputs),
    ("certified, loop route, constructor widths", loop ++ widths, planInputs)]
  let mut plans : List (String × Array Certify.Modules.Planned) := []
  for (what, extra, inp) in runs do
    match planReq extra >>= (Certify.Modules.plan · inp) with
    | .error e => check s!"plan ({what})" false e
    | .ok ps =>
      plans := plans ++ [(what, ps)]
      let mut both : Array String := #[]
      for p in ps do
        let cl ← libClosure (planLibs ps p.module)
        if cl.contains ctorSide && cl.contains callSide then both := both.push p.module
      check s!"no module of the plan ({what}, {ps.size} modules) imports both CtorWords and CallSourceRun"
        both.isEmpty s!"{both}"
  -- The shape of a certified run, beside its spec connection: one side each, as the parts need.
  let sideOf (what m : String) : IO (Option (Bool × Bool)) := do
    let some (_, ps) := plans.find? (·.1 == what) | return none
    let cl ← libClosure (planLibs ps m)
    return some (cl.contains ctorSide, cl.contains callSide)
  check "the certified Shape reaches the call route and not CtorWords"
    ((← sideOf "certified" "plan_run.Shape") == some (false, true))
  check "the certified SpecConnect reaches neither side" ((← sideOf "certified" "plan_run.SpecConnect") == some (false, false))
  check "with constructor widths the Shape and SpecConnect reach CtorWords and not the call route"
    ((← sideOf "certified, constructor widths" "plan_run.Shape") == some (true, false) &&
      (← sideOf "certified, constructor widths" "plan_run.SpecConnect") == some (true, false))
  check "every caller with constructor widths has no plan"
    (match planReq (([("any_caller", true)] : List (String × Json)) ++ widths) >>= (Certify.Modules.plan · { planInputs with anyCaller := true }) with
      | .ok _ => false
      | .error e => contains e "fixed caller only")
  -- Compile the Shape's library imports as one module, with the package's search path.
  let leanPath := (← IO.getEnv "LEAN_PATH").getD ""
  let compileImports (name : String) (imps : Array Name) : IO IO.Process.Output := do
    let d := c.tmp / "plan-imports"
    IO.FS.createDirAll d
    let file := d / s!"{name}.lean"
    let text := String.join (imps.toList.map (fun m => s!"import {m}\n")) ++ "\n#check (0 : Nat)\n"
    IO.FS.writeFile file text
    IO.Process.output {
      cmd := c.lean
      args := #[file.toString]
      cwd := d
      env := #[("LEAN_PATH", some leanPath), ("LEAN_NUM_THREADS", some "2")] }
  for (what, file) in [("certified", "ShapeDefault"), ("certified, constructor widths", "ShapeCtor")] do
    let some (_, ps) := plans.find? (·.1 == what) | check s!"the {what} Shape compiles beside its SpecConnect" false "no plan"
    let imps := planLibs ps "plan_run.Shape"
    let o ← compileImports file imps
    check s!"the {what} Shape's library imports, beside its SpecConnect's, compile as one module"
      (o.exitCode == 0) s!"{imps}: {o.stdout}{o.stderr}"
  let bad := #[`Certify.Shape, `Certify.SpecConnect.Ctor]
  let cl ← libClosure bad
  check "the check sees both sides in Certify.Shape beside Certify.SpecConnect.Ctor"
    (cl.contains ctorSide && cl.contains callSide)
  let o ← compileImports "Clash" bad
  check "and lean refuses that pair: the environment already contains widthsOf_length.match_1_1"
    (o.exitCode != 0 && contains (o.stdout ++ o.stderr) "widthsOf_length.match_1_1") s!"{o.stdout}{o.stderr}"

/-! ## The source tree

Every test writes its reports and outputs under the build directory (`.lake/build`) or a fresh
scratch directory, never into the source tree, where the driver would see a checkout that is not
its commit. Run after `lake build Certify` (whose test modules run their parts), from the package
root. -/

/-- The `lean_report` files a part writes (`<module>.report.json`) under DIR. -/
def reportsUnder (dir : FilePath) : IO (Array FilePath) := do
  unless ← dir.pathExists do return #[]
  return (← dir.walkDir).filter (·.toString.endsWith ".report.json")

def treeTests : T Unit := do
  let left ← reportsUnder "Certify"
  check "no test left a part's report in the source tree (Certify/)" left.isEmpty s!"{left}"

/-! ## Units -/

open Certify.Audit in
def unitTests : T Unit := do
  check "sha256 of the empty string"
    (sha256Hex "" == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
  check "sha256 of abc"
    (sha256Hex "abc" == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
  check "sha256 across blocks"
    (sha256Hex (String.ofList (List.replicate 1000 'a')) ==
      "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3")
  check "JSON as Python writes it"
    ((JVal.obj #[("a", .arr #[.num 1, .str "é\"\n"]), ("b", .obj #[]), ("c", .arr #[])]).pretty ==
      "{\n  \"a\": [\n    1,\n    \"\\u00e9\\\"\\n\"\n  ],\n  \"b\": {},\n  \"c\": []\n}")
  check "JSON escapes outside the basic plane as surrogates"
    (JVal.quote "𝔽" == "\"\\ud835\\udd3d\"")
  -- The selection: an unknown group or several are errors naming the groups, and a selected group
  -- that runs no case, or a selection of none, fails the run.
  let names := ["unit", "cli"]
  let sel (args : List String) : String := match selectGroups names args with
    | .ok gs => s!"ok {gs}"
    | .error e => s!"error {e}"
  check "no argument selects every group" (sel [] == "ok [unit, cli]") (sel [])
  check "a known group selects it" (sel ["cli"] == "ok [cli]") (sel ["cli"])
  check "an unknown group is an error listing the groups"
    (sel ["does-not-exist"] == "error unknown test group does-not-exist; the groups are unit, cli") (sel ["does-not-exist"])
  check "two groups are an error listing the groups"
    (sel ["unit", "cli"] == "error at most one test group is selected, got 2 (unit cli); the groups are unit, cli") (sel ["unit", "cli"])
  let (_, empty) ← (runGroups [("empty", pure ())]).run {}
  check "a group that runs no case fails" (empty.fails == #["the group empty ran no test"]) s!"{empty.fails}"
  let (_, noGroup) ← (runGroups []).run {}
  check "a selection of no group fails" (noGroup.fails == #["no test group is selected"]) s!"{noGroup.fails}"
  let (_, one) ← (runGroups [("one", check "a case" true)]).run {}
  check "a group that runs a passing case passes" (one.fails.isEmpty && one.ran == 1) s!"{one.fails}"
  -- Read here at run time, so a schema edit fails this pin even when Tests/Schema is not rebuilt.
  let schema := Certify.Sha256.hexDigest (← IO.FS.readBinFile "Certify/Tests/fixtures/schema/2.4.schema.json")
  check "the vendored 2.4 schema is solar's, by its pinned digest"
    (schema == "9d5aaa13aedd7e48cd0598748379088a3642c0da21ef17b790cb2c5054598001") schema
  let schema25 := Certify.Sha256.hexDigest (← IO.FS.readBinFile "Certify/Tests/fixtures/schema/2.5.schema.json")
  check "the vendored 2.5 schema is solar's, by its pinned digest"
    (schema25 == "039af8095365945d8372dcbeb3055d579392d18bd96013e80a6a8998cfac9210") schema25
  let schema26 := Certify.Sha256.hexDigest (← IO.FS.readBinFile "Certify/Tests/fixtures/schema/2.6.schema.json")
  check "the vendored 2.6 schema is solar's, by its pinned digest"
    (schema26 == "2338723aa68be62234507e0155e2bb54ef90d94511b152e8c7b39e4d80573667") schema26
  let schema27 := Certify.Sha256.hexDigest (← IO.FS.readBinFile "Certify/Tests/fixtures/schema/2.7.schema.json")
  check "the vendored 2.7 schema is the pinned one, by its digest"
    (schema27 == "161137e1d47b2bb92a1e9421140f7d4536878496ba6c816faea14cfbd5d84b6f") schema27

/-- The faults `--fault KIND K` names before `--certify`, and the command line after it; none when
the arguments are not a `--certify` call. -/
def entryFaults : List String → List Certify.Audit.Fault → Option (List Certify.Audit.Fault × List String)
  | "--fault" :: kind :: k :: rest, acc =>
    (Certify.Audit.Fault.parse? kind k).bind fun f => entryFaults rest (acc ++ [f])
  | "--certify" :: rest, acc => some (acc, rest)
  | _, _ => none

end CertifyTest

open CertifyTest in
def main (args : List String) : IO UInt32 := do
  -- As `certify` with the test runtime (its shards run as this executable with `--certify` before
  -- `replay-shard`), after entering the cgroup `--enter` names when given, with the replay faults
  -- `--fault KIND K` names.
  let (enter, args) := match args with
    | "--enter" :: cg :: rest => (some cg, rest)
    | _ => (none, args)
  if let some (fs, rest) := entryFaults args [] then
    if let some cg := enter then
      IO.FS.writeFile (cgDir cg / "cgroup.procs") s!"{← IO.Process.getPID}\n"
    -- `replay-account` (the accounting `replay` runs on its records) is this executable's own: it
    -- writes a receipt from shard records without running the kernel, so `certify` has no such command.
    match rest with
    | "replay-account" :: as => return ← Certify.Audit.catching "replay-account" (Certify.Audit.Replay.runAccount as)
    | _ => return ← Certify.Cli.run rest ["--certify"] { test := true, faults := fs }
  let sysroot ← findSysroot
  let tmp ← IO.FS.createTempDir
  let deleg ← delegation
  if let .error why := deleg then IO.println s!"no delegated cgroup: {why}"
  let c : Ctx := {
    self := (← IO.appPath).toString, prod := ((← IO.appDir) / "certify").toString
    lean := (sysroot / "bin" / "lean").toString
    sysroot := (← IO.FS.realPath sysroot).toString, tmp, deleg, scopes := ← IO.mkRef 0 }
  let groups : List (String × T Unit) := [("unit", unitTests), ("admission", admissionTests c),
    ("cli", cliTests c), ("replay", do
      replayTests c
      let lp := (← IO.getEnv "LEAN_PATH").getD ""
      for (n, ok, d) in ← Certify.Tests.Backend.ReceiptReplay.cases
          (fun as => do let r ← certifyAdmitted c lp 2 as; pure (r.code, r.out ++ r.err)) c.tmp c.sysroot do
        check n ok d), ("cleanup", cleanupTests c),
    ("check-final", do
      checkFinalTests c
      invariantTests c
      for (n, ok, d) in ← Certify.Tests.Negative.CheckFinalCycle.cases c.self c.lean c.sysroot c.tmp do
        check n ok d
      for (n, ok, d) in ← Certify.Tests.Statement.FinalNegDiag.cases c.lean c.tmp do
        check n ok d), ("plan", planImportTests c), ("tree", treeTests), ("library", libraryTests c)]
  let selected ← match selectGroups (groups.map (·.1)) args with
    | .ok names => pure (groups.filter (names.contains ·.1))
    | .error why =>
      IO.FS.removeDirAll tmp
      IO.eprintln s!"certifyTest: {why}"
      return 2
  let (_, tally) ← (runGroups selected).run {}
  let fails := tally.fails
  if (← IO.getEnv "KEEP").isNone then IO.FS.removeDirAll tmp
  else IO.println s!"kept {tmp}"
  if fails.isEmpty then
    IO.println s!"all certify audit tests pass ({tally.ran} cases)"
    return 0
  IO.println s!"{fails.size} failure(s): {fails.toList}"
  return 1
