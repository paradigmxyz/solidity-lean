import Certify.Cli

/-! # Tests of the audit commands of `lake exe certify`

```
lake build certify certifyTest && lake exe certifyTest [unit|admission|cli|replay|cleanup|check-final]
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

/-- Deep -> Mid -> Final, with Statement beside them. -/
def replayModules (deep : String) (extra : List (String × String) := [])
    (final := "import Mid\nimport Statement\ntheorem final : Statement := midLemma 3 4\n") :
    List (String × String) :=
  [("Deep", deep),
   ("Mid", "import Deep\ntheorem midLemma (a b : Nat) : (a + 0) + b = a + b := by rw [deepLemma]\n"),
   ("Statement", "def Statement : Prop := (3 + 0) + 4 = 3 + 4\ndef Other : Prop := 3 + 4 = 4 + 3\n")] ++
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

def refused (name : String) (r : Result) : T Unit :=
  check s!"{name} is refused" (r.code == 1 && !r.ok) s!"exit {r.code}: {r.out}{r.err}"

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
        "sorry_present", "constants", "shards", "checker", "toolchain"].mergeSort (· ≤ ·)))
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
  IO.FS.writeFile (good / "request.json") ("{\"schema\": \"solar-certify\", \"version\": \"2.1\", \"kind\": \"certify_request\", \"body\": " ++
    "{\"name\": \"q\", \"contract\": \"C\", \"module\": \"Certified.q\", \"tier\": \"certified\", " ++
    "\"source\": {\"path\": \"q.sol\", \"sha256\": \"0000000000000000000000000000000000000000000000000000000000000000\"}, \"documents\": [], \"constructor_args\": [], " ++
    "\"lean\": {\"heartbeats\": 200000, \"max_rec_depth\": null}, \"report\": \"report.json\", " ++
    "\"succeeds_witness\": null, \"routes\": [], \"any_caller\": false, \"constructor_widths\": [], \"negative\": null}}\n")
  compile c good [
    ("q.Statement", "namespace Certified.q.Final
def Statement : Prop := ∀ p : Prop, p ∨ ¬p
end Certified.q.Final
"),
    ("q.Final", "import q.Statement
namespace Certified.q.Final
theorem final : Statement := fun p => Classical.em p
end Certified.q.Final
")]
  let rq ← certifyAdmitted c good 2 ["replay", (good / "request.json").toString, "--shards", "2"]
  let qd := (Json.parse (← readFile (good / "replay_receipt.json"))).toOption.getD .null
  let qb := (qd.getObjVal? "body").toOption.getD .null
  check "replay REQUEST replays the request's final and writes its replay_receipt beside it"
    (rq.ok && get qd "kind" == .str "replay_receipt" &&
      get qb "theorem" == .str "Certified.q.Final.final" &&
      (← (good / "replay" / "receipt.json").pathExists)) s!"{rq.out}"
  let bad ← certify c good ["replay", (c.tmp / "no-such-request.json").toString]
  check "a missing request is refused with one JSON object" (bad.code == 1 && !bad.ok && !(bad.str "error").isEmpty) s!"{bad.out}"
  -- A sorry, an axiom deep in the closure.
  let s ← replay c sorryD "s" 1
  refused "a sorry deep in the closure" s
  check "the sorry is named" (contains (← readFile (shardFile c "s" 0 1 "out")) "sorryAx")
  let a ← replay c axiomD "a" 1
  refused "an axiom deep in the closure" a
  check "the axiom is named" (contains (← readFile (shardFile c "a" 0 1 "out")) "deepFact")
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
    (final := "import Mid\nimport Statement\nimport Fake\ntheorem final : Statement := False.elim fake\n"))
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
def statementSrc (extraImport : String := "") (stmt? : Option String := none) : String :=
  "import ShapesStub\n" ++ extraImport ++
  "namespace Certified.n.Final\ndef runtimeBytes : List Nat := [96, 128, 96]\n" ++
  "def code : ByteArray := ⟨(runtimeBytes.map UInt8.ofNat).toArray⟩\n" ++
  "def Statement : Prop := " ++ stmt?.getD
    "[96, 128, 96] = runtimeBytes ∧ (SolidCore.Refinement.Shapes.Certified 0 0 code ∧ ∀ p : Prop, p ∨ ¬p)" ++
  "\nend Certified.n.Final\n"

def finalSrc (thm : String := "theorem final : Statement := ⟨rfl, trivial, fun p => Classical.em p⟩") : String :=
  "import n.Statement\nimport n.Helper\nnamespace Certified.n.Final\n" ++ thm ++ "\nend Certified.n.Final\n"

def helperClean := "theorem n_aux_ok (a : Nat) : a + 0 = a := Nat.add_zero a\n"

def finalPkg (c : Ctx) (name : String) (helper : String := helperClean) (stmt := statementSrc)
    (final := finalSrc) : IO FilePath :=
  fixture c name [("ShapesStub", shapesStub), ("n.Helper", helper), ("n.Statement", stmt),
    ("n.Final", final)]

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
  IO.FS.writeFile (d / "request.json") ("{\"schema\": \"solar-certify\", \"version\": \"2.1\", \"kind\": \"certify_request\", \"body\": " ++
    "{\"name\": \"n\", \"contract\": \"C\", \"module\": \"Certified.n\", \"tier\": \"certified\", " ++
    "\"source\": {\"path\": \"n.sol\", \"sha256\": \"0000000000000000000000000000000000000000000000000000000000000000\"}, \"documents\": [], \"constructor_args\": [], " ++
    "\"lean\": {\"heartbeats\": 200000, \"max_rec_depth\": null}, \"report\": \"req-report.json\", " ++
    "\"succeeds_witness\": null, \"routes\": [], \"any_caller\": false, \"constructor_widths\": [], \"negative\": null}}\n")
  let rq ← certify c d ["check-final", (d / "request.json").toString, "n.Helper", hex]
  let t ← thm0 (d / "req-report.json")
  check "check-final reads a certify request and reports where it says"
    (rq.ok && (t.getObjValAs? String "status").toOption == some "checked") s!"{rq.out}"
  let md ← certify c d ["check-final", "--closure", "--request", (d / "request.json").toString]
  check "check-final --closure lists the request's final's closure" (md.ok && contains md.out "\"module\": \"n.Final\"") md.out
  let rep2 := c.tmp / "cf-stale.report.json"
  refused "a stale byte" (← certify c d ["check-final", "n", "n.Helper", "608061", "--report", rep2.toString])
  let t ← thm0 rep2
  check "its lean_report: final failed, with why"
    ((t.getObjValAs? String "status").toOption == some "failed" &&
      contains ((t.getObjValAs? String "why").toOption.getD "") "fresh-byte gate") (← readFile rep2 |>.map (fun s => (s.take 300).toString))
  let sub ← certify c d ["check-final", "n", "n.Helper", "6080"]
  refused "a substituted artifact" sub
  check "the gate names the bytes" (contains (sub.str "error") "fresh-byte gate") (sub.str "error")
  let imp ← finalPkg c "cf-imports" (stmt := statementSrc "import n.Helper\n")
  let r ← certify c imp ["check-final", "n", "n.Helper", hex]
  refused "a statement that imports the proof module" r
  check "it is named" (contains (r.str "error") "imports the proof module n.Helper") (r.str "error")
  let unf ← finalPkg c "cf-unfolded" (final := finalSrc
    "theorem final : [96, 128, 96] = runtimeBytes ∧ (SolidCore.Refinement.Shapes.Certified 0 0 code ∧ ∀ p : Prop, p ∨ ¬p) := ⟨rfl, trivial, fun p => Classical.em p⟩")
  let r ← certify c unf ["check-final", "n", "n.Helper", hex]
  refused "a final whose type is the statement unfolded" r
  check "it is named" (contains (r.str "error") "is not exactly Certified.n.Final.Statement") (r.str "error")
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
  -- Premises (Certify/Audit/Premises.lean): a runner premise only as a claim, a witness premise
  -- only with its satisfiable instance proved by a theorem of final's replay closure in the run's
  -- modules, or entailed by the statement. Each result is decoded once into Premises.Verdict.
  let premStub := "namespace SolidCore.Refinement.Solar.AssembleCallSeg\ndef StaticRunner (g : Nat) : Prop := g < 10\nend SolidCore.Refinement.Solar.AssembleCallSeg\n" ++
    "namespace SolidCore.Refinement.Shapes\ndef FootSeparated (k : Nat) : Prop := k < 3\nend SolidCore.Refinement.Shapes\n"
  let inst := "(∃ k, SolidCore.Refinement.Shapes.FootSeparated k)"
  let witness := s!"theorem n_wit : {inst} := ⟨0, (by decide : 0 < 3)⟩\n"
  let premPkg (name claim proof : String) (helper := helperClean) (stub := "") : IO FilePath :=
    fixture c name [("ShapesStub", shapesStub ++ premStub ++ stub), ("n.Helper", "import ShapesStub\n" ++ helper),
      ("n.Statement", statementSrc (stmt? := some s!"[96, 128, 96] = runtimeBytes ∧ (SolidCore.Refinement.Shapes.Certified 0 0 code ∧ {claim})")),
      ("n.Final", finalSrc s!"theorem final : Statement := ⟨rfl, trivial, {proof}⟩")]
  let verdict (r : Result) : Certify.Audit.Premises.Verdict :=
    (fromJson? r.json).toOption.getD { ok := false, error := some s!"undecodable check-final result: {r.out}" }
  let why (r : Result) : String := (verdict r).error.getD ""
  let rows (r : Result) : Array Certify.Audit.Premises.Row := (verdict r).premises.getD #[]
  let pr ← premPkg "cf-prem-runner" "(SolidCore.Refinement.Solar.AssembleCallSeg.StaticRunner 3 → ∀ p : Prop, p ∨ ¬p)" "fun _ p => Classical.em p"
  let r ← certify c pr ["check-final", "n", "n.Helper"]
  refused "a statement that assumes a runner premise" r
  check "it is named" (contains (why r) "premises: " &&
    contains (why r) "runner premise SolidCore.Refinement.Solar.AssembleCallSeg.StaticRunner is a hypothesis") (why r)
  let pc ← premPkg "cf-prem-claim" "SolidCore.Refinement.Solar.AssembleCallSeg.StaticRunner 3 ∧ ∀ p : Prop, p ∨ ¬p" "(by decide : 3 < 10), fun p => Classical.em p"
  let r ← certify c pc ["check-final", "n", "n.Helper"]
  check "check-final accepts a runner premise the statement proves"
    ((verdict r).ok && (rows r).any (fun w => w.position == "claim" && !w.refused)) s!"{r.out}{r.err}"
  let wa := "(∀ k, SolidCore.Refinement.Shapes.FootSeparated k → ∀ p : Prop, p ∨ ¬p)"
  let wm ← premPkg "cf-prem-nowitness" wa "fun _ _ p => Classical.em p"
  let r ← certify c wm ["check-final", "n", "n.Helper"]
  refused "a statement that assumes a separation premise with no witness" r
  check "it is named" (contains (why r) "no theorem of the run proves its satisfiable instance") (why r)
  let wo ← premPkg "cf-prem-foreignwitness" wa "fun _ _ p => Classical.em p" (stub := witness)
  refused "a witness outside the run's modules" (← certify c wo ["check-final", "n", "n.Helper"])
  let wu ← premPkg "cf-prem-unusedwitness" wa "fun _ _ p => Classical.em p" (helper := helperClean ++ witness)
  let r ← certify c wu ["check-final", "n", "n.Helper"]
  refused "a witness outside final's replay closure" r
  check "it is named" (contains (why r) "no theorem of the run proves its satisfiable instance") (why r)
  let wd ← premPkg "cf-prem-disjunct" s!"({inst} ∨ True) ∧ {wa}" "Or.inr trivial, fun _ _ p => Classical.em p"
  let r ← certify c wd ["check-final", "n", "n.Helper"]
  refused "a disjunct of the statement as the witness" r
  check "it is named" (contains (why r) "no theorem of the run proves its satisfiable instance") (why r)
  let wl ← premPkg "cf-prem-later" "(∀ k, SolidCore.Refinement.Shapes.FootSeparated k → k > 5 → ∀ p : Prop, p ∨ ¬p)"
    "Exists.elim n_wit (fun _ _ _ _ _ p => Classical.em p)" (helper := helperClean ++ witness)
  let r ← certify c wl ["check-final", "n", "n.Helper"]
  refused "a witness that drops a later hypothesis on its binder" r
  check "it is named" (contains (why r) "And (GT.gt k 5) (SolidCore.Refinement.Shapes.FootSeparated k)") (why r)
  let wp ← premPkg "cf-prem-witness" wa "Exists.elim n_wit (fun _ _ _ _ p => Classical.em p)" (helper := helperClean ++ witness)
  let r ← certify c wp ["check-final", "n", "n.Helper"]
  check "check-final accepts a separation premise with its instance proved in final's closure"
    ((verdict r).ok && (rows r).any (·.witness == some "n_wit")) s!"{r.out}{r.err}"
  let wc ← premPkg "cf-prem-conjunct" s!"{inst} ∧ {wa}" "⟨0, (by decide : 0 < 3)⟩, fun _ _ p => Classical.em p"
  let r ← certify c wc ["check-final", "n", "n.Helper"]
  check "check-final accepts a separation premise whose instance the statement claims"
    ((verdict r).ok && (rows r).any (·.witness == some "statement_claim")) s!"{r.out}{r.err}"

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
        contains r.err "the groups are unit, admission, cli, replay, cleanup, check-final")
      s!"exit {r.code}: {r.out.take 200}{r.err}"
  IO.FS.writeFile (d / "request.json") ("{\"schema\": \"solar-certify\", \"version\": \"2.1\", \"kind\": \"certify_request\", \"body\": " ++
    "{\"name\": \"n\", \"contract\": \"C\", \"module\": \"Certified.n\", \"tier\": \"certified\", " ++
    "\"source\": {\"path\": \"n.sol\", \"sha256\": \"0000000000000000000000000000000000000000000000000000000000000000\"}, \"documents\": [], \"constructor_args\": [], " ++
    "\"lean\": {\"heartbeats\": 200000, \"max_rec_depth\": null}, \"report\": \"req-report.json\", " ++
    "\"succeeds_witness\": null, \"routes\": [], \"any_caller\": false, \"constructor_widths\": [], \"negative\": null}}\n")
  usageErr "check-final REQUEST without the proof module" (← certify c d ["check-final", (d / "request.json").toString]) "PROOF_MODULE is required"
  check "it wrote no report" !(← (d / "req-report.json").pathExists)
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
    ("cli", cliTests c), ("replay", replayTests c), ("cleanup", cleanupTests c),
    ("check-final", checkFinalTests c)]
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
