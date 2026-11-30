import Certify.Audit.Common
import Certify.Audit.Runtime

/-! # The memory admission of the kernel replay (cgroup v2)

`certify replay` runs each shard as a worker process of its own (this executable, re-invoked with
`replay-shard`), each in a cgroup of its own capped at `--memory` MB with no swap, inside the cgroup the
replay was started in. It refuses to start, and a worker refuses to load anything, unless every cap
reads back as required:

* the replay's own cgroup (the `0::PATH` line of /proc/self/cgroup) is not the root, its memory.max
  is a byte count (never `max`) of at least SHARDS × MB MiB, and its memory.swap.max is 0;
* the replay can delegate in it: it moves every process of the cgroup into a new leaf
  `PATH/certify-replay-PID-coordinator` (cgroup v2 lets a cgroup hand memory to children only when it holds
  no process itself), enables the memory controller in PATH/cgroup.subtree_control, and creates
  `PATH/certify-replay-PID-shard-K` for each shard with memory.max MB MiB and memory.swap.max 0, each read
  back exactly;
* each worker moves itself into its shard's cgroup before it imports any module, and checks that
  /proc/self/cgroup names that cgroup and that its memory.max and memory.swap.max read back as MB
  MiB and 0. Its record starts with the `ADMITTED` line the accounting requires.

Every exit of the replay after it delegated, normal or not (a refusal, a spawn that throws, a record
it cannot read), kills and reaps the workers it started and removes the shard cgroups it made, and
the replay reports the cgroups it could not remove.

`certify` reads only the system's /sys/fs/cgroup and /proc. Fixture trees are read only by the test
executable (`Runtime.test`, from CERTIFY_TEST_CGROUP_ROOT and CERTIFY_TEST_PROC_ROOT), where the
replay runs its checks on them and then refuses, so a fixture never replays anything and never
yields a receipt; `certify` refuses every command while either variable is set. -/

namespace Certify.Audit.Cgroup

open Lean System

/-- Where cgroup v2 and /proc are read: the system's, or fixture trees in tests. -/
structure Roots where
  cgroup : FilePath
  proc : FilePath
  fixture : Bool

/-- The system's cgroup v2 tree and /proc, the only roots `certify` reads. -/
def Roots.system : Roots := { cgroup := "/sys/fs/cgroup", proc := "/proc", fixture := false }

/-- The roots a command of runtime RT reads: the system's in production, whatever fixture
variables are set; in the test executable, the fixture trees they name. -/
def roots (rt : Runtime) : IO Roots := do
  unless rt.test do return Roots.system
  let c ← IO.getEnv "CERTIFY_TEST_CGROUP_ROOT"
  let p ← IO.getEnv "CERTIFY_TEST_PROC_ROOT"
  return { cgroup := c.getD "/sys/fs/cgroup", proc := p.getD "/proc", fixture := c.isSome || p.isSome }

/-- The directory of cgroup CG (an absolute cgroup path such as /a/b). -/
def Roots.dir (r : Roots) (cg : String) : FilePath :=
  ⟨r.cgroup.toString ++ (if cg == "/" then "" else cg)⟩

abbrev M := ExceptT String IO

def MiB : Nat := 1048576

private def trimWs (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

private def digits? (s : String) : Option Nat :=
  if !s.isEmpty && s.toList.all Char.isDigit then s.toNat? else none

/-- An IO action whose failure is this module's refusal, worded by WHY. -/
def io (act : IO α) (why : IO.Error → String) : M α := do
  match ← act.toBaseIO with
  | .ok a => pure a
  | .error e => throw (why e)

def readTrim (f : FilePath) : M String := do
  return trimWs (← io (IO.FS.readFile f) fun e => s!"cannot read {f}: {e}")

def readWords (f : FilePath) : M (List String) := do
  let s ← io (IO.FS.readFile f) fun e => s!"cannot read {f}: {e}"
  return (s.toList.splitBy (fun a b => a.isWhitespace == b.isWhitespace)).filterMap fun cs =>
    if cs.all Char.isWhitespace then none else some (String.ofList cs)

/-- One write of S to a cgroup file (each such file takes one value per write). -/
def put (f : FilePath) (s : String) : M Unit := do
  io (IO.FS.writeFile f s) fun e => s!"cannot write {trimWs s} to {f}: {e}"

/-- The cgroup v2 path of this process: the `0::PATH` line of PROC/self/cgroup. -/
def ownCgroup (r : Roots) : M String := do
  let f := r.proc / "self" / "cgroup"
  let s ← io (IO.FS.readFile f) fun e => s!"cannot read {f}: {e}"
  let some l := (s.splitOn "\n").find? (·.startsWith "0::")
    | throw s!"{f} has no cgroup v2 entry (0::PATH), so there is no memory limit to admit against"
  let p := String.ofList (l.toList.drop 3)
  unless p.startsWith "/" do throw s!"{f} names the cgroup '{p}', which is not an absolute cgroup path"
  return p

/-- CG's memory.max as a byte count; refuses `max` and anything else that is not one. -/
def memoryMax (r : Roots) (cg : String) : M Nat := do
  let f := r.dir cg / "memory.max"
  let v ← readTrim f
  if v == "max" then throw s!"{f} is max (no limit), so nothing bounds the replay's memory"
  let some n := digits? v | throw s!"{f} holds no byte count: {v}"
  return n

/-- CG's memory.swap.max is 0. -/
def swapZero (r : Roots) (cg : String) : M Unit := do
  let f := r.dir cg / "memory.swap.max"
  let v ← readTrim f
  unless v == "0" do throw s!"{f} is {v}, not 0: the replay may not swap"

/-- The admitted cgroup of a replay of N shards of MB MiB each: this process's own, with its
memory.max (bytes). -/
def admit (r : Roots) (n mb : Nat) : M (String × Nat) := do
  if n == 0 || mb == 0 then throw "the shard count and the memory per shard must be positive"
  let cg ← ownCgroup r
  if cg == "/" then throw "the replay runs in the root cgroup, which has no memory limit to admit against"
  let limit ← memoryMax r cg
  swapZero r cg
  let need := n * mb * MiB
  unless need ≤ limit do
    throw s!"{n} shard(s) of {mb} MB need {need} bytes, more than memory.max {limit} of {cg}"
  return (cg, limit)

/-- The cgroups a delegation made: the coordinator's leaf and one cgroup per shard. -/
structure Delegation where
  cgroup : String
  coordinator : String
  shards : Array String

/-- Delegates in the admitted cgroup CG (see the module doc): the coordinator's leaf, the memory
controller for CG's children, and one cgroup of MB MiB without swap per shard, each read back.
Each shard cgroup is added to MADE as soon as it exists, so the caller removes every one it made
however the delegation ends. FAIL_AT (a test fault) fails the creation of that shard's cgroup. -/
def delegate (r : Roots) (cg : String) (n mb : Nat) (tag : String) (made : IO.Ref (Array String))
    (failAt : Option Nat := none) : M Delegation := do
  let base := r.dir cg
  let coord := s!"{cg}/{tag}-coordinator"
  io (IO.FS.createDir (r.dir coord)) fun e => s!"cannot create the cgroup {coord}: {e}"
  for p in ← readWords (base / "cgroup.procs") do
    if let .error e ← (IO.FS.writeFile (r.dir coord / "cgroup.procs") (p ++ "\n")).toBaseIO then
      -- A process that exited meanwhile has left the list; one still listed did not move.
      if (← readWords (base / "cgroup.procs")).contains p then
        throw s!"cannot move process {p} from {cg} into {coord}: {e}"
  let left ← readWords (base / "cgroup.procs")
  unless left.isEmpty do throw s!"{cg} still holds processes {left} after the move into {coord}"
  let own ← ownCgroup r
  unless own == coord do throw s!"the replay is in {own}, not {coord}, after the move"
  put (base / "cgroup.subtree_control") "+memory\n"
  unless (← readWords (base / "cgroup.subtree_control")).contains "memory" do
    throw s!"{base}/cgroup.subtree_control does not enable memory for {cg}'s children"
  let mut shards := #[]
  for k in [0:n] do
    let s := s!"{cg}/{tag}-shard-{k}"
    if failAt == some k then throw s!"cannot create the cgroup {s}: test fault"
    io (IO.FS.createDir (r.dir s)) fun e => s!"cannot create the cgroup {s}: {e}"
    made.modify (·.push s)
    put (r.dir s / "memory.max") s!"{mb * MiB}\n"
    put (r.dir s / "memory.swap.max") "0\n"
    let m ← memoryMax r s
    unless m == mb * MiB do throw s!"{s}/memory.max reads back {m}, not {mb * MiB}"
    swapZero r s
    shards := shards.push s
  return { cgroup := cg, coordinator := coord, shards }

/-- A worker's admission: it moves itself into its shard's cgroup CG and checks, before it loads
anything, that it is there and that CG's caps read back as MB MiB and no swap. Returns its
`ADMITTED` line. -/
def enter (r : Roots) (cg : String) (mb : Nat) (k n : Nat) : M String := do
  let pid ← IO.Process.getPID
  put (r.dir cg / "cgroup.procs") s!"{pid}\n"
  let own ← ownCgroup r
  unless own == cg do throw s!"the worker of shard {k} is in {own}, not its cgroup {cg}"
  let m ← memoryMax r cg
  unless m == mb * MiB do throw s!"{cg}/memory.max is {m}, not the {mb * MiB} bytes of --memory {mb}"
  swapZero r cg
  return s!"ADMITTED shard {k} of {n} in {cg}: memory.max {m} bytes, memory.swap.max 0"

/-- An `ADMITTED` line of shard K of N: its cgroup and memory.max, or none. -/
def parseAdmitted (l : String) (k n : Nat) : Option (String × Nat) := do
  let pre := s!"ADMITTED shard {k} of {n} in "
  guard (l.startsWith pre && l.endsWith " bytes, memory.swap.max 0")
  let rest := String.ofList (l.toList.drop pre.length)
  let [cg, tail] := rest.splitOn ": memory.max " | none
  guard (cg.startsWith "/")
  let some b := digits? (String.ofList (tail.toList.take (tail.length - " bytes, memory.swap.max 0".length))) | none
  guard (b > 0)
  return (cg, b)

/-- A shard cgroup's memory.peak and oom_kill count after its worker ran (each none when unreadable). -/
def usage (r : Roots) (cg : String) : IO (Option Nat × Option Nat) := do
  let peak ← (do return digits? (trimWs (← IO.FS.readFile (r.dir cg / "memory.peak")))) <|> pure none
  let oom ← (do
      let ls := (← IO.FS.readFile (r.dir cg / "memory.events")).splitOn "\n"
      return (ls.find? (·.startsWith "oom_kill ")).bind fun l => digits? (String.ofList (l.toList.drop 9))) <|> pure none
  return (peak, oom)

/-- Whether cgroup CG holds no process (its cgroup.procs is empty or unreadable). -/
def empty (r : Roots) (cg : String) : IO Bool := do
  try return (← IO.FS.readFile (r.dir cg / "cgroup.procs")).trimAscii.toString.isEmpty
  catch _ => return true

/-- Removes the shard cgroups SHARDS: kills whatever still runs in each (cgroup.kill), waits up to
two seconds for it to leave, and removes the cgroup; returns those it could not remove. -/
def release (r : Roots) (shards : Array String) : IO (Array String) := do
  let mut failed := #[]
  for s in shards do
    unless ← (r.dir s).pathExists do continue
    unless ← empty r s do
      try IO.FS.writeFile (r.dir s / "cgroup.kill") "1\n" catch _ => pure ()
    let mut gone := false
    for _ in [0:100] do
      if ← empty r s then
        try
          IO.FS.removeDir (r.dir s)
          gone := true
        catch _ => pure ()
      if gone then break
      IO.sleep 20
    unless gone do failed := failed.push s
  return failed

end Certify.Audit.Cgroup
