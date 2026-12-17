/-! # What the executable running a command may do

`certify` (Certify/Main.lean) runs every command with `Runtime.production`: the system's cgroup
tree and /proc, and no faults. Only the test executable (`certifyTest`,
tests/certify/CertifyTest.lean) runs commands with another runtime, `test := true`: it reads fixture
cgroup roots from CERTIFY_TEST_CGROUP_ROOT and CERTIFY_TEST_PROC_ROOT and may inject faults into the
replay's coordinator. `certify` has no option or variable that asks for either, and it refuses every
command while a fixture variable is set (`Certify.Cli.run`). -/

namespace Certify.Audit

/-- The environment variables that point the cgroup checks at fixture trees, in tests only. -/
def fixtureVars : List String := ["CERTIFY_TEST_CGROUP_ROOT", "CERTIFY_TEST_PROC_ROOT"]

/-- The fixture variables set in this process's environment. -/
def fixtureVarsSet : IO (List String) :=
  fixtureVars.filterM fun v => return (← IO.getEnv v).isSome

/-- A fault the tests inject into `replay`'s coordinator at shard K, to check that every exit path
kills and reaps the workers and removes the shard cgroups. -/
inductive Fault where
  /-- Creating shard K's cgroup fails (after the cgroups of the shards below K were made). -/
  | delegate (k : Nat)
  /-- Spawning shard K's worker throws (after the workers below K were started). -/
  | spawn (k : Nat)
  /-- Shard K's worker is started from a path that does not exist: it exits without a record. -/
  | exec (k : Nat)
  /-- Reading shard K's record throws once its worker exited (the other workers may still run). -/
  | record (k : Nat)
  /-- Once `check-final` has read its request, the request's file is replaced with the bytes of the file
  beside it named `<request>.swap`, so a test can show the report names the bytes it read. -/
  | swapRequest
  deriving BEq, Repr

/-- A fault as the test executable's `--fault KIND K` names it. -/
def Fault.parse? (kind k : String) : Option Fault := do
  let n ← k.toNat?
  match kind with
  | "delegate" => some (.delegate n)
  | "spawn" => some (.spawn n)
  | "exec" => some (.exec n)
  | "record" => some (.record n)
  | "swap-request" => if n == 0 then some .swapRequest else none
  | _ => none

/-- What a command may read and which faults it runs with. -/
structure Runtime where
  /-- The test executable's runtime: fixture cgroup roots are read and faults are injected. -/
  test : Bool := false
  faults : List Fault := []

/-- `certify`'s runtime. -/
def Runtime.production : Runtime := {}

/-- Whether the runtime injects FAULT (never in production). -/
def Runtime.injects (rt : Runtime) (f : Fault) : Bool := rt.test && rt.faults.contains f

end Certify.Audit
