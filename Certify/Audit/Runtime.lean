/-! # What the executable running a command may do

`certify` (Certify/Main.lean) runs every command with `Runtime.production`: the system's cgroup
tree and /proc. Only the test executable (`certifyTest`,
tests/certify/CertifyTest.lean) runs commands with another runtime, `test := true`: it reads fixture
cgroup roots from CERTIFY_TEST_CGROUP_ROOT and CERTIFY_TEST_PROC_ROOT. `certify` has no option or
variable that asks for it, and it refuses every command while a fixture variable is set
(`Certify.Cli.run`). -/

namespace Certify.Audit

/-- The environment variables that point the cgroup checks at fixture trees, in tests only. -/
def fixtureVars : List String := ["CERTIFY_TEST_CGROUP_ROOT", "CERTIFY_TEST_PROC_ROOT"]

/-- The fixture variables set in this process's environment. -/
def fixtureVarsSet : IO (List String) :=
  fixtureVars.filterM fun v => return (← IO.getEnv v).isSome

/-- What a command may read. -/
structure Runtime where
  /-- The test executable's runtime: fixture cgroup roots are read. -/
  test : Bool := false

/-- `certify`'s runtime. -/
def Runtime.production : Runtime := {}

end Certify.Audit
