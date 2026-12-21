import SolidCore.Solidity.Checked
import Certify.Loop.UnrollCmd

/-! The unroll route tells a contract the source unit does not declare from a declared contract
without loops: the first is refused, by the command and by the command line's line, and only the
second is the record with no loops. -/

open SolidCore.Solidity

namespace Certify.Tests.Loop.UnrollAbsent

def emptyUnit : SourceUnit := { items := [] }

def plainUnit : SourceUnit :=
  { items := [.contract { kind := ContractKind.contract, name := "Plain", abstract := false, bases := [], items := [] }] }

#guard !Certify.Loop.Unroll.hasContract emptyUnit "DoesNotExist"
#guard Certify.Loop.Unroll.hasContract plainUnit "Plain"

/-- error: {"ok":false,"reason":"Certify.Tests.Loop.UnrollAbsent.emptyUnit declares no contract DoesNotExist","step":"loop_unroll"} -/
#guard_msgs in
#unroll_route emptyUnit "DoesNotExist"

/-- error: {"ok":false,"reason":"Certify.Tests.Loop.UnrollAbsent.plainUnit declares no contract Other","step":"loop_unroll"} -/
#guard_msgs in
#unroll_route plainUnit "Other"

/-- info: {"contract":"Plain","loops":[],"ok":true,"step":"loop_unroll","unrolled":false} -/
#guard_msgs in
#unroll_route plainUnit "Plain"

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let absent := Certify.Loop.Unroll.cliLine env "Certify.Tests.Loop.UnrollAbsent.emptyUnit" "DoesNotExist"
  let plain := Certify.Loop.Unroll.cliLine env "Certify.Tests.Loop.UnrollAbsent.plainUnit" "Plain"
  unless absent.startsWith "{\"ok\":false" do throwError "absent contract: {absent}"
  unless plain.startsWith "{\"contract\":\"Plain\",\"loops\":[],\"ok\":true" do
    throwError "loop-free contract: {plain}"

end Certify.Tests.Loop.UnrollAbsent
