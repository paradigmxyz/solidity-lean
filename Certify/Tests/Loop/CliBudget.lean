import Certify.Loop.CutCli
import Certify.Loop.OblCli

/-! The loop command lines' heartbeat budget: `--heartbeats N` is taken out of the arguments wherever
it stands, defaults to `Certify.Loop.cliHeartbeatsDefault`, and a value that is not a positive number
is refused (`0` would be no limit). `lake exe certify loop-cut … --heartbeats 1` stops at that budget
with the refusal at step `evaluate` (the CLI control in the commit message). -/

namespace Certify.Tests.Loop.CliBudget

open Certify.Loop

#guard match cliHeartbeats ["M", "S", "--heartbeats", "7", "h.json"] with
  | .ok (7, ["M", "S", "h.json"]) => true
  | _ => false

#guard match cliHeartbeats ["M", "S"] with
  | .ok (n, ["M", "S"]) => n == cliHeartbeatsDefault
  | _ => false

#guard cliHeartbeatsDefault == 2000000

#guard match cliHeartbeats ["--heartbeats", "0"] with
  | .error e => e == "--heartbeats takes a positive number (thousands of heartbeats), not 0"
  | .ok _ => false

#guard match cliHeartbeats ["--heartbeats", "1e6"] with
  | .error e => e == "--heartbeats takes a positive number (thousands of heartbeats), not 1e6"
  | .ok _ => false

#guard match cliHeartbeats ["M", "--heartbeats"] with
  | .error e => e == "--heartbeats takes a positive number (thousands of heartbeats)"
  | .ok _ => false

#guard match OblCli.parse ["--sel", "1", "--heartbeats", "30"] {} with
  | .ok o => o.heartbeats == 30 && o.sel == 1
  | .error _ => false

#guard match OblCli.parse ["--sel", "1"] {} with
  | .ok o => o.heartbeats == cliHeartbeatsDefault
  | .error _ => false

#guard match OblCli.parse ["--heartbeats", "-3"] {} with
  | .error e => e == "--heartbeats takes a positive number (thousands of heartbeats), not -3"
  | .ok _ => false

end Certify.Tests.Loop.CliBudget
