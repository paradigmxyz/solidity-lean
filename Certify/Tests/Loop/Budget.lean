import Certify.Loop.Budget

/-! A proof's own heartbeat budget only lowers the limit in force: under a finite `maxHeartbeats`
a positive budget is the smaller of the two, and a budget of 0 (no budget of its own) keeps the
limit rather than becoming Lean's 0, no limit. Without a limit in force the proof's own budget is
the limit, 0 included. -/

namespace Certify.Tests.Loop.Budget

open Lean Elab Command

set_option maxHeartbeats 1000 in
run_cmd do
  let b0 ← Certify.Loop.heartbeatBudget 0
  let b1 ← Certify.Loop.heartbeatBudget 2000
  let b2 ← Certify.Loop.heartbeatBudget 500
  unless b1 == 1000 && b2 == 500 do
    throwError "finite positive budgets: {b1} {b2}, not 1000 500"
  unless b0 == 1000 do
    throwError "a budget of 0 under maxHeartbeats 1000 is {b0}, not 1000"

set_option maxHeartbeats 0 in
run_cmd do
  let b0 ← Certify.Loop.heartbeatBudget 0
  let b1 ← Certify.Loop.heartbeatBudget 2000
  unless b0 == 0 && b1 == 2000 do
    throwError "without a limit in force: {b0} {b1}, not 0 2000"

end Certify.Tests.Loop.Budget
