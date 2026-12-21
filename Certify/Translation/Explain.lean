import SolidCore.Refinement.Universal.Lower

/-!
# Where did source erasure stop?

Diagnostics only. Do not infer a counterexample from failed proof search.
Use the real eraser for each statement, including the state on each
feasible symbolic path. Show the first unsupported child rather than
dumping an entire function. Paths number children from zero.
-/

namespace Certify.Translation.Explain
open SolidCore.Solidity.Source SolidCore.Refinement
open SolidCore.Refinement.Generic SolidCore.Refinement.Universal

def brief {α : Type} [Repr α] (x : α) : String :=
  let t := ((repr x).pretty 512).replace "SolidCore.Solidity.Source." ""
  let s := (t.replace "SolidCore.Solidity." "").replace "\n" " "
  if s.length ≤ 220 then s else (s.take 219).toString ++ "…"

/-- Thread the symbolic state through one step. Report a failing state
only from a normal leaf. A prior return or revert stops the path. -/
private def advance (step : SymState → Option Br) : Br → Except SymState Br
  | .leaf (.normal s) =>
    match step s with
    | some b => .ok b
    | none => .error s
  | .leaf l => .ok (.leaf l)
  | .ite cond t e => do return .ite cond (← advance step t) (← advance step e)

def statement (E : EraseEnv) : Nat → Nat → Stmt → SymState → String
  | _, 0, _, _ => "statement depth exhausted"
  | 0, _, _, _ => "diagnostic depth exhausted"
  | d+1, n+1, stmt, s => Id.run do
    match stmt with
    | .block ss =>
      let mut b := Br.leaf (.normal s.push)
      for child in ss, i in [:ss.length] do
        match advance (eraseStmt E n child) b with
        | .ok next => b := next
        | .error state => return s!"[{i}]{statement E d n child state}"
      return ": block result"
    | .captureReturn _ body =>
      if (eraseStmt E n body s).isNone then return s!".capture{statement E d n body s}"
      return ": binding captured returns"
    | .ifElse c t e =>
      let known := knownCond E.fields s c
      if known != some false && (eraseStmt E n t s).isNone then
        return s!".then{statement E d n t s}"
      if known != some true && (eraseStmt E n e s).isNone then
        return s!".else{statement E d n e s}"
      return s!": condition {brief c}"
    | _ => return s!": {brief stmt}"

/-- Called after the real entry check has refused. -/
def erasure (E : EraseEnv) (fuel : Nat) (fn : FunctionDef) : String := Id.run do
  let some ws := widthsOfT fn.params fn.paramAbiCleanups | return "parameter widths"
  if !fn.returns.all retBinding then return "return bindings"
  if !tagsOk fn then return "local types"
  let env := { E with facts := callerFact :: argFacts ws 0 }
  if (eraseStmt env fuel fn.body (initFrom fn)).isSome ||
      (Loop.eraseLoopCall env fuel fn.body (initFrom fn)).isSome then
    return "encoding return data and side effects"
  return "body" ++ statement env 16 fuel fn.body (initFrom fn)

end Certify.Translation.Explain
