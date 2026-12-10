import Certify.Loop.ResourcesCore

/-!
# `#certify_refuses`: a command must refuse with a given record

`#certify_refuses "<step>" "<reason prefix>" in <command>` elaborates the command, requires it to fail
with the structured refusal `{"ok":false,"step":<step>,"reason":<reason>}` whose reason starts with
the prefix, and then drops its messages and declarations, so a test module of mutated inputs builds
only when every mutant is refused where expected.
-/

namespace Certify.Loop.ResourcesTest

open Lean Elab Command

syntax (name := refuses) "#certify_refuses " str str " in " command : command

/-- The refusal record in a message, if any. -/
def recordOf (msg : String) : Option (String × String) := do
  let line ← (msg.splitOn "\n").find? (fun l => (l.splitOn "\"ok\":false").length > 1)
  let r ← Certify.Loop.StepRefusal.parse? line
  pure (r.step, r.reason)

@[command_elab refuses]
def elabRefuses : CommandElab := fun stx => do
  let some step := stx[1].isStrLit? | throwError "step"
  let some pre := stx[2].isStrLit? | throwError "prefix"
  let st ← get
  let saved := st.messages
  let n := saved.toList.length
  let env ← getEnv
  let mut texts : List String := []
  try elabCommand stx[4]
  catch e => texts := [← e.toMessageData.toString]
  let logged ← (((← get).messages.toList.drop n).filter (·.severity == .error)).mapM (·.data.toString)
  texts := texts ++ logged
  set st
  setEnv env
  let recs := texts.filterMap recordOf
  match recs.find? (fun (s, r) => s == step && r.startsWith pre) with
  | some (s, r) => logInfo m!"refused as expected: step {s}: {r}"
  | none => throwError m!"expected a refusal at step {step} with reason {pre}..., got: {texts}"

end Certify.Loop.ResourcesTest
