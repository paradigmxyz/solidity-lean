import Certify.Statement.Command
import Certify.Statement.Dump
import Certify.Statement.Bind
import Certify.Tests.Statement.FinalNeg

/-!
# The statement's commands of `lake exe certify`

* `statement-record NAME`: the record `certify_statement` stored in the built `NAME.Statement`
  (statuses, statement, excluded, assumptions, …), with the probes the driver lifts unchanged.
* `statement-dump MODULE OUT`: the digests of a built module's declarations (`Dump`).
* `statement-binds MODULE... -- GEN THEOREM...`: whether theorems bind to the fresh export (`Bind`).
* `statement-final-neg CONFIG STATEMENT_IMPORTS FINAL_IMPORTS CHECKER WORK [OTHER_HEX]`: the negative
  controls of a built run (`Certify.Tests.Statement.FinalNeg`).
-/

namespace Certify.Statement

open Lean

unsafe def recordMainImpl (args : List String) : IO UInt32 := do
  match args with
  | [name] =>
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let env ← importModules #[{ module := s!"{name}.Statement".toName }] {} (loadExts := true)
    match recordOf? env (nameOf s!"Certified.{name}.Final") with
    | some r =>
      let sha : Json := match statementSha256 env (nameOf s!"Certified.{name}.Final") with
        | .ok d => .str d
        | .error _ => .null
      IO.println (Json.mkObj [("ok", true), ("record", r),
        ("probes", Json.mkObj (probesOf r ++ [("statement_sha256", sha)]))]).compress
      return 0
    | none =>
      IO.println (Json.mkObj [("ok", false), ("error", "no record"),
        ("message", s!"{name}.Statement holds no record of certify_statement")]).compress
      return 1
  | _ =>
    IO.println (Json.mkObj [("ok", false), ("error", "usage"), ("message", "statement-record NAME")]).compress
    return 2

@[implemented_by recordMainImpl] opaque recordMain : List String → IO UInt32

end Certify.Statement
