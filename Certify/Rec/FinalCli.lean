import Lean
import Certify.Rec.Final

/-!
# `lake exe certify rec-final`

The recursion route's decisions on the command line. Each subcommand prints one JSON object; a
refusal prints `{"ok":false,"step":…,"reason":…}` and exits 2.

The module imports only Lean and `Certify.Rec.Final` (which imports no proof library), so
`Certify.Cli` registers `runCli` with `usage` directly.

* `route FILE`: the route's function of a contract from its `source_facts` document, or `null`;
* `plan FILE`: the function and its program, refusing at `recursion` or `program`;
* `program CONTRACT FUNCTION`: the program's record;
* `shape CONTRACT FUNCTION`: the statement's inputs (the shape record);
* `manifest-key FILE`: a manifest's text with its argument list sorted;
* `export-problem RUN_DIR PINNED_DIR EXPORT_DIR`: refuses at `export` when EXPORT_DIR is no program's
  pinned export, or the run's stage files or the pinned ones are not exactly that program's stage
  files (`Program.stageFiles`), each the pinned text.
-/

namespace Certify.Rec.Final

open Lean

/-- A usage error, printed as JSON; exit 2. -/
def usageError (msg : String) : IO UInt32 := do
  IO.println (Json.compress (Json.mkObj [("ok", false), ("error", "usage"), ("message", msg)]))
  return 2

private def refuse (r : Refusal) : IO UInt32 := do
  IO.println r.render
  return 2

private def ok (fields : List (String × Json)) : IO UInt32 := do
  IO.println (Json.mkObj (("ok", true) :: fields)).compress
  return 0

private def readInput (path : String) : IO (Except String SourceFacts) := do
  pure (SourceFacts.parse (← IO.FS.readFile path))

/-- The `*.lean` files of a directory, by name. -/
def leanFiles (dir : System.FilePath) : IO (List (String × String)) := do
  let mut out := []
  for e in ← dir.readDir do
    if e.fileName.endsWith ".lean" && !(← e.path.isDir) then
      out := (e.fileName, ← IO.FS.readFile e.path) :: out
  return out

/-- The subcommands of `rec-final`. -/
def runCli : List String → IO UInt32
  | ["route", f] => do
    match ← readInput f with
    | .error e => usageError s!"source_facts: {e}"
    | .ok i => match route i.recursion with
      | .error r => refuse r
      | .ok r => ok [("route", toJson r)]
  | ["plan", f] => do
    match ← readInput f with
    | .error e => usageError s!"source_facts: {e}"
    | .ok i => match plan i with
      | .error r => refuse r
      | .ok (r, p) => ok [("route", toJson r), ("program", programJson p)]
  | ["program", c, fn] =>
    match program c fn with
    | .error r => refuse r
    | .ok p => ok [("program", programJson p)]
  | ["shape", c, fn] =>
    match program c fn with
    | .error r => refuse r
    | .ok p => ok [("shape", shapeJson p)]
  | ["manifest-key", f] => do
    ok [("key", manifestKey (← IO.FS.readFile f))]
  | ["export-problem", runDir, pinnedDir, exportDir] => do
    match programOfExport exportDir with
    | .error r => refuse r
    | .ok p =>
      match exportProblem exportDir p.stageFiles (← leanFiles runDir) (← leanFiles pinnedDir) with
      | some why => refuse { step := "export", reason := why }
      | none => ok [("export", exportDir), ("files", toJson (p.stageFiles.length))]
  | _ => usageError "rec-final route|plan FILE | program|shape CONTRACT FUNCTION | manifest-key FILE | export-problem RUN_DIR PINNED_DIR EXPORT_DIR"

/-- The arguments of `lake exe certify rec-final`, as `certify help` lists them. -/
def usage : String :=
  "route|plan FILE | program|shape CONTRACT FUNCTION | manifest-key FILE | export-problem RUN PINNED DIR"

end Certify.Rec.Final
