import Lean
import Certify.Negative.Class

/-! # The negative tests' worker: one module elaborated in one process

`certify negative-worker JOB OUT` elaborates one module's source the way `lean` does, with what a
negative control's run asks for and no change to the text:

- **shadowed imports**: an import of a module the job maps to another module file loads that file
  (the case's `#certify stage` module of an edited document), and so does every import of it in
  the closure;
- **memory**: `memoryMB` caps what the elaboration allocates beyond the imported modules, as
  `lean -M` does: a watcher task interrupts the elaboration when the resident memory grows past it
  (Lean's own `-M` is not reachable from a program). The text's own limits are kept: a job never
  raises a heartbeat or recursion budget, so a case runs within its request's limits.

The result, written to OUT as JSON, is the list of error messages with the declaration of the
command each belongs to, the theorems the module declares, the time and the peak resident memory;
with `writeOlean` the elaborated module is saved as a module file (the artifact other jobs import). -/

namespace Certify.Negative.Worker

open Lean Elab Frontend

/-- One elaboration. -/
structure Job where
  file : String
  module : String
  shadow : Array (String × String) := #[]
  writeOlean : Option String := none
  memoryMB : Nat := 3000
  deriving ToJson, FromJson, Inhabited

/-- What the elaboration ended with. -/
structure Outcome where
  ok : Bool
  errors : Array Failure
  ms : Nat
  peakKB : Nat
  /-- The theorems the module itself declares (its own constants that are theorems, by full name):
  what a control of a module no part ran shows it checked. -/
  theorems : Array String := #[]
  deriving ToJson, FromJson, Inhabited

/-- `elabCommandAtFrontend` with the job's cancel token. -/
def elabCommandWith (tk : IO.CancelToken) (stx : Syntax) : FrontendM Unit := do
  let ctx ← read
  let s ← get
  let cmdCtx : Command.Context := { cmdPos := s.cmdPos, fileName := ctx.inputCtx.fileName, fileMap := ctx.inputCtx.fileMap, snap? := none, cancelTk? := some tk }
  -- The state lives in a reference that outlasts an interruption: what the command logged before
  -- it stopped (the procedure's mismatch, then the kernel interrupted) stays.
  let ref ← liftM (m := IO) (IO.mkRef s.commandState)
  let _ ← liftM (m := IO) (EIO.toIO' (((Command.elabCommandTopLevel stx : Command.CommandElabM Unit) cmdCtx) ref))
  setCommandState (← liftM (m := IO) ref.get)

/-- The name a declaration command declares, in the current namespace. -/
partial def declIdOf? (stx : Syntax) : Option Name :=
  if stx.getKind == ``Lean.Parser.Command.declId then some stx[0].getId
  else stx.getArgs.findSome? declIdOf?

/-- The error messages of a log, with the declaration they belong to. -/
def failuresOf (msgs : List Lean.Message) (decl module : String) : IO (Array Failure) := do
  let mut out := #[]
  for m in msgs do
    if m.severity == .error then
      out := out.push { line := m.pos.line, column := m.pos.column, text := (← m.data.toString),
                        decl, module, tag := toString m.data.stripNestedTags.kind }
  return out

/-- Moves the log's errors, and those of the snapshot tasks, into `fails` (each once): the
elaborator starts each command with a fresh log, as the language server's snapshots do. -/
def harvest (fails : IO.Ref (Array Failure)) (decl module : String) : FrontendM Unit := do
  let st ← getCommandState
  let mut msgs : Array Lean.Message := st.messages.reported.toArray ++ st.messages.unreported.toArray
  for t in st.snapshotTasks do
    for snap in t.task.get.getAll do
      msgs := msgs ++ snap.diagnostics.msgLog.reported.toArray ++ snap.diagnostics.msgLog.unreported.toArray
  let known := (← fails.get).map fun f => (f.line, f.column, f.text)
  let mut add : Array Failure := #[]
  for m in msgs do
    if m.severity == .error then
      let text ← m.data.toString
      if known.contains (m.pos.line, m.pos.column, text) || add.any (fun f => f.line == m.pos.line && f.column == m.pos.column && f.text == text) then continue
      add := add.push { line := m.pos.line, column := m.pos.column, text, decl, module,
                        tag := toString m.data.stripNestedTags.kind }
  fails.modify (· ++ add)

partial def loop (job : Job) (fails : IO.Ref (Array Failure)) (tk : IO.CancelToken) : FrontendM Unit := do
  updateCmdPos
  let cmdState ← getCommandState
  let ictx ← getInputContext
  let pstate ← getParserState
  let scope := cmdState.scopes.head!
  let pmctx := { env := cmdState.env, options := scope.opts, currNamespace := scope.currNamespace,
                 openDecls := scope.openDecls }
  let (cmd, ps, messages) := Parser.parseCommand ictx pmctx pstate cmdState.messages
  setParserState ps
  setMessages messages
  let decl := match declIdOf? cmd with
    | some id => toString (scope.currNamespace ++ id)
    | none => ""
  if Parser.isTerminalCommand cmd then
    harvest fails "" job.module
    return
  elabCommandWith tk cmd
  harvest fails decl job.module
  loop job fails tk

/-- A field of `/proc/self/status` in kB (`VmHWM`, `VmRSS`), or 0. -/
def statusKB (field : String) : IO Nat := do
  try
    let s ← IO.FS.readFile "/proc/self/status"
    for line in s.splitOn "\n" do
      if line.startsWith (field ++ ":") then
        let digits := (line.drop (field.length + 1)).trimAscii.takeWhile Char.isDigit
        return digits.toNat!
    return 0
  catch _ => return 0

/-- Peak resident memory of this process (kB). -/
def peakKB : IO Nat := statusKB "VmHWM"

/-- Watches the resident memory: past `base + capMB` it interrupts the elaboration through `tk`
(the kernel and the elaborator stop at their next check, as with `lean -M`'s "excessive memory
consumption"). -/
partial def watchMemory (stop : IO.Ref Bool) (tk : IO.CancelToken) (hit : IO.Ref Nat) (out : String)
    (base capMB : Nat) (t0 : Nat) : IO Unit := do
  IO.sleep 100
  if ← stop.get then return
  let rss ← statusKB "VmRSS"
  if rss > base + capMB * 1024 && (← hit.get) == 0 then
    hit.set rss
    tk.set
  watchMemory stop tk hit out base capMB t0

def run (job : Job) (outFile : String) (stop : IO.Ref Bool) : IO Outcome := do
  let t0 ← IO.monoMsNow
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let input ← IO.FS.readFile job.file
  let inputCtx := Parser.mkInputContext input job.file
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let arts : NameMap ImportArtifacts := job.shadow.foldl (init := {}) fun m (n, p) =>
    m.insert n.toName (.ofArrays #[#[p]])
  let opts := ({} : Options).setBool `Elab.async false
  let (env, messages) ← processHeaderCore (HeaderSyntax.startPos header) (HeaderSyntax.imports header) (HeaderSyntax.isModule header) opts
    messages inputCtx (mainModule := job.module.toName) (arts := arts) (headerStx? := header)
  let tk ← IO.CancelToken.new
  let hit ← IO.mkRef 0
  if job.memoryMB > 0 then
    let base ← statusKB "VmRSS"
    let _ ← IO.asTask (prio := .dedicated) (watchMemory stop tk hit outFile base job.memoryMB t0)
  let headerFails ← failuresOf messages.toList "" job.module
  -- As `lean` on the command line: no info trees (they keep every term a tactic made).
  let cmdState := { Command.mkState env messages opts with infoState := { enabled := false } }
  let fails ← IO.mkRef #[]
  let ((), st) ← (loop job fails tk { inputCtx }).run
    { commandState := cmdState, parserState, cmdPos := parserState.pos }
  let mut errors := headerFails ++ (← fails.get)
  let rss ← hit.get
  if rss > 0 then
    let text := s!"excessive memory consumption: resident {rss / 1024} MB, past the {job.memoryMB} MB cap above the imports; the elaboration was interrupted"
    errors := errors.push { line := 0, column := 0, module := job.module, tag := "runtime.memory", text }
  if errors.isEmpty then
    if let some out := job.writeOlean then
      if let some dir := (System.FilePath.mk out).parent then IO.FS.createDirAll dir
      writeModule st.commandState.env out
  let theorems := st.commandState.env.constants.foldStage2 (fun acc n ci =>
    if ci.isTheorem && !n.isInternal then acc.push n.toString else acc) #[]
  let t1 ← IO.monoMsNow
  return { ok := errors.isEmpty, errors, ms := t1 - t0, peakKB := ← peakKB, theorems }

/-- `certify negative-worker JOB OUT`. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [jobFile, outFile] =>
    let stop ← IO.mkRef false
    let outcome ← try
      let json ← IO.ofExcept (Json.parse (← IO.FS.readFile jobFile))
      let job ← IO.ofExcept (fromJson? (α := Job) json)
      run job outFile stop
    catch e =>
      pure { ok := false, errors := #[{ line := 0, column := 0, text := s!"negatives worker: {e}", tag := "worker" }],
             ms := 0, peakKB := ← peakKB }
    IO.FS.writeFile outFile (toJson outcome).compress
    -- The memory watcher ends at its next look.
    stop.set true
    return 0
  | _ =>
    IO.eprintln "usage: certify negative-worker JOB OUT"
    return 2

end Certify.Negative.Worker
