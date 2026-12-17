import Certify.Translation.Batch
import Certify.Translation.Cli

/-!
# Run the translation checker on staged requests

The driver prepares data; no user Lean module, code, theorem or path to a prior proof
is accepted as proof input. A probe only helps locate unsupported cases. All other
modes run a fresh replay. Only compile can return bytes. None issues a release certificate.
-/

namespace Certify.Translation
open Lean

private def requests (file digest : String) : IO (List Request) := do
  let bytes ← IO.FS.readBinFile file
  unless Certify.Sha256.hexDigest bytes == digest do throw (IO.userError "batch SHA-256 mismatch")
  let some text := String.fromUTF8? bytes | throw (IO.userError "invalid UTF-8")
  let j ← IO.ofExcept (Certify.Schema.parseDocument text)
  let batch ← IO.ofExcept (Request.batch j)
  batch.mapM fun r => do return { r with file := ← relativeTo file r.file }

/-- Accept exactly the handoff written by the finished translation export. Never compute
the expected request digest by reading the file about to be checked. -/
def prepared (stdout : String) : Except String Request := do
  let lines := stdout.splitOn "\n"
  let [record] := lines.filter (·.startsWith "prepared-input: ")
    | throw "missing or duplicate prepared input; use a driver with request digest handoff"
  let verdict :: last :: _ := (lines.filter (!·.isEmpty)).reverse
    | throw "missing prepare-only verdict"
  unless verdict.startsWith "PREPARED: " && record == last do throw "missing final PREPARED verdict"
  let doc ← Certify.Schema.parseDocument (record.drop "prepared-input: ".length).toString
  Request.decode doc

/-- Constructor arguments are static words. "-" means explicitly no arguments.
Refuse noncanonical spellings rather than passing ambiguous input to the exporter. -/
def parseWords (text : String) : Except String (List Nat) := do
  if text == "-" then return []
  (text.splitOn ",").mapM fun part => do
    unless !part.isEmpty && part.length ≤ 78 do throw "expected a decimal constructor word"
    let some n := part.toNat? | throw "expected a decimal constructor word"
    unless toString n == part && n < 2 ^ 256 do throw "noncanonical or oversized constructor word"
    return n

inductive SelectedPolicy where
  | document (file : String) (sourceText : Bool)
  | fromSource
  deriving BEq

def SelectedPolicy.sourceText : SelectedPolicy → Bool
  | .document _ b => b
  | .fromSource => true

/-- Driver choices precede the compiler's options. Pin any policy before
the external process starts. No option may silently change the theorem. -/
def selections (args : List String) (contract : Option String := none)
    (policy : Option SelectedPolicy := none) :
    Except String (Option String × Option SelectedPolicy × List String) := do
  match args with
  | "--contract" :: c :: rest =>
    if contract.isSome || c.isEmpty then throw "missing or duplicate contract"
    selections rest (some c) policy
  | [] | ["--"] => return (contract, policy, ["-Ogas", "--evm-version", "osaka"])
  | "--" :: rest => return (contract, policy, rest)
  | "--from-source" :: rest => do
    if policy.isSome then throw "duplicate policy selection"
    selections rest contract (some .fromSource)
  | flag :: p :: rest =>
    unless flag == "--policy" || flag == "--source-policy" do
      throw "expected --contract, --policy, --source-policy, --from-source or -- before compiler options"
    if policy.isSome || p.isEmpty || p.startsWith "--" then throw "missing or duplicate policy"
    selections rest contract (some (.document p (flag == "--source-policy")))
  | _ => throw "missing value for --contract, --policy or --source-policy"

private def compileInput (driver source : String) (opts : List String)
    (creationWords : Option (List Nat) := none) :
    IO (Request × Selection) := do
  let path ← IO.FS.realPath source
  let origin ← pinSource path
  let input := match origin with
    | .single _ => #[path.toString]
    | .closure .. => #["--closure", path.toString]
  let (adviser, opts) ← match opts with
    | "--infer" :: program :: rest => do
      if program.isEmpty || program.startsWith "-" then throw (IO.userError "expected a solver path")
      let path ← IO.FS.realPath program
      pure (some (Advice.Tool.mk driver path.toString), rest)
    | _ => pure (none, opts)
  let (contract, policy, options) ← IO.ofExcept (selections opts)
  let (doc, policySha256) ← match policy with
    | none => pure (#[], none)
    | some .fromSource => do
      unless origin matches .single _ do
        throw (IO.userError "source text: expected a single source file")
      pure (#[], none)
    | some (.document selected text) => do
      if text && !(origin matches .single _) then
        throw (IO.userError "source text: expected a single source file")
      let file ← IO.FS.realPath selected
      let bytes ← IO.FS.readBinFile file
      pure (#["--policy", file.toString], some (Sha256.hexDigest bytes))
  let select := match contract with
    | some c => #["--contract", c]
    | none => #[]
  let init := match creationWords with
    | some xs => #["--init-args=" ++ String.intercalate "," (xs.map toString)]
    | none => #[]
  let result ← IO.Process.output
    { cmd := driver, args := #["run"] ++ input ++
        #["--tier", "compiled", "--prepare-translation"] ++ select ++ init ++ doc ++ #["--"] ++ options.toArray }
  (← IO.getStderr).putStr result.stderr
  unless result.exitCode == 0 do
    let lines := (result.stdout.splitOn "\n").filter (·.startsWith "BLOCKED:")
    throw (IO.userError s!"preparation exited {result.exitCode}: {String.intercalate "; " lines}")
  let r ← IO.ofExcept (prepared result.stdout)
  if r.sourceText || r.violation.isSome then throw (IO.userError "unexpected claim from exporter")
  return ({ r with sourceText := policy.any (·.sourceText) },
    { origin, contract, options, creationWords, policySha256, adviser })

private def stored (dir : System.FilePath) (digest : String) : IO (List Request) := do
  let bytes ← Store.readFile dir "inputs.json" (4 * 1024 * 1024)
  unless Certify.Sha256.hexDigest bytes == digest do throw (IO.userError "input list SHA-256 mismatch")
  let some text := String.fromUTF8? bytes | throw (IO.userError "invalid UTF-8")
  let j ← IO.ofExcept (Certify.Schema.parseDocument text)
  let batch ← IO.ofExcept (Request.batch j)
  unless Store.inputList batch == bytes do throw (IO.userError "unexpected input paths")
  batch.mapM fun r => do
    unless r.sha256.length == 64 && r.sha256.toList.all (fun c =>
        c.isDigit || ('a' ≤ c && c ≤ 'f')) do throw (IO.userError "invalid input digest")
    return { r with file := ← relativeTo (dir / "inputs.json") r.file }

private def execute (env : Environment) (job : MetaM Json) : IO UInt32 := do
  let ctx : Core.Context :=
    { fileName := "<translation>", fileMap := default
      maxHeartbeats := 10000000 * 1000, initHeartbeats := ← IO.getNumHeartbeats, maxRecDepth := 16000 }
  let (report, _) ← (Meta.MetaM.run' job).toIO ctx { env }
  IO.println report.compress
  if (report.getObjVal? "result").toOption == some (.str "proposal_only") then return 4
  -- Exit 3 means a checked counterexample. Only a positive translation
  -- can return zero. A plain refusal still exits 1.
  if (report.getObjVal? "result").toOption == some (.str "policy_refuted") then return 3
  return if (report.getObjVal? "ok").toOption == some (.bool true) then 0 else 1

private def check (env : Environment) (store : Store) (batch : List Request)
    (pin : Option Selection := none) : IO UInt32 :=
  execute env (proveBatch batch pin store)

private def verify (env : Environment) (args : List String) : IO UInt32 := do
  if let [dir, sha] := args then return ← check env (.verify dir) (← stored dir sha)
  if args.length < 4 || args.length % 2 != 0 then return ← Audit.usage "translation" Cli.usage
  let mut batches := #[]
  for pair in args.toChunks 2 do
    let [dir, sha] := pair | return ← Audit.usage "translation" Cli.usage
    batches := batches.push (System.FilePath.mk dir, ← stored dir sha)
  execute env (verifyTogether batches)

private def overlaps (a b : System.FilePath) : Bool :=
  a.components.isPrefixOf b.components || b.components.isPrefixOf a.components

private def resume (env : Environment) (args : List String) : IO UInt32 := do
  if args.isEmpty || args.length % 4 != 0 then return ← Audit.usage "translation" Cli.usage
  let mut batches := #[]
  let mut paths : Array System.FilePath := #[]
  for group in args.toChunks 4 do
    let [fromDir, sha, proofPin, toDir] := group | return ← Audit.usage "translation" Cli.usage
    let source ← IO.FS.realPath fromDir
    let target : System.FilePath := toDir
    let some file := target.fileName | throw (IO.userError "expected a fresh output directory")
    let parent ← IO.FS.realPath (target.parent.getD ".")
    let dest := parent / file
    if file.isEmpty || file == "." || file == ".." || (← dest.pathExists) ||
        overlaps source dest || paths.any (fun p => overlaps p source || overlaps p dest) then
      throw (IO.userError "expected disjoint drafts and fresh output directories")
    let inputs ← stored source sha
    paths := (paths.push source).push dest
    batches := batches.push (source, proofPin, dest, inputs)
  if let #[(dir, proofPin, out, inputs)] := batches then
    return ← check env (.resume dir proofPin out) inputs
  execute env (resumeTogether batches)

private def diagnose (batch : List Request) : IO UInt32 := do
  if batch.isEmpty then throw (IO.userError "empty translation batch")
  let mut failed := false
  let mut records := #[]
  for r in batch do
    let report ← try
      let i ← Certify.Translation.read r.file r.sha256
      let candidate := do
        if r.violation.isSome then throw "verify the pinned counterexample instead"
        let (i, _) ← SourceFile.select i r.sourceText
        let strategy ← selectProof i false r.hints
        let suspect := i.policy.bind fun p => Violation.find? strategy.input i.creation p.bundle
        if suspect.isNone then discard (strategy.planPolicy i)
        return (i, strategy, suspect)
      match candidate with
      | .error why =>
        failed := true
        pure (i.summary.setObjVal! "blocked" (toJson why))
      | .ok (i, plan, none) => pure (plan.describe (i.summary.setObjVal! "result" (toJson "candidate_not_proved")))
      | .ok (i, plan, some v) =>
        failed := true
        let item := i.summary.setObjVal! "result" (.str "possible_counterexample_not_proved")
        pure (plan.describe (item.setObjVal! "candidate" (toJson v)))
    catch e =>
      failed := true
      pure (Json.mkObj [("request", toJson r.sha256), ("blocked", toJson e.toString)])
    records := records.push report
  IO.println (Json.mkObj [("ok", toJson (!failed)), ("result", toJson "probe_only"),
    ("requests", .arr records)]).compress
  return if failed then 1 else 0

def run : Cli.Runner := fun env args => do
  if let "verify" :: pairs := args then return ← verify env pairs
  if let "resume" :: groups := args then return ← resume env groups
  if let ["propose", dir, file, sha] := args then
    if ← (System.FilePath.mk dir).pathExists then throw (IO.userError "proposal directory already exists")
    return ← execute env (proposeBatch dir (← requests file sha))
  if let ["probe", file, sha] := args then return ← diagnose (← requests file sha)
  let (store, args) ← match args with
    | "record" :: dir :: rest => do
      if ← (System.FilePath.mk dir).pathExists then throw (IO.userError "proof store already exists")
      pure (Store.record dir, rest)
    | _ => pure (Store.memory, args)
  match args with
  | "compile" :: driver :: source :: opts =>
    let (request, selected) ← compileInput driver source opts
    check env store [request] (some selected)
  | "translate" :: driver :: source :: opts =>
    let (request, selected) ← compileInput driver source opts
    check env store [request] (some { selected with returnBytes := false })
  | "compile-creation" :: driver :: source :: words :: opts =>
    let args ← IO.ofExcept (parseWords words)
    let (request, selected) ← compileInput driver source opts (some args)
    check env store [request] (some selected)
  | "check-creation" :: driver :: source :: words :: opts =>
    let args ← IO.ofExcept (parseWords words)
    let (request, selected) ← compileInput driver source opts (some args)
    check env store [request] (some { selected with returnBytes := false })
  | ["check", file, sha] => check env store [{ file, sha256 := sha }]
  | ["batch", file, sha] => check env store (← requests file sha)
  | _ => return ← Audit.usage "translation" Cli.usage

end Certify.Translation
