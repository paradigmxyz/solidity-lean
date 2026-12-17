import Certify.Translation.CutProof
import Certify.Translation.SpecProof
import Certify.Translation.CounterexampleProof
import Certify.Translation.InitialFailureSearch
import Certify.Translation.ProofStore

/-!
# Batch replay with shared dependencies

Form the conjunction of the requested statements and the conjunction of their scope
witnesses. Replay the *union* of the closures in one empty kernel. Shared lemmas are
checked once, not assumed; every leaf theorem and companion is a dependency. No
selection after seeing results: the batch is all-or-nothing.
-/

namespace Certify.Translation
open Lean Meta

structure Selection where
  origin : Origin
  contract : Option String
  options : List String
  /-- A bytecode-returning compilation also requires a uniform, representable
  gas guarantee. A translation-only run checks the same preservation theorem. -/
  returnBytes : Bool := true
  /-- None requests no creation check; some [] requires a no-argument deployment. -/
  creationWords : Option (List Nat) := none
  policySha256 : Option String := none
  adviser : Option Advice.Tool := none

def Selection.validate (pin : Selection) (i : Input) : Except String Unit := do
  unless pin.policySha256 == i.policy.map (·.digest) do
    throw "not the selected policy"
  unless pin.creationWords == i.creation.map (·.words) do
    throw "not the selected creation code mode or constructor arguments"
  unless pin.origin == i.origin do throw "not the selected source or import closure"
  unless pin.contract.all (· == i.contract) do throw "not the selected contract"
  unless i.manifest.compiler.treeClean && i.manifest.compiler.commit.isSome do
    throw "expected a clean compiler build at a recorded revision"
  -- The Rust exporter supplies the entry, any remappings, the options,
  -- then its own output switches. An old export of the same source at
  -- different options is not the compilation the caller requested.
  let (entry, remaps) ← match pin.origin with
    | .single _ =>
      let [src] := i.manifest.sources | throw "expected exactly one source"
      pure (src.path, [])
    | .closure file _ =>
      let mappings := i.manifest.remappings.map fun (ctx, pre, dir) =>
        (if ctx.isEmpty then "" else ctx ++ ":") ++ pre ++ "=" ++ dir
      pure ((file.drop "closure/".length).toString, mappings)
  let prefixArgs := entry :: (remaps ++ pin.options)
  let tail := i.manifest.arguments.drop prefixArgs.length
  unless i.manifest.arguments.take prefixArgs.length == prefixArgs do
    throw "entry or compiler options do not match the requested compilation"
  let "--emit=bin-runtime" :: stages :: facts :: extra := tail
    | throw "expected runtime, stages and facts from the exporter"
  let extra := match extra with
    | opt :: rest => if opt.startsWith "-Zlean-stages-namespace=" then rest else extra
    | [] => []
  unless stages.startsWith "-Zemit-lean-stages=" && facts.startsWith "-Zemit-certify-facts=" &&
      extra == (if pin.creationWords.isSome then ["--emit=bin"] else []) do
    throw "unexpected compiler options after runtime selection"

private def group (ns stmt thm : Name) (roots : List Name) : MetaM Unit := do
  let first :: rest := roots | throwError "empty translation batch"
  let mut type := mkConst (first ++ stmt)
  let mut value := mkConst (first ++ thm)
  for root in rest do
    let next := mkConst (root ++ stmt)
    value := mkApp4 (mkConst ``And.intro) type next value (mkConst (root ++ thm))
    type := mkApp2 (mkConst ``And) type next
  addDecl (.defnDecl
    { name := ns ++ stmt, levelParams := [], type := mkSort .zero, value := type
      hints := .regular (getMaxHeight (← getEnv) type + 1), safety := .safe })
  addDecl (.thmDecl
    { name := ns ++ thm, levelParams := [], type := mkConst (ns ++ stmt), value })

private def progress (msg : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn msg
  err.flush

def CreationInput.summary (x : CreationInput) : Json :=
  Json.mkObj [("init_sha256", toJson (Sha256.hexDigest x.init)), ("init_bytes", toJson x.init.size),
    ("arguments", toJson (x.words.map toString)), ("frame_sha256", toJson (Sha256.hexDigest x.bytes)),
    ("initialization", toJson "per-contract"), ("gas_limit", toJson (10000000 : Nat))]

def Input.summary (i : Input) : Json :=
  let base := Json.mkObj [("request", toJson i.request), ("source", toJson i.source),
    ("source_closure", toJson i.manifest.sourceClosureSha256),
    ("compiler_commit", toJson i.manifest.compiler.commit),
    ("creation", toJson (i.creation.map CreationInput.summary)),
    ("compiler_binary", toJson i.manifest.compiler.binarySha256),
    ("tree_clean", toJson i.manifest.compiler.treeClean),
    ("evm_version", toJson i.manifest.evmVersion),
    ("contract", toJson i.contract), ("runtime", toJson (Sha256.hexDigest i.bytes)),
    ("bytes", toJson i.bytes.size), ("optimization", toJson i.manifest.optimization),
    ("selectors", toJson i.interface.length), ("rows", toJson i.manifest.stages.length)]

  let base := match i.linking with
    | none => base
    | some l =>
      base.setObjVal! "linking" <| Json.mkObj [
        ("template_sha256", toJson i.manifest.bytecode.sha256),
        ("bindings", toJson (l.bindings.map fun (id, name) =>
          Json.mkObj [("id", toJson id), ("name", toJson name)])),
        ("holes", toJson (l.holes.map fun (id, start, bytes) =>
          Json.mkObj [("id", toJson id), ("start", toJson start), ("bytes", toJson bytes)]))]
  match i.policy with
  | some p => base.setObjVal! "policy" p.summary
  | none => base

/-- Discovery chooses how to construct the proof, never what to prove. -/
inductive Strategy where
  | direct (s : Subject)
  | linked (s : Subject) (x : CreationInput) (plan : Link.Plan)
  | cyclic (work : Cyclic.Work)

def Strategy.input : Strategy → Subject
  | .direct s | .linked s .. => s
  | .cyclic w => w.subject

def Strategy.describe (route : Strategy) (record : Json) : Json :=
  match route with
  | .direct s =>
    (record.setObjVal! "route" (toJson "symbolic")).setObjVal! "block_fuel" (toJson s.w.blocks)
  | .linked s .. =>
    (record.setObjVal! "route" (toJson "linked")).setObjVal! "block_fuel" (toJson s.w.blocks)
  | .cyclic w =>
    let cuts := w.pending.map fun job =>
      let (method, qs, source) := match job.recipe with
        | .summary q none => ("summary", q.uniq.length, 0)
        | .summary q (some p) => ("inductive", q.uniq.length, p.ss.eraseDups.length)
        | .paired p => ("paired", p.ss.eraseDups.length, 0)
      Json.mkObj [("selector", toJson job.key.1), ("method", toJson method),
        ("sequents", toJson qs), ("source_sequents", toJson source)]
    (record.setObjVal! "route" (toJson "cut-points")).setObjVal! "cuts" (toJson cuts)

private def selectRuntime (i : Input) (tight : Bool) : Except String Strategy := do
  if let some l := i.linking then
    let some x := i.creation | throw "linked translation needs a deployment"
    return .linked (← linkedSubject i l x tight) x l
  let res := if tight then subject i else (discover i).map fun w =>
    ⟨i.unit, i.contract, i.interface, w, i.bytes, Subject.boundFor w⟩
  match res with
  | .ok s => return .direct s
  | .error why =>
    unless Stages.Cut.mirLoops i.path.first && i.schedule.isSome do throw why
    let w ← (Cyclic.prepare i).mapError fun err => s!"{why}; cut-points: {err}"
    return .cyclic w

def selectProof (i : Input) (tight : Bool) (hints : Option (List Advice.Suggested) := none) :
    Except String Strategy := do
  if i.linking.isSome && (hints.isSome || i.policy.isSome) then
    throw "linked translation does not support external hints or policies"
  let r ← match hints with
    | none => selectRuntime i tight
    | some xs => Strategy.cyclic <$> Advice.prepare i xs
  if let some x := i.creation then
    unless r.input.installCheck x do
      throw "creation: unsupported frame or mismatch in constructor, storage, logs or runtime"
  return r

def Strategy.planPolicy (strategy : Strategy) (i : Input) : Except String (Array Policy.Plan) := do
  let some p := i.policy | return #[]
  let cuts := match strategy with
    | .direct _ | .linked .. => []
    | .cyclic w => w.pending
  discard <| Policy.suggestStart strategy.input i.creation p.bundle
  Policy.plan strategy.input p.bundle cuts

private structure PendingBatch where
  job : Audit.Replay.ReplayJob
  save : System.FilePath → IO Json
  finish : Audit.Replay.ReplayResult → IO Json

private def prepareBatch (batch : List Request) (pin : Option Selection)
    (store : Store) : MetaM PendingBatch :=
    withOptions (Elab.async.set · false) do
  if batch.isEmpty then throwError "empty translation batch"
  if pin.isSome && batch.length != 1 then throwError "expected exactly one compilation"
  if (batch.map (·.sha256)).eraseDups.length != batch.length then throwError "duplicate request"
  let library ← getEnv
  let mut files := #[]
  let mut expected := #[]
  let mut witnesses := []
  let mut manifest := #[]
  let mut records := #[]
  for r in batch do
    let i ← read r.file r.sha256
    -- Also apply the provenance floor when receiving a worker batch.
    -- This does not authenticate a producer: the coordinator pins each
    -- complete prepared request independently before dispatch.
    unless i.manifest.compiler.treeClean && i.manifest.compiler.commit.isSome do
      throwError "expected a clean compiler build at a recorded revision"
    if let some selected := pin then
      IO.ofExcept (selected.validate i)
      if r.hints.isSome then throwError "unexpected proposals in compiler handoff"
    let root := `Translation ++ Name.mkSimple ("r" ++ i.request)
    progress s!"checking {i.contract}: {i.manifest.stages.length} rows, request {i.request}"
    let search ← IO.monoMsNow
    let (i, selected) ← IO.ofExcept (SourceFile.select i r.sourceText)
    let file := selected.map Prod.fst
    let hints ← match pin.bind (·.adviser) with
      | none => pure r.hints
      | some tool =>
        if store.verifying then throwError "verification cannot run a solver"
        some <$> Advice.collect i tool
    let strategy ← IO.ofExcept (selectProof i true hints)
    let s := strategy.input
    if !store.verifying && r.violation.isSome then
      throwError "a counterexample can only be supplied in a pinned proof store"
    -- Search proposes a transaction. No failure or error in the
    -- positive proof path is ever interpreted as a refutation.
    let violation := if store.verifying then r.violation
      else i.policy.bind fun p => Violation.find? s i.creation p.bundle
    if violation.isSome && i.policy.isNone then throwError "refutation without a policy"
    unless store matches .memory do files := files.push ({ r with hints, violation }, i)
    let compile := pin.any (·.returnBytes) && violation.isNone
    if compile && s.bound.isNone then
      throwError "no representable uniform gas bound; use translate to check per-call preservation"
    let cyclic := strategy matches .cyclic _
    let leaf := Binding.fromInput i s.w.fuel s.w.blocks s.w.activation cyclic r.sourceText violation
    -- A verifier reconstructs the literal claim, not the producer's
    -- non-vacuity witnesses, commands or search decisions.
    let jobs ← if store.verifying || violation.isSome then pure #[] else IO.ofExcept (strategy.planPolicy i)
    let start ← IO.monoMsNow
    let annotated := if file.isSome && i.policy.isSome then root ++ `annotated else root
    let runtime := if i.policy.isSome || file.isSome then annotated ++ `runtime else root
    if hints.isSome then
      let .cyclic w := strategy | throwError "unused solver result"
      witnesses := Advice.expected runtime w ++ witnesses
    unless store.verifying do
      let hashes ← signatureTables runtime s i.signatures
      match strategy with
      | .direct x => emit runtime x hashes i.creation
      | .linked x init l => emitLinked runtime x init l hashes
      | .cyclic w => Cyclic.emit runtime i w hashes
      if let some p := i.policy then
        if let some v := violation then
          Violation.emit root runtime hashes s i.creation p.bundle file v
        else
          Policy.emit annotated hashes s i.creation p.bundle jobs
          if let some bytes := file then SourceFile.emit root hashes bytes s i.creation p.bundle
      else if let some (bytes, b) := selected then
        SourceFile.Plain.emit root hashes bytes s i.creation b i.linking
    let elapsed := (← IO.monoMsNow) - start
    expected := expected.push leaf
    let recd := i.summary.setObjVal! "statement" (toJson (Binding.leafDigest leaf))
    let recd := match file with
      | some bytes => recd.setObjVal! "source_reader"
          (.str (if (SourceFile.parse bytes).isSome then "G0" else "G1"))
      | none => recd
    let recd := match violation with
      | none => match i.policy, i.creation with
        | some p, some _ =>
          let inv := p.bundle.spec.invariants
          if inv.isEmpty || !inv.all Policy.stateOnly then recd
          else recd.setObjVal! "tracked_invariants" (toJson inv.length)
        | _, _ => recd
      | some v => recd.setObjVal! "counterexample" (toJson v)
    let recd := recd.setObjVal! "source_fuel" (toJson s.w.fuel)
    let recd := strategy.describe recd
    let recd := match hints with
      | none => recd
      | some xs => recd.setObjVal! "inference" (toJson xs)
    let recd := recd.setObjVal! "gas_bound" (toJson s.bound)
    let recd := recd.setObjVal! "source_constructor_example" (toJson s.w.activation)
    let recd := recd.setObjVal! "explicit_transfers" (toJson s.w.assembly.retained)
    let docs := i.documents.map fun ref =>
      Json.mkObj [("kind", toJson ref.kind), ("path", toJson ref.path), ("sha256", toJson ref.sha256)]
    manifest := manifest.push <| Json.mkObj [
      ("subject", recd), ("final", toJson (root ++ `final).toString),
      ("arguments", toJson i.manifest.arguments), ("documents", .arr docs), ("stages", Binding.rows i)]
    -- Only a uniformly bounded compile or deploy returns bytecode. Replay must finish before any
    -- record is released; the probe and progress lines never carry these bytes.
    let recd := if compile then recd.setObjVal! "runtime_hex" (toJson (Sha256.hex i.bytes))
      else recd
    let recd := recd.setObjVal! "search_ms" (toJson (start - search))
    records := records.push (recd.setObjVal! "kernel_ms" (toJson elapsed))
    unless store.verifying do
      progress s!"checked {i.contract} in {elapsed} ms; not yet replayed"
  let ns := `Translation.Batch
  let leaves := expected.toList
  let roots := leaves.map (·.root)
  unless store.verifying do
    group ns `Statement `final roots
    group ns `Satisfiable `satisfiable roots
  let (plan, data) ← store.plan library (← getEnv) leaves
  -- A proof for a different suggestion can be rejected before an
  -- expensive replay. Preserve the authoritative check in the new kernel.
  if store.verifying then
    IO.ofExcept <| (Advice.check witnesses fun n => plan.closure[n]?).mapError
      fun msg => "submitted invariant: " ++ msg
  progress plan.header
  let job : Audit.Replay.ReplayJob := ⟨plan, fun find => do
    Binding.check plan leaves find
    Advice.check witnesses find⟩
  return ⟨job, fun dir => Store.proposal dir files data, fun replay => do
    let ⟨log, proofs, elapsed⟩ := replay
    let binding := Binding.inventory plan proofs manifest
    let artifact ← store.finish files data binding proofs log
    let bad := leaves.any (·.violation.isSome)
    let result := if bad then "policy_refuted" else "translation_replayed"
    return Json.mkObj [("ok", toJson (!bad)), ("result", toJson result),
      ("lean", toJson Lean.versionString), ("requests", .arr records),
      ("scope", toJson "all non-self 160-bit callers; all storage; selector plus one word per argument"),
      ("replay_ms", toJson elapsed), ("constants", toJson plan.names.size),
      ("proofs", toJson proofs.size), ("replay", toJson log),
      ("binding", binding), ("store", artifact)]⟩

/-- This function cannot issue an acceptance receipt. Its output is a
portable, explicitly unverified worker result, not a kernel checkpoint. -/
def proposeBatch (dir : System.FilePath) (batch : List Request) : MetaM Json := do
  let pending ← prepareBatch batch none (.record dir)
  pending.save dir

def proveBatch (batch : List Request) (pin : Option Selection := none)
    (store : Store := .memory) : MetaM Json := do
  let pending ← prepareBatch batch pin store
  let t ← IO.monoMsNow
  let (status, log, proofs) ← Audit.Replay.runShardChecking pending.job.plan 0 1 pending.job.inspect
  unless status == 0 do throwError "{log}"
  pending.finish ⟨log, proofs, (← IO.monoMsNow) - t⟩

/-- Verify several independently pinned stores in one process. Shared
work is limited to fresh kernel checks of common library dependencies.
An input error in any store prevents a combined verdict. -/
private def finishTogether (batches : Array (Store × List Request)) : MetaM Json := do
  let library ← getEnv
  let pending ← batches.mapM fun (mode, inputs) => prepareBatch inputs none mode
  let replay ← Audit.Replay.runTogether library (pending.map (·.job))
  unless replay.results.size == pending.size do throwError "incomplete group replay"
  let mut reports := #[]
  let mut proofs := 0
  for p in pending, r in replay.results do
    reports := reports.push (← p.finish r)
    proofs := proofs + r.proofs.size
  let bad := reports.any fun j => (j.getObjVal? "result").toOption == some (.str "policy_refuted")
  let result := if bad then "policy_refuted" else "translations_replayed"
  return Json.mkObj [("ok", toJson (!bad)), ("result", toJson result), ("stores", .arr reports),
    ("shared_constants", toJson replay.sharedConstants), ("shared_proofs", toJson replay.sharedProofs),
    ("shared_replay_ms", toJson replay.sharedMs),
    ("proofs_checked", toJson (proofs - (pending.size - 1) * replay.sharedProofs))]

def verifyTogether (batches : Array (System.FilePath × List Request)) : MetaM Json :=
  finishTogether (batches.map fun (dir, inputs) => (.verify dir, inputs))

/-- Assemble a cohort of independently pinned proposals. Only library
declarations that have already been replayed in this call are shared.
Never import a worker's compiled modules or dispatch code from a worker. -/
def resumeTogether
    (batches : Array (System.FilePath × String × System.FilePath × List Request)) : MetaM Json :=
  finishTogether (batches.map fun (fromDir, pin, toDir, inputs) => (.resume fromDir pin toDir, inputs))

end Certify.Translation
