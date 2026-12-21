import Lean
import Certify.Negative.Evm
import Certify.Negative.Mir
import Certify.Negative.Mutants
import Certify.Negative.Worker
import Certify.Data.Stage
import Certify.Stages.Cut.Infer

/-! # `certify negatives`: negative controls driven by documents

`lake exe certify negatives REQUEST [--route stages|any|all] [--jobs N] [--memory MB]
[--memory-any MB] [--only CASE]... [--work DIR] [--cores N] [--gen PREFIX] [--proofs PREFIX]
[--tree SRC_DIR] [--shell DIR]` is the Lean-native harness of the mutant table: it reads a
`certify_request` and the documents it names (its `stage_manifest` and the `stage` documents that
lists), makes each mutant as a typed edit of one document (the stage's program read with its
`FromJson`, changed, written back with its `ToJson`; the bytecode's hex), and runs the parts on it
as the driver does: it writes the case's copy of the documents and a request naming them with
`negative: {id, expected_class}`, elaborates the edited artifact's `#certify stage` module, then
the part that checks it (`#certify run_<stage>`, `#certify assembly`) against that module, and reads
the class of each failure from the part's `lean_report`. A case passes when its run fails with the
class the table names at the table's obligation (`Obligation`: the module, and one of the
theorems the table lists for it, each compared by its full name in the run: `Target`), or checks
for a control. Nothing is written as text but the two
modules a case runs, each its imports and one `#certify` command, as a run's modules are.

The edits are those of the earlier shell drivers, found on the values (`Evm.lean`, `Mir.lean`): a
stage's program is read as a term (`toExpr`), the case changes one instruction or operand of the
term, and the changed term is evaluated back to the program the new document holds. Each run of
the parts reads that document again, so the document is the mutant.

* `--tree SRC_DIR`: for an artifact no part checks yet (the source stage's check of `Stage0`, today
  in the run's `Lowering` module), the run's own module from SRC_DIR, elaborated unchanged against the
  edited artifact's module; its failures are classed by the module's role. On the loop route a
  stage is checked by `#certify run_<stage>` too, which proves it through cut points there.
* `--shell DIR`: the edited modules `negative.sh` compiled (its case directories, `DIR/<case>/olean`)
  are compared with the case's `#certify stage` module: every constant of the shell's module must
  be in the case's module with the same type and value (`expr` in the result).

`certify negatives export SRC_DIR NAME OUT [--contract C]` writes a built run of today's layout
(its exported modules `NAME.gen.C.*`) as those documents: a `stage` document per stage (with the
block labels and function names its module's text marks), the `stage_manifest`, the `schedule`
document when the export has a `Schedule.json`, and a `certify_request`. `certify negatives table`
prints the mutant table. Every document is read into a structure and written from one. -/

namespace Certify.Negative

open Lean Elab Term Meta Certify.Schema Certify.Data

/-! ## The documents -/

instance : Inhabited SolarTV.MIR.Lowered.Module := ⟨⟨[], 0⟩⟩
instance : Inhabited SolarTV.EVM.Program.Program := ⟨⟨[]⟩⟩
instance : Inhabited StageProgram := ⟨.evm default⟩
instance : Inhabited Stage := ⟨{ contract := "", index := 0, pass := "", program := default }⟩

/-- A MIR function's name, which a `stage` document writes beside its term. -/
structure NamedFunction where
  name : String
  deriving FromJson

/-- An EVM IR block's label, which a `stage` document writes beside its term. -/
structure LabeledBlock where
  label : Nat
  deriving FromJson

/-- The functions of a `stage` document's MIR module, as far as their names. -/
structure NamedModule where
  functions : Array NamedFunction
  deriving FromJson

/-- The blocks of a `stage` document's EVM IR program, as far as their labels. -/
structure LabeledProgram where
  blocks : Array LabeledBlock
  deriving FromJson

/-- A `stage` document's program, as far as its names: one of its three kinds. -/
structure NamedProgram where
  mir : Option NamedModule := none
  sched : Option LabeledProgram := none
  evm : Option LabeledProgram := none
  deriving FromJson

/-- A `stage` document's body, as far as its names. -/
structure NamedStage where
  program : NamedProgram
  deriving FromJson

/-- What a `stage` document holds that its Lean term does not: each MIR function's `name`, each
EVM IR block's `label` (the cut-point proofs read the labels). -/
structure StageNames where
  functions : Array String := #[]
  labels : Array Nat := #[]
  deriving Inhabited

/-- The names of a `stage` document's body, decoded once. -/
def StageNames.ofBody (j : Json) : Except String StageNames := do
  let s : NamedStage ← fromJson? j
  let p := s.program
  return { functions := ((p.mir.map (·.functions.map (·.name))).getD #[]),
           labels := (((p.sched.orElse fun _ => p.evm).map (·.blocks.map (·.label))).getD #[]) }

/-- The body of a `stage` document holding `s`, with the function names and block labels `names`
where they are as many as the program's functions or blocks (an edit keeps their number), else
the ones `ToJson` gives. -/
def stageBody (s : Stage) (names : StageNames) : Json := Id.run do
  let base := toJson s
  let program : Option Json := match s.program with
    | .mir m =>
      if names.functions.size != m.functions.length then none else
      some (Json.mkObj [("mir", Json.mkObj [
        ("functions", Json.arr (m.functions.toArray.mapIdx fun i f => Json.mkObj [
          ("name", names.functions[i]!), ("blocks", toJson f.blocks), ("params", toJson f.params),
          ("entryHeap", toJson f.entryHeap)])),
        ("entry", toJson m.entry)])])
    | .sched p | .evm p =>
      if names.labels.size != p.blocks.length then none else
      some (Json.mkObj [(s.program.kind, Json.mkObj [
        ("blocks", Json.arr (p.blocks.toArray.mapIdx fun i b =>
          Json.mkObj [("label", toJson names.labels[i]!), ("instrs", toJson b)]))])])
  let some program := program | return base
  return Json.mkObj [("contract", s.contract), ("index", s.index), ("pass", s.pass), ("program", program)]

/-- A stage document of the request's manifest. -/
structure StageDoc where
  entry : StageEntry
  stage : Stage
  /-- What the document holds besides the Lean term (block labels, function names), which an edited
  copy keeps. -/
  names : StageNames := {}
  deriving Inhabited

/-- A request and the documents the cases edit. -/
structure Docs where
  reqPath : System.FilePath
  dir : System.FilePath
  req : CertifyRequest
  manifestRef : DocumentRef
  manifest : StageManifest
  /-- The manifest's directory, relative to the request's. -/
  mrel : System.FilePath
  stages : Array StageDoc

def readDocs (path : System.FilePath) : IO Docs := do
  let (req, dir) ← readRequest path
  let some mref := req.documents.find? (·.kind == "stage_manifest")
    | throw (IO.userError s!"{path}: the request names no stage_manifest")
  let mj ← readChecked (dir / mref.path) "stage_manifest" mref.sha256
  let manifest ← IO.ofExcept (fromJson? mj : Except String StageManifest)
  let mrel := (System.FilePath.mk mref.path).parent.getD ""
  let mut stages := #[]
  for e in manifest.stages do
    let j ← readChecked (dir / mrel / e.file) "stage" e.sha256
    let s ← IO.ofExcept ((fromJson? j : Except String Stage).mapError (s!"{e.file}: " ++ ·))
    let names ← IO.ofExcept ((StageNames.ofBody j).mapError (s!"{e.file}: " ++ ·))
    stages := stages.push { entry := e, stage := s, names }
  return { reqPath := path, dir, req, manifestRef := mref, manifest, mrel, stages }

/-- The stem of a stage document's file (`Evm5.json` is `Evm5`). -/
def stemOf (file : String) : String := if file.endsWith ".json" then (file.dropEnd 5).toString else file

/-! ## Programs as terms and back -/

unsafe def evalTermUnsafe (α : Type) [Inhabited α] (ty : Name) (e : Expr) : TermElabM α :=
  Meta.evalExpr α (mkConst ty) e (safety := .safe)

/-- The value of a closed term of type `ty`, evaluated in the interpreter. -/
@[implemented_by evalTermUnsafe]
opaque evalTerm (α : Type) [Inhabited α] (ty : Name) (e : Expr) : TermElabM α

def evmType : Name := ``SolarTV.EVM.Program.Program
def mirType : Name := ``SolarTV.MIR.Lowered.Module

/-- A stage program as the term `#certify stage` declares (every `have` of a long list unfolded). -/
def _root_.Certify.Data.StageProgram.term : StageProgram → Expr
  | .mir m => zeta (toExpr m)
  | .sched p | .evm p => zeta (toExpr p)

/-- The stage with the program a term denotes, of the stage's own kind. -/
def withTerm (s : Stage) (e : Expr) : TermElabM Stage := do
  match s.program with
  | .mir _ => return { s with program := .mir (← evalTerm _ mirType e) }
  | .sched _ => return { s with program := .sched (← evalTerm _ evmType e) }
  | .evm _ => return { s with program := .evm (← evalTerm _ evmType e) }

/-! ## Cases -/

/-- What a case changes. -/
inductive Edit where
  /-- The stage document `file` (`Evm5.json`) as this stage. -/
  | stage (file : String) (s : Stage)
  /-- The manifest's bytecode as this hex. -/
  | bytecode (hex : String)
  deriving Inhabited

/-- The module a case checks with: a part on the case's request, or the run's own module. -/
inductive Check where
  | part (part : String) (module : Name) (imports : Array Name)
  | tree (module : Name)
  deriving Inhabited

structure DocCase where
  name : String
  mutant : String
  edit : Edit
  /-- The artifact module the edit changes (`<gen>.Evm5`), elaborated from the case's request. -/
  data : Name
  check : Check
  expect : Expect
  note : String := ""
  /-- What must refuse it, or check for a control (the table's, made the case's stage, its module
  named in full: `obligationOf`). -/
  obligation : Obligation := default
  /-- The obligation in the run: its module and each declaration by its full name (`obligationOf`),
  which `judge` compares exactly. A case without one obliges nothing a run can show. -/
  target : Target := default
  deriving Inhabited

/-- How to run. -/
structure Options where
  request : String
  stages : Bool := true
  any : Bool := false
  jobs : Nat := 4
  memoryMB : Nat := 3000
  memoryAnyMB : Nat := 6000
  only : Array String := #[]
  work : String := ""
  /-- The cores each worker process elaborates with (its LEAN_NUM_THREADS). -/
  cores : Nat := 1
  gen : Option String := none
  proofs : Option String := none
  tree : Option String := none
  shell : Option String := none
  deriving Inhabited

/-- The names of a run's modules. -/
structure Layout where
  gen : Name
  proofs : Name
  root : Name
  /-- The namespace the run's proof parts declare in (`proofNamespaceOf` its name:
  `SolarTV.Milestone.<Name>`), whatever module prefix `--proofs` gives their modules. -/
  proofNs : Name
  /-- The namespace root of the run's other modules: its request's `module`, `Certified.<name>`. -/
  declRoot : Name

/-- The namespace the proof parts of the run NAME declare in, `SolarTV.Milestone.<Name>`: the
parts' `Certify.Stages.proofNamespace` (Certify/Stages/Part.lean), restated so that the harness
does not import the parts' commands and their syntax; `Tests/Negative/QualifiedNames` checks that
the two agree. -/
def proofNamespaceOf (name : String) : Name :=
  .str `SolarTV.Milestone (String.join ((name.splitOn "_").map fun s => s.capitalize))

/-- The layout of the run NAME of CONTRACT, its export and proof modules under GEN and PROOFS when
given. -/
def Layout.ofRun (name contract : String) (gen proofs : Option String := none) : Layout :=
  { gen := (gen.getD s!"{name}.gen.{contract}").toName
    proofs := (proofs.getD s!"{name}.Proofs").toName
    root := name.toName
    proofNs := proofNamespaceOf name
    declRoot := `Certified ++ name.toName }

def Layout.of (o : Options) (d : Docs) : Layout := Layout.ofRun d.req.name d.manifest.contract o.gen o.proofs

/-- The artifact modules of the run: every stage, the bytecode and the manifest. -/
def Layout.dataModules (l : Layout) (d : Docs) : Array Name :=
  d.stages.map (fun s => l.gen ++ (stemOf s.entry.file).toName) ++ #[l.gen ++ `Bytecode, l.gen ++ `Manifest]

/-- The check of a stage: `#certify run_<stage>`. On the straight-line route that is a run equation at
fixed fuel; on the loop route (a stage's program has a cycle) the part proves the stage through cut
points (`Certify.Stages.Cut`, `sym_seg`), since a run equation at a fuel the loop outlasts holds of
programs that differ past it. -/
def runPartCheck (l : Layout) (d : Docs) (_loops _tree : Bool) (stem : String) (defn : String) : Except String Check :=
  .ok (.part s!"run_{defn}" (l.proofs ++ `Runs ++ stem.toName) (#[`Certify.Stages.Part] ++ l.dataModules d))

def evmCases : List (String × (Evm → EvmEdit)) := [
  ("add-sub", evmAddSub), ("sstore-key", evmSstoreKey), ("no-callvalue-check", evmNoCallvalueCheck),
  ("no-overflow-check", evmNoOverflowCheck), ("no-log", evmNoLog), ("no-keccak", evmNoKeccak),
  ("log-topic", evmLogTopic), ("log-offset", evmLogOffset), ("mapping-key", evmMappingKey),
  ("mapping-slot", evmMappingSlot), ("nested-mapping-key", evmNestedMappingKey),
  ("log-swap-topics", evmLogSwapTopics), ("no-storage-check", evmNoStorageCheck),
  ("no-all-ones-branch", evmNoAllOnes), ("mul-add", evmMulAdd), ("no-narrow-check", evmNoNarrowCheck),
  ("call-kind", evmCallKind), ("no-call-check", evmNoCallCheck), ("jump-table", evmJumpTable),
  ("loop-add-sub", (evmLoop · false)), ("loop-exit", (evmLoop · true))]

/-- A stage case from an edit of its program's term. -/
def stageCase (sd : StageDoc) (name mutant : String) (data : Name) (check : Check) (expect : Expect)
    (e : Expr) (note : String) : TermElabM DocCase := do
  return { name, mutant, edit := .stage sd.entry.file (← withTerm sd.stage e), data, check, expect, note }

/-- The cases of the `negative.sh` entries (the stages route). -/
def planStages (l : Layout) (d : Docs) (tree : Bool) : TermElabM (Array (Except String DocCase)) := do
  let mut out := #[]
  let loops := match d.stages.back?.bind (fun s => Evm.decode? s.stage.program.term) with
    | some p => !(onCycle p).isEmpty
    | none => false
  -- The bytecode.
  let codeEnd := d.manifest.bytecode.codeEnd
  let hex := d.manifest.bytecode.hex
  match bytesOfHex hex with
  | .error e => out := out.push (.error s!"bytecode: {e}")
  | .ok bytes =>
    let code := (bytes.toList.take codeEnd).toArray.map (·.toNat)
    let asm : Check := .part "assembly" (l.proofs ++ `Assembly) (#[`Certify.Stages.Part] ++ l.dataModules d)
    let bmod := l.gen ++ `Bytecode
    out := out.push (.ok { name := "bytecode-control", mutant := "bytecode-control", edit := .bytecode hex, data := bmod,
                           check := asm, expect := .pass, note := "the bytecode unchanged" })
    for kind in ["opcode", "lt", "jump-table"] do
      out := out.push <| match bytecodeEdit kind code hex with
        | .error why => .error s!"bytecode-{kind}: {why}"
        | .ok (_, hex', note) =>
          .ok { name := s!"bytecode-{kind}", mutant := s!"bytecode-{kind}", edit := .bytecode hex', data := bmod,
                check := asm, expect := .fail .assemblyCheck, note }
  -- The final EVM IR.
  let some lastS := d.stages.back? | return out.push (.error "no stages")
  let lstem := stemOf lastS.entry.file
  match Evm.decode? lastS.stage.program.term with
  | none => out := out.push (.error s!"{lstem}: not an EVM IR program")
  | some p =>
    let .ok chk := runPartCheck l d loops tree lstem lastS.entry.definition
      | return out.push (.error s!"{lstem}-*: the loop route: the cut-point simulation of a stage has no part yet (pass --tree)")
    let lm := l.gen ++ lstem.toName
    out := out.push (.ok (← stageCase lastS s!"{lstem}-control" "<last>-control" lm chk .pass p.encode "the values re-encoded"))
    for (id, e) in evmCases do
      match ← e p with
      | .error why => out := out.push (.error s!"{lstem}-{id}: {why}")
      | .ok (p', note) => out := out.push (.ok (← stageCase lastS s!"{lstem}-{id}" s!"<last>-{id}" lm chk (.fail .stageCheck) p'.encode note))
  -- The scheduled EVM IR.
  if let some sd := d.stages.find? (·.entry.kind == "sched") then
    let stem := stemOf sd.entry.file
    match Evm.decode? sd.stage.program.term with
    | none => out := out.push (.error "sched: not an EVM IR program")
    | some p =>
      match ← evmAddSub p with
      | .error why => out := out.push (.error s!"sched-add-sub: {why}")
      | .ok (p', note) =>
        if let .ok chk := runPartCheck l d loops tree stem sd.entry.definition then
          out := out.push (.ok (← stageCase sd "sched-add-sub" "sched-add-sub" (l.gen ++ stem.toName) chk (.fail .stageCheck) p'.encode note))
  -- Each lowered MIR pass after the first: what it wrote.
  let mirs := d.stages.filter (·.entry.kind == "mir")
  for k in [1:mirs.size] do
    let si := mirs[k - 1]!
    let s := mirs[k]!
    let st := stemOf s.entry.file
    match Mir.decode? si.stage.program.term, Mir.decode? s.stage.program.term with
    | some mi, some mm =>
      let .ok chk := runPartCheck l d loops tree st s.entry.definition | continue
      let dm := l.gen ++ st.toName
      out := out.push (.ok (← stageCase s s!"{st}-control" "<mir>-control" dm chk .pass mm.encode "the values re-encoded"))
      let ctx := PassCtx.of mi mm si.entry.index s.entry.index si.entry.pass s.entry.pass
      for kind in ["wrote", "cast", "phi", "op"] do
        let suffix := if kind == "wrote" then "wrote" else s!"wrote-{kind}"
        match ← passCase ctx kind with
        | .error why => out := out.push (.error s!"{st}-{suffix}: {why}")
        | .ok (m', note) => out := out.push (.ok (← stageCase s s!"{st}-{suffix}" s!"<mir>-{suffix}" dm chk (.fail .stageCheck) m'.encode note))
    | _, _ => out := out.push (.error s!"{st}: not a lowered MIR module")
  -- The last MIR's multi-word returns, checked by the scheduled stage's run.
  if let (some lm, some sd) := (mirs.back?, d.stages.find? (·.entry.kind == "sched")) then
    if let some mm := Mir.decode? lm.stage.program.term then
      let st := stemOf lm.entry.file
      let .ok chk := runPartCheck l d loops tree (stemOf sd.entry.file) sd.entry.definition | return out
      let dm := l.gen ++ st.toName
      let leaves := mm.fns.foldl (init := #[]) fun acc f => f.blocks.foldl (init := acc) fun acc b =>
        if isCtor b.term "Terminator" "leave" && (match listElems? (args b.term)[0]! with | some xs => decide (xs.size ≥ 2) | none => false) then acc.push b else acc
      if leaves.isEmpty then
        out := out.push (.error s!"{st}-control: no leave of several values")
      else
        out := out.push (.ok (← stageCase lm s!"{st}-control" "<last-mir>-control" dm chk .pass mm.encode "the values re-encoded"))
        let mut m2? : Option Mir := none
        for fi in [0:mm.fns.size] do
          for bi in [0:mm.fns[fi]!.blocks.size] do
            let b := mm.fns[fi]!.blocks[bi]!
            if m2?.isNone && isCtor b.term "Terminator" "leave" then
              let lv := (args b.term)[0]!
              if let (some xs, some ty) := (listElems? lv, listType? lv) then
                if xs.size ≥ 2 then
                  m2? := some (mm.modifyBlock fi bi fun b => { b with term := setArg b.term 0 (mkListOf ty xs.reverse) })
        if let some m2 := m2? then
          out := out.push (.ok (← stageCase lm s!"{st}-swap-results" "<last-mir>-swap-results" dm chk (.fail .stageCheck) m2.encode "the first leave of several values reversed"))
        let mut m3? : Option Mir := none
        for fi in [0:mm.fns.size] do
          for bi in [0:mm.fns[fi]!.blocks.size] do
            let b := mm.fns[fi]!.blocks[bi]!
            for ii in [0:b.insts.size] do
              let e := b.insts[ii]!
              if m3?.isNone && isCtor e "Inst" "call" && (args e).size ≥ 4 then
                let lst := (args e)[3]!
                if let (some xs, some ty) := (listElems? lst, listType? lst) then
                  if let some j := xs.findIdx? (fun x => head? x == some "some") then
                    let sx := xs[j]!
                    let none := mkApp (.const ``Option.none sx.getAppFn.constLevels!) (args sx)[0]!
                    let e' := setArg e 3 (mkListOf ty (xs.set! j none))
                    m3? := some (mm.modifyBlock fi bi fun b => { b with insts := b.insts.set! ii e' })
        match m3? with
        | some m3 => out := out.push (.ok (← stageCase lm s!"{st}-unbound-result" "<last-mir>-unbound-result" dm chk (.fail .stageCheck) m3.encode "the first further result a call binds as none"))
        | none => out := out.push (.error s!"{st}-unbound-result: no call binding a further result")
  return out

/-- The `negative_any.sh` entries a document drives: the source stage's check of `Stage0` (the run's
`Lowering` module, from `--tree`). The others edit what no document of these runs holds: the
checker with contexts' certificate (`asm_cert` of the route `contexts`, which these requests do not
name), the every-caller bound `gas_le` (computed by `#certify any_caller` from that certificate),
the published statement (the `statement` document), and the pattern controls' appended command. -/
def planAny (l : Layout) (d : Docs) (tree : Bool) : TermElabM (Array (Except String DocCase)) := do
  let mut out := #[]
  let notDocs := ["CtxGas-reads", "control-CtxGas-actual", "CtxGas-cost-b<b>", "CtxGas-cost-zero",
    "control-CtxGas-pattern", "AnyCaller-gas-below", "control-Lowering-pattern", "Statement-any-gas-below",
    "Statement-any-no-ctx-ok", "control-AnyCaller", "control-Final"]
  for id in notDocs do
    out := out.push (.error s!"{id}: no document of the request holds what it edits")
  unless tree do return out.push (.error "Stage0-*: the source stage's check is the run's Lowering module (pass --tree)")
  let some s0 := d.stages.find? (fun s => s.entry.kind == "mir" && s.entry.index == 0)
    | return out.push (.error "Stage0-*: no first lowered MIR")
  let some mm := Mir.decode? s0.stage.program.term | return out.push (.error "stage0: not a lowered MIR module")
  let chk : Check := .tree (l.root ++ `Lowering)
  let dm := l.gen ++ (stemOf s0.entry.file).toName
  out := out.push (.ok (← stageCase s0 "control-Lowering" "control-Lowering" dm chk .pass mm.encode "the values re-encoded"))
  let mut branch? : Option Mir := none
  let mut caller? : Option Mir := none
  for fi in [0:mm.fns.size] do
    for bi in [0:mm.fns[fi]!.blocks.size] do
      let b := mm.fns[fi]!.blocks[bi]!
      for ii in [0:b.insts.size] do
        let e := b.insts[ii]!
        let isCv := isCtor e "Inst" "effect" && head? (args e)[1]! == some "callvalue" &&
          head? (args e)[0]! == some "some" && (listElems? (args e)[2]!).any (·.isEmpty)
        if isCv && caller?.isNone then
          caller? := some (mm.modifyBlock fi bi fun b => { b with insts := b.insts.set! ii (setArg e 1 (renameHead (args e)[1]! "caller")) })
        if isCv && branch?.isNone && ii + 2 == b.insts.size then
          let v := (args (args e)[0]!)[1]!
          let ne := b.insts[ii + 1]!
          if isCtor ne "Inst" "ne" && (args (args ne)[1]!)[0]? == some v && head? (args ne)[1]! == some "value" &&
              head? (args ne)[2]! == some "const" && natLit? (args (args ne)[2]!)[0]! == some 0 &&
              isCtor b.term "Terminator" "branch" && head? (args b.term)[0]! == some "value" &&
              natLit? (args (args b.term)[0]!)[0]! == natLit? (args ne)[0]! then
            let t := b.term
            branch? := some (mm.modifyBlock fi bi fun b => { b with term := setArg (setArg t 1 (args t)[2]!) 2 (args t)[1]! })
  for (nm, r?) in [("Stage0-value-branch", branch?), ("Stage0-callvalue-as-caller", caller?)] do
    match r? with
    | some r => out := out.push (.ok (← stageCase s0 nm nm dm chk (.fail .sourceStageCheck) r.encode ""))
    | none => out := out.push (.error s!"{nm}: no such code in stage0")
  return out

/-! ## Obligations -/

/-- The obligation with its placeholders made the case's stage: in the module the stage document's
stem (`Proofs.Runs.Evm5`), in the theorem its definition (`evm5_run`, as `#certify run_evm5` names
it). -/
def Obligation.instantiate (o : Obligation) (stem defn : String) : Obligation :=
  let sub (by_ : String) (s : String) : String :=
    obligationPlaceholders.foldl (fun s p => s.replace p by_) s
  { module := sub stem o.module, theorems := o.theorems.map (sub defn) }

/-- The full name of a module of the run the table names relative to its root: `Proofs.*` under the
run's proofs prefix, anything else under its root. -/
def Layout.moduleOf (l : Layout) (rel : String) : String :=
  if rel.startsWith "Proofs." then s!"{l.proofs}.{(rel.drop 7).toString}" else s!"{l.root}.{rel}"

/-- The namespace a part declares the theorems of a module of the run in (the module named relative
to the run's root, as the table names it): the run proofs' for `Proofs.*` (`Certify.Stages.Part`'s
`proofNamespace`), the module's own name for `SpecConnect` (`Certify.Shape.Common.readRun`'s `sc`,
`<name>.SpecConnect`), else the request's module and the module (`Certified.<name>.Lowering`, as
`#certify lowering` declares `check_sym_stage0`; `Final`, `AnyCaller`, `CtxGas` alike). -/
def Layout.namespaceOf (l : Layout) (rel : String) : Name :=
  if rel.startsWith "Proofs." then l.proofNs
  else if rel == "SpecConnect" then l.root ++ `SpecConnect
  else l.declRoot ++ rel.toName

/-- An obligation of the table, made a stage (`Obligation.instantiate`), in the run: its module in
full, and each of its theorems (a last component) in its module's namespace. -/
def Layout.targetOf (l : Layout) (o : Obligation) : Target :=
  { module := (l.moduleOf o.module).toName, declarations := o.theorems.map (Name.mkStr (l.namespaceOf o.module)) }

/-- A case's obligation: the table's for its mutant, made the case's stage, with the module's full
name, and its target in the run (`Layout.targetOf`). -/
def obligationOf (l : Layout) (d : Docs) (c : DocCase) : Except String (Obligation × Target) := do
  let some m := table.find? (·.id == c.mutant) | throw s!"{c.name}: the mutant {c.mutant} is not in the table"
  let (stem, defn) := match c.edit with
    | .stage file _ =>
      (stemOf file, ((d.stages.find? (·.entry.file == file)).map (·.entry.definition)).getD (stemOf file))
    | .bytecode _ => ("", "")
  let o := m.obligation.instantiate stem defn
  return ({ o with module := l.moduleOf o.module }, l.targetOf o)

/-! ## Running a case -/

/-- One theorem of a part's `lean_report`, as a case reads it. -/
structure ReportTheorem where
  name : String
  status : String
  «class» : Option String := none
  deriving FromJson, ToJson, Inhabited

/-- The probes of a part's `lean_report` a case reads: its negative probe, and the documents
the part read (the request first, with the SHA-256 of its bytes), which bind the report to the
attempt that wrote it. -/
structure ReportProbes where
  negative : Option NegativeProbe := none
  documents : Array DocumentRef := #[]
  deriving FromJson

/-- A part's `lean_report` body, as a case reads it. -/
structure ReportView where
  module : String
  theorems : Array ReportTheorem
  probes : ReportProbes
  deriving FromJson

/-- The failures of a report, each at the report's module and its theorem (`none` for the module
itself), with its class. -/
def ReportView.failed (r : ReportView) : Array NegativeFailure :=
  r.theorems.filterMap fun t =>
    if t.status == "checked" then none else
    t.«class».bind fun c => (Class.ofName? c).map fun k =>
      { module := r.module, «theorem» := if t.name == r.module then none else some t.name, «class» := k }

/-- Whether a failure counts at a target: in its module, and at exactly one of its declarations (by
full name) when it names any; a target that names none (a module-level row) counts any failure of
the module. A failure of the module itself, or of another declaration (one with the same last
component in another namespace among them), never counts at a target that names declarations. -/
def _root_.Certify.NegativeFailure.meets (f : NegativeFailure) (t : Target) : Bool :=
  nameOf? f.module == some t.module && (t.declarations.isEmpty || match f.«theorem».bind nameOf? with
    | some n => t.declarations.contains n
    | none => false)

/-- One elaboration of a case, as its result records it. -/
structure Attempt where
  step : String
  module : String
  ok : Bool
  errors : Nat
  first_error : String
  ms : Nat
  peak_kb : Nat
  deriving ToJson

structure Result where
  caseName : String
  mutant : String
  route : String
  expect : Expect
  obligation : Obligation := default
  target : Target := default
  verdict : String
  reason : String := ""
  note : String := ""
  data : String := ""
  check : String := ""
  classes : Array String := #[]
  /-- The run's failures, each at its module and theorem. -/
  failed : Array NegativeFailure := #[]
  theorems : Array ReportTheorem := #[]
  negative : Option NegativeProbe := none
  expr : Json := .null
  attempts : Array Attempt := #[]
  ms : Nat := 0

instance : Inhabited Result := ⟨{ caseName := "", mutant := "", route := "", expect := .pass, verdict := "fail" }⟩

instance : ToJson Result where
  toJson r := Json.mkObj [("case", r.caseName), ("mutant", r.mutant), ("route", r.route), ("expect", toJson r.expect),
    ("obligation", toJson r.obligation), ("target", toJson r.target), ("verdict", r.verdict), ("reason", r.reason), ("note", r.note),
    ("data", r.data), ("check", r.check), ("classes", toJson r.classes), ("failed", toJson r.failed),
    ("theorems", toJson r.theorems), ("negative", toJson r.negative), ("expr", r.expr),
    ("attempts", toJson r.attempts), ("ms", r.ms)]

def workerFail (text : String) : Worker.Outcome :=
  { ok := false, errors := #[{ line := 0, column := 0, text, tag := "worker" }], ms := 0, peakKB := 0 }

def runJob (cores : Nat) (dir : System.FilePath) (tag : String) (job : Worker.Job) : IO Worker.Outcome := do
  let jf := dir / s!"{tag}.job.json"
  let of := dir / s!"{tag}.out.json"
  IO.FS.writeFile jf (toJson job).compress
  if ← of.pathExists then IO.FS.removeFile of
  let out ← IO.Process.output { cmd := (← IO.appPath).toString, args := #["negative-worker", jf.toString, of.toString], env := #[("LEAN_NUM_THREADS", some (toString cores))] }
  if ← of.pathExists then
    match Json.parse (← IO.FS.readFile of) >>= fromJson? with
    | .ok o => return o
    | .error e => return workerFail s!"worker output: {e}"
  else
    return workerFail s!"worker exited {out.exitCode} without a result (out of memory?): {String.ofList (out.stderr.toList.drop (out.stderr.length - 2000))}"

def attemptOf (tag : String) (j : Worker.Job) (o : Worker.Outcome) : Attempt :=
  { step := tag, module := j.module, ok := o.ok, errors := o.errors.size,
    first_error := ((o.errors[0]?.map (·.text.take 400 |>.toString)).getD ""), ms := o.ms, peak_kb := o.peakKB }

/-- The module file of an olean of module `m` under `root`. -/
def oleanOf (root : System.FilePath) (m : Name) : System.FilePath :=
  (m.components.foldl (fun p c => p / toString c) root).addExtension "olean"

/-- Copies a file, creating its directory. -/
def copyFile (src dst : System.FilePath) : IO Unit := do
  if let some p := dst.parent then IO.FS.createDirAll p
  IO.FS.writeBinFile dst (← IO.FS.readBinFile src)

def writeDoc (path : System.FilePath) (kind : String) (body : Json) : IO String := do
  if let some p := path.parent then IO.FS.createDirAll p
  writeDocument path kind body
  return Sha256.hexDigest (← IO.FS.readBinFile path)

/-- One slot of a built tree's `Schedule.json` as the schema writes it: `"junk"`, `"ret"`, and
`{"value": n}` for the exporter's `"v<n>"`; a slot already written as the schema writes it is
kept. -/
def treeSlot : Json → Except String Json
  | .str "junk" => pure "junk"
  | .str "ret" => pure "ret"
  | .str s =>
    let d := (s.drop 1).toString
    if s.startsWith "v" && !d.isEmpty && d.all Char.isDigit then pure (Json.mkObj [("value", d.toNat!)])
    else throw s!"unknown slot {s.quote}"
  | x => pure x

/-- A block of a built tree's `Schedule.json` (the schema's `ScheduledBlock`, its slots as the
exporter writes them). -/
structure TreeBlock where
  block : Nat
  start : Option (Nat × Nat)
  layout : Array Json
  floating : Bool
  continues : Option Nat
  deriving FromJson, ToJson

/-- A call of a built tree's `Schedule.json` (the schema's `ScheduledCall`). -/
structure TreeCall where
  block : Nat
  «return» : Option Nat
  below : Array Json
  deriving FromJson, ToJson

/-- A function of a built tree's `Schedule.json` (the schema's `ScheduledFunction`): an older
exporter leaves out `calls` when it recorded none. -/
structure TreeFunction where
  function : Nat
  entry : Option Nat
  returns : Bool
  rebuilt : Bool
  unsupported : Option String
  blocks : Array TreeBlock
  calls : Option (Array TreeCall) := none
  deriving FromJson, ToJson

/-- A built tree's `Schedule.json`: the schedule map without its contract. -/
structure TreeSchedule where
  functions : Array TreeFunction
  deriving FromJson

/-- The `schedule` document's body from a built tree's `Schedule.json` (the Lean-text exporter's
schedule map), decoded once: the contract added, each slot as the schema writes it (`treeSlot`),
and a function's `calls` `[]` where the exporter left it out. Nothing else is filled in: a field the
schema requires that the tree's map lacks is a decoding error. -/
def scheduleOfTree (contract : String) (j : Json) : Except String Json := do
  let t : TreeSchedule ← fromJson? j
  let fs ← t.functions.mapM fun f => do
    let blocks ← f.blocks.mapM fun b => return { b with layout := ← b.layout.mapM treeSlot }
    let calls ← (f.calls.getD #[]).mapM fun c => return { c with below := ← c.below.mapM treeSlot }
    return toJson { f with blocks, calls := some calls }
  return Json.mkObj [("contract", contract), ("functions", .arr fs)]

/-- Writes the case's documents and request under `dir`: a copy of every document the request
names, the manifest and its stage documents, with the case's edit, and a request naming them with
the case's `negative`. Returns the request's path. -/
def writeCase (d : Docs) (c : DocCase) (dir : System.FilePath) : IO System.FilePath := do
  for r in d.req.documents do
    if r.kind != "stage_manifest" then copyFile (d.dir / r.path) (dir / r.path)
  let mut entries := #[]
  let mut stageShas : Array (String × String) := #[]
  for sd in d.stages do
    let path := dir / d.mrel / sd.entry.file
    match c.edit with
    | .stage file s =>
      if file == sd.entry.file then
        let sha ← writeDoc path "stage" (stageBody s sd.names)
        entries := entries.push { sd.entry with sha256 := sha }
        stageShas := stageShas.push (file, sha)
        continue
    | _ => pure ()
    copyFile (d.dir / d.mrel / sd.entry.file) path
    entries := entries.push sd.entry
  let mut manifest := { d.manifest with stages := entries.toList }
  if let .bytecode hex := c.edit then
    let bytes ← IO.ofExcept (bytesOfHex hex)
    manifest := { manifest with bytecode := { manifest.bytecode with hex, sha256 := Sha256.hexDigest bytes } }
  let msha ← writeDoc (dir / d.manifestRef.path) "stage_manifest" (toJson manifest)
  let documents := d.req.documents.map fun r =>
    let file := (System.FilePath.mk r.path).fileName.getD ""
    let sha := if r.kind == "stage_manifest" then msha
      else (stageShas.find? (·.1 == file) |>.map (·.2)).getD r.sha256
    { r with sha256 := sha }
  let negative : Option Negative := match c.expect with
    | .fail k => some { id := c.mutant, expectedClass := k.name }
    | _ => none
  -- The request's own limits: a case never runs with a larger budget than the run it edits.
  let req : CertifyRequest :=
    { d.req with documents := documents, negative := negative, report := "report.json" }
  let rp := dir / "certify_request.json"
  writeDocument rp "certify_request" (toJson req)
  return rp

/-- The text of a module of a run: its imports and one command. -/
def moduleText (imports : Array Name) (cmds : Array String) : String :=
  String.join (imports.toList.map (s!"import {·}\n")) ++ "\n" ++ String.join (cmds.toList.map (· ++ "\n"))

/-- A part's `lean_report` at `path`, decoded, or `none` when the part wrote none. -/
def readReportView (path : System.FilePath) : IO (Option ReportView) := do
  unless ← path.pathExists do return none
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let body ← IO.ofExcept (openEnvelope "lean_report" j)
  return some (← IO.ofExcept ((fromJson? body : Except String ReportView).mapError (s!"{path}: " ++ ·)))

/-- A case's report as an attempt left it. -/
inductive CaseReport where
  /-- The attempt wrote none. -/
  | absent
  /-- The report of this attempt. -/
  | bound (v : ReportView)
  /-- A report that is not this attempt's, or does not decode. -/
  | unbound (why : String)
  deriving Inhabited

def CaseReport.view? : CaseReport → Option ReportView
  | .bound v => some v
  | _ => none

/-- The report at PATH of the module MODULE that ran on the request at REQUEST (whose SHA-256 is
REQUEST_SHA): bound when it is MODULE's and the part read exactly that request, unbound when it is
another's, names another request or other bytes of it, or does not decode. -/
def readCaseReport (path : System.FilePath) (module request requestSha : String) : IO CaseReport := do
  unless ← path.pathExists do return .absent
  let text ← IO.FS.readFile path
  match Json.parse text >>= openEnvelope "lean_report" >>= fun b => (fromJson? b : Except String ReportView) with
  | .error e => return .unbound s!"{path} does not decode: {e}"
  | .ok v =>
    unless v.module == module do
      return .unbound s!"{path} is the report of {v.module}, not of {module}"
    unless v.probes.documents.any fun d =>
        d.kind == "certify_request" && d.path == request && d.sha256 == requestSha do
      return .unbound s!"{path} was not written for this attempt's request {request} (SHA-256 {requestSha})"
    return .bound v

/-- The case's directory, made ready for an attempt: emptied, so no report or module of an earlier
attempt is there to be read as this one's. -/
def prepareCase (dir : System.FilePath) : IO Unit := do
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll (dir / "src")

/-- The classes of a report's failures, first failure first, each once. -/
def ReportView.classes (r : ReportView) : Array String :=
  r.failed.foldl (init := #[]) fun acc f => if acc.contains f.«class».name then acc else acc.push f.«class».name

/-- Compares the constants of the shell's edited module with the case's `#certify stage` module. -/
def compareShell (shell ours : System.FilePath) : IO Json := do
  unless ← shell.pathExists do return Json.mkObj [("status", "no shell module"), ("path", toString shell)]
  let (sd, _) ← readModuleData shell
  let (od, _) ← readModuleData ours
  let mut equal := #[]
  let mut differ := #[]
  let mut missing := #[]
  for c in sd.constants do
    match od.constants.find? (·.name == c.name) with
    | none => missing := missing.push (toString c.name)
    | some o =>
      if o.type == c.type && o.value? == c.value? then equal := equal.push (toString c.name)
      else differ := differ.push (toString c.name)
  return Json.mkObj [("status", if differ.isEmpty && missing.isEmpty then "equal" else "differ"),
    ("equal", toJson equal), ("differ", toJson differ), ("missing", toJson missing)]

/-- The failures of the worker's errors, each at its module and the declaration of its command
(`none` outside a declaration). -/
def workerFailed (w : Worker.Outcome) : Array NegativeFailure :=
  w.errors.map fun f =>
    { module := f.module, «theorem» := if f.decl.isEmpty then none else some f.decl, «class» := f.cls }

/-- A case's verdict from its check's elaboration and report. -/
structure Judgement where
  verdict : String
  reason : String
  failed : Array NegativeFailure
  classes : Array String

/-- The verdict of the case C whose check's worker ended with R and left the report REP. Only this
attempt's report is credited (a report that is not, `CaseReport.unbound`, fails the case). A part's
failures are those its report classes and what stopped the process (memory, time, a missing
module); a part that wrote no report is credited with nothing else, so a process that stopped is
never the semantic refusal a mutant needs. A module no part ran (the run's own, from `--tree`) is
classed from the worker's errors by its role. A run that only a resource or the harness stopped
(a timeout, the recursion depth, memory, a killed or missing process, a missing module) refuses
nothing: neither a mutant nor a pattern control is credited with it. A control that passes must
show it: its obligation lists the theorems it checks (an obligation that lists none shows
nothing), and one of them is checked in the obligation's module, by the part's report of it, or,
for a module no part ran, among the theorems the module declares (`Worker.Outcome.theorems`). An
unrelated theorem checked is not the control's. Every module and declaration is compared by its
full name with the case's `target` (`obligationOf`), never by its last component: a theorem of
the same last component in another namespace is another theorem. -/
def judge (c : DocCase) (r : Worker.Outcome) (rep : CaseReport) : Judgement := Id.run do
  let classesOf (fs : Array NegativeFailure) : Array String :=
    fs.foldl (init := #[]) fun acc f => if acc.contains f.«class».name then acc else acc.push f.«class».name
  let resource (f : NegativeFailure) : Bool := !f.«class».isCheck && f.«class» != .unclassified
  if let .unbound why := rep then
    let failed := (workerFailed r).filter resource
    return { verdict := "fail", reason := s!"no report of this attempt to credit: {why}", failed,
             classes := classesOf failed }
  let rep := rep.view?
  let fromWorker := (workerFailed r).filter fun f => match c.check with
    | .tree _ => true
    | .part .. => resource f
  let failed := ((rep.map (·.failed)).getD #[]) ++ fromWorker
  let cls := classesOf failed
  -- Whether anything but a resource or the harness stopped the run: a check's refusal, or an
  -- error the classes do not name.
  let decided := failed.any (!resource ·)
  let theorems := (rep.map (·.theorems)).getD #[]
  let checked := r.ok && !theorems.any (·.status != "checked")
  let tg := c.target
  -- Whether a declaration is one the target names: by its full name, exactly.
  let named (n : String) : Bool := (nameOf? n).any tg.declarations.contains
  let covered := match c.check with
    | .tree _ => true
    | .part .. => theorems.any fun t => t.status == "checked" && (tg.declarations.isEmpty || named t.name)
  -- What a control shows it checked: one of the declarations its target names, in the target's
  -- module.
  let checkModule := match c.check with | .part _ m _ | .tree m => m
  let shown := !tg.declarations.isEmpty && checkModule == tg.module && match c.check, rep with
    | .tree _, _ => r.theorems.any named
    | .part .., some v => nameOf? v.module == some tg.module && theorems.any fun t => t.status == "checked" && named t.name
    | .part .., none => false
  let noReport := match c.check, rep with
    | .part .., none => true
    | _, _ => false
  let at_ : String := if tg.declarations.isEmpty then toString tg.module
    else s!"{tg.module} ({", ".intercalate (tg.declarations.toList.map toString)})"
  let (verdict, reason) := match c.expect with
    | .pass =>
      if tg.declarations.isEmpty then ("fail", s!"the control's obligation at {tg.module} lists no theorem, so it shows nothing checked")
      else if checked && shown then ("ok", "checks")
      else if checked && noReport then ("fail", "the control's part wrote no report")
      else if checked then
        match c.check with
        | .tree _ => ("fail", s!"the control's module declares no theorem of {at_}")
        | .part .. => ("fail", s!"the control's report checks no theorem at {at_}")
      else ("fail", "the control does not check")
    | .fail k =>
      if checked && covered then ("fail", "the mutant checks")
      else if failed.any (fun f => f.«class» == k && f.meets tg) then ("ok", s!"refused: {k.name} at {at_}")
      else if !failed.isEmpty && !decided then
        ("fail", s!"only a resource or the harness stopped it ({", ".intercalate cls.toList}), not a refusal with {k.name}")
      else if noReport then ("fail", s!"the part wrote no report, so nothing refused it with {k.name}")
      else if cls.contains k.name then ("fail", s!"refused with {k.name}, but not at {at_}")
      else ("fail", s!"refused without {k.name}")
    | .failWithout k =>
      if checked && covered then ("fail", "the pattern control checks")
      else if noReport then ("fail", "the pattern control's part wrote no report")
      else if cls.contains k.name then ("fail", s!"an unrelated edit has {k.name}")
      else if !decided then
        ("fail", s!"nothing but a resource or the harness stopped the pattern control ({", ".intercalate cls.toList})")
      else ("ok", "refused without the class")
  return { verdict, reason, failed, classes := cls }

def runCase (o : Options) (d : Docs) (_l : Layout) (route : String) (dir : System.FilePath) (c : DocCase) : IO Result := do
  let t0 ← IO.monoMsNow
  prepareCase dir
  let checkName := match c.check with | .part _ m _ | .tree m => m
  let base : Result := { caseName := c.name, mutant := c.mutant, route, expect := c.expect, obligation := c.obligation,
                         target := c.target,
                         verdict := "fail", note := c.note, data := toString c.data, check := toString checkName }
  let mem := if route == "any" then o.memoryAnyMB else o.memoryMB
  let mut attempts := #[]
  let rp ← writeCase d c dir
  let abs ← IO.FS.realPath rp
  let reqSha := Sha256.hexDigest (← IO.FS.readBinFile rp)
  -- The edited artifact's module, from the case's request.
  let dataFile := dir / "src" / "Data.lean"
  IO.FS.writeFile dataFile (moduleText #[`Certify.Data.Stage] #[s!"#certify stage {repr abs.toString}"])
  let olean := oleanOf (dir / "shadow") c.data
  let job : Worker.Job := { file := dataFile.toString, module := toString c.data, writeOlean := some olean.toString, memoryMB := mem }
  let a ← runJob o.cores dir "data" job
  attempts := attempts.push (attemptOf "data" job a)
  let expr ← match o.shell with
    | some sdir => if a.ok then compareShell (oleanOf (System.FilePath.mk sdir / c.name / "olean") c.data) olean else pure .null
    | none => pure .null
  if !a.ok then
    let rep := (← readCaseReport (dir / s!"{c.data}.report.json") (toString c.data) abs.toString reqSha).view?
    let why := s!"the edited {c.data} does not check"
    return { base with reason := why, classes := (rep.map (·.classes)).getD #[], failed := (rep.map (·.failed)).getD #[],
                       theorems := (rep.map (·.theorems)).getD #[], expr, attempts, ms := (← IO.monoMsNow) - t0 }
  let shadow := #[(toString c.data, olean.toString)]
  -- The check, within the request's limits: a timeout or recursion depth is the run's class, never
  -- a reason to run it again with a larger budget.
  let job : Worker.Job ← match c.check with
    | .part part m imports =>
      let f := dir / "src" / "Check.lean"
      IO.FS.writeFile f (moduleText imports #[s!"#certify {part} {repr abs.toString}"])
      pure { file := f.toString, module := toString m, shadow, memoryMB := mem }
    | .tree m =>
      let some t := o.tree | throw (IO.userError "--tree is needed for this case")
      let f := (m.components.foldl (fun p c => p / toString c) (System.FilePath.mk t)).addExtension "lean"
      pure { file := f.toString, module := toString m, shadow, memoryMB := mem }
  let r ← runJob o.cores dir "check" job
  attempts := attempts.push (attemptOf "check" job r)
  let rep ← readCaseReport (dir / s!"{checkName}.report.json") (toString checkName) abs.toString reqSha
  let j := judge c r rep
  let rep := rep.view?
  return { base with verdict := j.verdict, reason := j.reason, classes := j.classes, failed := j.failed,
                     theorems := (rep.map (·.theorems)).getD #[], negative := rep.bind (·.probes.negative),
                     expr, attempts, ms := (← IO.monoMsNow) - t0 }

/-- `f` on each item, at most `n` at a time. -/
def parallel [Inhabited α] [Inhabited β] (n : Nat) (xs : Array α) (f : α → IO β) : IO (Array β) := do
  let next ← IO.mkRef 0
  let results ← IO.mkRef (Array.replicate xs.size (default : β))
  let worker : IO Unit := do
    repeat
      let i ← next.modifyGet fun i => (i, i + 1)
      if i ≥ xs.size then break
      let r ← f xs[i]!
      results.modify (·.set! i r)
  let tasks ← (List.range (max n 1)).mapM fun _ => IO.asTask worker
  for t in tasks do
    match t.get with
    | .ok _ => pure ()
    | .error e => throw e
  results.get

/-- Runs `x` (the planning of the cases: the edits of the programs' terms) in `env`, within the
request's heartbeats (`heartbeats`, in thousands, as `maxHeartbeats` counts them). The planning
elaborates no module, so no module budget applies to it; each case's parts run within their own
modules' budgets (`partBudget`), from the request's `lean.budgets`, which the case's request keeps
(`writeCase`). -/
def runTerm (env : Environment) (heartbeats : Nat) (x : TermElabM α) : IO α := do
  let ctx : Core.Context := { fileName := "<negatives>", fileMap := default, maxHeartbeats := heartbeats * 1000 }
  let (a, _) ← (x.run' {} |>.run' {}).toIO ctx { env }
  return a

def usageText : String :=
  "REQUEST [--route stages|any|all] [--jobs N] [--memory MB] [--memory-any MB] [--only CASE]... [--work DIR] [--cores N] [--gen PREFIX] [--proofs PREFIX] [--tree SRC_DIR] [--shell DIR] | export SRC_DIR NAME OUT [--contract C] | table"

/-- A case the run could not make, and why. -/
structure Skip where
  route : String
  why : String
  deriving ToJson

def parseArgs (args : List String) : Except String Options := do
  match args with
  | request :: rest =>
    let mut o : Options := { request }
    let mut rest := rest
    let nat (flag v : String) : Except String Nat :=
      match v.toNat? with
      | some n => pure n
      | none => throw s!"{flag} takes a number, not {v.quote}"
    while !rest.isEmpty do
      match rest with
      | "--route" :: v :: r =>
        unless ["stages", "any", "all"].contains v do
          throw s!"unknown route {v.quote}: the routes are stages, any and all"
        o := { o with stages := v == "stages" || v == "all", any := v == "any" || v == "all" }; rest := r
      | "--jobs" :: v :: r => o := { o with jobs := ← nat "--jobs" v }; rest := r
      | "--memory" :: v :: r => o := { o with memoryMB := ← nat "--memory" v }; rest := r
      | "--memory-any" :: v :: r => o := { o with memoryAnyMB := ← nat "--memory-any" v }; rest := r
      | "--only" :: v :: r => o := { o with only := o.only.push v }; rest := r
      | "--work" :: v :: r => o := { o with work := v }; rest := r
      | "--cores" :: v :: r => o := { o with cores := ← nat "--cores" v }; rest := r
      | "--gen" :: v :: r => o := { o with gen := some v }; rest := r
      | "--proofs" :: v :: r => o := { o with proofs := some v }; rest := r
      | "--tree" :: v :: r => o := { o with tree := some v }; rest := r
      | "--shell" :: v :: r => o := { o with shell := some v }; rest := r
      | a :: _ => throw s!"unknown argument {a}"
      | [] => pure ()
    return o
  | _ => throw s!"usage: certify negatives {usageText}"

/-! ## `certify negatives export` -/

unsafe def evalConstUnsafe (α : Type) [Inhabited α] (env : Environment) (n : Name) : IO α :=
  IO.ofExcept (env.evalConst α {} n)

@[implemented_by evalConstUnsafe]
opaque evalConstIO (α : Type) [Inhabited α] (env : Environment) (n : Name) : IO α

/-- Today's `gen/<C>/manifest.json`: the stages of a built run, read only to export them. -/
structure TodayStage where
  definition : String
  file : String
  index : Nat
  kind : String
  pass : String
  deriving FromJson, Inhabited

structure TodayManifest where
  stages : Array TodayStage
  contract : String
  deriving FromJson, Inhabited
/-- Writes a built run's exported modules as documents under `out`: `stages/<S>.json` per stage,
`stages/stages.json` (the `stage_manifest`) and `certify_request.json`. -/
def exportRun (srcDir name out : String) (contract? : Option String) : IO UInt32 := do
  let genDir := System.FilePath.mk srcDir / name / "gen"
  let contract ← match contract? with
    | some c => pure c
    | none => match (← genDir.readDir).toList with
      | [d] => pure d.fileName
      | _ => throw (IO.userError s!"{genDir}: several contracts, pass --contract")
  let today ← IO.ofExcept (Json.parse (← IO.FS.readFile (genDir / contract / "manifest.json")) >>= fromJson? (α := TodayManifest))
  let gen := s!"{name}.gen.{contract}".toName
  let progs := today.stages.filter (·.kind != "bytecode")
  let leanStem (f : String) : String := if f.endsWith ".lean" then (f.dropEnd 5).toString else f
  let mods := progs.map (fun s => gen ++ (leanStem s.file).toName) ++ #[gen ++ `Bytecode, gen ++ `Manifest]
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let env ← importModules (mods.map ({ module := · })) {} (loadExts := true)
  -- The export's namespace: the Bytecode module's `bytecode`'s.
  let some idx := env.getModuleIdx? (gen ++ `Bytecode) | throw (IO.userError "no Bytecode module")
  let some bc := (env.header.moduleData[idx.toNat]!).constNames.find? (·.toString.endsWith ".bytecode")
    | throw (IO.userError "no bytecode constant")
  let ns := bc.getPrefix
  let dir := System.FilePath.mk out
  let sdir := dir / "stages"
  IO.FS.createDirAll sdir
  let mut entries : Array StageEntry := #[]
  let mut prev : Option String := none
  for s in progs do
    let stem := leanStem s.file
    let c := ns ++ s.definition.toName
    let prog ← if s.kind == "mir" then StageProgram.mir <$> evalConstIO SolarTV.MIR.Lowered.Module env c
      else if s.kind == "sched" then StageProgram.sched <$> evalConstIO SolarTV.EVM.Program.Program env c
      else StageProgram.evm <$> evalConstIO SolarTV.EVM.Program.Program env c
    let st : Stage := { contract, index := s.index, pass := s.pass, program := prog }
    -- The block labels and function names the exporter wrote before each block (`-- bbN`) and
    -- function (`-- @name`) of the stage's module, which the Lean term does not hold.
    let text ← IO.FS.readFile (genDir / contract / s.file)
    let marks (pre : String) : Array String := (text.splitOn "\n").foldl (init := #[]) fun acc l =>
      let t := (l.dropWhile Char.isWhitespace).toString
      if t.startsWith pre then acc.push ((t.drop pre.length).toString.takeWhile (fun c => c != ':' && c != ' ') |>.toString) else acc
    let names : StageNames := if s.kind == "mir" then { functions := marks "-- @" }
      else { labels := (marks "-- bb").map (·.toNat!) }
    let sha ← writeDoc (sdir / s!"{stem}.json") "stage" (stageBody st names)
    let file := s!"{stem}.json"
    entries := entries.push { file, sha256 := sha, definition := s.definition, kind := s.kind,
                              index := s.index, pass := s.pass, passRun := 0, previous := prev }
    prev := some s!"{stem}.json"
  let mns := ns ++ `Manifest
  let opt {α} [Inhabited α] (n : Name) : IO (Option α) :=
    if env.contains n then some <$> evalConstIO α env n else pure none
  let bytes : List Nat ← evalConstIO (List Nat) env (ns ++ `bytecode)
  let hex : String ← evalConstIO String env (ns ++ `bytecodeHex)
  let sources : List (String × String) := (← opt (mns ++ `sources)).getD []
  let imms : List (Nat × Nat × Nat) := (← opt (mns ++ `immutables)).getD []
  let dents : List (String × Nat × Nat) := (← opt (mns ++ `data)).getD []
  let hexBytes ← IO.ofExcept (bytesOfHex hex)
  let m : StageManifest := {
    contract, ns := ns.toString, sources := sources.map fun (p, s) => { path := p, sha256 := s },
    compiler := { version := (← opt (mns ++ `compiler)).getD "", commit := none, treeClean := false,
                  binarySha256 := String.ofList (List.replicate 64 '0'), profile := "release" },
    arguments := (← opt (mns ++ `arguments)).getD [], evmVersion := (← opt (mns ++ `evmVersion)).getD "",
    optimization := (← opt (mns ++ `optimization)).getD "", stages := entries.toList,
    bytecode := { hex, sha256 := Sha256.hexDigest hexBytes, codeEnd := bytes.length },
    data := dents.map fun (k, o, s) => { key := k, offset := o, size := s },
    -- A tree exported as Lean text records no import remappings or source closure.
    remappings := [], sourceClosureSha256 := none,
    immutables := imms.map fun (i, s, b) => { id := i, start := s, bytes := b } }
  let msha ← writeDoc (sdir / "stages.json") "stage_manifest" (toJson m)
  -- The schedule map, when the exporter wrote one (`Schedule.json`), as a `schedule` document.
  let mut docs : Array DocumentRef := #[{ kind := "stage_manifest", path := "stages/stages.json", sha256 := msha }]
  let sf := genDir / contract / "Schedule.json"
  if ← sf.pathExists then
    let sj ← IO.ofExcept ((parseDocument (← IO.FS.readFile sf)).mapError (s!"{sf}: " ++ ·))
    let body ← IO.ofExcept ((scheduleOfTree contract sj).mapError (s!"{sf}: " ++ ·))
    let ssha ← writeDoc (sdir / "schedule.json") "schedule" body
    -- What was written is read back as the parts read it.
    let back ← readChecked (sdir / "schedule.json") "schedule" ssha
    discard <| IO.ofExcept ((Certify.Stages.Cut.Schedule.ofJson back).mapError (s!"{sf}: " ++ ·))
    docs := docs.push { kind := "schedule", path := "stages/schedule.json", sha256 := ssha }
  let req : CertifyRequest := {
    name, contract, module := name, tier := .compiled, source := { path := "stages/stages.json", sha256 := msha },
    documents := docs, constructorArgs := #[], lean := { heartbeats := 200000, maxRecDepth := none, budgets := {} },
    report := "report.json" }
  writeDocument (dir / "certify_request.json") "certify_request" (toJson req)
  discard <| readRequest (dir / "certify_request.json")
  IO.println (Json.mkObj [("command", "negatives export"), ("ok", true), ("name", name), ("contract", contract),
    ("namespace", ns.toString), ("stages", entries.size), ("request", toString (dir / "certify_request.json"))]).compress
  return 0

def main (args : List String) : IO UInt32 := do
  if args == ["table"] then
    IO.println (toJson table).pretty
    return 0
  if let "export" :: srcDir :: name :: out :: rest := args then
    let contract := match rest with | ["--contract", c] => some c | _ => none
    return ← exportRun srcDir name out contract
  let o ← match parseArgs args with
    | .ok o => pure o
    | .error e =>
      IO.println (Json.mkObj [("ok", false), ("error", "usage"), ("message", e)]).compress
      return 2
  let t0 ← IO.monoMsNow
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let d ← readDocs o.request
  let l := Layout.of o d
  let env ← importModules #[{ module := `Certify.Negative.Run }] {} (loadExts := true)
  let mut planned : Array (String × Except String DocCase) := #[]
  if o.stages then planned := planned ++ (← runTerm env d.req.lean.heartbeats (planStages l d o.tree.isSome)).map ("stages", ·)
  if o.any then planned := planned ++ (← runTerm env d.req.lean.heartbeats (planAny l d o.tree.isSome)).map ("any", ·)
  let work := if o.work.isEmpty then System.FilePath.mk ".lake" / "negatives" / d.req.name else System.FilePath.mk o.work
  let mut todo : Array (String × DocCase × System.FilePath) := #[]
  let mut skipped : Array Skip := #[]
  for (route, p) in planned do
    match p >>= (fun c => do let (obligation, target) ← obligationOf l d c; return { c with obligation, target }) with
    | .error why => skipped := skipped.push { route, why }
    | .ok c =>
      if !o.only.isEmpty && !o.only.contains c.name then continue
      todo := todo.push (route, c, work / c.name)
  -- A run passes only on cases it ran: every `--only` names a case the run makes, and at least one
  -- case runs (a run whose every case was skipped, or that selected none, tested nothing).
  let unmatched := o.only.filter fun s => !todo.any (·.2.1.name == s)
  let refuse (why : String) : IO UInt32 := do
    IO.println (Json.mkObj [("command", "negatives"), ("ok", false), ("name", d.req.name),
      ("contract", d.manifest.contract), ("error", why), ("cases", (0 : Nat)), ("failed", (0 : Nat)),
      ("skipped", skipped.size), ("unmatched", toJson unmatched), ("ms", (← IO.monoMsNow) - t0),
      ("results", Json.arr #[]), ("skips", toJson skipped)]).compress
    return 1
  unless unmatched.isEmpty do
    return ← refuse s!"--only names no case this run makes: {unmatched.toList}"
  if todo.isEmpty then
    return ← refuse "the run makes no case to run: every case it planned was skipped"
  let results ← parallel o.jobs todo fun (route, c, dir) => runCase o d l route dir c
  let failed := results.filter (·.verdict != "ok")
  let ok := !results.isEmpty && failed.isEmpty
  IO.println (Json.mkObj [("command", "negatives"), ("ok", ok), ("name", d.req.name), ("contract", d.manifest.contract),
    ("cases", results.size), ("failed", failed.size), ("skipped", skipped.size), ("ms", (← IO.monoMsNow) - t0),
    ("results", toJson results), ("skips", toJson skipped)]).compress
  return if ok then 0 else 1

end Certify.Negative
