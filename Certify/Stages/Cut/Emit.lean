import Lean
import W1Proofs.Segment
import W1Proofs.Stage
import W1Proofs.Axioms
import SolarTV.Termination
import Certify.Command
import Certify.Data.Stage
import Certify.Stages.Run
import Certify.Stages.Cut.Infer

/-! # Cut points of the stages of programs that loop: the stage proofs

`certify_stage_cut G S in N from "<request>"` adds the cut-point proof of the stage from the stage
before `S` to `S` of the export `G`, in namespace `N` (solar's cutpoints.py `pair_module` and
certify.py's `write_cut_points`, ported): the cut tests and their equations, the relations `S_rels`
(`Certify.Stages.Cut.plan`, from the evaluated stages, the stage documents' block labels and the
`schedule` document the request names), one relation lemma per relation at cut points, one segment
proof per relation (`sym_seg`, through the rule set's entry `certify_vc`), `S_segments`, the
simulation `S_sim`, `S_bounded`, and `S_certified` and `S_certified_back` (every end of either
program on a call is matched by an agreeing end of the other, for any number of loop iterations).

Every declaration is built as syntax naming its constants, from the plan's data, and elaborated
where it is declared, so its type and value are the terms the driver's text elaborated to; nothing
computed here is trusted. A stage the inference cannot relate is refused before any declaration,
with the record `{"ok":false,"kind":"stage_check",...}` naming the pass and why; a segment whose ends
differ fails its proof with `sym_seg`'s mismatch, and nothing after it is declared. -/

namespace Certify.Stages.Cut

open Lean Elab Command Term Meta
open Certify.Stages (Stage Kind refuse evalIn programStages stageOpens checkAxioms Failure.json)

set_option hygiene false

/-! ## Inputs beside the stage values -/

/-- What the exporter wrote beside the stage values: each EVM IR stage's block labels and each
lowered MIR stage's function names (by stage definition), the schedule map, and the documents read. -/
structure Inputs where
  ids : List (String × Array Nat) := []
  names : List (String × List String) := []
  schedule : Option Schedule := none
  docs : Array Schema.DocumentRef := #[]
  deriving Inhabited

/-- A MIR function's name, which a `stage` document writes for people. -/
structure FunctionName where
  name : String
  deriving FromJson

/-- An EVM IR block's label, which a `stage` document writes for people. -/
structure BlockLabel where
  label : Nat
  deriving FromJson

/-- The functions' names of a MIR stage. -/
structure ModuleNames where
  functions : Array FunctionName
  deriving FromJson

/-- The blocks' labels of an EVM IR stage. -/
structure ProgramLabels where
  blocks : Array BlockLabel
  deriving FromJson

/-- A stage's program, with only its names and labels read (one of its kinds is present). -/
structure ProgramNames where
  mir : Option ModuleNames := none
  sched : Option ProgramLabels := none
  evm : Option ProgramLabels := none
  deriving FromJson

/-- The names and labels of a `stage` document's body, decoded once beside its program. -/
structure StageLabels where
  program : ProgramNames
  deriving FromJson

/-- Reads the stage documents the request's `stage_manifest` lists for their block labels and
function names, and the request's `schedule` document, if any. Every document is read through
`Schema.readChecked` (its SHA-256 checked, duplicate keys refused, exactly the schema's version, a form's whole
body checked) and decoded by its strict reader (`Data.StageManifest`, `Data.Stage`,
`Schedule.ofJson`): each stage must be the one the manifest lists, of the manifest's contract, and
the schedule map of that contract. The labels and names are the stage document's own fields, which
the Lean term of the program does not hold. -/
def readInputsOf (req : Schema.CertifyRequest) (dir : System.FilePath) : IO Inputs := do
  let some mref := req.documents.find? (·.kind == "stage_manifest")
    | throw <| IO.userError "the request names no stage_manifest"
  let mj ← Schema.readChecked (dir / mref.path) "stage_manifest" mref.sha256
  let m ← IO.ofExcept ((fromJson? mj : Except String Certify.Data.StageManifest).mapError (s!"{mref.path}: " ++ ·))
  let mdir := (dir / mref.path).parent.getD dir
  let rel := (System.FilePath.mk mref.path).parent.getD ""
  let mut inp : Inputs := { docs := #[mref] }
  for e in m.stages do
    -- A stage the request names itself must be this one, with this digest.
    for d in req.documents.filter (·.kind == "stage") do
      if (System.FilePath.mk d.path).fileName == some e.file && d.sha256 != e.sha256 then
        throw <| IO.userError s!"the request names {d.path} with SHA-256 {d.sha256}, the stage manifest {e.sha256}"
    let j ← Schema.readChecked (mdir / e.file) "stage" e.sha256
    let s ← IO.ofExcept ((fromJson? j : Except String Certify.Data.Stage).mapError (s!"{e.file}: " ++ ·))
    unless s.contract == m.contract && s.program.kind == e.kind && s.index == e.index && s.pass == e.pass do
      throw <| IO.userError s!"{e.file} is {s.program.kind} {s.index} after {s.pass} of {s.contract}; the stage manifest lists {e.kind} {e.index} after {e.pass} of {m.contract}"
    inp := { inp with docs := inp.docs.push { kind := "stage", path := (rel / e.file).toString, sha256 := e.sha256 } }
    -- The decoder checked that each function has a string `name` and each block a number `label`.
    let v ← IO.ofExcept ((fromJson? j : Except String StageLabels).mapError (s!"{e.file}: " ++ ·))
    match s.program, v.program with
    | .mir _, { mir := some m, .. } =>
      inp := { inp with names := inp.names ++ [(e.definition, m.functions.toList.map (·.name))] }
    | .sched _, { sched := some p, .. } | .evm _, { evm := some p, .. } =>
      inp := { inp with ids := inp.ids ++ [(e.definition, p.blocks.map (·.label))] }
    | _, _ => throw <| IO.userError s!"{e.file}: the program is not the {e.kind} the stage manifest lists"
  match req.documents.filter (·.kind == "schedule") with
  | #[] => pure ()
  | #[d] =>
    let sj ← Schema.readChecked (dir / d.path) "schedule" d.sha256
    let s ← IO.ofExcept ((Schedule.ofJson sj).mapError (s!"{d.path}: " ++ ·))
    unless s.contract == m.contract do
      throw <| IO.userError s!"{d.path}: the schedule map of {s.contract}, the stage manifest's contract is {m.contract}"
    inp := { inp with schedule := some s, docs := inp.docs.push d }
  | _ => throw <| IO.userError "the request names several schedule documents"
  return inp

/-- `readInputsOf` the request at `reqPath`. -/
def readInputs (reqPath : System.FilePath) : IO Inputs := do
  let (req, dir) ← Schema.readRequest reqPath
  readInputsOf req dir

/-! ## Syntax from the plan -/

def sid (s : String) : Ident := mkIdent (Name.mkSimple s)
def nlit (n : Nat) : Term := quote n
def hexLit (n : Nat) : Term := ⟨Syntax.mkNumLit ("0x" ++ String.ofList (Nat.toDigits 16 n))⟩

def wT : W → CommandElabM Term
  | .var x => pure (sid x)
  | .label n => `(BitVec.ofNat 256 $(nlit n))
  | .env e v => `($(sid e) $(nlit v))
  | .lit n => `(($(nlit n) : EvmRules.Word))
  | .storage c => `(s.storage ($(hexLit c) : EvmRules.Word))
  | .mload c => `(s.memory.load $(nlit c))
  | .calldata c => `(calldataWord call $(nlit c))

def tyT : Ty → CommandElabM Term
  | .word => `(EvmRules.Word)
  | .state => `(State)
  | .env => `(MIR.Lowered.Env)

def conj (xs : List Term) : CommandElabM Term := do
  match xs.reverse with
  | [] => `(True)
  | last :: rest => rest.foldlM (fun acc x => `($x ∧ $acc)) last

def exs (vs : List (String × Ty)) (body : Term) : CommandElabM Term :=
  vs.foldrM (fun (x, t) acc => do `(∃ ($(sid x):ident : $(← tyT t)), $acc)) body

def orChain (xs : List Term) : CommandElabM Term := do
  match xs with
  | [] => `(false)
  | x :: rest => rest.foldlM (fun acc y => `($acc || $y)) x

def explicitB (x : String) (t : Term) : CommandElabM (TSyntax ``Lean.Parser.Term.bracketedBinder) :=
  `(bracketedBinder| ($(sid x) : $t))
def implicitB (x : String) (t : Term) : CommandElabM (TSyntax ``Lean.Parser.Term.bracketedBinder) :=
  `(bracketedBinder| {$(sid x) : $t})

def memProof (i : Nat) : CommandElabM Term := do
  let mut t ← `(List.Mem.head _)
  for _ in [0:i] do t ← `(List.Mem.tail _ ($t))
  return t

def simpLemmas (xs : List Ident) : CommandElabM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :=
  xs.toArray.mapM fun i => `(Lean.Parser.Tactic.simpLemma| $i:ident)

def tacSeq (ts : Array (TSyntax `tactic)) : CommandElabM (TSyntax ``Lean.Parser.Tactic.tacticSeq) :=
  `(Lean.Parser.Tactic.tacticSeq| $[$ts]*)

def rcasesAlts (n : Nat) : CommandElabM (TSyntax ``Lean.Parser.Tactic.rcasesPatMed) := do
  let ps ← (List.range n).toArray.mapM fun _ => `(rcasesPat| rfl)
  return ⟨Syntax.node .none ``Lean.Parser.Tactic.rcasesPatMed
    #[mkNullNode (mkSepArray (ps.map (·.raw)) (mkAtom "|"))]⟩

/-- The elements of a list term (`List.cons` and `List.nil` applications). -/
partial def listElems (e : Expr) : Option (List Expr) :=
  match e.getAppFnArgs with
  | (``List.nil, _) => some []
  | (``List.cons, #[_, hd, tl]) => (hd :: ·) <$> listElems tl
  | _ => none

/-- A subterm of a stage constant's value as syntax that elaborates to it again: the delaborator's
output, with nothing elided. -/
def delabTerm (e : Expr) : CommandElabM Term := liftTermElabM do
  withOptions (fun o => (o.setBool `pp.deepTerms true).set `pp.maxSteps (10000000 : Nat) |>.setBool `pp.proofs true
      |>.setBool `pp.fullNames true)
    (PrettyPrinter.delab e)

/-- The return a call site pushes (cutpoints.py's `frame_term`): `⟨f, b, dst, rest, term, env,
extras, publish⟩`, the call's operands and the rest of its block read from the module's value. -/
def frameTerm (modVal : Expr) (fn : Fn) (site : Site) (env : String) : CommandElabM Term := do
  let (f, b, k) := site
  let fail {α : Type} : CommandElabM α := refuse { kind := "input", message := s!"the module's value has no call {k} in bb{b} of function {f}" }
  let some idx := callIndex fn b k | fail
  let modVal ← liftTermElabM (Meta.zetaReduce modVal)
  let #[fs, _] := modVal.getAppArgs | fail
  let some fns := listElems fs | fail
  let some fe := fns[f]? | fail
  let #[bs, _, _] := fe.getAppArgs | fail
  let some blks := listElems bs | fail
  let some be := blks[b]? | fail
  let #[_, insts, term] := be.getAppArgs | fail
  let some is := listElems insts | fail
  let some call := is[idx]? | fail
  let args := call.getAppArgs
  unless args.size == 5 do fail
  let instTy := Lean.mkConst ``SolarTV.MIR.Lowered.Inst
  let rest := (is.drop (idx + 1)).foldr (fun x acc => mkApp3 (Lean.mkConst ``List.cons [0]) instTy x acc) (mkApp (Lean.mkConst ``List.nil [0]) instTy)
  `(⟨$(nlit f), $(nlit b), $(← delabTerm args[0]!), $(← delabTerm rest), $(← delabTerm term), $(sid env), $(← delabTerm args[3]!), $(← delabTerm args[4]!)⟩)

/-- What the syntax of a stage's side needs: its kind, its constant and, for MIR, its value. -/
structure Side where
  mir : Bool
  defn : Ident
  value : Expr := .const ``Unit []
  fn : Nat → Fn := fun _ => default

def cfgTerm (side : Side) : Cfg → CommandElabM Term
  | .evmInit => `((0, [], State.initial call))
  | .mirInit => do
    let entry := mkIdent (side.defn.getId ++ `entry)
    `(([], .enter $entry 0 0, fun _ => 0, MIR.Lowered.Module.startState $(side.defn) (State.initial call)))
  | .evm idx stack => do
    let ws ← stack.toArray.mapM wT
    `(($(nlit idx), [$ws,*], s))
  | .mir frames f p h env => do
    let fs ← frames.toArray.mapM fun (site, c) => frameTerm side.value (side.fn site.1) site c
    `(([$fs,*], MIR.Lowered.Pos.enter $(nlit f) $(nlit p) $(nlit h), $(sid env), s))

/-! ## The declarations -/

/-- Elaborates one declaration command; an error it logs stops the stage's proof there. -/
def elabStop (c : TSyntax `command) : CommandElabM Bool := do
  let before := (← get).messages.toList.filter (·.severity == .error) |>.length
  Certify.elabDeclCommand c
  let after := (← get).messages.toList.filter (·.severity == .error) |>.length
  return after == before

/-- The cut test of one side and its unfolding equations (cutpoints.py's `cut_defs`). -/
def cutDefs (p : String) (sideName : String) (mir : Bool) (tests : List (Nat × Nat)) :
    CommandElabM (Ident × List Ident × Array (TSyntax `command)) := do
  let name := sid s!"{p}_cut{sideName}"
  if !mir then
    let mk := sid s!"{p}_cut{sideName}_mk"
    let tx ← orChain (← tests.mapM fun (_, i) => `(x.1 == $(nlit i)))
    let tb ← orChain (← tests.mapM fun (_, i) => `(b == $(nlit i)))
    return (name, [mk], #[
      ← `(command| def $name : Nat × EVM.Stack × State → Bool := fun x => $tx),
      ← `(command| theorem $mk (b : Nat) (st : EVM.Stack) (s : State) :
            $name (b, st, s) = ($tb) := rfl)])
  let enter := sid s!"{p}_cut{sideName}_enter"
  let resume := sid s!"{p}_cut{sideName}_resume"
  let test ← orChain (← tests.mapM fun (fn, h) => `((f == $(nlit fn) && b == $(nlit h))))
  return (name, [enter, resume], #[
    ← `(command| def $name : MIR.Lowered.Frame → Bool := fun x =>
          match x.2.1 with
          | .enter f _ b => $test
          | .resume .. => false),
    ← `(command| theorem $enter (rs : List MIR.Lowered.Return) (f p b : Nat) (env : MIR.Lowered.Env) (s : State) :
          $name (rs, .enter f p b, env, s) = ($test) := rfl),
    ← `(command| theorem $resume (rs : List MIR.Lowered.Return) (f b : Nat) (is : List MIR.Lowered.Inst)
          (t : MIR.Lowered.Terminator) (env : MIR.Lowered.Env) (s : State) :
          $name (rs, .resume f b is t, env, s) = false := rfl)])

def cfgType (mir : Bool) : CommandElabM Term :=
  if mir then `(MIR.Lowered.Frame) else `(Nat × EVM.Stack × State)

def stepTerm (side : Side) : CommandElabM Term :=
  if side.mir then `(MIR.Lowered.moduleBlock o call $(side.defn)) else `(EVM.Program.block o call $(side.defn))

def layerTerm (mir : Bool) : CommandElabM Term :=
  if mir then `(MIR.Lowered.moduleLayer) else `(EVM.Program.layer)

/-- The declarations of the stage's cut-point proof, elaborated in order; returns the names a part
records, or none when a declaration failed (its error logged). -/
def emit (p : String) (a b : Side) (plan : Plan) (heartbeats : Nat) : CommandElabM (Option (Array Name)) := do
  let CA ← cfgType a.mir
  let CB ← cfgType b.mir
  let (cutA, unfA, cmdsA) ← cutDefs p "A" a.mir plan.testsA
  let (cutB, unfB, cmdsB) ← cutDefs p "B" b.mir plan.testsB
  for c in cmdsA ++ cmdsB do
    unless ← elabStop c do return none
  let rels := sid s!"{p}_rels"
  let initRel : Rel := { srcVars := [], src := if a.mir then .mirInit else .evmInit, tgt := if b.mir then .mirInit else .evmInit }
  let allRels := initRel :: plan.rels
  let src (r : Rel) := cfgTerm a r.src
  let tgt (r : Rel) := cfgTerm b r.tgt
  let condT (c : W × W) : CommandElabM Term := do `($(← wT c.1) = $(← wT c.2))
  let bodies ← allRels.toArray.mapM fun r => do
    let inner ← conj ([← `(x = $(← src r)), ← `(x' = $(← tgt r))] ++ (← r.conds.mapM condT))
    let body ← exs (r.srcVars ++ r.tgtVars) inner
    `(fun x x' => $body)
  unless ← elabStop (← `(command| def $rels (call : Call) : List ($CA → $CB → Prop) := [$bodies,*])) do return none
  -- The relation lemmas of the cut points.
  let mut mks : Array Ident := #[]
  for (r, n) in plan.rels.zipIdx do
    let n := n + 1
    let name := sid s!"{p}_mk{n}"
    mks := mks.push name
    let conds ← r.conds.mapM condT
    let concl ← conj ([← `(y = $(← tgt r))] ++ conds)
    let h ← exs r.tgtVars concl
    let names := r.srcVars.map (·.1)
    let k := r.conds.length + 1
    let mem ← memProof n
    let hs := (List.range k).map fun i => sid s!"h{i}"
    let mut bs := #[← implicitB "call" (← `(Call))]
    for (x, t) in r.srcVars do bs := bs.push (← implicitB x (← tyT t))
    bs := bs.push (← implicitB "y" CB)
    bs := bs.push (← explicitB "h" h)
    let srcT ← src r
    let cmd ← if !r.tgtVars.isEmpty then
        let tnames := r.tgtVars.map (·.1)
        let pat : Array Ident := (tnames.map sid ++ hs).toArray
        let wit : Array Term := (names.map (fun x => (sid x : Term)) ++ tnames.map (fun x => (sid x : Term))).toArray ++
          #[← `(rfl)] ++ (hs.map fun x => (x : Term)).toArray
        `(command| theorem $name $bs:bracketedBinder* : ∃ Q ∈ $rels call, Q $srcT y := by
            obtain ⟨$[$pat:ident],*⟩ := h
            exact rel_mem ($mem) ⟨$wit,*⟩)
      else if k == 1 then
        let wit : Array Term := (names.map (fun x => (sid x : Term))).toArray ++ #[← `(rfl), sid "h"]
        `(command| theorem $name $bs:bracketedBinder* : ∃ Q ∈ $rels call, Q $srcT y :=
            rel_mem ($mem) ⟨$wit,*⟩)
      else
        let pat : Array Ident := hs.toArray
        let wit : Array Term := (names.map (fun x => (sid x : Term))).toArray ++ #[← `(rfl)] ++ (hs.map fun x => (x : Term)).toArray
        `(command| theorem $name $bs:bracketedBinder* : ∃ Q ∈ $rels call, Q $srcT y := by
            obtain ⟨$[$pat:ident],*⟩ := h
            exact rel_mem ($mem) ⟨$wit,*⟩)
    unless ← elabStop cmd do return none
  -- The segments: from each pair of related configurations the two segments end alike.
  let segRel ← `(SegRel Agree (fun y y' => ∃ Q ∈ $rels call, Q y y'))
  let stepA ← stepTerm a
  let stepB ← stepTerm b
  let fb := nlit plan.fuelB
  let unf ← simpLemmas (unfA ++ unfB)
  let hbT : NumLit := Syntax.mkNumLit (toString heartbeats)
  let mut segs : Array Ident := #[]
  for (r, n) in allRels.zipIdx do
    let name := sid s!"{p}_seg{n}"
    segs := segs.push name
    let mut bs := #[← explicitB "o" (← `(Oracle)), ← explicitB "call" (← `(Call))]
    for (x, t) in r.srcVars ++ r.tgtVars do bs := bs.push (← explicitB x (← tyT t))
    for (c, i) in r.conds.zipIdx do bs := bs.push (← explicitB s!"h{i}" (← condT c))
    let ty ← `(∃ k, $segRel
                (seg ($stepA) $cutA k $(← src r))
                (seg ($stepB) $cutB $fb $(← tgt r)))
    let cmd ← `(command| set_option maxHeartbeats $hbT in
      theorem $name $bs:bracketedBinder* : $ty := by
        refine ⟨$(nlit plan.fuelA), ?_⟩
        certify_stage [$unf,*] [$mks,*])
    unless ← elabStop cmd do return none
  -- All segments, the simulation, its bound and the certificates.
  let segsName := sid s!"{p}_segments"
  let mut caseTacs : Array (TSyntax `tactic) := #[]
  for (r, n) in allRels.zipIdx do
    let vs := (r.srcVars ++ r.tgtVars).map (·.1)
    let hs := (List.range r.conds.length).map (s!"h{·}")
    let pat : Array Ident := (vs.map sid).toArray ++ #[sid "rfl", sid "rfl"] ++ (hs.map sid).toArray
    let args : Array Term := (vs ++ hs).toArray.map fun x => (sid x : Term)
    let segN := segs[n]!
    let seq ← tacSeq #[← `(tactic| obtain ⟨$[$pat:ident],*⟩ := holds), ← `(tactic| exact $segN o call $args*)]
    caseTacs := caseTacs.push (← `(tactic| · $seq))
  let alts ← rcasesAlts allRels.length
  let seq ← tacSeq (#[← `(tactic| intro P mem x x' holds),
    ← `(tactic| simp only [$rels:ident, List.mem_cons, List.not_mem_nil, or_false] at mem),
    ← `(tactic| rcases mem with $alts:rcasesPatMed)] ++ caseTacs)
  unless ← elabStop (← `(command| theorem $segsName (o : Oracle) (call : Call) :
      ∀ P ∈ $rels call, ∀ x x', P x x' → ∃ k, $segRel
        (seg ($stepA) $cutA k x)
        (seg ($stepB) $cutB $fb x') := by $seq)) do return none
  let simName := sid s!"{p}_sim"
  let m0 ← memProof 0
  let segApp ← `($segsName o call P m x x' hP)
  let initA ← cfgTerm a (if a.mir then .mirInit else .evmInit)
  let initB ← cfgTerm b (if b.mir then .mirInit else .evmInit)
  unless ← elabStop (← `(command|
    def $simName (o : Oracle) :
        CutPoint.LayerSim $(← layerTerm a.mir) $(← layerTerm b.mir) o $(a.defn) $(b.defn) anyCall where
      σ := $CA
      τ := $CB
      step call := $stepA
      step' call := $stepB
      init call := $initA
      init' call := $initB
      runs _ _ := rfl
      runs' _ _ := rfl
      cut := $cutA
      cut' := $cutB
      Rel call := fun x x' => ∃ P ∈ $rels call, P x x'
      start _ _ := ⟨_, $m0, rfl, rfl⟩
      sim call _ := CutPoint.Sim.of_each fun P m x x' hP =>
        match $segApp:term with | ⟨k, s⟩ => ⟨k, $fb, s⟩)) do return none
  let bndName := sid s!"{p}_bounded"
  unless ← elabStop (← `(command|
    theorem $bndName (o : Oracle) (call : Call) :
        CutPoint.BoundedSim ($stepA) $cutA ($stepB) $cutB Agree
          (fun x x' => ∃ P ∈ $rels call, P x x') $fb :=
      fun x x' ⟨P, m, h⟩ => $segsName o call P m x x' h)) do return none
  let cert := sid s!"{p}_certified"
  let back := sid s!"{p}_certified_back"
  let LA ← layerTerm a.mir
  let LB ← layerTerm b.mir
  unless ← elabStop (← `(command|
    theorem $cert (o : Oracle) :
        Certified $LA $LB o $(a.defn) $(b.defn) anyCall :=
      ($simName o).certified)) do return none
  unless ← elabStop (← `(command|
    theorem $back (o : Oracle) :
        Certified $LB $LA o $(b.defn) $(a.defn) anyCall :=
      ($simName o).certified_back)) do return none
  return some (#[segsName, simName, bndName, cert, back].map (·.getId))

/-! ## The command -/

/-- The evaluated program of a stage, with what the exporter wrote beside it. -/
def progOf (inp : Inputs) (s : Stage) : CommandElabM Prog := do
  let d := s.defn.getString!
  if s.kind == .mir then
    let m ← evalIn Mir s.defn
    return .mir m ((inp.names.find? (·.1 == d)).map (·.2) |>.getD [])
  let p ← evalIn SolarTV.EVM.Program.Program s.defn
  let some (_, ids) := inp.ids.find? (·.1 == d)
    | refuse { kind := "input", message := s!"{d}: no block labels (the request's stage documents do not list {d})" }
  unless ids.size == p.blocks.length do
    refuse { kind := "input", message := s!"{d}: its stage document labels {ids.size} blocks, the program has {p.blocks.length}" }
  return .evm { blocks := p.blocks.toArray, ids }

/-- Whether the export is on the cut-point route: some stage's program has a cycle (a MIR loop
header or an EVM IR cycle), as certify.py's `loops_somewhere` decides: `cutRouteOf` on the stages in
the environment, the decision the module plan takes on their documents. -/
def cutRoute (gen : Name) : CommandElabM Bool := do
  Certify.Stages.stagesLoop ((← programStages gen).toList.filterMap id)

/-- The cut-point proof of the stage from the one before `stage` to `stage`, in namespace `ns`;
returns the names a part records. -/
def cutStage (gen stage ns : Name) (inp : Inputs) (heartbeats : Nat) : CommandElabM (Array Name) := do
  let ps ← programStages gen
  let some k := ps.findIdx? fun s => match s with | some s => s.short == stage | none => false
    | refuse { kind := "input", message := s!"{stage} is not a stage of {gen} in the environment" }
  if k == 0 then
    refuse { kind := "stage_check", message := s!"{stage}: the first lowered MIR is no stage of a pair: the cut-point route proves each later stage from the one before it" }
  let some b := ps[k]! | refuse { kind := "input", message := s!"{stage} is not in the environment" }
  let some a := ps[k - 1]! | refuse { kind := "input", message := s!"the stage before {stage} is not in the environment" }
  if let some (some s0) := ps[0]? then
    if recursive (← evalIn Mir s0.defn) then
      refuse { kind := "unsupported", message := s!"{stage}: a recursive function: its stages are cut at its call frames (the recursive route), not here" }
  let pa ← progOf inp a
  let pb ← progOf inp b
  if let (.mir ma _, .evm _) := (pa, pb) then
    if mirLoops ma && inp.schedule.isNone then
      refuse { kind := "input", message := s!"{b.pass}: no schedule map from the exporter (the request names no schedule document)" }
  let plan ← match plan b.pass pa pb inp.schedule with
    | .ok p => pure p
    | .error e => refuse { kind := "stage_check", message := e }
  let side (s : Stage) (pr : Prog) : CommandElabM Side := do
    match pr with
    | .mir m _ =>
      let some ci := (← getEnv).find? s.defn | refuse { kind := "input", message := s!"{s.defn} is not in the environment" }
      return { mir := true, defn := mkIdent s.defn, value := ci.value?.getD (.const ``Unit []), fn := fun f => m.functions[f]?.getD default }
    | .evm _ => return { mir := false, defn := mkIdent s.defn }
  let sa ← side a pa
  let sb ← side b pb
  let p := b.short.toString
  -- `SolarTV` opened outside `ns`, as the driver's namespace `SolarTV.Milestone.<Name>` reaches it,
  -- wherever `ns` is (inside `ns`, `open SolarTV` could name a namespace under it).
  elabCommand (← `(command| section))
  elabCommand (← `(command| open SolarTV))
  elabCommand (← `(command| namespace $(mkIdent ns)))
  let out ← try
      elabCommand (← `(command| open $(stageOpens gen)*))
      elabCommand (← `(command| open SolarTV.CutPoint (seg SegRel)))
      -- Elaborated synchronously, so a failing segment stops the rest; within the caller's recursion
      -- depth (under `#certify`, the request's).
      let opts (o : Options) : Options := Elab.async.set o false
      withScope (fun sc => { sc with opts := opts sc.opts }) (emit p sa sb plan heartbeats)
    finally
      elabCommand (← `(command| end $(mkIdent ns)))
      elabCommand (← `(command| end))
  let some names := out | return #[]
  for n in [s!"{p}_certified", s!"{p}_certified_back"] do checkAxioms (ns ++ n.toName)
  return names.map (ns ++ ·)

syntax (name := certifyStageCut) "certify_stage_cut " ident ident " in " ident " from " str (ppSpace certify_opt)* : command

@[command_elab certifyStageCut] def elabStageCut : CommandElab := fun stx => do
  let `(certify_stage_cut $gen $stage in $ns from $req $opts*) := stx | throwUnsupportedSyntax
  let o := Certify.Stages.parseOpts opts
  let inp ← (readInputs req.getString : IO Inputs)
  let hb ← Certify.Stages.budgetUnder (o.heartbeats.getD 2000000)
  discard <| cutStage gen.getId stage.getId ns.getId inp hb

end Certify.Stages.Cut
