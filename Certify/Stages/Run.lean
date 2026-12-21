import Lean
import Certify.Stages.Basic
import Certify.Stages.Infer
import Certify.Stages.Ctx
import Certify.Stages.Cut.Infer

/-! # The stage proofs' commands

`certify_stage_run` and `certify_stages` (see `Certify.Stages.Command` for all the commands), with
the reading of the export they share: this module imports only the stages' semantics and the
proof procedure, so a run proof's module stays as light as the driver's. -/

namespace Certify.Stages

open Lean Elab Command Meta Term

instance : Inhabited SolarTV.EVM.Program.Program := ⟨⟨[]⟩⟩
instance : Inhabited SolarTV.MIR.Lowered.Module := ⟨⟨[], 0⟩⟩
instance : Inhabited SolarTV.EVM.Program.Instr := ⟨.stop⟩

/-- A refusal as the one JSON record a command's error carries. -/
def Failure.json (f : Failure) : Json :=
  Json.mkObj ([("ok", Lean.toJson false), ("kind", Lean.toJson f.kind), ("message", Lean.toJson f.message)] ++
    (match f.block with | some b => [("block", Lean.toJson b)] | none => []))

def refuse {α} (f : Failure) : CommandElabM α :=
  throwError (f.json.compress)

def liftFailure {α} (x : Except Failure α) : CommandElabM α :=
  match x with
  | .ok a => pure a
  | .error f => refuse f

/-- The value of a compiled constant, evaluated in the interpreter. -/
unsafe def evalUnsafe (α) [Inhabited α] (n : Name) : CommandElabM α := do
  match (← getEnv).evalConst α (← getOptions) n with
  | .ok v => pure v
  | .error e => refuse { kind := "eval", message := s!"cannot evaluate {n}: {e}" }

@[implemented_by evalUnsafe]
opaque evalIn (α) [Inhabited α] (n : Name) : CommandElabM α

/-! ## The stages of an export -/

inductive Kind where
  | mir | sched | evm | bytecode
  deriving BEq, Repr, Inhabited

/-- One exported stage: its definition, its module's stem, the pass that made it, its kind and
its block and call-site counts. -/
structure Stage where
  defn : Name
  module : String
  pass : String
  kind : Kind
  blocks : Nat
  calls : Nat
  deriving Inhabited, Repr

def Stage.short (s : Stage) : Name := Name.mkSimple s.defn.getString!

/-- The manifest's stages, in order: file stem, definition, pass. -/
def manifestStages (gen : Name) : CommandElabM (List (String × String × String)) := do
  let n := gen ++ `Manifest ++ `stages
  unless (← getEnv).contains n do
    refuse { kind := "input", message := s!"{n} is not in the environment: import the export's Manifest module" }
  let xs ← evalIn (List (String × String × String × String)) n
  return xs.map fun (file, d, pass, _) => (file, d, pass)

/-- The kind of an exported definition, from its type. -/
def kindOf (n : Name) : CommandElabM (Option Kind) := do
  let some ci := (← getEnv).find? n | return none
  match ci.type with
  | .const `SolarTV.MIR.Lowered.Module _ => return some .mir
  | .const `SolarTV.EVM.Program.Program _ => return some .evm
  | _ => return some .bytecode

/-- The stages of the export whose definitions are in the environment (`none` for the others),
with the scheduled EVM IR the first EVM IR after the lowered MIR. -/
def stagesOf (gen : Name) : CommandElabM (Array (Option Stage)) := do
  let mut out := #[]
  let mut seenEvm := false
  for (file, d, pass) in ← manifestStages gen do
    -- The bytecode is no program stage.
    if d == "bytecode" then continue
    let defn := gen ++ Name.mkSimple d
    match ← kindOf defn with
    | none =>
      out := out.push none
      -- an absent stage's kind still decides which later program is the scheduled one
      if pass == "stack-schedule" then seenEvm := true
    | some .mir =>
      let m ← evalIn SolarTV.MIR.Lowered.Module defn
      out := out.push (some { defn, module := String.ofList (file.toList.take (file.length - 5)), pass, kind := .mir, blocks := mirBlocks m, calls := mirCalls m })
    | some .evm =>
      let p ← evalIn SolarTV.EVM.Program.Program defn
      let kind := if seenEvm then Kind.evm else Kind.sched
      seenEvm := true
      out := out.push (some { defn, module := String.ofList (file.toList.take (file.length - 5)), pass, kind, blocks := evmBlocks p, calls := evmCalls p })
    | some _ => out := out.push (some { defn, module := String.ofList (file.toList.take (file.length - 5)), pass, kind := .bytecode, blocks := 0, calls := 0 })
  return out

/-! ## Options -/

/-- The heartbeat budget (as `maxHeartbeats`; 0 is no limit) of a proof whose own budget is `own`,
within the limit the command runs under (under `#certify`, the request's `lean.heartbeats`): the
lower of the two. A proof's budget lowers the caller's limit and never raises it. -/
def budgetUnder (own : Nat) : CommandElabM Nat := do
  let caller := Lean.maxHeartbeats.get (← getOptions)
  return if caller == 0 then own else if own == 0 then caller else min caller own

declare_syntax_cat certify_opt
syntax "(" &"loops" " := " num ")" : certify_opt
syntax "(" &"heartbeats" " := " num ")" : certify_opt
syntax "(" &"skip" " := " "[" num,* "]" ")" : certify_opt
/-- Leave the calls of these external functions out of every theorem's scope (certify.py's
`--exclude SELECTOR=SIGNATURE`): each run proof assumes the call's selector word is none of them. -/
syntax "(" &"exclude" " := " "[" num,* "]" ")" : certify_opt

structure Opts where
  loops : Nat := 0
  heartbeats : Option Nat := none
  skip : List Nat := []
  exclude : List Nat := []

def parseOpts (xs : Array (TSyntax `certify_opt)) : Opts := Id.run do
  let mut o : Opts := {}
  for x in xs do
    match x with
    | `(certify_opt| (loops := $n)) => o := { o with loops := n.getNat }
    | `(certify_opt| (heartbeats := $n)) => o := { o with heartbeats := some n.getNat }
    | `(certify_opt| (skip := [$ns,*])) => o := { o with skip := ns.getElems.toList.map (·.getNat) }
    | `(certify_opt| (exclude := [$ns,*])) => o := { o with exclude := ns.getElems.toList.map (·.getNat) }
    | _ => pure ()
  return o

/-! ## Syntax from data -/

def i (n : Name) : Ident := mkIdent n
def num (n : Nat) : Term := Syntax.mkNumLit (toString n)
def natList (xs : List Nat) : CommandElabM Term := do
  let xs := xs.toArray.map num
  `([$xs,*])
def boolT (b : Bool) : CommandElabM Term := if b then `(Bool.true) else `(Bool.false)
def tyT : Ty → CommandElabM Term
  | none => `(Option.none)
  | some b => do `(Option.some $(← boolT b))
def tyList (xs : List Ty) : CommandElabM Term := do
  let xs ← xs.toArray.mapM tyT
  `([$xs,*])
def optNat : Option Nat → CommandElabM Term
  | none => `(Option.none)
  | some n => `(Option.some $(num n))
def labT : Lab → CommandElabM Term
  | none => `(Option.none)
  | some ls => do `(Option.some $(← natList ls))
def topT : Option Nat → CommandElabM Term
  | none => `(2 ^ 140)
  | some n => pure (num n)

/-- The loop checker's certificate as an `Assemble.Cert` term. -/
def certTerm (c : CertData) : CommandElabM Term := do
  let types ← c.types.toArray.mapM tyList
  `({ offsets := $(← natList c.offsets), needs := $(← natList c.needs), top := $(← topT c.top), turned := $(← natList c.turned), costs := $(← natList c.costs), types := [$types,*], rets := $(← natList c.rets), env := $(← boolT c.env), reads := $(← boolT c.reads) : $(i `SolidCore.Refinement.Solar.Assemble.Cert) })

def knownTerm (ks : List (List (Option Nat))) : CommandElabM Term := do
  let rows ← ks.toArray.mapM fun k => do
    let xs ← k.toArray.mapM optNat
    `([$xs,*])
  `([$rows,*])

/-- The checker with contexts' certificate as an `AssembleCtx.CtxCert` term. -/
def ctxCertTerm (c : CtxCertData) : CommandElabM Term := do
  let rows ← c.ctxs.toArray.mapM fun row => do
    let xs ← row.toArray.mapM fun x => do
      let succ ← x.succ.toArray.mapM fun (t, j) => `(($(num t), $(num j)))
      let labs ← x.labs.toArray.mapM labT
      `({ need := $(num x.need), max := $(num x.max), types := $(← tyList x.types), labs := [$labs,*], succ := [$succ,*], rets := $(← natList x.rets) : $(i `SolidCore.Refinement.Solar.AssembleCtx.Ctx) })
    `([$xs,*])
  let base ← if c.calls then
      `({ offsets := $(← natList c.offsets), needs := [], top := $(← topT c.top), turned := $(← natList c.turned), costs := $(← natList c.costs), rets := $(← natList c.rets), env := $(← boolT c.env), reads := $(← boolT c.reads), calls := Bool.true : $(i `SolidCore.Refinement.Solar.Assemble.Cert) })
    else
      `({ offsets := $(← natList c.offsets), needs := [], top := $(← topT c.top), turned := $(← natList c.turned), costs := $(← natList c.costs), rets := $(← natList c.rets), env := $(← boolT c.env), reads := $(← boolT c.reads) : $(i `SolidCore.Refinement.Solar.Assemble.Cert) })
  `({ base := $base, ctxs := [$rows,*] : $(i `SolidCore.Refinement.Solar.AssembleCtx.CtxCert) })

/-! ## Running declarations in a namespace -/

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Fail unless the constant's axioms are among the standard three. -/
def checkAxioms (n : Name) : CommandElabM Unit := do
  let axs ← liftCoreM <| collectAxioms n
  let bad := axs.toList.filter (!allowedAxioms.contains ·)
  unless bad.isEmpty do
    refuse { kind := "axioms", message := s!"{n} depends on axioms outside [propext, Classical.choice, Quot.sound]: {bad}" }

/-- Elaborate commands inside `namespace ns` with `opens` open. -/
def inNamespace (ns : Name) (opens : Array Ident) (cmds : Array Command) : CommandElabM Unit := do
  let nsId := mkIdent ns
  elabCommand (← `(command|namespace $nsId))
  try
    unless opens.isEmpty do elabCommand (← `(command|open $opens*))
    for c in cmds do elabCommand c
  finally
    elabCommand (← `(command|end $nsId))


/-- The run function, layer and semantics of a stage's kind. -/
def runFn (s : Stage) : Ident :=
  i (if s.kind == .mir then `SolarTV.MIR.Lowered.Module.run else `SolarTV.EVM.Program.run)
def layerFn (s : Stage) : Ident :=
  i (if s.kind == .mir then `SolarTV.MIR.Lowered.moduleLayer else `SolarTV.EVM.Program.layer)
def semFn (s : Stage) : Ident :=
  i (if s.kind == .mir then `SolarTV.mirSem else `SolarTV.evmirSem)

def fuelOfStage (o : Opts) (s : Stage) : Nat := fuelOf s.blocks s.calls o.loops

/-- The standard opens of a stage proof: `sym_exec`'s steps are unhygienic and resolve their
lemmas where they run. -/
def stageOpens (gen : Name) : Array Ident :=
  #[i `SolarTV.Machine, i gen, i `SolarTV.Milestone.W1]

/-- A selector as the hexadecimal literal the driver's text wrote (the same `Expr` as any numeral). -/
def hexLit (n : Nat) : Term := ⟨Syntax.mkNumLit ("0x" ++ String.ofList (Nat.toDigits 16 n))⟩

/-- The selector test of an excluded function: the call's selector word is not `sel`. -/
def exclTest (call : Ident) (sel : Nat) : CommandElabM Term :=
  `(EvmRules.Evm.shr 224 (SolarTV.Machine.calldataWord $call 0) ≠ $(hexLit sel))

/-- The scope of stages that leave out the calls of the excluded selectors: `anyCall` for none, else
the namespace's `scope` (`fun call => t₀ ∧ t₁ ∧ ..`). -/
def scopeDef (call : Ident) (sels : List Nat) : CommandElabM (Option Command) := do
  match sels.reverse with
  | [] => return none
  | s :: rest =>
    let body ← rest.foldlM (fun acc s => do `($(← exclTest call s) ∧ $acc)) (← exclTest call s)
    return some (← `(command| def $(i `scope) : SolarTV.Call → Prop := fun $call => $body))

/-- The run proofs' assumptions from `h : scope call`: `h`, or `h.1 h.2.1 .. h.2.2`. -/
def givenArgs (h : Ident) (n : Nat) : CommandElabM (Array Term) :=
  (List.range n).toArray.mapM fun k => do
    let mut t : Term := ⟨h.raw⟩
    for _ in [0:k] do t ← `(And.right $t)
    if k + 1 < n then t ← `(And.left $t)
    pure t

/-- The present stages of the export without its bytecode, checked to be a lowered MIR, then
one scheduled EVM IR, then EVM IR. -/
def programStages (gen : Name) : CommandElabM (Array (Option Stage)) := do
  let all ← stagesOf gen
  let ps := all.filter fun s => match s with | some s => s.kind != .bytecode | none => true
  match ps[0]? with
  | some (some s) => unless s.kind == .mir do
      refuse { kind := "stages", message := "the first stage is not lowered MIR" }
  | _ => pure ()
  return ps

/-! ## `certify_stage_run` -/

/-- A stage's evaluated program as the route decision reads it (`Cut.Prog.ofMir`, `Cut.Prog.ofEvm`);
none for the bytecode. -/
def stageProg (s : Stage) : CommandElabM (Option Cut.Prog) := do
  match s.kind with
  | .mir => return some (.ofMir (← evalIn SolarTV.MIR.Lowered.Module s.defn))
  | .bytecode => return none
  | _ => return some (.ofEvm (← evalIn SolarTV.EVM.Program.Program s.defn))

/-- Whether the stages' programs have a cycle (`Cut.cutRouteOf`), refused with class `stage_check`
when a program's cycles cannot be read. -/
def stagesLoop (ss : List Stage) : CommandElabM Bool := do
  let mut ps := #[]
  for s in ss do
    if let some p ← stageProg s then ps := ps.push (s.pass, p)
  match Cut.cutRouteOf ps.toList with
  | .ok b => return b
  | .error e => refuse { kind := "stage_check", message := e }

/-- Whether a stage's program has a cycle: a lowered MIR loop header or an EVM IR cycle. -/
def stageLoops (s : Stage) : CommandElabM Bool := stagesLoop [s]

/-- A run equation at a fixed fuel is no stage proof of programs with a back edge: programs that
differ past the fuel satisfy it. Refused (class `stage_check`) unless the iterations are bounded
explicitly (`(loops := K)`, whose end proof then checks the bound); such a stage is proved through cut
points (`certify_stage_cut`, `#certify run_<stage>` on the cut-point route). -/
def refuseCyclic (o : Opts) (ss : List Stage) : CommandElabM Unit := do
  if o.loops != 0 then return
  for s in ss do
    if ← stageLoops s then
      refuse { kind := "stage_check", message := s!"{s.short}: its program has a back edge: a run equation at a fixed fuel holds of programs that differ past the fuel, so the stage is proved through cut points (certify_stage_cut), not by a run at fixed fuel" }

syntax (name := certifyStageRun) "certify_stage_run " ident ident " in " ident (ppSpace certify_opt)* : command

@[command_elab certifyStageRun] def elabStageRun : CommandElab := fun stx => do
  let `(certify_stage_run $gen $stage in $ns $opts*) := stx | throwUnsupportedSyntax
  let o := parseOpts opts
  let gen := gen.getId
  let ps ← programStages gen
  let some k := ps.findIdx? fun s => match s with | some s => s.short == stage.getId | none => false
    | refuse { kind := "input", message := s!"{stage.getId} is not a stage of {gen} in the environment" }
  let some b := ps[k]! | unreachable!
  let anyCalls := ps.any fun s => match s with | some s => s.calls > 0 | none => false
  let hb ← budgetUnder (o.heartbeats.getD (2000000 * (if anyCalls then 4 else 1)))
  let hbT : NumLit := Syntax.mkNumLit (toString hb)
  let call := i `call
  let oo := i `o
  -- The excluded selectors: one assumption each, and both orientations of it, so that the case
  -- split's test of the selector in either order rewrites to false and the excluded path ends.
  let hs : Array Ident := (List.range o.exclude.length).toArray.map fun k => i (Name.mkSimple s!"hsel{k}")
  -- `∀ (hsel0 : t₀) .., goal`: the assumptions as the binders of the driver's statement.
  let withHyps : Term → CommandElabM Term := fun goal =>
    (o.exclude.toArray.zip hs).foldrM (fun (sel, h) acc => do `(∀ ($h : $(← exclTest call sel)), $acc)) goal
  let prune ← hs.mapM fun (h : Ident) => do
    `(tactic| have $(i (h.getId.appendAfter "s")) := Ne.symm $h)
  let close ← `(tactic| certify_stage)
  let intro ← `(tactic| intro $hs*)
  let tacs := (if hs.isEmpty then #[] else #[intro]) ++ prune.push close
  let tac ← `(tactic| ($tacs;*))
  if k == 0 then
    refuseCyclic o [b]
    let name := i (b.short.appendAfter "_ends")
    let cmd ← `(command|set_option maxHeartbeats $hbT:num in
      theorem $name ($oo : SolarTV.Machine.Oracle) ($call : SolarTV.Call) :
          $(← withHyps (← `(($(runFn b) $oo $(i b.defn) $call $(num (fuelOfStage o b))).isSome = true))) := by
        $tac:tactic)
    inNamespace ns.getId (stageOpens gen) #[cmd]
    checkAxioms (ns.getId ++ b.short.appendAfter "_ends")
  else
    let some a := ps[k - 1]! | refuse { kind := "input", message := s!"the stage before {b.short} is not in the environment" }
    refuseCyclic o [a, b]
    let name := i (b.short.appendAfter "_run")
    let cmd ← `(command|set_option maxHeartbeats $hbT:num in
      theorem $name ($oo : SolarTV.Machine.Oracle) ($call : SolarTV.Call) :
          $(← withHyps (← `($(runFn a) $oo $(i a.defn) $call $(num (fuelOfStage o a)) =
            $(runFn b) $oo $(i b.defn) $call $(num (fuelOfStage o b))))) := by
        $tac:tactic)
    inNamespace ns.getId (stageOpens gen) #[cmd]
    checkAxioms (ns.getId ++ b.short.appendAfter "_run")

/-! ## `certify_stages` -/

syntax (name := certifyStages) "certify_stages " ident " as " ident " in " ident (ppSpace certify_opt)* : command

@[command_elab certifyStages] def elabStages : CommandElab := fun stx => do
  let `(certify_stages $gen as $label in $ns $opts*) := stx | throwUnsupportedSyntax
  let o := parseOpts opts
  let gen := gen.getId
  let ps ← programStages gen
  let some stages := ps.mapM id
    | refuse { kind := "input", message := "import every stage of the export (and its run proofs)" }
  unless (stages.filter (·.kind == .sched)).size == 1 do
    refuse { kind := "stages", message := "expected one scheduled EVM IR" }
  let oo := i `o
  let call := i `call
  let h := i `h
  -- The calls the stages are about: every call, or every call but the excluded functions'.
  let scopeCmd ← scopeDef call o.exclude
  let anyCall := if scopeCmd.isSome then i (ns.getId ++ `scope) else i `SolarTV.Milestone.W1.anyCall
  let given ← givenArgs h o.exclude.length
  -- `fun call _ => f o call`, or with exclusions `fun call h => f o call h.1 h.2`.
  let lam : Ident → CommandElabM Term := fun f => do
    let body := Syntax.mkApp f (#[(oo : Term), (call : Term)] ++ given)
    if o.exclude.isEmpty then `(fun $call _ => $body) else `(fun $call $h => $body)
  let mut cmds : Array Command := scopeCmd.toArray
  let mut refs : Array Term := #[]
  let first := stages[0]!
  let last := stages[stages.size - 1]!
  let mut prevEnds : Term ← lam (i (first.short.appendAfter "_ends"))
  for k in [1:stages.size] do
    let a := stages[k - 1]!
    let b := stages[k]!
    let n := num (fuelOfStage o a)
    let m := num (fuelOfStage o b)
    let same : Term ← lam (i (b.short.appendAfter "_run"))
    let stageName := i (Name.mkSimple ("stage_" ++ b.short.toString))
    cmds := cmds.push (← `(command|
      theorem $stageName ($oo : SolarTV.Machine.Oracle) :
          SolarTV.Stage ($(semFn a) $oo) ($(semFn b) $oo) $(i a.defn) $(i b.defn) $anyCall :=
        SolarTV.Milestone.W1.stage_of_runs (A := $(layerFn a)) (B := $(layerFn b)) $n $m $prevEnds $same))
    refs := refs.push (← `(Certify.Stages.refines_of_runs (A := $(layerFn a)) (B := $(layerFn b)) $n $m $prevEnds $same))
    if k + 1 < stages.size then
      let endsName := i (b.short.appendAfter "_ends")
      cmds := cmds.push (← `(command|
        theorem $endsName ($oo : SolarTV.Machine.Oracle) : ∀ $call:ident, $anyCall $call →
            ($(runFn b) $oo $(i b.defn) $call $m).isSome = true :=
          SolarTV.Milestone.W1.ends_of_runs (A := $(layerFn a)) (B := $(layerFn b))
            (o := $oo) (p := $(i a.defn)) (q := $(i b.defn)) (n := $n) (m := $m) $prevEnds $same))
      prevEnds ← `($endsName $oo)
  -- The compilation, and its stages chained through WP refinement.
  let mirs := stages.filter (·.kind == .mir)
  let sched := (stages.find? (·.kind == .sched)).get!
  let evms := stages.filter (·.kind == .evm)
  let mirPasses := (mirs.extract 1 mirs.size).map fun s => (i s.defn : Term)
  let evmPasses := evms.map fun s => (i s.defn : Term)
  cmds := cmds.push (← `(command|
    def $(i `compilation) : SolarTV.Compilation := ⟨$(i first.defn), [$mirPasses,*], $(i sched.defn), [$evmPasses,*]⟩))
  -- refs[k - 1] proves stage k from stage k - 1
  let steps (xs : Array Term) : CommandElabM Term :=
    if xs.isEmpty then `(trivial) else `(⟨$xs,*, trivial⟩)
  let nm := mirs.size
  let mirSteps ← steps (refs.extract 0 (nm - 1))
  let schedRef := refs[nm - 1]!
  let evmSteps ← steps (refs.extract nm refs.size)
  let final := i (label.getId.appendAfter "_mir_to_evmir")
  cmds := cmds.push (← `(command|
    theorem $final ($oo : SolarTV.Machine.Oracle) :
        SolarTV.Stage (SolarTV.mirSem $oo) (SolarTV.evmirSem $oo) $(i first.defn) $(i last.defn) $anyCall :=
      SolarTV.WP.stage_of_refines
        (SolarTV.WP.mir_to_evmir_refines $oo $anyCall $(i (ns.getId ++ `compilation)) $mirSteps $schedRef $evmSteps)))
  inNamespace ns.getId (stageOpens gen) cmds
  for k in [1:stages.size] do
    checkAxioms (ns.getId ++ Name.mkSimple ("stage_" ++ stages[k]!.short.toString))
  checkAxioms (ns.getId ++ label.getId.appendAfter "_mir_to_evmir")

/-! ## `certify_stages_cut` -/

syntax (name := certifyStagesCut) "certify_stages_cut " ident " as " ident " in " ident (&" runs " ident)? : command

/-- The cut-point route's stages module: from each pair's certificates (`<s>_certified` and
`<s>_certified_back`, the cut-point simulations' theorems in the environment), the compilation and
its stages chained through WP refinement (`<label>_mir_to_evmir`), the certificates chained both
ways (`<label>_certified`, `<label>_certified_back`) and, when the final EVM IR's fixed fuel was
proved (`<last>_ends`), `<last>_ends_within` at the fuel that theorem states. -/
@[command_elab certifyStagesCut] def elabStagesCut : CommandElab := fun stx => do
  let `(certify_stages_cut $gen as $label in $ns $[runs $r?]?) := stx | throwUnsupportedSyntax
  let gen := gen.getId
  let N := ns.getId
  -- The namespace of the cut-point proofs (N unless runs M names another).
  let R := match r? with | some m => m.getId | none => N
  let L := label.getId
  let ps ← programStages gen
  let some stages := ps.mapM id
    | refuse { kind := "input", message := "import every stage of the export (and its cut-point proofs)" }
  let oo := i `o
  let call := i `call
  let anyCall := i `SolarTV.Milestone.W1.anyCall
  let first := stages[0]!
  let last := stages[stages.size - 1]!
  let mirs := stages.filter (·.kind == .mir)
  let sched := (stages.find? (·.kind == .sched)).get!
  let evms := stages.filter (·.kind == .evm)
  let cert (s : Stage) (sfx : String) : Term := Syntax.mkApp (i (R ++ s.short.appendAfter sfx)) #[oo]
  let refs : Array Term ← (stages.extract 1 stages.size).mapM fun s =>
    `(SolarTV.WP.refines_iff_certified.mpr $(cert s "_certified"))
  let steps (xs : Array Term) : CommandElabM Term :=
    if xs.isEmpty then `(trivial) else `(⟨$xs,*, trivial⟩)
  let nm := mirs.size
  let mut cmds : Array Command := #[]
  cmds := cmds.push (← `(command|
    def $(i `compilation) : SolarTV.Compilation :=
      ⟨$(i first.defn), [$((mirs.extract 1 nm).map fun s => (i s.defn : Term)),*], $(i sched.defn), [$(evms.map fun s => (i s.defn : Term)),*]⟩))
  cmds := cmds.push (← `(command|
    theorem $(i (L.appendAfter "_mir_to_evmir")) ($oo : SolarTV.Machine.Oracle) :
        SolarTV.Stage (SolarTV.mirSem $oo) (SolarTV.evmirSem $oo) $(i first.defn) $(i last.defn) $anyCall :=
      SolarTV.WP.stage_of_refines (SolarTV.WP.mir_to_evmir_refines $oo $anyCall $(i (N ++ `compilation))
        $(← steps (refs.extract 0 (nm - 1))) $(refs[nm - 1]!) $(← steps (refs.extract nm refs.size)))))
  let mut fwd := cert stages[1]! "_certified"
  for s in stages.extract 2 stages.size do
    fwd ← `(($fwd).trans $(cert s "_certified"))
  let mut back := cert last "_certified_back"
  for s in (stages.extract 1 (stages.size - 1)).reverse do
    back ← `(($back).trans $(cert s "_certified_back"))
  cmds := cmds.push (← `(command|
    theorem $(i (L.appendAfter "_certified")) ($oo : SolarTV.Machine.Oracle) :
        SolarTV.Machine.Certified SolarTV.MIR.Lowered.moduleLayer SolarTV.EVM.Program.layer $oo $(i first.defn) $(i last.defn) $anyCall :=
      $fwd))
  cmds := cmds.push (← `(command|
    theorem $(i (L.appendAfter "_certified_back")) ($oo : SolarTV.Machine.Oracle) :
        SolarTV.Machine.Certified SolarTV.EVM.Program.layer SolarTV.MIR.Lowered.moduleLayer $oo $(i last.defn) $(i first.defn) $anyCall :=
      $back))
  -- The fixed fuel, read off the end proof the stages import.
  let endsName := R ++ last.short.appendAfter "_ends"
  let fuel? : Option Nat ← match (← getEnv).find? endsName with
    | none => pure none
    | some ci => liftTermElabM do
      Meta.forallTelescope ci.type fun _ body => do
        -- (run o p call n).isSome = true
        let some (_, lhs, _) := body.eq? | return none
        let args := lhs.getAppArgs
        let some run := args.back? | return none
        let some n := (← Meta.whnfR run.getAppArgs.back!).rawNatLit? <|> (run.getAppArgs.back!.nat?) | return none
        return some n
  if let some n := fuel? then
    cmds := cmds.push (← `(command|
      theorem $(i (last.short.appendAfter "_ends_within")) ($oo : SolarTV.Machine.Oracle) : ∀ $call:ident, $anyCall $call →
          (SolarTV.EVM.Program.run $oo $(i last.defn) $call $(num n)).isSome = true :=
        fun $call _ => $(i endsName) $oo $call))
  inNamespace N (stageOpens gen) cmds
  checkAxioms (N ++ L.appendAfter "_mir_to_evmir")

end Certify.Stages
