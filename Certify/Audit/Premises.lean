import Lean
import Certify.Audit.Json

/-! # The premise audit of a published statement

A published statement may not rest on a premise it assumes instead of proving
(docs/CERTIFICATION_TARGET.md, "Premises"). `audit` walks the statement's value with polarity,
unfolding Prop-valued definitions, projections and the fields of Prop structures (`And`,
`Exists`, `Iff`, the certified shapes) one step at a time, and finds every occurrence of a
registered premise:

* a **runner premise** (`StaticRunner`, `CalleesRun*`, `EcrecoverAgree`, …: a named hypothesis on
  the runner of messages, the callees or a model's agreement with EthLib) may occur only where the
  statement claims it. Where the statement assumes it (a hypothesis, at any depth), it is refused:
  the premise must be proved, not assumed.
* a **witness premise** (storage-hash separation, `HashScope*`, an environment or world premise
  such as `CallEnvOk`) may be assumed only with a kernel-checked satisfiable instance: a theorem,
  among the candidates the caller passes (check-final: the theorems of the run's own modules in
  final's constant closure, which the kernel replay checks), whose type is the instance the
  audit builds, `∃ x₁ … xₙ, H₁ ∧ … ∧ Hₖ ∧ H`, where `H` is the hypothesis the premise occurs in,
  `x₁ … xₙ` are the binders of the statement `H` depends on and `H₁ … Hₖ` the statement's
  hypotheses, before and after `H` on its spine, that constrain them; or a claim the statement itself entails outright (outside every
  binder and hypothesis, and never one branch of a disjunction) that is that instance. Without one it is refused, and the refusal prints
  the instance to prove.
* a premise in any other position (inside data, a decision, an indexed or recursive inductive, past
  the unfolding budget) is refused: its polarity is unknown.

Premises are recognised by name (the registry below and the name patterns of `kindByName`) and by
the repository's convention for them, a docstring that says "Named hypothesis". The registry is
the one place to add a premise. -/

namespace Certify.Audit.Premises

open Lean Meta

/-- What a premise needs before a statement may assume it. -/
inductive Kind where
  /-- Must be proved: never assumed. -/
  | runner
  /-- May be assumed with a kernel-checked satisfiable instance. -/
  | witness
  deriving BEq, Repr, Inhabited

def Kind.toString : Kind → String
  | .runner => "runner"
  | .witness => "witness"

/-- The premises named so far (docs/CERTIFICATION_TARGET.md, E5 and "Hash premises"). -/
def registry : List (Name × Kind) :=
  [(`SolidCore.Refinement.Solar.AssembleCallSeg.StaticRunner, .runner),
   (`SolidCore.Refinement.Solar.AssembleCallSeg.CalleesRun, .runner),
   (`SolidCore.Refinement.Solar.AssembleCallSeg.CalleesRunR, .runner),
   (`SolidCore.Refinement.Solar.AssembleCallIn.CalleesRunIn, .runner),
   (`SolidCore.Refinement.Solar.AssembleCallOpen.CalleesRunOpen, .runner),
   (`SolidCore.Refinement.Solar.AssembleRevertCall.CalleesRunE, .runner),
   (`SolidCore.Refinement.Solar.AssembleCallPre.EcrecoverAgree, .runner),
   (`SolidCore.Refinement.Solar.AssembleCallStaticRunner.OutputRunner, .runner),
   (`SolidCore.Refinement.Solar.AssembleCallCut.OutputFits, .runner),
   (`SolidCore.Refinement.Solar.AssembleCallCut.StaticNoLogs, .runner),
   (`SolidCore.Refinement.Solar.AssembleCreateRunF.SitesRun, .runner),
   (`SolidCore.Refinement.Solar.AssembleCallValueSeg.CallOk, .runner),
   (`SolidCore.Refinement.Solar.AssembleCreateSeg.CreateOk, .runner),
   (`SolidCore.Refinement.Shapes.CallEnvOk, .witness),
   (`SolidCore.Refinement.Shapes.CallWorldOk, .witness),
   (`SolidCore.Verify.Spec.TrustedBase.KeccakSeparated, .witness),
   (`SolidCore.Verify.Spec.SlotsSeparated, .witness),
   (`SolidCore.Verify.Spec.MapSlotsSeparated, .witness),
   (`SolidCore.Verify.Spec.NestedSlotsSeparated, .witness),
   (`SolidCore.Verify.Spec.HashScope, .witness),
   (`SolidCore.Verify.Spec.MapScope, .witness),
   (`SolidCore.Verify.Spec.ScopedSep, .witness),
   (`SolidCore.Verify.Spec.SeparatedBy, .witness),
   (`SolidCore.Verify.Spec.KeccakSep, .witness),
   (`SolidCore.Verify.Spec.UniversalTransferSep, .witness)]

/-- The last component of a name. -/
def lastStr : Name → String
  | .str _ s => s
  | _ => ""

/-- The kind a premise's name gives it: the registry, then the name patterns. -/
def kindByName (n : Name) : Option Kind :=
  match registry.lookup n with
  | some k => some k
  | none =>
    let s := lastStr n
    if s.endsWith "Separated" || s.startsWith "HashScope" || s.startsWith "HashSep" ||
        s.startsWith "KeccakSep" || s.endsWith "ScopedSep" || s.startsWith "SeparatedBy" ||
        s.endsWith "Apart" || s.startsWith "KeccakModel" || s.endsWith "TransferSep" ||
        s.endsWith "EnvOk" || s.endsWith "WorldOk" || s.endsWith "Footprint" then some .witness
    else if s.endsWith "Runner" || s.startsWith "CalleesRun" || s.endsWith "Agree" then some .runner
    else none

/-- The audit's state: the kinds and mentions already computed. -/
structure Cache where
  kinds : Std.HashMap Name (Option Kind) := {}
  mentions : Std.HashMap Name Bool := {}

/-- One occurrence of a premise. -/
structure Finding where
  premise : Name
  kind : Kind
  /-- `claim` (proved by the statement), `hypothesis` (assumed) or `unknown`. -/
  position : String
  /-- Where it occurs, outermost first. -/
  path : List String
  /-- For an assumed witness premise: the instance to prove, and the theorem that proves it. -/
  instance? : Option String := none
  witness? : Option Name := none
  /-- The instance itself, closed, until the witnesses are looked up. -/
  inst? : Option Expr := none
  deriving Inhabited

/-- Refused: assumed runner premises, unwitnessed witness premises, unknown positions. -/
def Finding.refused (f : Finding) : Bool :=
  f.position == "unknown" || (f.position == "hypothesis" &&
    (f.kind == .runner || f.witness?.isNone))

def Finding.describe (f : Finding) : String :=
  let where_ := " ".intercalate (f.path.map (s!"[{·}]"))
  let base := s!"{f.kind.toString} premise {f.premise} is a {f.position} at {where_}"
  match f.position, f.kind, f.instance?, f.witness? with
  | "hypothesis", .witness, some i, some w => base ++ s!"; satisfiable instance {i} proved by {w}"
  | "hypothesis", .witness, some i, none =>
    base ++ s!"; no theorem of the run proves its satisfiable instance {i}"
  | "hypothesis", .witness, none, _ => base ++ "; its satisfiable instance could not be built"
  | "hypothesis", .runner, _, _ => base ++ "; a runner premise must be proved, not assumed"
  | "unknown", _, _, _ => base ++ "; its polarity is unknown (inside data, a decision or an inductive family, or past the unfolding budget)"
  | _, _, _, _ => base

/-- A finding as check-final reports it (the `premises` probe), encoded and decoded by the derived
instances only. -/
structure Row where
  premise : String
  kind : String
  position : String
  refused : Bool
  path : Array String
  «instance» : Option String := none
  witness : Option String := none
  deriving ToJson, FromJson, Inhabited

def Finding.toRow (f : Finding) : Row :=
  { premise := f.premise.toString, kind := f.kind.toString, position := f.position,
    refused := f.refused, path := f.path.toArray, «instance» := f.instance?,
    witness := f.witness?.map toString }

/-- check-final's result as far as the premises go, decoded from its JSON line in one step. -/
structure Verdict where
  ok : Bool
  error : Option String := none
  premises : Option (Array Row) := none
  deriving FromJson, Inhabited

/-- Lean's JSON as the audit commands' ordered JSON (an object's keys sorted, as Lean keeps them). -/
partial def jvalOf : Json → JVal
  | .null => .null
  | .bool b => .bool b
  | .num n => if n.exponent == 0 then .num n.mantissa else .str (toString n)
  | .str s => .str s
  | .arr xs => .arr (xs.map jvalOf)
  | .obj kvs => .obj (kvs.foldl (fun acc k v => acc.push (k, jvalOf v)) #[])

def Finding.toJVal (f : Finding) : JVal := jvalOf (toJson f.toRow)

/-- Where the walk is. `locals` are the binders and hypothesis proofs of the statement's own
spine (outside every hypothesis); `root?` is the hypothesis the walk is inside, with the spine's
locals at it. -/
structure Pos where
  pol : Bool := true
  locals : Array Expr := #[]
  root? : Option (Option Expr) := none
  path : List String := []
  fuel : Nat := 400
  /-- The statement entails what is walked: false below a disjunct (a constructor of an inductive
  with several), so that no branch is taken for a fact. -/
  entailed : Bool := true

/-- What the walk collects: the findings, and the statement's closed claims (the propositions
it asserts outright, outside every binder and hypothesis), which are witnesses too. -/
structure Out where
  findings : Array Finding := #[]
  facts : Array Expr := #[]

abbrev AuditM := StateRefT Cache (StateRefT Out MetaM)

def push (f : Finding) : AuditM Unit :=
  liftM (m := StateRefT Out MetaM) (modify fun o => { o with findings := o.findings.push f })

def fact (e : Expr) : AuditM Unit :=
  liftM (m := StateRefT Out MetaM) (modify fun o => { o with facts := o.facts.push e })

/-- Whether a type is a proposition-valued family, `∀ x₁ … xₙ, Prop`, read syntactically. -/
def resultIsProp : Expr → Bool
  | .forallE _ _ b _ => resultIsProp b
  | .mdata _ e => resultIsProp e
  | .sort u => u == .zero
  | _ => false

/-- The kind of a constant: by name, then by a "Named hypothesis" docstring on a definition. Only a
proposition-valued constant is a premise (outside the registry): a name pattern or a docstring on
data, such as EthLib's `MessageRunner` type, names no premise. -/
def kindOf (c : Name) : AuditM (Option Kind) := do
  if let some k := (← get).kinds[c]? then return k
  let propValued := match (← getEnv).find? c with
    | some ci => resultIsProp ci.type
    | none => false
  let k ← match kindByName c with
    | some k => pure (if (registry.lookup c).isSome || propValued then some k else none)
    | none =>
      match (← getEnv).find? c with
      | some (.defnInfo _) | some (.opaqueInfo _) =>
        match ← findDocString? (← getEnv) c with
        | some d => pure (if propValued && (d.splitOn "Named hypothes").length > 1 then some .runner else none)
        | none => pure none
      | _ => pure none
  modify fun s => { s with kinds := s.kinds.insert c k }
  return k

/-- Whether a constant reaches a premise through the definitions, opaque values and inductive
types it is built from (theorems, whose proofs say nothing of a statement's meaning, are not
followed). -/
partial def mentions (c : Name) : AuditM Bool := do
  if let some b := (← get).mentions[c]? then return b
  if (← kindOf c).isSome then
    modify fun s => { s with mentions := s.mentions.insert c true }
    return true
  -- Cycles (mutual inductives, recursive definitions) are cut by assuming false while in progress.
  modify fun s => { s with mentions := s.mentions.insert c false }
  let env ← getEnv
  let exprs : List Expr := match env.find? c with
    | some (.defnInfo d) => [d.type, d.value]
    | some (.opaqueInfo d) => [d.type, d.value]
    | some (.axiomInfo d) => [d.type]
    | some (.inductInfo d) => d.type :: d.ctors.filterMap fun k => (env.find? k).map (·.type)
    | some (.ctorInfo d) => [d.type, .const d.induct []]
    | _ => []
  let mut b := false
  for e in exprs do
    for k in e.getUsedConstants do
      if k != c && (← mentions k) then
        b := true
        break
    if b then break
  modify fun s => { s with mentions := s.mentions.insert c b }
  return b

def mentionsE (e : Expr) : AuditM Bool := do
  for k in e.getUsedConstants do
    if ← mentions k then return true
  return false

/-- Weak head normal form that stops at a premise: beta, projections and one definition at a
time, never unfolding a premise itself (whose body would hide it). -/
partial def whnfStop (e : Expr) (fuel : Nat := 256) : AuditM Expr := do
  if fuel == 0 then return e
  let e ← whnfCore e
  match e.getAppFn with
  | .const c _ =>
    if (← kindOf c).isSome then return e
    match (← getEnv).find? c with
    | some (.defnInfo _) =>
      match ← unfoldDefinition? e with
      | some e' => whnfStop e' (fuel - 1)
      | none => return e
    | _ => return e
  | f@(.proj ..) =>
    match ← reduceProj? f with
    | some f' => whnfStop (mkAppN f' e.getAppArgs) (fuel - 1)
    | none => return e
  | _ => return e

/-- Whether a term in a data position reaches a premise once reduced: its head is put in weak
head normal form (stopping at a premise), constructors are looked through, and anything else that
mentions a premise counts. -/
partial def dataMentions (e : Expr) (depth : Nat := 64) : AuditM Bool := do
  unless ← mentionsE e do return false
  if depth == 0 then return true
  let e' ← whnfStop e
  match e'.getAppFn with
  | .const c _ =>
    if (← kindOf c).isSome then return true
    if let some (.ctorInfo _) := (← getEnv).find? c then
      for a in e'.getAppArgs do
        if ← dataMentions a (depth - 1) then return true
      return false
    mentionsE e'
  | .lit _ => return false
  | _ => mentionsE e'

/-- The premises a term mentions by name, else the constants that reach one. -/
def premisesIn (e : Expr) : AuditM (List Name) := do
  let mut out := []
  for k in e.getUsedConstants do
    if (← kindOf k).isSome then out := k :: out
  if out.isEmpty then
    for k in e.getUsedConstants do
      if ← mentions k then out := k :: out
  return out

/-- The free variables of a term. -/
def fvarsOf (e : Expr) : MetaM (Std.HashSet FVarId) := do
  let r ← IO.mkRef ({} : Std.HashSet FVarId)
  e.forEach fun x => if x.isFVar then r.modify (·.insert x.fvarId!) else pure ()
  r.get

/-- The satisfiable instance a hypothesis needs: `∃ x₁ … xₙ, H₁ ∧ … ∧ Hₖ ∧ H` over the spine's
binders `H` depends on, with the spine's hypotheses that constrain them (`H` alone when it is
closed). -/
def instanceOf (locals : Array Expr) (h : Expr) (self? : Option Expr := none) : MetaM Expr := do
  let mut keep : Std.HashSet FVarId ← fvarsOf h
  let types ← locals.mapM fun x => do return (x, ← inferType x)
  let mut changed := true
  while changed do
    changed := false
    for (x, t) in types.reverse do
      let id := x.fvarId!
      let tfv ← fvarsOf t
      let constrains := (← isProp t) && tfv.toList.any keep.contains
      if keep.contains id || constrains then
        let before := keep.size
        keep := tfv.fold (init := keep.insert id) fun s y => s.insert y
        if keep.size != before then changed := true
  let used := locals.filter fun x => keep.contains x.fvarId!
  let mut hyps := #[]
  let mut binders := #[]
  for x in used do
    let t ← inferType x
    if ← isProp t then hyps := hyps.push t else binders := binders.push x
  let body := hyps.foldr (fun a b => mkApp2 (mkConst ``And) a b) h
  -- A hypothesis that a later binder or hypothesis depends on as a proof cannot be conjoined.
  for x in used do
    if (← isProp (← inferType x)) && body.containsFVar x.fvarId! then
      throwError "a hypothesis is used as a proof"
  if let some me := self? then
    if body.containsFVar me.fvarId! then throwError "a later hypothesis uses the premise's proof"
  let mut out := body
  for x in binders.reverse do
    let t ← inferType x
    let u ← getLevel t
    let l ← mkLambdaFVars #[x] out
    let l := match l with
      | .lam n ty b bi => .lam n.eraseMacroScopes ty b bi
      | l => l
    out := mkApp2 (mkConst ``Exists [u]) t l
  if out.hasFVar then throwError "the instance depends on a variable outside the statement's spine"
  return out

/-- The candidate witnesses: the theorems (name and type) of `closure` (final's constant closure,
which the kernel replay checks) declared by a module `sel` picks. A theorem outside the closure is
never replayed, so it is never a witness. -/
def candidatesIn (env : Environment) (closure : Std.HashMap Name ConstantInfo) (sel : Name → Bool) :
    Array (Name × Expr) := Id.run do
  let mut out := #[]
  for (n, ci) in closure do
    if let .thmInfo t := ci then
      if t.levelParams.isEmpty then
        if let some i := env.getModuleIdxFor? n then
          if let some m := env.header.moduleNames[i.toNat]? then
            if sel m then out := out.push (n, t.type)
  return out.qsort fun a b => a.1.toString < b.1.toString

/-- The candidate whose type is `inst`: syntactically, else up to definitional unfolding. A type
that names a constant the audit's environment lacks is no witness. -/
def witnessFor (inst : Expr) (candidates : Array (Name × Expr)) (facts : Array Expr) :
    MetaM (Option Name) := do
  for f in facts do
    if f.consumeMData == inst then return some `statement_claim
  for (c, ty) in candidates do
    if ty == inst then return some c
  for f in facts do
    let ok ← try withTransparency .instances (isDefEq f inst) catch _ => pure false
    if ok then return some `statement_claim
  for (c, ty) in candidates do
    if ty.getAppFn.constName? == inst.getAppFn.constName? then
      let ok ← try withTransparency .default (isDefEq ty inst) catch _ => pure false
      if ok then return some c
  return none

def record (p : Pos) (c : Name) (k : Kind) : AuditM Unit := do
  let position := if p.pol then "claim" else "hypothesis"
  let mut f : Finding := { premise := c, kind := k, position, path := p.path.reverse }
  if !p.pol && k == .witness then
    if let some (some inst) := p.root? then
      let txt ← withOptions (fun o => o.setBool `pp.funBinderTypes true) (ppExpr inst)
      f := { f with instance? := some (toString txt), inst? := some inst }
  push f

def unknown (p : Pos) (e : Expr) : AuditM Unit := do
  for c in ← premisesIn e do
    let k := ((← kindOf c).getD .runner)
    push { premise := c, kind := k, position := "unknown", path := p.path.reverse }

/-- One step of unfolding a Prop: beta, projections of reducible structures, one definition. -/
def step (e : Expr) : MetaM (Option Expr) := do
  let e' ← whnfCore e
  if e' != e then return some e'
  match e.getAppFn with
  | .const c _ =>
    match (← getEnv).find? c with
    | some (.defnInfo _) => unfoldDefinition? e
    | _ => return none
  | f@(.proj ..) =>
    match ← reduceProj? f with
    | some f' => return some (mkAppN f' e.getAppArgs).headBeta
    | none => return none
  | _ => return none

/-- The hypotheses and binders that follow a point of the statement's spine: its foralls, through
definitions that are no premise (one step at a time), stopping at a premise, an inductive or what
does not unfold. `k` runs inside their scope. -/
partial def telescopeStop (e : Expr) (fuel : Nat) (acc : Array Expr)
    (k : Array Expr → AuditM (Option Expr)) : AuditM (Option Expr) := do
  if fuel == 0 then return ← k acc
  match e.consumeMData with
  | .forallE n t b bi =>
    withLocalDecl n bi t fun x => telescopeStop (b.instantiate1 x) (fuel - 1) (acc.push x) k
  | e =>
    match e.getAppFn with
    | .const c _ =>
      if (← kindOf c).isSome then return ← k acc
      if let some (.inductInfo _) := (← getEnv).find? c then return ← k acc
      match ← step e with
      | some e' => telescopeStop e' (fuel - 1) acc k
      | none => k acc
    | _ => k acc

/-- The satisfiable instance a hypothesis of the spine needs, `e` being the forall it is the
binder of: the binders before it (`locals`) and after it, closed under the hypotheses before and
after it that constrain them, so that no later constraint on the same binder is left out. None
when it cannot be built (the refusal says so). -/
def spineInst (locals : Array Expr) (e : Expr) : AuditM (Option Expr) := do
  let .forallE n t b bi := e.consumeMData | return none
  withLocalDecl n bi t fun h =>
    telescopeStop (b.instantiate1 h) 256 #[] fun later => do
      try some <$> instantiateMVars (← instanceOf (locals ++ later) t (some h))
      catch _ => pure none

mutual

/-- Walk a proposition with polarity `p.pol`. -/
partial def walk (candidates : Array (Name × Expr)) (p : Pos) (e : Expr) : AuditM Unit := do
  let e := e.consumeMData
  unless ← mentionsE e do return
  if p.fuel == 0 then return ← unknown p e
  let p := { p with fuel := p.fuel - 1 }
  if p.entailed && p.pol && p.root?.isNone && p.locals.isEmpty && !e.hasLooseBVars && !e.hasFVar then
    fact e
  match e with
  | .forallE n t b bi =>
    if ← isProp t then
      -- An implication (or a binder over proofs): `t` is a hypothesis.
      let root? ← match p.root? with
        | some r => pure (some r)
        | none => if p.pol then pure (some (← spineInst p.locals e)) else pure none
      walk candidates { p with pol := !p.pol, root?, path := s!"hypothesis {n}" :: p.path } t
      withLocalDecl n bi t fun h => do
        let locals := if p.root?.isNone && p.pol then p.locals.push h else p.locals
        walk candidates { p with locals } (b.instantiate1 h)
    else
      if ← dataMentions t then unknown { p with path := s!"type of {n}" :: p.path } t
      withLocalDecl n bi t fun x => do
        let locals := if p.root?.isNone then p.locals.push x else p.locals
        walk candidates { p with locals, path := s!"∀ {n}" :: p.path } (b.instantiate1 x)
  | .letE n _ v b _ => walk candidates { p with path := s!"let {n}" :: p.path } (b.instantiate1 v)
  | _ =>
    match e.getAppFn with
    | .const c _ =>
      if let some k ← kindOf c then
        return ← record p c k
      match (← getEnv).find? c with
      | some (.inductInfo iv) => walkInductive candidates p e iv
      | _ =>
        match ← step e with
        | some e' => walk candidates { p with path := s!"unfold {c}" :: p.path } e'
        | none => unknown p e
    | .proj .. | .lam .. =>
      match ← step e with
      | some e' => walk candidates p e'
      | none => unknown p e
    | _ =>
      -- A local predicate applied to arguments: only its arguments can carry a premise.
      for a in e.getAppArgs do
        if ← dataMentions a then unknown p a

/-- The fields of a Prop inductive's constructors, with the inductive's polarity: a structure is
a conjunction of its fields, several constructors a disjunction. Indexed or recursive families
are not looked into, so one whose constructors reach a premise is refused as unknown. -/
partial def walkInductive (candidates : Array (Name × Expr)) (p : Pos) (e : Expr) (iv : InductiveVal) :
    AuditM Unit := do
  let args := e.getAppArgs
  if iv.isRec || iv.numIndices > 0 || args.size != iv.numParams then
    for a in args do
      if ← dataMentions a then unknown p a
    -- Its constructors' fields are not walked, so a premise among them has no known polarity.
    if ← mentions iv.name then
      unknown { p with path := s!"inductive {iv.name}" :: p.path } (mkConst iv.name)
    return
  let lvls := e.getAppFn.constLevels!
  -- Several constructors are a disjunction: none of their fields is entailed.
  let p := if iv.ctors.length == 1 then p else { p with entailed := false }
  for k in iv.ctors do
    let some (.ctorInfo cv) := (← getEnv).find? k | continue
    let ty ← instantiateForall (cv.type.instantiateLevelParams cv.levelParams lvls) args
    walkFields candidates p k ty

partial def walkFields (candidates : Array (Name × Expr)) (p : Pos) (ctor : Name) (ty : Expr) :
    AuditM Unit := do
  match ty.consumeMData with
  | .forallE n t b bi =>
    let t := t.headBeta
    let field := s!"{ctor}.{n}"
    if ← isProp t then
      walk candidates { p with path := s!"field {field}" :: p.path } t
      withLocalDecl n bi t fun h => walkFields candidates p ctor (b.instantiate1 h)
    else
      if ← dataMentions t then unknown { p with path := s!"field {field}" :: p.path } t
      withLocalDecl n bi t fun x => do
        let locals := if p.root?.isNone then p.locals.push x else p.locals
        walkFields candidates { p with locals, path := s!"∃ {n}" :: p.path } ctor
          (b.instantiate1 x)
  | _ => return

end

/-- The audit of a statement: every premise occurrence, and why the statement is refused, if it
is. `candidates` are the theorems a witness may be (the run's generated modules). -/
def audit (stmt : Expr) (candidates : Array (Name × Expr)) : MetaM (Array Finding × Option String) := do
  let ((_, _), out) ← ((walk candidates {} stmt).run {}).run {}
  let fs ← out.findings.mapM fun f => do
    match f.inst? with
    | some i => return { f with witness? := ← witnessFor i candidates out.facts, inst? := none }
    | none => return f
  let bad := fs.filter (·.refused)
  if bad.isEmpty then return (fs, none)
  return (fs, some ("the statement rests on a premise it does not prove: " ++
    "; ".intercalate (bad.toList.map (·.describe))))

/-- The audit in an environment, as `check-final` runs it. -/
def auditIO (env : Environment) (stmt : Expr) (candidates : Array (Name × Expr)) :
    IO (Array Finding × Option String) := do
  let act : MetaM (Array Finding × Option String) := audit stmt candidates
  let (r, _) ← (act.run' {} {}).toIO
    { fileName := "check-final", fileMap := default, maxHeartbeats := 0 } { env }
  return r

/-! ## `#certify_premises NAME`: the audit of one constant, in a file -/

open Elab Command in
/-- `#certify_premises NAME` audits NAME's value if it is a Prop definition, else its type, with
the theorems of NAME's namespace as candidate witnesses; it logs every finding and is an error
when the audit refuses. -/
elab "#certify_premises " id:ident : command => do
  let n ← liftCoreM (realizeGlobalConstNoOverload id)
  let env ← getEnv
  let some ci := env.find? n | throwError "unknown constant {n}"
  let stmt : Expr := match ci with
    | .defnInfo d => if d.type.isProp then d.value else d.type
    | _ => ci.type
  let ns := n.getPrefix
  let candidates := env.constants.fold (init := #[]) fun acc k v =>
    match v with
    | .thmInfo t => if ns.isPrefixOf k && t.levelParams.isEmpty then acc.push (k, t.type) else acc
    | _ => acc
  let (fs, err?) ← liftTermElabM (audit stmt candidates)
  for f in fs do logInfo m!"{f.describe}"
  if fs.isEmpty then logInfo m!"no premise"
  if let some e := err? then throwError e

end Certify.Audit.Premises
