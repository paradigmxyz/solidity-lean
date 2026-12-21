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
  such as `CallEnvOk`) may be assumed only when the statement's instance covers it and is
  witnessed. The instance (`sat`, also the non-vacuity obligation of Certify/Audit/NonVacuity.lean)
  is one assignment satisfying every hypothesis of the statement together, with the constraints
  beside them. The instance is built only where every hypothesis it reaches is opened: across an
  atom whose arguments reach a premise it refuses, so a built instance holds the hypothesis every
  such premise sits in. A certified shape's valid calls are the exception, proved
  satisfiable. It is witnessed by a theorem among the candidates the caller passes (the run's own
  modules), by a claim the statement entails outright, or by the checked non-vacuity companion.
  Otherwise the statement is refused, and the refusal prints the instance to prove.
* an **invariant premise** (`CleanHigh`: clean high bits of lone sub-word slots, Verify/
  ShapeCleanHigh.lean) may be assumed only where the statement claims, outright, `StorageInvariant`
  with the premise's predicate: the constructor's storage satisfies it and every successful call
  keeps it. check-final also refuses it for bytes containing DELEGATECALL, CALLCODE or SELFDESTRUCT.
* a premise in any other position (inside data, a decision, an indexed or recursive inductive, past
  the unfolding budget) is refused: its polarity is unknown.

check-final passes no candidates: a witness premise there is covered by the statement's checked
non-vacuity companion (Certify/Audit/NonVacuity.lean) or refused. The candidate search remains for
`#certify_premises`.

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
  /-- A restriction to reachable storage: may be assumed only as the `cleanValid` conjunct of a
  certified shape's valid calls, where the statement also claims, beside that shape, that it is a
  storage invariant of the shape's own semantics, program and valid calls (`StorageInvariant`)
  from the storage a lifecycle statement of that program and code deploys, and only for the
  certified runtime bytes, with no DELEGATECALL, CALLCODE or SELFDESTRUCT. -/
  | invariant
  deriving BEq, Repr, Inhabited

def Kind.toString : Kind → String
  | .runner => "runner"
  | .witness => "witness"
  | .invariant => "invariant"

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
   (`SolidCore.Spec.TrustedBase.KeccakSeparated, .witness),
   (`SolidCore.Spec.SlotsSeparated, .witness),
   (`SolidCore.Spec.MapSlotsSeparated, .witness),
   (`SolidCore.Spec.NestedSlotsSeparated, .witness),
   (`SolidCore.Spec.HashScope, .witness),
   (`SolidCore.Spec.MapScope, .witness),
   (`SolidCore.Spec.ScopedSep, .witness),
   (`SolidCore.Spec.SeparatedBy, .witness),
   (`SolidCore.Spec.KeccakSep, .witness),
   (`SolidCore.Spec.UniversalTransferSep, .witness),
   (`SolidCore.Spec.FootprintSep, .witness),
   (`SolidCore.Refinement.Shapes.CleanHigh, .invariant)]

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
  /-- Whether a constant reaches the lifecycle statement (`lifecycleClaim`). -/
  life : Std.HashMap Name Bool := {}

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
  /-- For an invariant premise: its first argument (the predicate's parameter), when closed. -/
  invArg? : Option Expr := none
  /-- For an assumed invariant premise: the asserted certified shape whose valid calls it is in,
  with the spine's locals there. -/
  invShape? : Option (Expr × Array Expr) := none
  /-- For an invariant premise the statement proves: the code of the certified shape it is bound
  to, when closed (check-final binds the bytes it scans to it). -/
  invCode? : Option Expr := none
  /-- For an assumed invariant premise: it is the conjunct of `cleanValid R lone call` in the valid
  calls of the asserted certified shape `invShape?`, about the call those valid calls are applied to. -/
  invExact : Bool := false
  /-- For an assumed invariant premise: the `StorageInvariant` claim whose own valid calls (its `step`
  hypothesis) it is the `cleanValid` conjunct of. -/
  invClaimOf? : Option Nat := none
  /-- For an invariant premise the statement proves: the creation code and constructor argument words
  of the lifecycle statement that binds it, when closed (check-final binds them to the run's). -/
  invLife? : Option (Expr × Expr) := none
  /-- For an assumed witness premise: why the statement's instance covers it (its hypothesis is a
  conjunct of the instance, or the valid calls of a shape that proves its own `inhabited`), or
  none when it does not. -/
  covered? : Option String := none
  deriving Inhabited

/-- Refused: assumed runner premises, witness premises the statement's instance does not cover or
that no theorem witnesses, unknown positions. -/
def Finding.refused (f : Finding) : Bool :=
  f.position == "unknown" || (f.position == "hypothesis" &&
    (f.kind == .runner || (f.kind == .invariant && f.witness?.isNone) ||
      (f.kind == .witness && (f.covered?.isNone || f.witness?.isNone))))

def Finding.describe (f : Finding) : String :=
  let where_ := " ".intercalate (f.path.map (s!"[{·}]"))
  let base := s!"{f.kind.toString} premise {f.premise} is a {f.position} at {where_}"
  match f.position, f.kind, f.instance?, f.witness? with
  | "hypothesis", .invariant, _, some w => base ++ s!"; proved a storage invariant by {w}"
  | "hypothesis", .invariant, _, none =>
    base ++ (if f.invShape?.isNone && f.invClaimOf?.isNone then
      "; assumed as a premise, not proved invariant: only the conjunct of SolidCore.Refinement.Shapes.cleanValid R lone call in an asserted certified shape's valid calls, about that call's own storage, can be"
    else if f.invClaimOf?.isSome then
      "; assumed as a premise, not proved invariant: the StorageInvariant whose valid calls assume it is bound to no certified shape"
    else
      "; assumed as a premise, not proved invariant: the statement claims, beside the certified shape whose valid calls assume it, no StorageInvariant of that shape's semantics, program and valid calls with this predicate, from the storage a lifecycle statement (Verify.Lifecycle.Statement) of that program and the shape's code deploys")
  | "hypothesis", .witness, _, _ =>
    if f.covered?.isNone then
      base ++ "; the statement's instance does not cover it (its hypothesis is no conjunct of the instance and no shape's valid calls)"
    else match f.instance?, f.witness? with
      | some i, some w => base ++ s!"; satisfiable instance {i} proved by {w}"
      | some i, none => base ++ s!"; no theorem of the run proves its satisfiable instance {i}"
      | none, _ => base ++ "; its satisfiable instance could not be built"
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
  /-- The hypothesis of the spine the walk is inside (its free variables are `locals`). -/
  root? : Option Expr := none
  /-- The valid calls of the innermost certified shape the walk is inside, which carries its own
  `inhabited` field. -/
  shapeValid? : Option Expr := none
  /-- Inside a certified shape (an atom of the instance), asserted or not. -/
  inShape : Bool := false
  /-- The innermost asserted certified shape the walk is inside, with the spine's binders there. -/
  shape? : Option (Expr × Array Expr) := none
  /-- The spine's binders and hypotheses (not the proofs of sibling claims): what a claim made
  here is conditional on. -/
  binders : Array Expr := #[]
  /-- The `StorageInvariant` claim the walk is inside: its occurrence (index in `Out.invClaims`) and itself. -/
  invClaim? : Option (Nat × Expr) := none
  path : List String := []
  fuel : Nat := 400
  /-- The statement entails what is walked: false below a disjunct (a constructor of an inductive
  with several), so that no branch is taken for a fact. -/
  entailed : Bool := true
  /-- Below a binder or a hypothesis of the spine: no claim here is the statement's outright. -/
  bound : Bool := false
  /-- The data binder introduced last inside the innermost certified shape or StorageInvariant claim
  the walk is inside: the call its valid calls are about. -/
  callBinder? : Option Expr := none
  /-- The call binder in force where the hypothesis the walk is inside was introduced. -/
  hypCall? : Option Expr := none
  /-- Inside the hypothesis the walk is in, reached through its conjuncts only: under no implication
  or binder of the hypothesis itself, whose consequent the hypothesis does not assert. -/
  required : Bool := true

/-- What the walk collects: the findings, and the statement's closed claims (the propositions
it asserts outright, outside every binder and hypothesis), which are witnesses too. -/
structure Out where
  findings : Array Finding := #[]
  facts : Array Expr := #[]
  /-- The statement's claims of `StorageInvariant` on its positive spine, entailed, with the local
  context and the spine's binders where each is claimed. -/
  invClaims : Array (LocalContext × Array Expr × Expr) := #[]
  /-- The statement's lifecycle claims (`Verify.Lifecycle.Statement`) on its positive spine, the same way. -/
  lifeClaims : Array (LocalContext × Array Expr × Expr) := #[]

abbrev AuditM := StateRefT Cache (StateRefT Out MetaM)

def push (f : Finding) : AuditM Unit :=
  liftM (m := StateRefT Out MetaM) (modify fun o => { o with findings := o.findings.push f })

def fact (e : Expr) : AuditM Unit :=
  liftM (m := StateRefT Out MetaM) (modify fun o => { o with facts := o.facts.push e })

/-- The structure a statement claims to prove a restriction to reachable storage. -/
def invariantClaim : Name := `SolidCore.Refinement.Shapes.StorageInvariant

/-- Records a claim of `StorageInvariant`, returning its occurrence. -/
def invClaim (locals : Array Expr) (e : Expr) : AuditM Nat := do
  let lctx ← getLCtx
  liftM (m := StateRefT Out MetaM) do
    let o ← get
    set { o with invClaims := o.invClaims.push (lctx, locals, e) }
    return o.invClaims.size

/-- The one form in which a statement may assume the invariant premise: `cleanValid R lone call`,
`R call` with `CleanHigh lone` of the call's own storage (Verify/ShapeCleanHigh.lean). -/
def cleanValidName : Name := `SolidCore.Refinement.Shapes.cleanValid

/-- The invariant premise itself. -/
def cleanHighName : Name := `SolidCore.Refinement.Shapes.CleanHigh

/-- The lifecycle statement (Verify/Lifecycle/Route.lean): `Statement fuel c initcode code ws s`, the
creation installs `code` and leaves `s`, which SolidCore's constructor of `c` leaves too. -/
def lifecycleClaim : Name := `Verify.Lifecycle.Statement

def lifeClaim (locals : Array Expr) (e : Expr) : AuditM Unit := do
  let lctx ← getLCtx
  liftM (m := StateRefT Out MetaM) (modify fun o => { o with lifeClaims := o.lifeClaims.push (lctx, locals, e) })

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

/-- Whether a constant is a premise (the registry, a name pattern or a docstring, on a
proposition-valued constant). -/
def isPremise (c : Name) : MetaM Bool := do
  let ((k, _), _) ← ((kindOf c).run {}).run {}
  return k.isSome

/-- The constants a constant is built from: its definitions, opaque values and inductive types
(theorems, whose proofs say nothing of a statement's meaning, are not followed). -/
def edges (env : Environment) (c : Name) : List Name :=
  let exprs : List Expr := match env.find? c with
    | some (.defnInfo d) => [d.type, d.value]
    | some (.opaqueInfo d) => [d.type, d.value]
    | some (.axiomInfo d) => [d.type]
    | some (.inductInfo d) => d.type :: d.ctors.filterMap fun k => (env.find? k).map (·.type)
    | some (.ctorInfo d) => [d.type, .const d.induct []]
    | _ => []
  exprs.flatMap (·.getUsedConstants.toList)

/-- Whether a constant reaches a premise through what it is built from. A complete search from
`c`: a negative answer is cached only for the constants of a search that found none, so a
dependency cycle never caches a false negative. -/
def mentions (c : Name) : AuditM Bool := do
  if let some b := (← get).mentions[c]? then return b
  let env ← getEnv
  let mut seen : Std.HashSet Name := {}
  let mut todo := [c]
  let mut found := false
  while !todo.isEmpty do
    let k := todo.head!
    todo := todo.tail!
    if seen.contains k then continue
    seen := seen.insert k
    match (← get).mentions[k]? with
    | some true => found := true; break
    | some false => continue
    | none => pure ()
    if (← kindOf k).isSome then
      found := true
      break
    todo := edges env k ++ todo
  if found then
    modify fun s => { s with mentions := s.mentions.insert c true }
  else
    modify fun s => { s with mentions := seen.fold (init := s.mentions) fun m k => m.insert k false }
  return found

def mentionsE (e : Expr) : AuditM Bool := do
  for k in e.getUsedConstants do
    if ← mentions k then return true
  return false

/-- Whether a constant reaches the lifecycle statement `Verify.Lifecycle.Statement` through what it is
built from, searched as `mentions` searches for a premise. -/
def reachesLife (c : Name) : AuditM Bool := do
  if let some b := (← get).life[c]? then return b
  let env ← getEnv
  let mut seen : Std.HashSet Name := {}
  let mut todo := [c]
  let mut found := false
  while !todo.isEmpty do
    let k := todo.head!
    todo := todo.tail!
    if seen.contains k then continue
    seen := seen.insert k
    match (← get).life[k]? with
    | some true => found := true; break
    | some false => continue
    | none => pure ()
    if k == `Verify.Lifecycle.Statement then
      found := true
      break
    todo := edges env k ++ todo
  if found then
    modify fun s => { s with life := s.life.insert c true }
  else
    modify fun s => { s with life := seen.fold (init := s.life) fun m k => m.insert k false }
  return found

def reachesLifeE (e : Expr) : AuditM Bool := do
  for k in e.getUsedConstants do
    if ← reachesLife k then return true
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

/-- Shapes whose fields already give their own non-vacuity: atoms of the walk. -/
def atomShapes : List Name :=
  [`SolidCore.Refinement.Shapes.Certified, `SolidCore.Refinement.Shapes.Compiled,
   `SolidCore.Verify.Generic.CertifiedAt, `SolidCore.Verify.Generic.TranslationAt]

/-- The index of each atom shape's valid calls among its arguments. -/
def shapeValidArg : List (Name × Nat) :=
  [(`SolidCore.Refinement.Shapes.Certified, 3), (`SolidCore.Refinement.Shapes.Compiled, 3),
   (`SolidCore.Verify.Generic.CertifiedAt, 4), (`SolidCore.Verify.Generic.TranslationAt, 4)]

/-- Logical constants that are claims, never unfolded into hypotheses. -/
def atomLogic : List Name := [``Not, ``Iff, ``Ne, ``True, ``False, ``Eq, ``HEq]

/-- `∃ x, body` over the local `x`. -/
def mkExistsFVar (x body : Expr) : MetaM Expr := do
  let t ← inferType x
  let u ← getLevel t
  let l ← mkLambdaFVars #[x] body
  return mkApp2 (mkConst ``Exists [u]) t l

/-- `a ∧ b`, dropping a `True` side. -/
def mkAnd' (a b : Expr) : Expr :=
  if a.isConstOf ``True then b else if b.isConstOf ``True then a else mkApp2 (mkConst ``And) a b

/-- The conjuncts of a syntactic `∧` spine. -/
partial def conjuncts (e : Expr) : List Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then conjuncts (e.getArg! 0) ++ conjuncts (e.getArg! 1) else [e]

/-- The Prop a single-constructor, non-indexed, non-recursive structure application stands for:
`∃ data fields, Prop fields ∧ …`. -/
partial def desugarFields (ty : Expr) : MetaM Expr := do
  match ty.consumeMData with
  | .forallE n t b bi =>
    let t := t.headBeta
    withLocalDecl n bi t fun x => do
      let rest ← desugarFields (b.instantiate1 x)
      if ← isProp t then
        if rest.containsFVar x.fvarId! then mkExistsFVar x rest else return mkAnd' t rest
      else mkExistsFVar x rest
  | _ => return mkConst ``True

/-- The field a projection application reads, when its structure is a constructor once put in
weak head normal form stopping at a premise (`specAny.entries` of `def specAny : Spec where …` is
the `entries` given there), applied to the rest of the arguments; none otherwise. Only the
structure is reduced, never the field's value, so a premise the field names stays named. -/
def projField? (e : Expr) : AuditM (Option Expr) := do
  let (s, i, rest) ← match e.getAppFn with
    | .proj _ i s => pure (s, i, e.getAppArgs)
    | .const c _ => do
      let some info ← getProjectionFnInfo? c | return none
      if info.fromClass then return none
      let args := e.getAppArgs
      let some s := args[info.numParams]? | return none
      pure (s, info.i, args.extract (info.numParams + 1) args.size)
    | _ => return none
  let s' ← whnfStop s
  let .const k _ := s'.getAppFn | return none
  let some (.ctorInfo cv) := (← getEnv).find? k | return none
  let some v := s'.getAppArgs[cv.numParams + i]? | return none
  return some (mkAppN v rest).headBeta

/-- `e` with every projection read off by `projField?`, inside out: a term then names a premise
only when a field it reads does. -/
def reduceProjs (e : Expr) : AuditM Expr :=
  Meta.transform e (post := fun x => do
    match ← projField? x with
    | some x' => return .visit x'
    | none => return .done x)

/-- Refuses to build an instance across an atom (a term the instance does not open) whose
arguments reach a premise: a hypothesis there would be missing from the instance, so coverage
holds by construction wherever an instance is built. An argument is read with its projections
reduced (`reduceProjs`): a spec's `Allowed` field names no premise because its `Contexts`
field does. -/
def opaqueAtom (what : String) (args : Array Expr) : AuditM Unit := do
  for a in args do
    if ← mentionsE (← reduceProjs a) then
      throwError "a premise inside {what}, which the instance does not open: its hypotheses would be missing from the instance"

mutual

/-- The instance of `e`'s hypotheses, or none when it has none. Throws where the walk cannot tell
(a disjunction with a hypothesis inside, the unfolding budget). -/
partial def sat (e : Expr) (fuel : Nat := 1024) : AuditM (Option Expr) := do
  if fuel == 0 then throwError "the unfolding budget ran out"
  let e := e.consumeMData
  match e with
  | .forallE n t b bi =>
    let t := t.headBeta
    if ← isProp t then
      -- The hypothesis, opened so that every premise in it is a conjunct the instance establishes.
      let opened ← satHyp t (fuel - 1)
      withLocalDecl n bi t fun h => do
        let body := (← sat (b.instantiate1 h) (fuel - 1)).getD (mkConst ``True)
        if body.containsFVar h.fvarId! then
          let inner := if opened == t then body else mkAnd' opened body
          return some (← mkExistsFVar h inner)
        return some (mkAnd' opened body)
    else
      -- `∀ x ∈ l, B x` over a closed list literal is the finite conjunction of its members'
      -- `B a`: evaluated, not instantiated (`∀ kv ∈ [], …` holds, and asks for no member).
      if let some r ← satBounded b fuel then return r
      opaqueAtom "the type of a binder" #[t]
      -- The binder itself must have an inhabitant, hypothesis below it or not: `∀ x : Empty, False`
      -- holds of nothing.
      withLocalDecl n bi t fun x => do
        let r := (← sat (b.instantiate1 x) (fuel - 1)).getD (mkConst ``True)
        return some (← mkExistsFVar x r)
  | .letE _ _ v b _ => sat (b.instantiate1 v) (fuel - 1)
  | _ =>
    let some c := e.getAppFn.constName? | do
      -- A projection or an applied lambda is read through, as the main walk reads it; a local
      -- predicate applied to data is an atom.
      if e.getAppFn.isFVar then
        opaqueAtom "a local predicate" e.getAppArgs
        return none
      match ← step e with
      | some e' => return ← sat e' (fuel - 1)
      | none =>
        -- A field of a local applied to data (an entry's predicate `e.2 ctx call` in
        -- `Spec.Covered`) is a local predicate too: an atom.
        if let .proj _ _ st := e.getAppFn then
          if st.consumeMData.getAppFn.isFVar then
            opaqueAtom "a field of a local" e.getAppArgs
            return none
        throwError "cannot read {e}: the walk cannot establish its hypotheses"
    if c == ``And && e.getAppNumArgs == 2 then
      -- A side with no hypothesis is kept beside the other when it names a variable: it
      -- constrains the values the instance picks (`x = 5 ∧ (Sep x → …)`), wherever the conjunction
      -- sits (under an existential, a structure, a definition).
      let l := e.getArg! 0
      let r := e.getArg! 1
      match ← sat l (fuel - 1), ← sat r (fuel - 1) with
      | none, none => return none
      | some a, none => return some (if r.hasFVar then mkAnd' a r else a)
      | none, some b => return some (if l.hasFVar then mkAnd' l b else b)
      | some a, some b => return some (mkAnd' a b)
    if c == ``Exists && e.getAppNumArgs == 2 then
      return ← satExists (e.getArg! 0) (e.getArg! 1) (fuel - 1)
    if c == ``Or && e.getAppNumArgs == 2 then
      if (← sat (e.getArg! 0) (fuel - 1)).isSome || (← sat (e.getArg! 1) (fuel - 1)).isSome then
        throwError "a disjunction has a hypothesis inside: which branch must be satisfiable is unknown"
      return none
    -- Atoms. Their own hypotheses are not opened, so none may reach a premise: a premise in a
    -- hypothesis there would be missing from the instance. A certified shape's valid calls are the
    -- exception: its `inhabited` field proves them satisfiable.
    if c == ``True || c == ``False then return none
    if (← kindOf c).isSome then
      opaqueAtom s!"the arguments of the premise {c}" e.getAppArgs
      return none
    if atomLogic.contains c then
      opaqueAtom s!"{c}" e.getAppArgs
      return none
    if atomShapes.contains c then
      let v? := shapeValidArg.lookup c
      let args := e.getAppArgs
      opaqueAtom s!"the shape {c} (outside its valid calls)"
        ((List.range args.size).filter (some · != v?) |>.toArray.map (args[·]!))
      return none
    match (← getEnv).find? c with
    | some (.inductInfo iv) =>
      let args := e.getAppArgs
      if iv.isRec || iv.numIndices > 0 || args.size != iv.numParams || iv.ctors.length != 1 then
        if iv.isRec || iv.numIndices > 0 || args.size != iv.numParams then
          opaqueAtom s!"the inductive family {c}" (args.push (mkConst c))
        if iv.ctors.length > 1 && !iv.isRec && iv.numIndices == 0 then
          -- Several constructors: a disjunction of their fields.
          for k in iv.ctors do
            let some (.ctorInfo cv) := (← getEnv).find? k | continue
            let ty ← instantiateForall (cv.type.instantiateLevelParams cv.levelParams
              e.getAppFn.constLevels!) args
            if (← sat (← desugarFields ty) (fuel - 1)).isSome then
              throwError "a disjunction ({c}) has a hypothesis inside: which branch must be satisfiable is unknown"
        return none
      let some (.ctorInfo cv) := (← getEnv).find? iv.ctors.head! | return none
      let ty ← instantiateForall (cv.type.instantiateLevelParams cv.levelParams
        e.getAppFn.constLevels!) args
      sat (← desugarFields ty) (fuel - 1)
    | _ =>
      match ← step e with
      | some e' => sat e' (fuel - 1)
      | none =>
        opaqueAtom s!"{c}, which does not unfold" #[e]
        return none

/-- A hypothesis `t` as the instance holds it, opened through conjunctions, existentials,
single-constructor Prop structures and definitions down to every premise it reaches, so that the
instance states each premise itself, not only a proposition implying it (`P → Sep x` holds when
`P` fails). A hypothesis that reaches no premise is kept whole; one that reaches a premise
anywhere else (under an implication, a disjunction, a negation, an atom) is refused. -/
partial def satHyp (t : Expr) (fuel : Nat) : AuditM Expr := do
  if fuel == 0 then throwError "the unfolding budget ran out"
  let t := t.consumeMData.headBeta
  unless ← mentionsE t do return t
  if t.isAppOfArity ``And 2 then
    return mkAnd' (← satHyp (t.getArg! 0) (fuel - 1)) (← satHyp (t.getArg! 1) (fuel - 1))
  if t.isAppOfArity ``Exists 2 then
    let ty := t.getArg! 0
    let p := t.getArg! 1
    let n := match p.consumeMData with | .lam n .. => n | _ => `x
    -- A proof binder's type is a conjunct, opened like any other; a data binder's type is an atom.
    let tyOpened? ← if ← isProp ty then
        if ← mentionsE ty then pure (some (← satHyp ty (fuel - 1))) else pure none
      else do
        opaqueAtom "the type of an existential binder inside a hypothesis" #[ty]
        pure none
    let ex ← withLocalDecl n .default ty fun x => do
      mkExistsFVar x (← satHyp (mkApp p x).headBeta (fuel - 1))
    return match tyOpened? with | some a => mkAnd' a ex | none => ex
  match t.getAppFn with
  | .const c _ =>
    if (← kindOf c).isSome then
      opaqueAtom s!"the arguments of the premise {c}" t.getAppArgs
      return t
    if !atomLogic.contains c && !atomShapes.contains c then
      if let some (.inductInfo iv) := (← getEnv).find? c then
        let args := t.getAppArgs
        if !iv.isRec && iv.numIndices == 0 && args.size == iv.numParams && iv.ctors.length == 1 then
          let some (.ctorInfo cv) := (← getEnv).find? iv.ctors.head! | pure ()
          let ty ← instantiateForall (cv.type.instantiateLevelParams cv.levelParams
            t.getAppFn.constLevels!) args
          return ← satHyp (← desugarFields ty) (fuel - 1)
      else if let some t' ← step t then
        return ← satHyp t' (fuel - 1)
  | .proj .. | .lam .. =>
    if let some t' ← step t then return ← satHyp t' (fuel - 1)
  | _ => pure ()
  -- A hypothesis the walk does not open (`e ∈ spec.entries`, `∀ A ∈ spec.assumptions, A`) whose
  -- only route to a premise is a projection of a structure another field of which names one: read
  -- with its projections reduced, it reaches none, so it is kept whole.
  unless ← mentionsE (← reduceProjs t) do return t
  throwError "a premise inside the hypothesis {t}, where the instance cannot state it: holding the hypothesis would not establish the premise"

/-- `b` is the body of `∀ x, b`. When it is `x ∈ l → B x` (`Membership.mem` or `List.Mem`), with
`l` closed and reducing to a list literal and `B` not using the membership proof: the instance of
the conjunction of `B a` over `l`'s members (`some none` when none has a hypothesis, as for the
empty list). None when the pattern does not apply. -/
partial def satBounded (b : Expr) (fuel : Nat) : AuditM (Option (Option Expr)) := do
  let .forallE _ t2 b2 _ := b.consumeMData | return none
  let t2 := t2.consumeMData
  let l? : Option Expr :=
    if t2.isAppOfArity ``Membership.mem 5 && (t2.getArg! 4).consumeMData == .bvar 0 then
      some (t2.getArg! 3)
    else if t2.isAppOfArity ``List.Mem 3 && (t2.getArg! 1).consumeMData == .bvar 0 then
      some (t2.getArg! 2)
    else none
  let some l := l? | return none
  if l.hasLooseBVars || b2.hasLooseBVar 0 then return none
  -- A body that reaches a premise is read as an existential, as every binder is: the instance then
  -- states the premise for one member, and over an empty list it has none, so the statement has no
  -- companion. Expanding it would leave the premise out of the instance while the audit walks it.
  if ← mentionsE b2 then return none
  -- The membership is List's own (`List.Mem`), checked on the term, not assumed from its notation:
  -- another `Membership` instance on a list may mean something else.
  let lty ← whnf (← inferType l)
  unless lty.isAppOfArity ``List 1 do return none
  let α := lty.getArg! 0
  let u ← getLevel α
  let memStd : MetaM Bool := withLocalDecl `x .default α fun x => do
    let want := mkApp3 (mkConst ``List.Mem [u.dec.getD u]) α x l
    try withTransparency .default (isDefEq (t2.instantiate1 x) want) catch _ => pure false
  let std ← memStd
  unless std do return none
  -- Over a list an outer binder or the instance fixes (`args`, under `args.length = n`), a body
  -- with no hypothesis is a constraint on the list's members, kept whole: the instance does not
  -- ask for a member (an empty list holds it). A body with a hypothesis still reads as an
  -- existential, as every binder does.
  if l.hasFVar then
    let body := b2.lowerLooseBVars 1 1
    let free ← withLocalDecl `x .default α fun x => do
      let bx := (body.instantiate1 x).headBeta
      return (← sat bx (fuel - 1)).isNone && !(← mentionsE bx)
    return if free then some none else none
  -- The members of the literal, read by whnf, at most 4096.
  let mut xs : Array Expr := #[]
  let mut cur := l
  for _ in [0:4097] do
    let c ← whnfD cur
    if c.isAppOfArity ``List.nil 1 then
      -- `B a` with `x` at index 1 and the unused proof at index 0.
      let body := b2.lowerLooseBVars 1 1
      let mut hyps : Array Expr := #[]
      let mut free : Array Expr := #[]
      for a in xs do
        let ba := (body.instantiate1 a).headBeta
        match ← sat ba (fuel - 1) with
        | some r => hyps := hyps.push r
        | none => if ba.hasFVar then free := free.push ba
      if hyps.isEmpty then return some none
      return some (some ((free ++ hyps).foldr mkAnd' (mkConst ``True)))
    else if c.isAppOfArity ``List.cons 3 then
      xs := xs.push (c.getArg! 1)
      cur := c.getArg! 2
    else
      -- A closed list the statement fixes must be read member by member; one witness is not its
      -- coverage.
      throwError "a bounded quantifier over {l}, which does not reduce to a list literal: its members cannot all be read"
  throwError "a bounded quantifier over {l}, longer than 4096 members"

/-- `∃ x : ty, p x`: the instance below, with the conjuncts that pin `x`. -/
partial def satExists (ty p : Expr) (fuel : Nat) : AuditM (Option Expr) := do
  -- A proof binder `∃ (h : P), B` is `P ∧ B`: `P`'s own hypotheses are in the instance. A data
  -- binder's type is an atom: a premise in it is refused.
  let tyProp ← isProp ty
  let rt ← if tyProp then sat ty fuel else do
    opaqueAtom "the type of an existential binder" #[ty]
    pure none
  withLocalDecl `x .default ty fun x => do
    let body := (mkApp p x).headBeta
    let some r ← sat body fuel | return rt
    -- The constraints on `x` beside its hypotheses are kept by the conjunction rule of `sat`.
    let inner := r
    let n := match p.consumeMData with | .lam n .. => n | _ => `x
    let ex ← mkExistsFVar x inner
    -- Keep the statement's binder name.
    let ex := match ex with
      | .app f (.lam _ t b bi) => .app f (.lam n t b bi)
      | ex => ex
    return some (match rt with | some a => mkAnd' a ex | none => ex)

end

/-- The instance of a statement's hypotheses: `True` when it has none. -/
def instanceOfStatement (stmt : Expr) : MetaM Expr := do
  let ((r, _), _) ← ((sat stmt).run {}).run {}
  return (← instantiateMVars (r.getD (mkConst ``True)))

def record (full? : Option Expr) (p : Pos) (c : Name) (k : Kind) (e : Expr) : AuditM Unit := do
  let position := if p.pol then "claim" else "hypothesis"
  let invArg? := if k == .invariant then
      (e.getAppArgs[0]?).filter (fun a => !a.hasFVar && !a.hasLooseBVars) else none
  let invShape? := if k == .invariant && !p.pol then p.shape? else none
  let mut f : Finding := { premise := c, kind := k, position, path := p.path.reverse, invArg?, invShape? }
  if !p.pol && k == .witness then
    if let some full := full? then
      let txt ← withOptions (fun o => o.setBool `pp.funBinderTypes true) (ppExpr full)
      f := { f with instance? := some (toString txt), inst? := some full }
    if let some h := p.root? then
      -- The valid calls of a shape that proves its own `inhabited` field.
      if let some v := p.shapeValid? then
        let ok ← withNewMCtxDepth do
          let m ← mkFreshExprMVar none
          try withTransparency .default (isDefEq (mkApp v m) h) catch _ => pure false
        -- Its inhabited field establishes the premise only where opening the valid calls states it.
        let opens ← try (do let _ ← satHyp h 1024; pure true) catch _ => pure false
        if ok && opens then f := { f with covered? := some "the shape's inhabited field" }
      -- Elsewhere the instance covers it by construction: `sat` includes every hypothesis it
      -- meets and refuses to build across an atom that reaches a premise.
      -- Inside a shape's valid calls the instance holds nothing (the shape is an atom of it): only
      -- the shape's inhabited field can cover the premise there.
      if f.covered?.isNone && full?.isSome && !p.inShape then
        f := { f with covered? := some "the statement's instance, which holds every hypothesis it reaches" }
  push f

/-- An assumed `cleanValid R lone call`: its CleanHigh conjunct, credited only where the hypothesis it
is in is, as a term, the valid calls (of the innermost asserted certified shape, or of the
StorageInvariant claim the walk is inside) applied to `call`, and `call` is the very binder of that
shape or claim the hypothesis is introduced under (its call binder), reached from the hypothesis
through required conjuncts only (no disjunct or other branch, and no implication or binder inside the
hypothesis, as in `False → cleanValid …`). Nothing is inferred: no
metavariable fills in the call. -/
def recordClean (p : Pos) (e : Expr) : AuditM Unit := do
  let lone := e.getArg! 1
  let call := e.getArg! 2
  let ofValid (v : Expr) : Bool := Id.run do
    let some h := p.root? | return false
    unless call.isFVar && p.hypCall? == some call && p.entailed && p.required do return false
    let h := h.consumeMData
    return h == mkApp v call || h.headBeta == (mkApp v call).headBeta
  let inClaim := match p.invClaim? with
    | some (_, c) => ofValid (c.getArg! 2)
    | none => false
  let exact := !inClaim && match p.shapeValid?, p.shape? with
    | some v, some _ => ofValid v
    | _, _ => false
  push { premise := cleanHighName, kind := .invariant, position := "hypothesis", path := p.path.reverse,
         invArg? := if lone.hasFVar || lone.hasLooseBVars then none else some lone,
         invShape? := if exact then p.shape? else none, invExact := exact,
         invClaimOf? := if inClaim then p.invClaim?.map (·.1) else none }

mutual

/-- Walk a proposition with polarity `p.pol`. -/
partial def walk (full? : Option Expr) (p : Pos) (e : Expr) : AuditM Unit := do
  let e := e.consumeMData
  -- A lifecycle claim mentions no premise, but binds an invariant's initial storage: the walk goes
  -- on to it through what reaches it on the positive spine.
  if p.pol && p.entailed && p.root?.isNone && e.getAppFn.constName? == some lifecycleClaim && e.getAppNumArgs == 6 then
    lifeClaim p.binders e
    -- Its arguments are data, audited as data; its fields are walked below like any claim's.
    for x in e.getAppArgs do
      if ← dataMentions x then unknown { p with path := s!"argument of {lifecycleClaim}" :: p.path } x
  unless (← mentionsE e) || (p.pol && p.entailed && p.root?.isNone && (← reachesLifeE e)) do return
  if p.fuel == 0 then return ← unknown p e
  let p := { p with fuel := p.fuel - 1 }
  if p.entailed && p.pol && p.root?.isNone && !p.bound && !e.hasLooseBVars && !e.hasFVar then
    fact e
  -- A claim of StorageInvariant, bound later to the certified shape whose valid calls assume the
  -- invariant, and a lifecycle claim binding its initial storage: both walked like any claim.
  let outright := p.pol && p.entailed && p.root?.isNone
  let p ← if outright && e.getAppFn.constName? == some invariantClaim && e.getAppNumArgs == 5 then
      pure { p with invClaim? := some ((← invClaim p.binders e), e), callBinder? := none, hypCall? := none } else pure p
  -- `cleanValid R lone call` assumed: `R call` walked as the hypothesis it is, and the CleanHigh conjunct
  -- recorded as the one occurrence that can be proved invariant.
  if !p.pol && e.isAppOfArity cleanValidName 3 then
    recordClean p e
    for i in [1, 2] do
      if ← dataMentions (e.getArg! i) then unknown { p with path := s!"argument of {cleanValidName}" :: p.path } (e.getArg! i)
    return ← walk full? { p with path := s!"conjunct of {cleanValidName}" :: p.path } (mkApp (e.getArg! 0) (e.getArg! 2)).headBeta
  match e with
  | .forallE n t b bi =>
    if ← isProp t then
      -- An implication (or a binder over proofs): `t` is a hypothesis.
      let root? := p.root? <|> (if p.pol then some t else none)
      let hypCall? := if p.root?.isNone then p.callBinder? else p.hypCall?
      -- A hypothesis the statement introduces starts required; an implication inside one asserts
      -- neither side, so nothing below it is.
      let required := p.root?.isNone
      walk full? { p with pol := !p.pol, root?, hypCall?, required, path := s!"hypothesis {n}" :: p.path } t
      withLocalDecl n bi t fun h => do
        let locals := if p.root?.isNone && p.pol then p.locals.push h else p.locals
        let binders := if p.root?.isNone && p.pol then p.binders.push h else p.binders
        walk full? { p with locals, binders, bound := true, required := p.required && p.root?.isNone } (b.instantiate1 h)
    else
      if ← dataMentions t then unknown { p with path := s!"type of {n}" :: p.path } t
      withLocalDecl n bi t fun x => do
        let locals := if p.root?.isNone then p.locals.push x else p.locals
        let binders := if p.root?.isNone then p.binders.push x else p.binders
        let required := p.required && p.root?.isNone
        walk full? { p with locals, binders, bound := true, callBinder? := some x, required, path := s!"∀ {n}" :: p.path }
          (b.instantiate1 x)
  | .letE n _ v b _ => walk full? { p with path := s!"let {n}" :: p.path } (b.instantiate1 v)
  | _ =>
    match e.getAppFn with
    | .const c _ =>
      if let some k ← kindOf c then
        record full? p c k e
        -- Its arguments are data: a premise inside one has no known polarity.
        for a in e.getAppArgs do
          if ← dataMentions a then unknown { p with path := s!"argument of {c}" :: p.path } a
        return
      match (← getEnv).find? c with
      | some (.inductInfo iv) => walkInductive full? p e iv
      | _ =>
        match ← step e with
        | some e' => walk full? { p with path := s!"unfold {c}" :: p.path } e'
        | none => unknown p e
    | .proj .. | .lam .. =>
      match ← step e with
      | some e' => walk full? p e'
      | none => unknown p e
    | _ =>
      -- A local predicate applied to arguments: only its arguments can carry a premise.
      for a in e.getAppArgs do
        if ← dataMentions a then unknown p a

/-- The fields of a Prop inductive's constructors, with the inductive's polarity: a structure is
a conjunction of its fields, several constructors a disjunction. Indexed or recursive families
are not looked into, so one whose constructors reach a premise is refused as unknown. -/
partial def walkInductive (full? : Option Expr) (p : Pos) (e : Expr) (iv : InductiveVal) :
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
  -- A certified shape's valid calls: its `inhabited` field proves them satisfiable.
  let p := match shapeValidArg.lookup iv.name with
    -- Only where the statement asserts the shape (not one branch of a disjunction) does its
    -- inhabited field hold, so only there can it cover a premise.
    | some i => if h : i < args.size then
        (if p.entailed then { p with shapeValid? := some args[i], inShape := true, shape? := some (e, p.binders),
                                     callBinder? := none, hypCall? := none }
         else { p with shapeValid? := none, inShape := true, shape? := none, callBinder? := none, hypCall? := none })
        else { p with inShape := true }
    | none => p
  for k in iv.ctors do
    let some (.ctorInfo cv) := (← getEnv).find? k | continue
    let ty ← instantiateForall (cv.type.instantiateLevelParams cv.levelParams lvls) args
    walkFields full? p k ty

partial def walkFields (full? : Option Expr) (p : Pos) (ctor : Name) (ty : Expr) :
    AuditM Unit := do
  -- Every field is in scope while any one is walked: an obligation built inside one field then
  -- closes over the constraints its siblings put on the same binders (`∃ x, C x ∧ (Sep x → …)`).
  let rec intro (ty : Expr) (fs : Array (Name × Expr × Bool)) (p : Pos) : AuditM Unit := do
    match ty.consumeMData with
    | .forallE n t b bi =>
      let t := t.headBeta
      let prop ← isProp t
      if !prop then
        if ← dataMentions t then unknown { p with path := s!"field {ctor}.{n}" :: p.path } t
      withLocalDecl n bi t fun x => do
        let locals := if p.root?.isNone then p.locals.push x else p.locals
        let binders := if p.root?.isNone && !prop then p.binders.push x else p.binders
        let p' := if prop then { p with locals }
          else { p with locals, binders, bound := true, callBinder? := some x, path := s!"∃ {n}" :: p.path }
        intro (b.instantiate1 x) (fs.push (n, x, prop)) p'
    | _ =>
      for (n, x, prop) in fs do
        if prop then
          -- Its own proof is no constraint on itself.
          let locals := p.locals.filter (· != x)
          walk full? { p with locals, path := s!"field {ctor}.{n}" :: p.path } (← inferType x)
  intro ty #[] p

end

/-- The constructor storages valid calls `V` name: the storage argument of each
`genericValid fns s` (or `genericValid0`) among the conjuncts of `V call`, unfolded. -/
partial def ctorStorages (V : Expr) : MetaM (Array Expr) := do
  let .forallE n d _ _ ← whnf (← inferType V) | return #[]
  withLocalDecl n .default d fun x => do
    let rec go (e : Expr) (fuel : Nat) : MetaM (Array Expr) := do
      if fuel == 0 then return #[]
      let e := e.consumeMData.headBeta
      if e.isAppOfArity `SolidCore.Refinement.Shapes.genericValid 3 ||
          e.isAppOfArity `SolidCore.Refinement.Shapes.genericValid0 3 then
        let s := e.getArg! 1
        return if s.containsFVar x.fvarId! then #[] else #[s]
      if e.isAppOfArity ``And 2 then
        return (← go (e.getArg! 0) (fuel - 1)) ++ (← go (e.getArg! 1) (fuel - 1))
      match ← step e with
      | some e' => go e' (fuel - 1)
      | none => return #[]
    go (mkApp V x) 64

/-- Whether `claim`, a claim of `StorageInvariant S p V Inv init` made in `lctx` with the spine's
binders `cl`, proves the invariant premise `want` assumed in the valid calls (argument `vi`) of the
asserted certified shape `sh` (spine binders `shLocals`): claimed in the shape's scope (every
binder and hypothesis it is under, the shape is under too), of the shape's semantics, program and
valid calls, with predicate `want`, from the constructor storage those valid calls name. -/
def invariantBound (sh : Expr) (shLocals : Array Expr) (vi : Nat) (want : Expr) (lctx : LocalContext)
    (cl : Array Expr) (claim : Expr) (lifes : Array (LocalContext × Array Expr × Expr)) : MetaM (Option Expr) :=
  withLCtx lctx #[] do
    for x in (← fvarsOf sh).toArray do
      unless lctx.contains x do return none
    -- Conditional on nothing the shape is not: the claim's binders and hypotheses are the shape's.
    for x in cl do
      unless shLocals.contains x do return none
    let args := sh.getAppArgs
    let some V := args[vi]? | return none
    let eq (a b : Expr) : MetaM Bool := try withTransparency .default (isDefEq a b) catch _ => pure false
    unless ← eq (claim.getArg! 0) args[0]! do return none
    unless ← eq (claim.getArg! 1) args[1]! do return none
    unless ← eq (claim.getArg! 2) V do return none
    unless ← eq (claim.getArg! 3) want do return none
    -- The storage the valid calls name, if any, is the claim's initial storage.
    for st in ← ctorStorages V do
      unless ← eq (claim.getArg! 4) st do return none
    -- Deployment: a lifecycle statement of the shape's program and code, in the shape's scope,
    -- leaves exactly the claim's initial storage.
    let code := args[vi - 1]!
    for (_, lb, life) in lifes do
      unless lb.all shLocals.contains do continue
      unless (← fvarsOf life).toArray.all lctx.contains do continue
      if (← eq (life.getArg! 1) args[1]!) && (← eq (life.getArg! 3) code) && (← eq (life.getArg! 5) (claim.getArg! 4)) then
        return some life
    return none

/-- The audit of a statement: every premise occurrence, and why the statement is refused, if it
is. An assumed witness premise is refused unless the statement's instance (`sat`, the one
non-vacuity obligation of the whole statement) covers it and is witnessed: by a theorem among
`candidates` (the run's generated modules), a claim the statement makes outright, or `covered?`,
a checked non-vacuity companion of exactly that instance. -/
def audit (stmt : Expr) (candidates : Array (Name × Expr)) (covered? : Option Name := none) :
    MetaM (Array Finding × Option String) := do
  let full? ← try some <$> instanceOfStatement stmt catch _ => pure none
  let ((_, _), out) ← ((walk full? {} stmt).run {}).run {}
  let fullWitness ← match full?, covered? with
    | some _, some n => pure (some n)
    | some full, none => witnessFor full candidates out.facts
    | none, _ => pure none
  let fs := out.findings.map fun f =>
    if f.position == "hypothesis" && f.kind == .witness then
      { f with witness? := if f.covered?.isSome then fullWitness else none, inst? := none }
    else f
  -- An invariant premise is proved only as the cleanValid conjunct of a certified shape's valid
  -- calls, by a claim of StorageInvariant beside that shape and a lifecycle claim
  -- (`invariantBound`); inside such a claim's own valid calls, the same conjunct counts too.
  let mut boundClaims : Array Nat := #[]
  let mut fs1 : Array Finding := #[]
  for f in fs do
    let mut f := f
    if f.position == "hypothesis" && f.kind == .invariant && f.invExact then
      if let (some a, some (sh, shLocals)) := (f.invArg?, f.invShape?) then
        if let some vi := sh.getAppFn.constName?.bind (shapeValidArg.lookup ·) then
          let want := mkApp (mkConst f.premise) a
          for (lctx, cl, claim) in out.invClaims, i in [0:out.invClaims.size] do
            if let some life ← invariantBound sh shLocals vi want lctx cl claim out.lifeClaims then
              let code := sh.getArg! (vi - 1)
              let closed (x : Expr) := !x.hasFVar && !x.hasLooseBVars
              let (ic, ws) := (life.getArg! 2, life.getArg! 4)
              f := { f with witness? := some invariantClaim, covered? := some "a storage invariant",
                            invCode? := if closed code then some code else none,
                            invLife? := if closed ic && closed ws then some (ic, ws) else none }
              boundClaims := boundClaims.push i
              break
    fs1 := fs1.push f
  let fs ← fs1.mapM fun f => do
    if f.position == "hypothesis" && f.kind == .invariant then
      -- Its own claim occurrence, bound to a shape: not an identical claim elsewhere.
      if let (some i, some a) := (f.invClaimOf?, f.invArg?) then
        if boundClaims.contains i then
          if let some (lctx, _, c) := out.invClaims[i]? then
            let ok ← withLCtx lctx #[] do
              try withTransparency .default (isDefEq (c.getArg! 3) (mkApp (mkConst f.premise) a)) catch _ => pure false
            if ok then return { f with witness? := some invariantClaim, covered? := some "the valid calls of a bound storage invariant" }
    return f
  let bad := fs.filter (·.refused)
  if bad.isEmpty then return (fs, none)
  return (fs, some ("the statement rests on a premise it does not prove: " ++
    "; ".intercalate (bad.toList.map (·.describe))))

/-- check-final's budget for one walk over a statement (this audit, and the non-vacuity instance
`NonVacuity.check` builds), in thousands of heartbeats as `maxHeartbeats`, counted from the walk's
start. A command line has no enclosing limit to lower: this is the walk's only one. -/
def walkHeartbeats : Nat := 2000000

/-- The context check-final runs a walk in: at most `walkHeartbeats` thousand heartbeats from now,
so the modules imported before do not count. -/
def walkContext : IO Core.Context := do
  return { fileName := "check-final", fileMap := default, maxHeartbeats := walkHeartbeats * 1000,
           initHeartbeats := ← IO.getNumHeartbeats }

/-- The audit in an environment, as `check-final` runs it (`walkContext`); an audit that runs out
of its budget or throws is a refusal. -/
def auditIO (env : Environment) (stmt : Expr) (candidates : Array (Name × Expr))
    (covered? : Option Name := none) : IO (Array Finding × Option String) := do
  let act : MetaM (Array Finding × Option String) := audit stmt candidates covered?
  match ← ((act.run' {} {}).toIO (← walkContext) { env }).toBaseIO with
  | .ok (r, _) => return r
  | .error e => return (#[], some s!"the audit failed within its budget of {walkHeartbeats} thousand heartbeats: {e}")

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
