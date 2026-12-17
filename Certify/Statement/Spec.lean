import Certify.Statement.Basic

/-!
# The statement of each mode

The modes of the published statement, as final.py stated them, each a function from the run to the
statement module's declarations, the final theorem's proof and the record:

* `plainMode`: kinds certified, functional, compiled and open_functional, with assumptions (env),
  a source below SolidCore (sem/prog) and constructor arguments (ctor_args, ctor_returns);
* `boundMode`: a pinned artifact (pinned_bytes) and/or an iteration bound (iteration_bound);
* `expectedMode`: the driver-fixed `Generic.Expected src spec runtimeBytes` (statement expected),
  with the caller route any and the succeeds witness;
* `partsMode`: one claim per loop function (parts);
* `loopExpectedMode`: the loop route's expected statement (parts with statement expected).
-/

set_option hygiene false

namespace Certify.Statement

open Lean Elab Command

/-- What the companion `satisfiable` is proved from (`certify_sat`, Certify/Statement/Companion.lean):
proofs the run already has, each a hypothesis; terms elaborated against a leaf of the instance;
data witnesses for its `∃` binders; and lemmas that derive a further fact from each hypothesis they
apply to (a valid call's instance from the valid call). -/
structure SatWitnesses where
  facts : Array Term := #[]
  closers : Array Term := #[]
  data : Array Term := #[]
  derive : Array Term := #[]

/-- What a mode gives: the declarations of the statement module (inside `namespace Certified.NAME.Final`),
the final theorem's proof of `Statement`, the two modules' imports, and the record. -/
structure Plan where
  decls : Array Command
  proof : Term
  stmtImports : Array String
  finalImports : Array String
  record : Json
  /-- The statement's body as the record reads it. -/
  statementText : String
  /-- The non-vacuity companion's witnesses (`Certify.Statement.Companion`), or why the mode has
  none for its shape yet (the companion is then refused, class `nonvacuity_missing`). -/
  sat : Except String SatWitnesses := .error "the mode names no witnesses for the statement's hypotheses"

def dedup (xs : Array String) : Array String :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc.push x) #[]

/-- Blanks collapsed, as the record has always shown the statement. -/
def collapse (s : String) : String :=
  " ".intercalate ((s.splitToList Char.isWhitespace).filter (!·.isEmpty))

/-- Python's `str.strip()`. -/
def _root_.String.strip (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

def jstr (o : Option String) : Json := match o with | some s => .str s | none => .null

/-! ## What each obligation's status says -/

def replaceFirst (s pat rep : String) : String :=
  match s.splitOn pat with
  | a :: rest@(_ :: _) => a ++ rep ++ pat.intercalate rest
  | _ => s

/-- What the kernel-checked statement of each kind proves, obligation by obligation (final.py's
`statuses`). -/
partial def statuses (kind : String) (spec : Option String) (bound : Bool) (vacuity : Option String) :
    Array (String × String) := Id.run do
  if kind == "open_functional" then
    let st := statuses "functional" spec bound vacuity
    return st.map fun (k, v) =>
      if k == "equivalence" then (k, "proved (published statement, Shapes.OpenFunctional): in every admitted " ++
          "environment of other accounts, at every gas below 2^256, every result of the exact " ++
          "bytecode on a valid call is the source's in some admitted open world, or a failure that " ++
          "changes nothing, or a result only a world outside the admitted ones explains " ++
          "(Shapes.Unadmitted, reported, outside the specification's guarantee)")
      else if k == "termination" then (k, v.replace "the source ends on every valid call"
          "the source ends on every valid call in every admitted world")
      else if k == "spec" then (k, v.replace "of every source result on a valid call"
          "of every source result on a valid call in every admitted world")
      else (k, v)
  let res := kind == "certified" || kind == "compiled"
  let weak := match vacuity with | none => "" | some v => s!" (not shown non-vacuous: {v})"
  let specS :=
    if kind == "compiled" then
      let s := spec.getD ""
      if s.startsWith "none" then s else "none: " ++ (if s.isEmpty then "no specification declared" else s)
    else if !bound then
      "partial: proved of a Lean specification (shape.json post), not bound to " ++
        "solar-verify's export of the source" ++ weak
    else if vacuity.isSome then "partial: proved of solar-verify's exported specification" ++ weak
    else "proved (published statement, Shapes.Meets of Shapes.bundlePost of the " ++
      "specification solar-verify exported in this run, NonVacuous in the statement): " ++
      "the specification of every source result on a valid call, hence of every " ++
      "bytecode result that is not an inert failure"
  let mut term := "proved (published statement, Shapes.Terminates): the source ends on every valid call " ++
    (if kind == "compiled" then "with any status (no specification declares the allowed ones)"
     else "with an allowed status") ++
    (if res then "; the bytecode too, at gas from the bound on"
     else "; the bytecode's ending at a proved gas is not (resources)")
  if kind != "compiled" && vacuity.isSome then term := "partial: " ++ term ++ weak
  let equiv := "proved (published statement, Shapes.Equiv): at every gas below 2^256 every " ++
    "result of the exact bytecode on a valid call is the source's, or a failure that changes " ++
    "nothing (out of gas or a revert, whatever its data)" ++
    (if res then "; such a failure only below the gas bound, and from the bound on exactly the source's, " ++
      "revert data included (Shapes.EquivG, " ++
      (if kind == "compiled" then "a field of Shapes.Compiled)" else "Shapes.Certified.equivG)")
     else "")
  return #[("equivalence", equiv), ("termination", term), ("spec", specS),
    ("resources", if res then "proved (published statement, Shapes.Resources): from the gas bound on, below " ++
      "2^64, the bytecode gives the source's result" else "not proved"),
    ("vacuity", if kind == "compiled" then "not applicable (no specification)"
      else match vacuity with
        | none => "proved non-vacuous (NonVacuous in the statement)"
        | some v => "not shown: " ++ v)]

def stObj (st : Array (String × String)) : Json := Json.mkObj (st.toList.map fun (k, v) => (k, Json.str v))
def stUpd (st : Array (String × String)) (k : String) (f : String → String) : Array (String × String) :=
  st.map fun (k', v) => if k' == k then (k', f v) else (k', v)
def stGet (st : Array (String × String)) (k : String) : String := ((st.find? (·.1 == k)).map (·.2)).getD ""

/-! ## The succeeds witness (succeeds_witness.py) -/

/-- shape.json's succeeds_witness, checked: (function, selector, arity, args, storage). -/
def swCheck (sw : Keyed SucceedsWitnessShape) : Except String (String × Nat × Nat × List Nat × List Nat) := do
  unless sameKeys sw ["function", "sel", "arity", "args", "storage"] do
    throw "succeeds_witness must be {function, sel, arity, args, storage}"
  let w := sw.val
  let f := w.«function».getD ""
  unless isIdent f do throw "succeeds_witness.function must be a Solidity name"
  let some sel := w.sel | throw "succeeds_witness: sel and arity"
  let some n := w.arity | throw "succeeds_witness: sel and arity"
  unless sel < 2 ^ 32 && n < 64 do throw "succeeds_witness: sel and arity"
  let words (ws : Option (Array Nat)) : Option (List Nat) := do
    let a ← ws
    if a.all (· < 2 ^ 256) then some a.toList else none
  let some args := words w.args | throw "succeeds_witness.args must be arity words below 2^256"
  unless args.length == n do throw "succeeds_witness.args must be arity words below 2^256"
  let some st := words w.storage | throw "succeeds_witness.storage must be words below 2^256"
  return (f, sel, n, args, st)

def swDescribe (sw : Keyed SucceedsWitnessShape) : String :=
  match swCheck sw with
  | .ok (f, _, n, _, _) => s!"the succeeds witness {f} on {n} zero word(s) with no value, from the constructor's slots " ++
      "written with 0: its precondition holds there, and the statement's allowed statuses and " ++
      "postcondition (the export's, each with the witness clause) require it to succeed"
  | .error _ => ""

/-- BASE (a `Call → Observable → Prop` term) with the witness clause: `call = W → (some function
spec's precondition holds of call) → obs.success = true`. -/
def swStrengthen (base : T) (sw : Keyed SucceedsWitnessShape) (storage : T) (bundle : String) (ctx : T) : CommandElabM T := do
  let (_, sel, n, args, st) ← match swCheck sw with | .ok v => pure v | .error e => refuse s!"shape.json: {e}"
  if args.any (· != 0) || st.any (· != 0) then refuse "shape.json: succeeds_witness: only the zero call is supported"
  let selT := T.num sel
  let nT := T.num n
  let callStx ← `(⟨_root_.SolidCore.Refinement.Abi.calldata $selT.stx (List.replicate $nT.stx 0), 0,
      _root_.SolidCore.Refinement.Shapes.zeros ($storage.stx)⟩)
  let callTxt := s!"⟨_root_.SolidCore.Refinement.Abi.calldata {sel} (List.replicate {n} 0), 0, " ++
    s!"_root_.SolidCore.Refinement.Shapes.zeros ({storage.txt})⟩"
  let b := mkIdent (nameOf s!"_root_.{bundle}")
  let bs := mkIdent (nameOf s!"_root_.{bundle}")
  let dom ← `(∃ fs ∈ ($b).spec.specs, ∃ args pre, _root_.SolidCore.Spec.Pre $bs fs (($ctx.stx) call) pre call args)
  let domTxt := s!"∃ fs ∈ (_root_.{bundle}).spec.specs, ∃ args pre, " ++
    s!"_root_.SolidCore.Spec.Pre _root_.{bundle} fs (({ctx.txt}) call) pre call args"
  return ⟨← `(fun call obs => ($base.stx) call obs ∧ (call = $callStx → ($dom) → obs.success = true)),
    s!"fun call obs => ({base.txt}) call obs ∧ (call = {callTxt} → ({domTxt}) → obs.success = true)"⟩

/-! ## The specification keys (final.py's spec_of) -/

structure SpecOf where
  allowed : Option T := none
  post : Option T := none
  boundSpec : Bool := false
  boundAllowed : Bool := false
  vacuity : Option String := none
  nonvac : Option T := none
  allowedVac : Option String := none
  specArgs : Array T := #[]

def specOf (r : Run) (shape : Shape) (kind : String) (opened : Bool) (valid : T) : CommandElabM SpecOf := do
  if kind == "compiled" then
    for (k, present) in [("allowed", shape.allowed.isSome), ("post", shape.post.isSome),
        ("spec_export", shape.spec_export.isSome), ("nonvacuous", shape.nonvacuous.isSome),
        ("vacuity", shape.vacuity.isSome), ("allowed_vacuity", shape.allowed_vacuity.isSome)] do
      if present then refuse s!"shape.json: kind compiled states no specification (no {k})"
    return {}
  let mut sp : SpecOf := {}
  let bundle := s!"_root_.{r.exportNs}.{r.contract}"
  let seCtx := shape.spec_export.bind (·.val.ctx)
  if shape.allowed_export == some true then
    if shape.allowed.isSome || shape.spec_export.isNone then
      refuse "shape.json: allowed_export needs spec_export and excludes allowed"
    let ctx ← userTerm "ctx" seCtx
    sp := { sp with allowed := some (← T.app (T.id "_root_.SolidCore.Refinement.Shapes.bundleAllowed")
      #[T.id bundle, ← ctx.paren]), boundAllowed := true }
  else if shape.allowed_export.isSome then refuse "shape.json: allowed_export must be true when present"
  else sp := { sp with allowed := some (← userTerm "allowed" shape.allowed) }
  if let some se := shape.spec_export then
    if shape.post.isSome then refuse "shape.json: spec_export and post exclude each other"
    unless sameKeys se ["ctx", "step"] do
      refuse "shape.json: spec_export must be {\"ctx\": ..., \"step\": ...}"
    let mut post ← T.app (T.id "_root_.SolidCore.Refinement.Shapes.bundlePost")
      #[T.id bundle, ← (← userTerm "ctx" se.val.ctx).paren, ← (← userTerm "step" se.val.step).paren]
    if opened then post := ⟨← `(fun _ => $post.stx), "fun _ => " ++ post.txt⟩
    sp := { sp with post := some post, boundSpec := true }
  else sp := { sp with post := some (← userTerm "post" shape.post) }
  if let some avs := shape.allowed_vacuity then
    let av := avs.strip
    if av.isEmpty then refuse "shape.json: allowed_vacuity must say why"
    unless shape.nonvacuous.isSome do
      refuse "shape.json: allowed_vacuity narrows nonvacuous (the specification's half stays): it needs nonvacuous"
    sp := { sp with allowedVac := some av }
  let vacuityStr := (shape.vacuity.getD "").strip
  for (k, v) in [("allowed", sp.allowed), ("post", sp.post)] do
    if k == "allowed" && sp.allowedVac.isSome then continue
    if let some v := v then
      if isTrivial v.txt && vacuityStr.isEmpty then
        refuse s!"shape.json: {k} is trivially true ({v.txt.quote}): it must reject something, or vacuity must say why it does not"
  if shape.nonvacuous.isSome then
    if shape.vacuity.isSome then refuse "shape.json: nonvacuous and vacuity exclude each other"
    sp := { sp with nonvac := some (← userTerm "nonvacuous" shape.nonvacuous) }
  else if !vacuityStr.isEmpty then sp := { sp with vacuity := some vacuityStr }
  else refuse s!"shape.json: kind {kind} needs nonvacuous (a proof that the specification and the allowed statuses reject something) or vacuity (why that is not shown)"
  if let some sw := shape.succeeds_witness then
    unless sp.boundSpec && sp.boundAllowed && sp.nonvac.isSome && !opened do
      refuse "shape.json: succeeds_witness needs spec_export, allowed_export and nonvacuous"
    unless shape.statement == some "expected" do refuse "shape.json: succeeds_witness is for statement expected only"
    let storage ← userTerm "storage" shape.storage
    let ctx ← userTerm "ctx" seCtx
    let b := s!"{r.exportNs}.{r.contract}"
    sp := { sp with allowed := some (← swStrengthen sp.allowed.get! sw storage b ctx),
                    post := some (← swStrengthen sp.post.get! sw storage b ctx) }
  let mut args := #[← sp.allowed.get!.paren, ← sp.post.get!.paren]
  if opened then
    args := #[← (← userTerm "env_ok" shape.env_ok).paren, ← (← userTerm "wide" shape.wide).paren,
      ← (← userTerm "admit" shape.«admit»).paren, ← valid.paren] ++ args
  return { sp with specArgs := args }

/-! ## Constructor arguments, pinned bytes and iteration bounds -/

/-- shape.json's ctor_args, checked: the words and their widths. -/
def ctorArgs? (shape : Shape) (kind : String) : CommandElabM (Option (Array (String × Nat))) := do
  let some xs := shape.ctor_args | return none
  unless (kind == "compiled" || kind == "certified") && shape.sem.isNone && shape.source_sem.isNone do
    refuse "shape.json: ctor_args is for kinds compiled and certified on a checked source with SolidCore's semantics"
  if kind == "certified" && shape.statement != some "expected" then
    refuse "shape.json: ctor_args with kind certified is stated by statement expected"
  if xs.isEmpty then refuse "shape.json: ctor_args must be a non-empty list"
  if let some rj := shape.ctor_returns then
    let ok := match rj.val.witness with
      | some w => sameKeys rj ["witness"] && w.size == xs.size
      | none => false
    unless ok do refuse "shape.json: ctor_returns must be {\"witness\": [one natural number per argument]}"
  let mut out := #[]
  for i in [0:xs.size] do
    let x := xs[i]!
    unless sameKeys x ["var", "lt"] do
      refuse "shape.json: each ctor_args entry must be {\"var\": ..., \"lt\": ...}"
    let lt := x.val.lt.getD ""
    let w? := if lt.startsWith "2 ^ " && (lt.drop 4).all Char.isDigit && !(lt.drop 4).isEmpty then (lt.drop 4).toNat? else none
    if x.val.var != some s!"A{i}" then refuse s!"shape.json: ctor_args entry {i} must name A{i}"
    let some w := w? | refuse "shape.json: a ctor_args bound must be 2 ^ W, W 1 (a bool) or a multiple of 8 from 8 to 256"
    unless w == 1 || (8 ≤ w && w ≤ 256 && w % 8 == 0) do refuse "shape.json: a ctor_args bound must be 2 ^ W, W 1 (a bool) or a multiple of 8 from 8 to 256"
    out := out.push (s!"A{i}", w)
  let _ ← userTerm "contract" shape.contract
  let _ ← userTerm "fuel" shape.fuel
  if let some w := shape.ctor_returns.bind (·.val.witness) then
    for (x, (_, wd)) in w.toList.zip out.toList do
      if x ≥ 2 ^ wd then refuse s!"shape.json: the witness word {x} is not below 2 ^ {wd}"
  return some out

/-- The claim's binders and premises for constructor arguments: `∀ (A0 … : Nat), A0 < 2 ^ W0 → …
[→ CtorReturns FUEL CONTRACT [A0, …]] → BODY`. -/
def ctorClaim (shape : Shape) (args : Array (String × Nat)) (body : T) : CommandElabM T := do
  let vars := args.map (·.1)
  let ids : Array Ident := vars.map (mkIdent ·.toName)
  let mut acc := body
  let mut prefixTxt := ""
  if shape.ctor_returns.isSome then
    let fuel ← userTerm "fuel" shape.fuel
    let contract ← userTerm "contract" shape.contract
    let ws ← T.list (vars.map T.id)
    let ret ← T.app (T.id "_root_.SolidCore.Refinement.Generic.CtorReturns") #[← fuel.paren, ← contract.paren, ws]
    acc := ⟨← `($ret.stx → $acc.stx), ""⟩
    prefixTxt := ret.txt ++ " → "
  for (v, w) in args.reverse do
    let p ← T.lt (T.id v) (← T.pow2 w)
    acc := ⟨← `($p.stx → $acc.stx), ""⟩
  let lts := String.join (args.toList.map fun (v, w) => s!"{v} < 2 ^ {w} → ")
  acc := ⟨← `(∀ ($ids* : Nat), $acc.stx), s!"∀ ({" ".intercalate vars.toList} : Nat), " ++ lts ++ prefixTxt ++ "\n      " ++ body.txt⟩
  return acc

/-- The conjunct for ctor_returns: the constructor returns on the witness words. -/
def ctorWitness? (shape : Shape) : CommandElabM (Option T) := do
  let some w := shape.ctor_returns.bind (·.val.witness) | return none
  let ws ← T.list (w.map T.num)
  some <$> T.app (T.id "_root_.SolidCore.Refinement.Generic.CtorReturns")
    #[← (← userTerm "fuel" shape.fuel).paren, ← (← userTerm "contract" shape.contract).paren, ws]

/-- pinned_bytes/pinned_module and iteration_bound, checked. -/
def pinnedAndBound (shape : Shape) (kind proofMod : String) (specMods : Array String) :
    CommandElabM (Option (T × String) × Option (String × Nat)) := do
  let mut pinned := none
  let mut ib := none
  if shape.pinned_bytes.isSome || shape.pinned_module.isSome then
    unless ["certified", "functional", "compiled"].contains kind do
      refuse "shape.json: pinned_bytes is for kinds certified, functional and compiled"
    let pmod := shape.pinned_module.getD ""
    unless isLeanName pmod do refuse "shape.json: pinned_bytes needs pinned_module, the data module that defines it"
    if pmod == proofMod then refuse "shape.json: the pinned bytes cannot come from the proof module"
    pinned := some (← userTerm "pinned_bytes" shape.pinned_bytes, pmod)
  if let some b := shape.iteration_bound then
    unless ["certified", "functional", "compiled"].contains kind do
      refuse "shape.json: iteration_bound is for kinds certified, functional and compiled"
    unless sameKeys b ["var", "max"] do refuse "shape.json: iteration_bound must be {\"var\": V, \"max\": N}"
    let v := b.val.var.getD ""
    unless isIdent v && (v.toList.head?.any Char.isUpper) do refuse "shape.json: iteration_bound.var must be a capitalised identifier"
    let some n := b.val.max | refuse "shape.json: iteration_bound.max must be a natural number literal"
    let wordIn (m : String) : Bool := (m.splitToList fun c => !(isIdRest c)).contains v
    if ["code", "runtimeBytes", "c"].contains v || (specMods.push proofMod).any wordIn then
      refuse s!"shape.json: iteration_bound.var {v.quote} clashes with a module or statement name"
    ib := some (v, n)
  return (pinned, ib)

/-! ## NonVacuous -/

def callT : T := T.id "_root_.SolarTV.Call"
def obsT : T := T.id "_root_.SolarTV.Observable"

/-- The definition of the statement's non-vacuity, named NV (final.py's nonvac_text). -/
def nonvacDecl (valid post allowed : T) (allowedVac : Option String) (ib : Option String) (nv : String := "NonVacuous") :
    CommandElabM Command := do
  let c := callT.stx; let o := obsT.stx
  let nvId := mkIdent nv.toName
  let spec ← `((∃ (call : $c) (obs : $o), ($valid.stx) call ∧ ¬ ($post.stx) call obs))
  let nvAt := match ib with | some v => s!" (at the iteration bound {v})" | none => ""
  let (body, doc) ← match allowedVac with
    | some av => do
      let b ← `(∃ (call : $c) (obs : $o), ($valid.stx) call ∧ ¬ ($post.stx) call obs)
      pure (b, s!"\nThe specification is not vacuous{nvAt}: some valid call has a result it rejects (the allowed\nstatuses reject nothing: {av}). ")
    | none => do
      let b ← `($spec ∧ (∃ (call : $c) (obs : $o), ($valid.stx) call ∧ obs.success = false ∧ ¬ ($allowed.stx) call obs))
      pure (b, s!" The specification and the allowed statuses are not vacuous{nvAt}: some valid call has a result\nthe specification rejects, and some valid call has a revert the allowed statuses reject. ")
  match ib with
  | some v => `($(mkDoc doc):docComment def $nvId ($(mkIdent v.toName) : Nat) : Prop := $body)
  | none => `($(mkDoc doc):docComment def $nvId : Prop := $body)

end Certify.Statement
