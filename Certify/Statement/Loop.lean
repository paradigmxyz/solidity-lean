import Certify.Statement.Plain

/-!
# The loop route's expected statement (parts with statement expected)

final.py's loop_expected_mode: the driver-fixed statement of a contract with loop functions, built
from data only (each part's call data), never from the parts' Lean terms. It states the bytes, the
export's inventory, and per part the inhabited valid calls, Shapes.Certified and the export's
well-typed NonVacuous, or the checked absence of a spec: terms only. The source file's digest, the
stage files' digests (each hashed here), the bytecode's digest and the compile's metadata go to the
record (`expected`), where the driver's binding check reads them, not into the statement.
-/

set_option hygiene false

namespace Certify.Statement

open Lean Elab Command

def loopSem : String := "SolidCore.Refinement.Generic.Loop.solidCoreRuntime"
def loopFrame : String := "SolidCore.Spec.TreeLoop.ctx0"

def partKeys : List String := ["function", "valid", "allowed", "allowed_export", "post", "spec_export", "nonvacuous",
  "vacuity", "allowed_vacuity", "gas", "iteration_bound", "proof", "spec", "excluded"]
def notInParts : List String := ["pinned_bytes", "pinned_module", "sem", "prog", "env_ok", "wide", "admit",
  "statement", "ctor_args", "ctor_returns", "succeeds_witness"]
def expectedPartKeys : List String :=
  (partKeys.filter fun k => !["valid", "allowed", "post", "gas"].contains k) ++ ["call", "no_spec"]

/-- A part's entry of the record, with the fields the record's summary reads. -/
structure PartRecord where
  json : Json
  statuses : Array (String × String)
  nonvacuous : Option String
  vacuity : Option String
  allowedVacuity : Option String
  specBound : Option String
  allowedBound : Bool
  strongest : Bool

/-- final.py's lean_str: printable ASCII without quotes or backslashes. -/
def plainStr (s : String) : CommandElabM T := do
  unless s.toList.all (fun c => ' ' ≤ c && c ≤ '~' && c != '"' && c != '\\') do refuse s!"not a plain string literal: {s.quote}"
  return T.str s

/-- The stage export's stage list, read from the imported manifest module, with every stage file's
SHA-256 computed here: (file, def, pass, sha). -/
unsafe def stageManifestImpl (gen : System.FilePath) (exported : String) :
    CommandElabM (Array (String × String × String × String)) := do
  let c := nameOf s!"{exported}.Manifest.stages"
  unless (← getEnv).contains c do refuse s!"statement expected: no stage manifest {exported}.Manifest (import its module)"
  let rows ← liftCoreM <| (evalConst (List (String × String × String × String)) c : CoreM _)
  if rows.isEmpty then refuse "statement expected: the manifest's stage list is empty"
  let mut out := #[]
  for (f, d, p, _) in rows do
    let sf := gen / s!"{f}.lean"
    unless ← sf.pathExists do refuse s!"statement expected: the manifest's stage {f} has no file {sf}"
    out := out.push (f, d, p, Certify.Sha256.hexDigest (← IO.FS.readBinFile sf))
  let listed := out.map (·.1)
  let mut extra := #[]
  for e in ← gen.readDir do
    if e.fileName.endsWith ".lean" then
      let stem := String.ofList (e.fileName.toList.take (e.fileName.length - 5))
      unless listed.contains stem || stem == "Manifest" || stem == "Spec" do extra := extra.push stem
  unless extra.isEmpty do refuse s!"statement expected: stage modules the manifest does not list: {extra.qsort (· < ·)}"
  let (f0, d0, p0, _) := out[0]!
  let (fn, dn, pn, _) := out[out.size - 1]!
  unless (f0, d0, p0) == ("Stage0", "stage0", "lower-evm-shaped") && (fn, dn, pn) == ("Bytecode", "bytecode", "assemble") do
    refuse "statement expected: the stage list is not first lowered MIR (Stage0) to Bytecode"
  return out

@[implemented_by stageManifestImpl]
opaque stageManifest (gen : System.FilePath) (exported : String) :
    CommandElabM (Array (String × String × String × String))

/-- The valid calls of a part, from its call data. -/
def expectedValid (sel arity : Nat) (lim : Option (String × Nat)) (bound : Option T) : CommandElabM T := do
  let args := (List.range arity).toArray.map (s!"a{·}")
  let mut conj : Array T := ← args.mapM fun x => do T.lt (T.id x) (← T.pow2 256)
  if let some (k, i) := lim then
    let b := bound.getD (T.num 0)
    if k == "arg" then conj := conj.push (← T.le (T.id s!"a{i}") b)
    else conj := conj.push (← T.le (← T.app (T.id "_root_.SolarTV.slotValue") #[T.id "σ", T.num i]) b)
  let argsL ← T.list (args.map T.id)
  let cd ← T.app (T.id "_root_.SolidCore.Refinement.Abi.calldata") #[T.num sel, argsL]
  let callEq : T := ⟨← `(call = { calldata := $cd.stx, callvalue := 0, storage := σ }),
    "call = { calldata := " ++ cd.txt ++ ", callvalue := 0, storage := σ }"⟩
  let mut body := callEq
  for c in conj.reverse do body := ⟨← `($c.stx ∧ $body.stx), ""⟩
  let pre := String.join (conj.toList.map (·.txt ++ " ∧ "))
  let mut ex := body.stx
  for x in (#["σ"] ++ args).reverse do
    ex ← `(Exists fun $(mkIdent x.toName) => $ex)
  return ⟨ex, "∃ " ++ " ".intercalate (#["σ"] ++ args).toList ++ ", " ++ pre ++ callEq.txt⟩

/-- A proof of ∃ call, VALID: every argument zero, from empty storage. -/
def expectedInhabited (arity : Nat) (hasLim : Bool) (bound : Option Term) : CommandElabM Term := do
  let zeros : Array Term := (List.replicate arity (Syntax.mkNumLit "0")).toArray.map (⟨·⟩)
  let decs : Array Term ← (List.replicate arity ()).toArray.mapM fun _ => `(by decide)
  let lim : Array Term ← if hasLim then pure #[← `(Nat.zero_le $(bound.getD ⟨Syntax.mkNumLit "0"⟩))] else pure #[]
  let ps := zeros ++ decs ++ lim
  `(⟨_, [], $ps,*, rfl⟩)

/-- final.py's loop_expected_mode. -/
def loopExpectedMode (r : Run) : CommandElabM Plan := do
  let shape := r.shape
  let kind := shape.kind.getD ""
  unless kind == "certified" do refuse "shape.json: statement expected with parts is for kind certified"
  -- The manifest's own keys: a key of a part, or one parts do not take, is refused.
  for k in partKeys ++ notInParts.filter (· != "statement") do
    if r.keys.contains k && k != "spec" && k != "excluded" then refuse s!"shape.json: with parts, {k} belongs to a part, or is not supported"
  if !(shape.env.getD #[]).isEmpty then refuse "shape.json: parts take no env assumptions"
  let some srcPath := r.cfg.source | refuse "statement expected needs --source, this run's source file"
  let src : System.FilePath := srcPath
  unless ← src.pathExists do refuse s!"--source {src} is not a file"
  let srcSha := Certify.Sha256.hexDigest (← IO.FS.readBinFile src)
  let srcName := src.fileName.getD srcPath
  let gen : System.FilePath := r.cfg.gen.getD s!"Certified/{r.name}/gen/{r.contract}"
  let exported ← runExport shape r.contract
  let stages ← stageManifest gen exported
  let some ex := shape.expected | refuse "shape.json: statement expected needs expected {toolchain, inventory, inventory_module}"
  unless sameKeys ex ["toolchain", "inventory", "inventory_module"] do
    refuse "shape.json: statement expected needs expected {toolchain, inventory, inventory_module}"
  let tc := ex.val.toolchain
  let tcArgs := (tc.bind (·.val.arguments)).getD #[]
  unless (tc.map (sameKeys · ["compiler", "arguments", "evm_version", "optimization"])).getD false && !tcArgs.isEmpty do
    refuse "shape.json: expected.toolchain must be {compiler, arguments, evm_version, optimization}"
  if tcArgs[0]! != srcName then refuse s!"shape.json: the compiler's first argument is {tcArgs[0]!.quote}, not the source {srcName.quote}"
  let some inv := ex.val.inventory | refuse "shape.json: expected.inventory must list [name, selector] pairs"
  let invMod := ex.val.inventory_module.getD ""
  unless isLeanName invMod do refuse "shape.json: expected.inventory_module must be a module name"
  let saNs := shape.source_ast.bind (·.val.«namespace»)
  let srcMod := s!"{r.modRoot}.Source"
  unless saNs == some s!"Certified.{r.name}.Src" && shape.source_ast.bind (·.val.contract) == some r.contract do
    refuse s!"shape.json: statement expected needs source_ast of this contract in Certified.{r.name}.Src ({srcMod})"
  unless shape.source_sem == some loopSem do
    refuse s!"shape.json: statement expected states the loop route's source semantics {loopSem}"
  let fuel ← userTerm "fuel" shape.fuel
  unless fuel.txt.toList.all (fun c => c.isDigit || " ^+*()".contains c) do refuse "shape.json: fuel must be a numeral expression"
  let proofMod := shape.proof_module.getD ""
  unless isLeanName proofMod && ![s!"{r.modRoot}.Statement", s!"{r.modRoot}.Final", srcMod, invMod].contains proofMod do
    refuse "shape.json: proof_module must be a module other than the statement's inputs"
  let parts := shape.parts.getD #[]
  unless !parts.isEmpty do refuse "shape.json: parts must be a non-empty list of objects"
  let fns := parts.map fun p => p.val.«function».getD ""
  unless fns.all isIdent do refuse "shape.json: every part needs function, an identifier"
  unless (dedup fns).size == fns.size do refuse "shape.json: two parts name the same function"
  if shape.deployed.isSome then refuse "shape.json: deployed: the deployed loop statement is not stated by this command yet"
  let ns := r.ns
  let S := s!"_root_.Certified.{r.name}.gen.{r.contract}.Spec"
  let B := s!"{S}.{r.contract}"
  let I := s!"_root_.Certified.{invMod}"
  let contract ← T.app (T.id "_root_.SolidCore.Solidity.TypeCheck.CheckedInput.contract")
    #[T.id s!"_root_.{saNs.getD ""}.importedSourceUnit", ← plainStr r.contract]
  let sem ← T.app (T.id s!"_root_.{loopSem}") #[← fuel.paren]
  let frameFun : T := ⟨← `((fun _ => $(mkIdent (nameOf s!"_root_.{loopFrame}")))), s!"(fun _ => _root_.{loopFrame})"⟩
  let postArgs := #[T.id B, frameFun, T.id "_root_.SolidCore.Refinement.Shapes.idStep"]
  let post ← T.app (T.id "_root_.SolidCore.Refinement.Shapes.bundlePost") postArgs
  let allowed ← T.app (T.id "_root_.SolidCore.Refinement.Shapes.bundleAllowed") #[T.id B, frameFun]
  let invNames := inv.map (·.1)
  let invSels := inv.map (·.2)
  let codeI := r.nsId "code"
  let mut claims : Array T := #[]
  let mut terms : Array Term := #[]
  let mut recs : Array PartRecord := #[]
  let mut sels : Array Nat := #[]
  let mut nospecAny := false
  for (pk, fn) in parts.zip fns do
    for k in pk.keys do
      unless expectedPartKeys.contains k do refuse s!"shape.json: part {fn}: unknown key {k}"
    let p := pk.val
    unless (p.call.map (sameKeys · ["selector", "arity", "limit", "per_iteration_gas", "exit_gas", "M"])).getD false do
      refuse s!"shape.json: part {fn}: call must be {"{"}selector, arity, limit, per_iteration_gas, exit_gas, M}"
    let c := (p.call.map (·.val)).getD {}
    let (some sel, some arity, some pig, some eg) := (c.selector, c.arity, c.per_iteration_gas, c.exit_gas)
      | refuse s!"shape.json: part {fn}: call's selector, arity and gas parts must be naturals"
    unless sel < 2 ^ 32 do refuse s!"shape.json: part {fn}: call's selector, arity and gas parts must be naturals"
    let lim? : Option (Option (String × Nat)) := match c.limit with
      | none => some none
      | some (k, i) => if (k == "arg" && i < arity) || k == "slot" then some (some (k, i)) else none
    let some lim := lim? | refuse s!"shape.json: part {fn}: call.limit must be null, [\"arg\", i] or [\"slot\", n]"
    if lim.isNone != c.M.isSome then
      refuse s!"shape.json: part {fn}: a literal limit (call.limit null) needs its iteration count M, and only it"
    let iters := c.M.getD 0
    if sels.contains sel then refuse s!"shape.json: two parts state the selector {sel}"
    sels := sels.push sel
    let proof ← userTerm "proof" p.proof
    let ib := p.iteration_bound
    if ib.isNone != lim.isNone then
      refuse s!"shape.json: part {fn}: an iteration bound exactly when the loop's limit is the call's"
    let mut kmax := 0
    if let some ibj := ib then
      let some m := ibj.val.max.filter fun _ => sameKeys ibj ["var", "max"] && ibj.val.var == some "K"
        | refuse s!"shape.json: part {fn}: iteration_bound must be {"{"}\"var\": \"K\", \"max\": N}"
      kmax := m
    let bnd : Option T := if ib.isSome then some (T.id "K") else none
    let gasBody ← match bnd with
      | some k => do let m ← `($k.stx * $(Syntax.mkNumLit (toString pig)) + $(Syntax.mkNumLit (toString eg))); pure (⟨m⟩ : Term)
      | none => do let m ← `($(Syntax.mkNumLit (toString iters)) * $(Syntax.mkNumLit (toString pig)) + $(Syntax.mkNumLit (toString eg))); pure (⟨m⟩ : Term)
    let gas : T := ⟨← `(fun _ => $gasBody), match bnd with
      | some _ => s!"fun _ => K * {pig} + {eg}" | none => s!"fun _ => {iters} * {pig} + {eg}"⟩
    let valid ← expectedValid sel arity lim bnd
    let kT : Term := ⟨mkIdent `K⟩
    let inh ← expectedInhabited arity lim.isSome (if bnd.isSome then some kT else none)
    let argT : Array Term := if bnd.isSome then #[⟨mkIdent `hK⟩] else #[]
    let hasSpec := p.spec_export.isSome
    let existsCall : T := ⟨← `((∃ (call : _root_.SolarTV.Call), $valid.stx)), s!"(∃ (call : _root_.SolarTV.Call), {valid.txt})"⟩
    let funValid : T := ⟨← `((fun call => $valid.stx)), s!"(fun call => {valid.txt})"⟩
    let certified (al po : T) : CommandElabM T := do
      T.app (T.id "_root_.SolidCore.Refinement.Shapes.Certified") #[← sem.paren, T.id "c", codeI, funValid, al, po, ← gas.paren]
    let mut claim : T := default
    let mut term : Term := ⟨Syntax.missing⟩
    let kId := mkIdent `K; let hKId := mkIdent `hK
    let maxT := T.num kmax
    if hasSpec then
      let expSE : SpecExportShape := { ctx := some s!"fun _ => {loopFrame}", step := some "SolidCore.Refinement.Shapes.idStep" }
      unless p.allowed_export == some true &&
          (p.spec_export.map fun se => sameKeys se ["ctx", "step"] && se.val == expSE).getD false do
        refuse s!"shape.json: part {fn}: the expected statement states the export in the fixed frame {loopFrame}"
      unless invSels.contains sel do refuse s!"shape.json: part {fn}: its selector {sel} is not in the export's inventory"
      if p.no_spec.isSome || p.vacuity.isSome then
        refuse s!"shape.json: part {fn}: a part with the export's spec has nonvacuous, not no_spec or vacuity"
      let nonvac ← userTerm "nonvacuous" p.nonvacuous
      let selT := T.num sel
      let specs := mkIdent (nameOf s!"{B}.spec.specs")
      let rejects ← T.not (← T.app (T.id "_root_.SolidCore.Refinement.Shapes.bundlePost") (postArgs ++ #[T.id "call", T.id "obs"]))
      let nv : T := ⟨← `(∃ (call : _root_.SolarTV.Call) (obs : _root_.SolarTV.Observable), ($valid.stx) ∧
          (∃ s ∈ $specs, s.selector = $selT.stx ∧
            ∃ vs, _root_.SolidCore.Spec.decodeWords s.rets (_root_.SolidCore.Spec.words obs.output) = some vs) ∧
          $rejects.stx),
        s!"∃ (call : _root_.SolarTV.Call) (obs : _root_.SolarTV.Observable), ({valid.txt}) ∧\n" ++
        s!"        (∃ s ∈ {B}.spec.specs, s.selector = {sel} ∧\n" ++
        "          ∃ vs, _root_.SolidCore.Spec.decodeWords s.rets (_root_.SolidCore.Spec.words obs.output) = some vs) ∧\n" ++
        s!"        {rejects.txt}"⟩
      let cert ← certified (← allowed.paren) (← post.paren)
      let ex ← T.existsOk contract cert (sep := " ∧\n        ")
      let body ← T.and existsCall (← T.and (← nv.paren) ex (sep := " ∧\n      ")) (sep := " ∧\n      ")
      let pA : Term := ⟨Syntax.mkApp (← `(($proof.stx))) argT⟩
      let nA : Term := ⟨Syntax.mkApp (← `(($nonvac.stx))) argT⟩
      let inner ← `(⟨$inh, $nA, $pA⟩)
      if bnd.isSome then
        let le ← T.le (T.id "K") maxT
        claim := ⟨← `(∀ ($kId : Nat), $le.stx → $body.stx), s!"∀ (K : Nat), K ≤ {kmax} →\n      {body.txt}"⟩
        term ← `(fun $kId $hKId => $inner)
      else
        claim := body; term := inner
    else
      let nsThm := p.no_spec.getD ""
      unless isLeanName nsThm && nsThm.startsWith s!"Certified.{invMod}." do
        refuse s!"shape.json: part {fn}: a part without the export's spec needs no_spec, a theorem of {invMod}"
      if p.nonvacuous.isSome || p.allowed_export.isSome || p.allowed_vacuity.isSome then
        refuse s!"shape.json: part {fn}: a part without a spec has no nonvacuous or allowed statuses"
      let qual := s!"{r.contract}.{fn}"
      if invSels.contains sel || invNames.contains qual then
        refuse s!"shape.json: part {fn}: the export specifies it (name or selector): never True"
      nospecAny := true
      let qualT ← plainStr qual
      let absent : T := ⟨← `(($(mkIdent (nameOf s!"{B}.spec.specs.all")) fun s => s.name != $qualT.stx && s.selector != $((T.num sel).stx)) = true),
        s!"({B}.spec.specs.all fun s => s.name != {qualT.txt} && s.selector != {sel}) = true"⟩
      let tt : T := ⟨← `((fun _ _ => True)), "(fun _ _ => True)"⟩
      let cert ← certified tt tt
      let ex ← T.existsOk contract cert (sep := " ∧\n        ")
      let body ← T.and existsCall ex (sep := " ∧\n      ")
      let pA : Term := ⟨Syntax.mkApp (← `(($proof.stx))) argT⟩
      let inner ← `(⟨$inh, $pA⟩)
      let nsI := mkIdent (nameOf s!"_root_.{nsThm}")
      if bnd.isSome then
        let le ← T.le (T.id "K") maxT
        let q : T := ⟨← `(∀ ($kId : Nat), $le.stx → $body.stx), s!"∀ (K : Nat), K ≤ {kmax} →\n      {body.txt}"⟩
        claim ← T.and absent q
        term ← `(⟨$nsI, fun $kId $hKId => $inner⟩)
      else
        claim ← T.and absent body
        term ← `(⟨$nsI, $inner⟩)
    claims := claims.push claim
    terms := terms.push term
    let vac : Option String := if hasSpec then none else some (p.vacuity.getD "translation only: no spec in the export")
    let avac : Option String := if hasSpec then p.allowed_vacuity else none
    let mut st := statuses kind p.spec hasSpec vac
    if let some av := avac then
      st := stUpd st "termination" (· ++ s!" (the allowed statuses reject nothing: {av})")
      st := stUpd st "vacuity" (· ++ s!"; the allowed statuses: none rejected ({av})")
    let nvS : Option String := if hasSpec then some s!"{ns}.Statement (well-typed, by {p.nonvacuous.getD ""})" else none
    let specB : Option String := if hasSpec then some (B.drop 7).toString else none
    recs := recs.push {
      json := Json.mkObj ([
        ("function", Json.str fn), ("selector", Json.str s!"0x{"".pushn '0' (8 - (Nat.toDigits 16 sel).length)}{String.ofList (Nat.toDigits 16 sel)}"),
        ("valid", Json.str s!"fun call => {valid.txt}"), ("gas", Json.str gas.txt),
        ("nonvacuous", jstr nvS),
        ("no_spec", toJson p.no_spec), ("vacuity", jstr vac), ("allowed_vacuity", jstr avac),
        ("spec_bound_to_export", jstr specB),
        ("allowed_bound_to_export", Json.bool hasSpec), ("spec", specJ p.spec), ("statuses", stObj st),
        ("strongest", Json.bool (hasSpec && avac.isNone)),
        ("iteration_bound", match ib with | some _ => Json.mkObj [("var", "K"), ("max", kmax)] | none => .null),
        ("excluded", excludedJ p.excluded)] : List (String × Json))
      statuses := st, nonvacuous := nvS, vacuity := vac, allowedVacuity := avac, specBound := specB,
      allowedBound := hasSpec, strongest := hasSpec && avac.isNone }
  -- the fixed conjuncts
  let bytesSha := Certify.Sha256.hexDigest (ByteArray.mk (r.bytes.map (·.toUInt8)))
  let eqT (lhs : String) (rhs : T) : CommandElabM T := T.eq (T.id lhs) rhs
  let invLit ← T.list (← inv.mapM fun (n, s) => do
    let nT ← plainStr n; let sT := T.hexNum s 8
    pure ⟨← `(($nT.stx, $sT.stx)), s!"({nT.txt}, {sT.txt})"⟩)
  let mapFn : T := ⟨← `((fun s => (s.name, s.selector))), "(fun s => (s.name, s.selector))"⟩
  let invLhs ← T.app (T.id s!"{B}.spec.specs.map") #[mapFn]
  -- The statement speaks of terms only: the stages, the spec and the bytes. The artifacts' digests
  -- (the source file's, the stage files', the bytecode's) and the compile's metadata (compiler,
  -- options, EVM version, optimization) stay in the manifest, the record and the driver's binding
  -- check, which ties the terms to exactly those bytes; none is a conjunct of the statement.
  let mut fixed : Array (String × T × Term) := #[
    ("the spec's inventory", ← T.eq invLhs invLit, ⟨mkIdent (nameOf s!"{I}.inventory")⟩)]
  if nospecAny then
    fixed := fixed.push ("no contract invariant", ← eqT s!"{B}.spec.invariants" ⟨← `([]), "[]"⟩, ⟨mkIdent (nameOf s!"{I}.no_invariants")⟩)
  -- the claims, each parenthesized, joined by ∧
  let claimsP ← claims.mapM (·.paren)
  let mut claim := claimsP[claimsP.size - 1]!
  for c in (claimsP.pop).reverse do claim ← T.and c claim
  let mut body : T := ⟨claim.stx, "\n    -- per function\n    " ++ claim.txt⟩
  for (what, prop, _) in fixed.reverse do
    let pp ← prop.paren
    body := ⟨← `($pp.stx ∧ $body.stx), s!"\n    -- {what}\n    {pp.txt} ∧" ++ body.txt⟩
  let binding ← r.binding
  let stmt : T := ⟨← `($binding.stx ∧ $body.stx), binding.txt ++ " ∧" ++ body.txt⟩
  let mut decls ← runtimeDecls r
  decls := decls.push (← exportCodeDecl s!"_root_.{exported}" " The freshly exported bytecode the obligations speak of. ")
  decls := decls.push (← statementDecl stmt " **The published statement** (expected). ")
  decls := decls.push (← r.boundDecl)
  let proofs : Array Term := #[(r.nsId "bound").stx] ++ fixed.map (·.2.2) ++ terms
  let proof ← `(⟨$proofs,*⟩)
  -- the record
  let per (key : String) : String := Id.run do
    let vals := recs.map fun j => stGet j.statuses key
    if (dedup vals).size == 1 then return vals[0]!
    return "per function: " ++ "; ".intercalate ((fns.zip vals).toList.map fun (f, v) => s!"{f}: {v}")
  let some_ (field : PartRecord → Option String) : Json :=
    let vals := (fns.zip recs).filterMap fun (f, j) => (field j).map (s!"{f}: " ++ ·)
    if vals.isEmpty then .null else .str ("; ".intercalate vals.toList)
  let recsOut := recs.map (·.json)
  let exportedB := recs.filterMap (·.specBound)
  let stKeys := #["equivalence", "termination", "spec", "resources", "vacuity"]
  let binds : Array Json := (fixed.map (Json.str ·.1)) ++ #[Json.str "the runtime bytes",
    Json.str "per function: inhabited valid calls and Shapes.Certified, with the export's well-typed NonVacuous or the checked absence of a spec"]
  let record := Json.mkObj ([
    ("module", Json.str s!"{r.modRoot}.Final"), ("statement_module", Json.str s!"{r.modRoot}.Statement"),
    ("theorem", Json.str s!"{ns}.final"), ("kind", Json.str kind), ("shape", "SolidCore.Refinement.Shapes.Certified"),
    ("statement", Json.str (collapse stmt.txt)), ("statement_kind", "expected"),
    ("expected", Json.mkObj [
      ("source_sha256", srcSha), ("source_file", srcName), ("spec_bundle", Json.str (B.drop 7).toString),
      ("inventory", Json.arr (inv.map fun (n, s) => Json.mkObj [("name", n),
        ("selector", Json.str s!"0x{"".pushn '0' (8 - (Nat.toDigits 16 s).length)}{String.ofList (Nat.toDigits 16 s)}")])),
      ("inventory_module", invMod), ("no_invariants", nospecAny), ("toolchain", toJson tc),
      ("stages", Json.arr (stages.map fun (f, d, p, h) => Json.mkObj [("file", f), ("def", d), ("pass", p), ("sha256", h)])),
      ("runtime_sha256", bytesSha), ("binds", Json.arr binds)]),
    ("nonvacuous", some_ (·.nonvacuous)), ("vacuity", some_ (·.vacuity)), ("allowed_vacuity", some_ (·.allowedVacuity)),
    ("spec_bound_to_export", if exportedB.isEmpty then .null else .str exportedB[0]!),
    ("allowed_bound_to_export", Json.bool (recs.any (·.allowedBound))),
    ("assumptions", Json.arr #[]), ("excluded", excludedJ shape.excluded), ("spec", specJ shape.spec),
    ("statuses", Json.mkObj (stKeys.toList.map fun k => (k, Json.str (per k)))),
    ("strongest", Json.bool (recs.all (·.strongest))),
    ("parts", Json.arr recsOut)] : List (String × Json))
  return { decls, proof, record, statementText := stmt.txt,
           stmtImports := #["Verify.Shapes", "Verify.ShapeBundle", "Verify.ShapeSpecExport", "Verify.Spec.Contract",
             "Verify.Spec.TreeLoop", s!"{r.modRoot}.gen.{r.contract}.Spec", s!"{r.modRoot}.gen.{r.contract}.Manifest",
             s!"{r.modRoot}.gen.{r.contract}.Bytecode", srcMod],
           finalImports := #[s!"{r.modRoot}.Statement", proofMod, invMod],
           -- The companion's facts: every part's proof, as the final proof uses them.
           sat := .ok { facts := proofs, data := #[⟨Syntax.mkNumLit "0"⟩] } }

/-- final.py's parts_mode (parts without the expected statement): not stated by this command yet. -/
def partsMode (_r : Run) : CommandElabM Plan :=
  refuse "shape.json: parts without statement expected: not stated by this command yet"

end Certify.Statement
