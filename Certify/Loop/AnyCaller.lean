import Lean
import Verify.Spec.Contract
import Verify.Spec.Tree
import SolidCore.Solidity.Shared.PrecompileCrypto

/-!
# Every-caller route of a loop function

`any_caller_route` states and proves one loop function's translation and property theorems for
every caller, over one run's exported spec and runtime bytes. A module that uses it is

```
import Certify.Loop.AnyCaller
import Verify.Phase2.CallerFrom
import <the profile's translation module>
import <the profile's value module>
import <the run's spec export>
any_caller_route <the export's Bundle> profile <Contract> source_sha256 "<hex>" runtime "<hex>"
```

The export is solar-verify's `--emit-lean-spec` module, imported as is: the command reads its
`Bundle` and `manifest` constants by evaluation, checks them against the run (the manifest's
digests, the function spec's selector, arity and clauses), then elaborates the route's fixed-shape
declarations from syntax quotations naming the profile's constants. Every declaration is
re-checked by the kernel as it is elaborated; `runtime_is_fresh` binds the profile's pinned bytes
to the run's bytes by kernel evaluation, and `<fn>_spec_selector` and `manifest_is_the_runs` bind
the export to the source and the run.

A refusal is an error whose message is one compact JSON record
`{"ok":false,"step":<step>,"reason":<reason>}`.

`any_caller_witness` elaborates the same module up to the property section and then the tree half
for the one caller `0x2000`; the route runs the same probe itself when the every-caller proof fails
and the selector's clauses reference `msg.sender`, to tell a caller-dependent spec from a failure.
-/

set_option hygiene false

namespace Certify.Loop.AnyCaller

open Lean Elab Command Meta
open SolidCore.Spec

/-! ## Refusals -/

def witnessCaller : Nat := 0x2000

def everyCallerFailed : String :=
  "every-caller proof failed: tree_meets_fixed with the caller free does not prove the exported " ++
  "spec of the function's tree, so it does not certify from every caller"

def callerDependent : String :=
  everyCallerFailed ++ "; caller-dependent, witness 0x2000: the same proof for the " ++
  "fixed caller 0x2000 checks"

def noWitness : String :=
  everyCallerFailed ++ "; its proof for the fixed caller 0x2000 fails too, so there is no " ++
  "caller-dependence witness"

/-- What a route label means. -/
def routeMeaning : String → String
  | "sender-reference" => "msg.sender occurs in this selector's clauses"
  | _ => "no sender reference in this selector's clauses"

/-- A structured refusal: the step that refused and the reason. -/
structure Refusal where
  step : String
  reason : String

def Refusal.json (r : Refusal) : Json :=
  Json.mkObj [("ok", false), ("step", r.step), ("reason", r.reason)]

/-- Throws the refusal as an error whose message is its compact JSON record. -/
def refuse {m : Type → Type} {α : Type} [Monad m] [MonadError m] (r : Refusal) : m α :=
  throwError (r.json.compress)

/-! ## Profiles -/

/-- The theorems a non-payable profile proves calls with a value with. -/
structure ValueProfile where
  module : Name
  callv : Name
  g0 : Name
  nonpayable : Name
  rejects : Name
  deriving Inhabited, Repr

/-- One loop function the route covers: the source model's constants its proofs are about. -/
structure Profile where
  ns : Name
  title : String
  contract : String
  final : Name
  fn : String
  specName : String
  src : Name
  selname : Name
  selector : Option Nat
  tree : Name
  body : Name
  treeeq : Name
  call : Name
  argsok : Name
  bytes : Name
  gas : Name
  translationModule : Name
  translation : Name
  value : Option ValueProfile
  deriving Inhabited, Repr

/-- Counter's `bump`. -/
def counter : Profile where
  ns := `Verify.Phase2.CounterCaller
  title := "Counter.bump"
  contract := "Counter"
  final := `Certified.counter_loop.Final
  fn := "bump"
  specName := "Counter.bump"
  src := `Contracts.VerifyCounter.Source
  selname := `bumpSel
  -- `bumpSel`'s value (keccak256("bump(uint256)")[:4]); `bump_spec_selector` checks it.
  selector := some 0xB20EB4C4
  tree := `Verify.LoopSource.Equiv.CounterObl.T
  body := `Verify.LoopSource.Equiv.CounterCtx.bodyRunsFrom
  treeeq := `Verify.LoopSource.Equiv.CounterCtx.treeFrom
  call := `Verify.LoopSource.MirLink.bumpCall
  argsok := `Verify.LoopSource.MirLink.args_one
  bytes := `SolarTV.Export.Counter.bytecode
  gas := `Verify.LoopSource.Equiv.CounterCtx.G
  translationModule := `Verify.Phase2.CounterRun
  translation := `Verify.Phase2.CounterRun.counter_run_any
  value := some {
    module := `Verify.AllValue.CounterValue
    callv := `Verify.AllValue.CounterValue.bumpCallV
    g0 := `Verify.AllValue.CounterValue.G0
    nonpayable := `Verify.AllValue.CounterValue.counter_nonpayable
    rejects := `Verify.AllValue.CounterValue.source_rejects }

def profiles : List Profile := [counter]

def profileOf (contract : String) : Option Profile := profiles.find? (·.contract == contract)

/-! ## The run's bytes -/

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- The bytes of the pairs of hex digits, or none. -/
def hexPairs : List Char → Option (List Nat)
  | a :: b :: rest => do
    let x ← hexDigit? a
    let y ← hexDigit? b
    return (16 * x + y) :: (← hexPairs rest)
  | [] => some []
  | [_] => none

/-- The bytes of a hex string (surrounding whitespace, case and a `0x` prefix ignored). -/
def runtimeBytes (hex : String) : Except Refusal (List Nat) := do
  let h := hex.trimAscii.toString.toLower
  let h := if h.startsWith "0x" then (h.drop 2).toString else h
  let cs := h.toList
  let bad : Refusal := ⟨"runtime", "the run's runtime bytecode is not hex"⟩
  if cs.isEmpty then throw bad
  match hexPairs cs with
  | some bs => return bs
  | none => throw bad

def hexByte (b : Nat) : String :=
  let d := "0123456789abcdef".toList
  String.ofList [d[b / 16 % 16]!, d[b % 16]!]

def hexOf (bs : List Nat) : String := String.join (bs.map hexByte)

/-- The SHA-256 of a byte list, as lowercase hex. -/
def sha256Hex (bs : List Nat) : String :=
  hexOf (SolidCore.Solidity.Shared.Crypto.sha256Bytes bs)

/-- `n` as `0x` and eight lowercase hex digits (Python's `{n:#010x}`). -/
def hex08 (n : Nat) : String :=
  let s := Nat.toDigits 16 n
  "0x" ++ String.ofList (List.replicate (8 - s.length) '0' ++ s)

def isDigest (s : String) : Bool :=
  s.length == 64 && s.toList.all fun c => ('0' ≤ c ∧ c ≤ '9') || ('a' ≤ c ∧ c ≤ 'f')

/-! ## The selector's clauses -/

mutual
/-- Whether `.env .sender` occurs in a term, and the spec functions it calls, in text order. -/
partial def termScan : SolidCore.Spec.Term → Bool × List String
  | .env .sender => (true, [])
  | .lit _ | .arg _ | .ret _ | .var _ | .env _ => (false, [])
  | .load p off _ _ => joinScan [placeScan p, termScan off]
  | .len p => placeScan p
  | .ghost _ ks => joinScan (ks.map termScan)
  | .old t | .un _ t | .shl t _ | .shr t _ | .all _ _ t | .ex _ _ t => termScan t
  | .bin _ a b => joinScan [termScan a, termScan b]
  | .ite c a b => joinScan [termScan c, termScan a, termScan b]
  | .call f args => let r := joinScan (args.map termScan); (r.1, f :: r.2)

partial def placeScan : SolidCore.Spec.Place → Bool × List String
  | .slot _ => (false, [])
  | .offset b k | .entry b k | .elem b k _ | .packedElem b k _ => joinScan [placeScan b, termScan k]

partial def joinScan (rs : List (Bool × List String)) : Bool × List String :=
  (rs.any (·.1), rs.flatMap (·.2))
end

/-- The clauses that apply to a call at `sel`: the requires, ensures and succeeds-if of every
function spec with that selector, the invariants, and the bodies of the spec functions these call,
transitively (a call to a function the export does not define is refused). -/
def selectorClauses (b : Bundle) (sel : Nat) : Except Refusal (List SolidCore.Spec.Term) := do
  let mut clauses : Array SolidCore.Spec.Term := #[]
  for s in b.spec.specs do
    if s.selector == sel then
      clauses := clauses ++ (s.requires ++ s.ensures ++ s.succeedsIf).toArray
  clauses := clauses ++ b.spec.invariants.toArray
  let mut seen : List String := []
  let mut todo : Array String := (clauses.toList.flatMap fun t => (termScan t).2).toArray
  -- A name defined twice: the last definition, as a mapping from names to bodies keeps.
  let fns := b.spec.fns.reverse
  -- Each name is expanded once, so the loop pushes finitely many names.
  let mut budget := (b.spec.fns.length + 1) * (todo.size + 1) * 1000 + 1000000
  while todo.size > 0 && budget > 0 do
    let n := todo.back!
    todo := todo.pop
    budget := budget - 1
    if seen.contains n then continue
    let some f := fns.find? (·.name == n)
      | throw ⟨"route", s!"a clause calls the spec function '{n}', which the export does not define"⟩
    seen := n :: seen
    clauses := clauses.push f.body
    todo := todo ++ (termScan f.body).2.toArray
  return clauses.toList

def senderLabel (b : Bundle) (sel : Nat) : Except Refusal String := do
  let cs ← selectorClauses b sel
  return if cs.any (fun t => (termScan t).1) then "sender-reference" else "no-sender-reference"

/-! ## The plan: what the route states, from the export and the run -/

/-- The export's text of a parameter type. -/
def tyText : Ty → String
  | .uint n => s!"(.uint {n})"
  | .int n => s!"(.int {n})"
  | .bool => ".bool"
  | .address => ".address"
  | .fixedBytes n => s!"(.fixedBytes {n})"
  | .enum n => s!"(.enum {n})"
  | .math => ".math"

/-- A Python list of strings' text (`['a', 'b']`). -/
def pyStrList (xs : List String) : String :=
  "[" ++ ", ".intercalate (xs.map fun x => "'" ++ x ++ "'") ++ "]"

structure Plan where
  idx : Nat
  nspecs : Nat
  route : String
  notes : List String
  value : Option ValueProfile
  bytes : List Nat
  bytesSha : String
  deriving Inhabited

/-- The checks `loop_any_caller.py`'s `any_caller_pair` runs before any Lean, in its order, on the
evaluated manifest and bundle. -/
def plan (p : Profile) (manifest : Manifest) (b : Bundle) (hex srcSha : String) :
    Except Refusal Plan := do
  let bs ← runtimeBytes hex
  let bytesSha := sha256Hex bs
  for (k, v) in [("sourceSha256", manifest.sourceSha256), ("bytecodeSha256", manifest.bytecodeSha256)] do
    unless isDigest v do throw ⟨"manifest", s!"the export's manifest does not record one {k}"⟩
  if manifest.sourceSha256 != srcSha then
    throw ⟨"manifest", s!"the export's manifest is of a source with SHA-256 {manifest.sourceSha256}, not the run's ({srcSha})"⟩
  if manifest.bytecodeSha256 != bytesSha then
    throw ⟨"manifest", s!"the export's manifest is about bytecode with SHA-256 {manifest.bytecodeSha256}, not the run's ({bytesSha})"⟩
  let specs := b.spec.specs
  let idxs := (List.range specs.length).filter fun j => specs[j]!.name == p.specName
  let [idx] := idxs | throw ⟨"spec", s!"{p.specName}: no single function spec of that name"⟩
  let fs := specs[idx]!
  if (List.range specs.length).any fun j => j != idx && specs[j]!.selector == fs.selector then
    throw ⟨"spec", s!"{fs.name}: another function spec has its selector"⟩
  if let some want := p.selector then
    if fs.selector != want then
      throw ⟨"spec", s!"{fs.name}: the export puts it at selector {hex08 fs.selector}, not the source's {p.selname} ({hex08 want})"⟩
  if fs.params != [.uint 256] then
    throw ⟨"spec", s!"{fs.name}: the every-caller template states one uint256 argument, not {pyStrList (fs.params.map tyText)}"⟩
  if !fs.succeedsIf.isEmpty then
    throw ⟨"spec", s!"{fs.name}: succeeds-if conditions (the every-caller loop proof covers specs without them)"⟩
  let route ← senderLabel b fs.selector
  let mut notes : Array String := #[]
  let mut value := p.value
  if fs.payable then
    notes := notes.push ("payable: calls with a value run the body, which this slice does not cover; " ++
      "only calls without value are certified")
    value := none
  else if value.isNone then
    notes := notes.push "non-payable, but the profile names no rejection theorem for calls with a value"
  else if specs.any (fun s => !s.succeedsIf.isEmpty) then
    notes := notes.push "a function spec has succeeds-if conditions: calls with a value are not covered"
    value := none
  if route == "sender-reference" then
    notes := notes.push ("msg.sender occurs in this selector's clauses: if the every-caller proof fails, the " ++
      "fixed caller 0x2000 is checked for a caller-dependence witness")
  return { idx, nspecs := specs.length, route, notes := notes.toList, value, bytes := bs, bytesSha }

/-! ## Reading the export from the environment -/

instance : Inhabited Bundle := ⟨⟨default, 0⟩⟩

unsafe def evalUnsafe (α : Type) [Inhabited α] (ty : Name) (env : Environment) (opts : Options) (n : Name) :
    Except String α :=
  env.evalConstCheck α opts ty n

@[implemented_by evalUnsafe]
opaque evalChecked (α : Type) [Inhabited α] (ty : Name) (env : Environment) (opts : Options) (n : Name) :
    Except String α

/-- The export as the environment holds it: its module, namespace and the constants the route
reads. -/
structure Export where
  module : Name
  ns : Name
  bundleName : Name
  bundle : Bundle
  manifestName : Name
  manifest : Manifest

/-- The export a `Bundle` constant belongs to, checked as `loop_any_caller.py` checks the export's
text: one `manifest : Manifest`, one `Bundle` named after the contract; and, returned to run after
the plan's checks as the Python orders them, no import but `Verify.Spec.Contract` and one
namespace. -/
def readExport (env : Environment) (opts : Options) (p : Profile) (bundleName : Name) :
    Except Refusal (Export × (Unit → Except Refusal Unit)) := do
  let oneBundle : Refusal := ⟨"export", s!"the export does not define exactly one Bundle {p.contract}"⟩
  let some idx := env.getModuleIdxFor? bundleName | throw oneBundle
  let module := env.header.moduleNames[idx.toNat]!
  let md := env.header.moduleData[idx.toNat]!
  let isUser (n : Name) := !n.isInternal && !isAuxRecursor env n && !isNoConfusion env n
  let names := md.constNames.toList.filter isUser
  let ns := bundleName.getPrefix
  let manifestName := ns ++ `manifest
  -- The manifest first: loop_any_caller.py reads its digests before the bundle.
  let manifestOk := names.contains manifestName &&
    (env.find? manifestName).any (·.type == mkConst ``Manifest)
  unless manifestOk do throw ⟨"manifest", "the export does not define exactly one manifest"⟩
  let manifest ← match evalChecked Manifest ``Manifest env opts manifestName with
    | .ok m => pure m
    | .error e => throw ⟨"manifest", s!"the export's manifest does not evaluate: {e}"⟩
  let bundles := names.filter fun n =>
    (env.find? n).any (·.type == mkConst ``Bundle) && n.getString! == p.contract
  unless bundles == [bundleName] do throw oneBundle
  let bundle ← match evalChecked Bundle ``Bundle env opts bundleName with
    | .ok b => pure b
    | .error e => throw ⟨"export", s!"the export's bundle does not evaluate: {e}"⟩
  let late : Unit → Except Refusal Unit := fun _ => do
    let imports := md.imports.toList.map (·.module) |>.filter (· != `Init)
    unless imports.contains `Verify.Spec.Contract do
      throw ⟨"export", "the export does not start with import Verify.Spec.Contract"⟩
    unless imports == [`Verify.Spec.Contract] do
      throw ⟨"export", "the export imports more than Verify.Spec.Contract"⟩
    unless names.all (ns.isPrefixOf ·) do
      throw ⟨"export", "the export does not open exactly one namespace"⟩
  return ({ module, ns, bundleName, bundle, manifestName, manifest }, late)

/-! ## The declarations -/

/-- Elaborates a command and returns the first line of each error it logs, which it removes from
the message log (the route reports them as one refusal). -/
def capture (stx : Syntax) : CommandElabM (List String) := do
  let saved := (← get).messages
  modify fun s => { s with messages := {} }
  elabCommand stx
  let msgs := (← get).messages
  let mut errs := #[]
  let mut kept := saved
  for m in msgs.toList do
    if m.severity == .error then
      let s ← m.data.toString
      errs := errs.push ((s.splitOn "\n").headD "").trimAscii.toString
    else
      kept := kept.add m
  modify fun s => { s with messages := kept }
  return errs.toList

def numLit (n : Nat) : TSyntax `term := ⟨Syntax.mkNumLit (toString n)⟩

def hexLit (n : Nat) : TSyntax `term := ⟨Syntax.mkNumLit ("0x" ++ hexByte n)⟩

def strLit (s : String) : TSyntax `term := ⟨Syntax.mkStrLit s⟩

/-- The route's inputs once checked. -/
structure Ctx where
  p : Profile
  pl : Plan
  ex : Export
  srcSha : String

def Ctx.fnId (c : Ctx) (sfx : String) : Ident := mkIdent (.mkSimple (c.p.fn ++ sfx))

/-- The commands before the property section: the namespace and its opens, `B`, the function's
spec and its selector, the manifest guard, the run's bytes and `T`. Each with its declaration. -/
def prefixCmds (c : Ctx) : CommandElabM (Array (String × Syntax)) := do
  let p := c.p
  let bundle := mkIdent c.ex.bundleName
  let specId := c.fnId "_spec"
  let selId := mkIdent (p.src ++ p.selname)
  let specSel := mkIdent (.str (.mkSimple (p.fn ++ "_spec")) "selector")
  let mSrc := mkIdent (c.ex.manifestName ++ `sourceSha256)
  let mBytes := mkIdent (c.ex.manifestName ++ `bytecodeSha256)
  let bytesId := mkIdent p.bytes
  let tree := mkIdent p.tree
  let lits : Array (TSyntax `term) := c.pl.bytes.toArray.map hexLit
  let mut out : Array (String × Syntax) := #[]
  out := out.push ("the module header", ← `(command| namespace $(mkIdent p.ns)))
  -- Proofs and kernel checks run in order, so each error is reported by the declaration it is in.
  out := out.push ("the module header", ← `(command| set_option Elab.async false))
  out := out.push ("the module header", ← `(command|
    open SolarTV SolidCore.Refinement SolidCore.Refinement.Generic SolidCore.Spec))
  out := out.push ("the module header", ← `(command|
    open SolidCore.Verify.AnyCaller SolidCore.Verify.Generic Verify.LoopSource.Generic Verify.Phase2.CallerFrom))
  out := out.push ("the module header", ← `(command|
    open SolidCore.Refinement.Shapes (bundlePost bundleAllowed idStep Inert)))
  out := out.push ("B", ← `(command| abbrev B : Bundle := $bundle))
  out := out.push (p.fn ++ "_spec", ← `(command|
    def $specId : FnSpec := B.spec.specs[$(numLit c.pl.idx)]'(by decide)))
  out := out.push (p.fn ++ "_spec_selector", ← `(command|
    theorem $(c.fnId "_spec_selector") : $specSel = $selId := by decide))
  out := out.push ("manifest_is_the_runs", ← `(command|
    theorem manifest_is_the_runs :
        $mSrc = $(strLit c.srcSha) ∧ $mBytes = $(strLit c.pl.bytesSha) := ⟨rfl, rfl⟩))
  out := out.push ("runtimeBytes", ← `(command| def runtimeBytes : List Nat := [$lits,*]))
  out := out.push ("runtime_is_fresh", ← `(command|
    theorem runtime_is_fresh : $bytesId = runtimeBytes := by decide +kernel))
  out := out.push ("code", ← `(command| abbrev code : ByteArray := runtimeCode runtimeBytes))
  out := out.push ("code_eq", ← `(command|
    theorem code_eq : runtimeCode $bytesId = code := congrArg runtimeCode runtime_is_fresh))
  out := out.push ("T", ← `(command| abbrev T : Tree := $tree))
  return out

/-- The property, translation, value and composed theorems. -/
def routeCmds (c : Ctx) : CommandElabM (Array (String × Syntax)) := do
  let p := c.p
  let bundle := mkIdent c.ex.bundleName
  let specId := c.fnId "_spec"
  let meets := c.fnId "_meets_from"
  let selId := mkIdent (p.src ++ p.selname)
  let tree := mkIdent p.tree
  let call := mkIdent p.call
  let contractQ := mkIdent (p.src ++ `contract?)
  let fuel := mkIdent (p.src ++ `fuel)
  let shapeOf := mkIdent (p.src ++ `shape_of)
  let body := mkIdent p.body
  let treeeq := mkIdent p.treeeq
  let argsok := mkIdent p.argsok
  let gas := mkIdent p.gas
  let translation := mkIdent p.translation
  let mut out : Array (String × Syntax) := #[]
  out := out.push (p.fn ++ "_meets_from", ← `(command|
    theorem $meets : ∀ a, a < 2 ^ 160 → a ≠ selfAddress →
        TreeMeetsFixedAt a B $specId (ctxAt a 0) 1 T := by
      intro a ha hne
      have hca : a % 2 ^ 256 = a := Nat.mod_eq_of_lt (by omega)
      tree_meets_fixed [T, $tree:ident, $specId:ident, B,
        $bundle:ident, SolidCore.Spec.ctxAt, hca,
        SolidCore.Refinement.Generic.UnOp.eval]))
  -- One case per function spec: the function's by its theorem, the others by their selectors.
  let n := c.pl.nspecs
  let mut steps : Array (TSyntax `tactic) := #[]
  for j in [0:n] do
    let tac ← if j == c.pl.idx then `(tactic| exact $meets a ha hne)
      else `(tactic| exact absurd hs (by decide))
    if j + 1 < n then
      steps := steps.push (← `(tactic| rcases hfs with rfl | hfs))
      steps := steps.push (← `(tactic| · $tac:tactic))
    else
      steps := steps.push (← `(tactic| rcases hfs with rfl))
      steps := steps.push tac
  let mut cases : TSyntax `tactic ← `(tactic| skip)
  for s in steps do
    cases ← `(tactic| ($cases:tactic; $s:tactic))
  out := out.push ("specs_meet_from", ← `(command|
    theorem specs_meet_from : ∀ a, a < 2 ^ 160 → a ≠ selfAddress → ∀ fs ∈ B.spec.specs,
        fs.selector = $selId → TreeMeetsFixedAt a B fs (ctxAt a 0) 1 T := by
      intro a ha hne fs hfs hs
      simp only [B, $bundle:ident, List.mem_cons, List.not_mem_nil,
        or_false] at hfs
      $cases:tactic))
  out := out.push (p.fn ++ "_property_from", ← `(command|
    theorem $(c.fnId "_property_from") : ∀ c, $contractQ = .ok c →
        ∀ x : Nat, x < 2 ^ 160 → x ≠ selfAddress →
        ∀ (σ : List (Nat × Nat)) (a : Nat), a < 2 ^ 256 →
        ∀ obs, (Loop.solidCoreRuntimeFrom x $fuel).run c ($call σ a) = some obs →
          bundlePost B (ctxOfCallFrom x) idStep ($call σ a) obs ∧
            bundleAllowed B (ctxOfCallFrom x) ($call σ a) obs := by
      intro c hc x hx hne σ a ha obs hrun
      exact property_from (by decide) ($shapeOf hc).2.2 (ws := [2 ^ 256 - 1]) rfl
        rfl ($body hc) $treeeq
        specs_meet_from x hx hne _ ⟨σ, [a], $argsok ha, rfl⟩ obs hrun))
  let transl := c.fnId "_translation_from"
  out := out.push (p.fn ++ "_translation_from", ← `(command|
    theorem $transl : ∀ c, $contractQ = .ok c →
        ∀ x : Nat, x < 2 ^ 160 → x ≠ selfAddress →
        ∀ (σ : List (Nat × Nat)) (a : Nat), a < 2 ^ 256 →
        ∃ obs, (Loop.solidCoreRuntimeFrom x $fuel).run c ($call σ a) = some obs ∧
          (∀ gas obs', runAt ⟨x⟩ gas code ($call σ a) = some obs' →
            obs' = obs ∨ (gas < $gas a ∧ Inert ($call σ a) obs')) ∧
          (∀ gas, $gas a ≤ gas → gas < 2 ^ 256 →
            runAt ⟨x⟩ gas code ($call σ a) = some obs) := by
      intro c hc x hx hne σ a ha
      rw [← code_eq]
      obtain ⟨c', hc', h⟩ := $translation
      obtain rfl : c' = c := Except.ok.inj (hc'.symm.trans hc)
      obtain ⟨obs, h1, h2, h3⟩ := h ⟨x⟩ ⟨hx, hne⟩ σ a ha
      exact ⟨obs, h1, h2, h3⟩))
  if let some v := c.pl.value then
    let callv := mkIdent v.callv
    let g0 := mkIdent v.g0
    let nonpayable := mkIdent v.nonpayable
    let rejects := mkIdent v.rejects
    out := out.push (p.fn ++ "_value_translation_from", ← `(command|
      theorem $(c.fnId "_value_translation_from") : ∀ c, $contractQ = .ok c →
          ∀ x : Nat, x < 2 ^ 160 → x ≠ selfAddress →
          ∀ (σ : List (Nat × Nat)) (a v : Nat), a < 2 ^ 256 → v < 2 ^ 256 → v ≠ 0 →
            (Loop.solidCoreRuntimeFrom x $fuel).run c ($callv σ a v) = some (Abi.rejected σ) ∧
              ∀ gas, $g0 ≤ gas → runAt ⟨x⟩ gas code ($callv σ a v) = some (Abi.rejected σ) := by
        intro c hc x hx hne σ a v ha hv hv0
        rw [← code_eq]
        exact $nonpayable c hc ⟨x⟩ ⟨hx, hne⟩ σ a v ha hv hv0))
    out := out.push ("no_succeeds", ← `(command|
      theorem no_succeeds : ∀ fs ∈ B.spec.specs, fs.succeedsIf = [] := by
        simp [B, $bundle:ident]))
    out := out.push (p.fn ++ "_value_property_from", ← `(command|
      theorem $(c.fnId "_value_property_from") : ∀ c, $contractQ = .ok c →
          ∀ x : Nat, x < 2 ^ 160 → x ≠ selfAddress →
          ∀ (σ : List (Nat × Nat)) (a v : Nat), a < 2 ^ 256 → v < 2 ^ 256 → v ≠ 0 →
          ∀ obs, (Loop.solidCoreRuntimeFrom x $fuel).run c ($callv σ a v) = some obs →
            obs = Abi.rejected σ ∧ bundlePost B (ctxOfCallFrom x) idStep ($callv σ a v) obs ∧
              bundleAllowed B (ctxOfCallFrom x) ($callv σ a v) obs := by
        intro c hc x hx hne σ a v ha hv hv0 obs hrun
        have h := $rejects hc x σ ha hv hv0
        have hrun' : Loop.runtimeRunFrom x $fuel c ($callv σ a v) = some obs := hrun
        rw [h] at hrun'
        obtain rfl := Option.some.inj hrun'
        exact ⟨rfl, fail_meets no_succeeds _ _ _ rfl⟩))
  let prop := c.fnId "_property_from"
  out := out.push (p.fn ++ "_bytes_meet_from", ← `(command|
    theorem $(c.fnId "_bytes_meet_from") : ∀ c, $contractQ = .ok c →
        ∀ x : Nat, x < 2 ^ 160 → x ≠ selfAddress →
        ∀ (σ : List (Nat × Nat)) (a : Nat), a < 2 ^ 256 →
          (∀ gas, $gas a ≤ gas → gas < 2 ^ 256 →
            ∃ obs, runAt ⟨x⟩ gas code ($call σ a) = some obs ∧
              bundlePost B (ctxOfCallFrom x) idStep ($call σ a) obs) ∧
          (∀ gas obs, runAt ⟨x⟩ gas code ($call σ a) = some obs →
            bundlePost B (ctxOfCallFrom x) idStep ($call σ a) obs ∨ Inert ($call σ a) obs) := by
      intro c hc x hx hne σ a ha
      obtain ⟨obs, h1, h2, h3⟩ := $transl c hc x hx hne σ a ha
      have hp := ($prop c hc x hx hne σ a ha obs h1).1
      refine ⟨fun gas hg hlt => ⟨obs, h3 gas hg hlt, hp⟩, fun gas obs' h => ?_⟩
      rcases h2 gas obs' h with rfl | ⟨-, hi⟩
      · exact Or.inl hp
      · exact Or.inr hi))
  return out

/-- The witness probe's theorem: the tree half for the one caller `0x2000`. -/
def witnessCmd (c : Ctx) : CommandElabM Syntax := do
  let p := c.p
  let caller : TSyntax `term := ⟨Syntax.mkNumLit "0x2000"⟩
  `(command|
    theorem $(c.fnId "_meets_at_witness") : ∀ a, a = $caller →
        TreeMeetsFixedAt a B $(c.fnId "_spec") (ctxAt a 0) 1 T := by
      rintro a rfl
      tree_meets_fixed [T, $(mkIdent p.tree):ident, $(c.fnId "_spec"):ident, B,
        $(mkIdent c.ex.bundleName):ident, SolidCore.Spec.ctxAt,
        SolidCore.Refinement.Generic.UnOp.eval])

/-! ## Refusal from the kernel's errors (`kernel_refusal`) -/

def guardFailed (where_ : List String) : Bool :=
  where_.any fun w => w == "runtime_is_fresh" || w == "manifest_is_the_runs" || w.endsWith "_spec_selector"

def kernelRefusal (errs : List (String × String)) (witness : Option Bool) : Refusal :=
  let where_ := (errs.map (·.1)).eraseDups.mergeSort (· ≤ ·)
  let first := match errs.head? with
    | some (w, m) => s!"{w}: {m}"
    | none => "the module: no output"
  let r (s : String) : Refusal := ⟨"kernel", s⟩
  if where_.contains "runtime_is_fresh" then
    r s!"the run's bytes are not the bytes the translation proofs are about ({first})"
  else if where_.contains "manifest_is_the_runs" then
    r s!"the inlined manifest is not of the run's source and bytes ({first})"
  else if where_.any (·.endsWith "_spec_selector") then
    r s!"the export puts the function's spec at another selector than the source's ({first})"
  else if where_.any (·.endsWith "_meets_from") then
    match witness with
    | some true => r s!"{callerDependent} ({first})"
    | some false => r s!"{noWitness} ({first})"
    | none => r s!"{everyCallerFailed} ({first})"
  else
    r s!"the kernel refuses the generated module at {", ".intercalate where_} ({first})"

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-! ## The commands -/

/-- Reads the export and the run and plans the route, or refuses. -/
def prepare (bundleName : Name) (contract srcSha hex : String) (ns? : Option Name) :
    CommandElabM Ctx := do
  let some p := profileOf contract
    | refuse ⟨"profile", s!"no every-caller profile for {contract}"⟩
  let p := match ns? with | some ns => { p with ns } | none => p
  let env ← getEnv
  -- The bytes are read first, as in the Python.
  if let .error r := runtimeBytes hex then refuse r
  let (ex, late) ← match readExport env (← getOptions) p bundleName with
    | .ok x => pure x
    | .error r => refuse r
  let pl ← match plan p ex.manifest ex.bundle hex srcSha with
    | .ok x => pure x
    | .error r => refuse r
  if let .error r := late () then refuse r
  -- The modules the declarations name must be imported.
  let need := [`Verify.Phase2.CallerFrom, p.translationModule] ++ (pl.value.map (·.module)).toList
  for m in need do
    unless (env.getModuleIdx? m).isSome do
      refuse ⟨"imports", s!"the module does not import {m}"⟩
  return { p, pl, ex, srcSha }

/-- Elaborates the commands, each with its errors captured; the errors by declaration. -/
def elabAll (cmds : Array (String × Syntax)) : CommandElabM (List (String × String)) := do
  let mut errs := #[]
  for (w, stx) in cmds do
    for e in ← capture stx do errs := errs.push (w, e)
  return errs.toList

def axiomsOk (n : Name) : CommandElabM Bool := do
  let axs ← collectAxioms n
  return axs.all (allowedAxioms.contains ·)

def published (c : Ctx) : List Name :=
  let f (s : String) := c.p.ns ++ .mkSimple (c.p.fn ++ s)
  [f "_translation_from", f "_property_from"] ++
    (if c.pl.value.isSome then [f "_value_translation_from", f "_value_property_from"] else []) ++
    [f "_bytes_meet_from"]

def endNs (c : Ctx) : CommandElabM Unit := do
  discard <| elabAll #[("end", ← `(command| end $(mkIdent c.p.ns)))]

/-- The route: every declaration, the kernel's refusal if any is rejected (with the witness probe
for a sender-referencing selector), and the axiom check of the published theorems. -/
def route (c : Ctx) : CommandElabM Unit := do
  let pre ← prefixCmds c
  let rest ← routeCmds c
  let errs ← elabAll (pre ++ rest)
  if !errs.isEmpty then
    let where_ := errs.map (·.1)
    let mut witness := none
    if c.pl.route == "sender-reference" && where_.any (·.endsWith "_meets_from") && !guardFailed where_ then
      let env ← getEnv
      let werrs ← elabAll #[("witness", ← witnessCmd c)]
      let wname := c.p.ns ++ .mkSimple (c.p.fn ++ "_meets_at_witness")
      let ok ← if werrs.isEmpty then axiomsOk wname else pure false
      setEnv env
      witness := some ok
    endNs c
    refuse (kernelRefusal errs witness)
  endNs c
  for n in published c do
    unless ← axiomsOk n do
      refuse ⟨"axioms", s!"{n} depends on an axiom outside propext, Classical.choice and Quot.sound"⟩

/-- The witness probe module's body: the route's prefix and the tree half for `0x2000`. -/
def witnessRoute (c : Ctx) : CommandElabM Unit := do
  let pre ← prefixCmds c
  let errs ← elabAll (pre.push ("witness", ← witnessCmd c))
  endNs c
  if !errs.isEmpty then refuse (kernelRefusal errs none)
  unless ← axiomsOk (c.p.ns ++ .mkSimple (c.p.fn ++ "_meets_at_witness")) do
    refuse ⟨"axioms", "the witness depends on an axiom outside propext, Classical.choice and Quot.sound"⟩

syntax (name := anyCallerRoute) "any_caller_route " ident " profile " ident
  " source_sha256 " str " runtime " str (" namespace " ident)? : command

syntax (name := anyCallerWitness) "any_caller_witness " ident " profile " ident
  " source_sha256 " str " runtime " str (" namespace " ident)? : command

@[command_elab anyCallerRoute] def elabAnyCallerRoute : CommandElab := fun stx => do
  match stx with
  | `(any_caller_route $b:ident profile $pr:ident source_sha256 $s:str runtime $h:str $[namespace $ns?]?) =>
    route (← prepare b.getId pr.getId.toString s.getString h.getString (ns?.map (·.getId)))
  | _ => throwUnsupportedSyntax

@[command_elab anyCallerWitness] def elabAnyCallerWitness : CommandElab := fun stx => do
  match stx with
  | `(any_caller_witness $b:ident profile $pr:ident source_sha256 $s:str runtime $h:str $[namespace $ns?]?) =>
    witnessRoute (← prepare b.getId pr.getId.toString s.getString h.getString (ns?.map (·.getId)))
  | _ => throwUnsupportedSyntax

/-! ## The plan as JSON (`lake exe certify any-caller-plan`, Certify/Loop/AnyCallerCli.lean) -/

/-- The checks the route runs before any Lean declaration, on an environment that imports the
export: the plan (route, its meaning, notes, the spec's index, the bytes' SHA-256, the modules the
route module imports) or the refusal, as one JSON record. -/
def planReport (env : Environment) (bundle contract srcSha hex : String) : Json := Id.run do
  let some p := profileOf contract
    | return (Refusal.json ⟨"profile", s!"no every-caller profile for {contract}"⟩)
  if let .error r := runtimeBytes hex then return r.json
  match readExport env {} p bundle.toName with
  | .error r => return r.json
  | .ok (ex, late) =>
    match plan p ex.manifest ex.bundle hex srcSha with
    | .error r => return r.json
    | .ok pl =>
      if let .error r := late () then return r.json
      return Json.mkObj [("ok", true), ("profile", p.title),
        ("namespace", p.ns.toString), ("spec_namespace", ex.ns.toString),
        ("route", pl.route), ("route_meaning", routeMeaning pl.route),
        ("notes", toJson pl.notes), ("spec_index", pl.idx), ("value", pl.value.isSome),
        ("runtime_sha256", pl.bytesSha),
        ("imports", toJson (([`Verify.Phase2.CallerFrom, p.translationModule] ++
          (pl.value.map (·.module)).toList).map Name.toString))]

end Certify.Loop.AnyCaller
