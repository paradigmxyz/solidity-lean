import Certify.Audit.Common
import Certify.Audit.EnvPhase
import Certify.Audit.Runtime
import Certify.Audit.Canon
import Certify.Class
import Certify.Audit.Premises
import Certify.Audit.NonVacuity
import Certify.Negative.Final
import Certify.Statement.Refusal
import Certify.Audit.LibraryTrust

/-! # `certify check-final`: the checker of a published statement

```
certify check-final NAME PROOF_MODULE [HEX] [--report FILE]
certify check-final REQUEST PROOF_MODULE [HEX] [--report FILE]
certify check-final --closure MODULE
```

PROOF_MODULE is required: the module whose proofs the final rests on (a module NAME.Final imports,
other than NAME.Statement and NAME.Final). Options are read strictly (`Certify.Audit.parseArgs`).
With REQUEST, the run's modules are under the request's module root (a negative control's are its
own, `NAME.Negative.<id'>`: `CertifyRequest.moduleRoot`) and the report is `check_final.json` beside
the request, whose own `report` is the module plan's.

Run in the package after NAME.Statement and NAME.Final are built. It imports only Lean itself and
reads the compiled environments, so no declaration, alias, notation or macro of the proof module
reaches it. It refuses (exit 1) unless:
* Certified.NAME.Final.final is a theorem of module NAME.Final whose type is exactly the constant
  Certified.NAME.Final.Statement;
* Certified.NAME.Final.Statement is a definition of module NAME.Statement, and NAME.Statement's
  imports do not reach the proof module (nor NAME.Final);
* the axioms final depends on are among propext, Classical.choice and Quot.sound, and not none of
  them, and the statement is not True (its value is in the result as `statement_value`);
* the statement's non-vacuity companion holds (`Certify.Audit.NonVacuity.check`, docs/
  CERTIFICATION_TARGET.md, "Non-vacuity"): Certified.NAME.Final.Satisfiable is a definition of a
  module of the run that reaches neither the proof module nor NAME.Final, its value is the instance
  of every hypothesis of the statement together, recomputed here from the statement's value, and
  Certified.NAME.Final.satisfiable, from a module of the run, proves exactly it with only the three
  axioms; a statement whose hypotheses cannot all hold has no companion, so it is refused (the
  companion is in the result as `nonvacuity` and in the report as its own theorem, whose
  `companion_of` is the final);
* no premise of the statement is assumed instead of proved (`Certify.Audit.Premises`): a runner
  premise only where the statement claims it, a witness premise only as a conjunct of the checked
  companion's instance (in the result as `premises`);
* every declaration of every module under NAME's root in final's closure (the run's generated
  modules: statement, proofs, stages, joins, obligations), used by final or not, depends only on
  those three axioms, so no unused lemma rests on sorryAx or a declared axiom;
* given HEX, the runtime bytecode this run's solar emitted (lowercase hex), the fresh-byte gate:
  Certified.NAME.Final.runtimeBytes is a definition of module NAME.Statement whose value is a list
  literal of exactly HEX's bytes, the statement is a conjunction whose first conjunct is an equality
  of a `List Nat` with that constant, and its second conjunct names `runtimeBytes` or `code`;
  `code` is the statement module's own, built from `runtimeBytes` or read back by the first
  conjunct, and every certified shape the claim applies (Shapes.Certified, Functional, Compiled,
  OpenFunctional, Generic.TranslationAt and CertifiedAt in a context, Generic.Expected, and
  ExpectedUnder: Expected under each call's footprint premise) takes `code` (Expected and
  ExpectedUnder: `runtimeBytes`) as its bytecode;
* the published theorem's checks against a hostile proof module (`Certify.Negative.Final.check`):
  only the statement's and the final theorem's modules declare names under the statement's
  namespace (and, of the run's other modules, only the non-vacuity companion's `Satisfiable` and
  `satisfiable`, with the auxiliary declarations its proof's elaboration adds under `satisfiable`,
  such as `satisfiable.match_1_1`), and every declaration of the proof module, as the final
  module's environment resolves its name, checks again in the kernel, on the declarations the final
  environment resolves the names of the proof module's imports to (a name the replay's base resolves
  to another of the declarations modules of the final's closure give it is refused).

A refusal has its class (`Certify.Class`: `axiom_audit` for an axiom beyond the three,
`bytecode_bound` for the fresh-byte gate, `kernel_replay` for a declaration the kernel refuses
again, `nonvacuity_missing` for a statement with no companion, `nonvacuity_failed` for a companion
that does not hold, `checker_refused` for the rest) in the result and in the report, and the result
carries its refusal record (`refusal`, `Certify.Statement.Refusal`): the check that refused, on
which declaration, with that check's class, which `statement-final-neg` credits. The result and the report carry `statement_sha256`, the digest of the canonical
printing of the statement's value (`Certify.Audit.Canon`), the digest the replay receipt and the
statement's record carry.

With a request (REQUEST, or `--request REQUEST`), the report has the `documents` probe a part's report
has (`runPart`): `certify_request` with the request's path as given and the SHA-256 of the bytes
check-final read it from, once (`readRequestOnce`), so the driver binds the report to this run's
request; check-final reads no other document. Without a request (NAME), the report has no
`documents` probe, and its `documents_unbound` probe says why.

The result lists every module of final's closure (`modules`: its olean, `replay` or `trusted`,
its imports; see `Certify.Audit.moduleRows`). `--closure MODULE` prints only that listing for
MODULE's closure. -/

namespace Certify.Audit.CheckFinal

open Lean

/-- The natural number a canonical literal denotes: a raw literal, or exactly
`@OfNat.ofNat Nat (lit n) (instOfNatNat (lit n))`. Any other instance is refused (`none`), since
an imported `OfNat Nat` instance may make the numeral `n` evaluate to another number. -/
def natLit? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      match (e.getArg! 0).consumeMData, (e.getArg! 1).consumeMData, (e.getArg! 2).consumeMData with
      | .const ``Nat [], .lit (.natVal n), inst =>
        if inst.isAppOfArity ``instOfNatNat 1 then
          match (inst.getArg! 0).consumeMData with
          | .lit (.natVal m) => if m == n then some n else none
          | _ => none
        else none
      | _, _, _ => none
    else none

/-- The numbers of a `List Nat` literal: a chain of `List.cons` ending in `List.nil`, each of
`Nat`, with the local definitions a long literal elaborates to (`have y := [..]; a :: .. :: y`)
substituted. -/
partial def natList? (e : Expr) : Option (List Nat) :=
  let e := e.consumeMData
  let ofNat (e : Expr) : Bool := (e.getArg! 0).consumeMData.isConstOf ``Nat
  if let .letE _ _ v b _ := e then natList? (b.instantiate1 v)
  else if e.isAppOfArity ``List.nil 1 && ofNat e then some []
  else if e.isAppOfArity ``List.cons 3 && ofNat e then do
    let h ← natLit? (e.getArg! 1)
    let t ← natList? (e.getArg! 2)
    pure (h :: t)
  else none

/-- The bytes of a lowercase hex string, or none. -/
def hexBytes? (s : String) : Option (List Nat) :=
  let digit (c : Char) : Option Nat :=
    if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
    else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87) else none
  let rec go : List Char → Option (List Nat)
    | [] => some []
    | a :: b :: rest => do pure ((16 * (← digit a) + (← digit b)) :: (← go rest))
    | [_] => none
  go s.toList

/-- `f` is the function `g` or its eta expansion `fun x => g x`. -/
def isFn (f : Expr) (g : Name) : Bool :=
  let f := f.consumeMData
  f.isConstOf g || match f with
    | .lam _ _ b _ =>
      let b := b.consumeMData
      b.isAppOfArity g 1 && (b.getArg! 0).consumeMData == .bvar 0
    | _ => false

/-- `v` is `⟨(rb.map UInt8.ofNat).toArray⟩`: the code of the constant byte list `rb`. -/
def codeOfBytes (v : Expr) (rb : Name) : Bool := Id.run do
  let v := v.consumeMData
  unless v.isAppOfArity `ByteArray.mk 1 do return false
  let a := (v.getArg! 0).consumeMData
  unless a.isAppOfArity `List.toArray 2 do return false
  let m := (a.getArg! 1).consumeMData
  return m.isAppOfArity `List.map 4 && isFn (m.getArg! 2) `UInt8.ofNat &&
    (m.getArg! 3).consumeMData.isConstOf rb

/-- `e` is `codeC.data.toList.map (·.toNat)`: the bytes of the constant `codeC`. -/
def bytesOfCode (e : Expr) (codeC : Name) : Bool := Id.run do
  let e := e.consumeMData
  unless e.isAppOfArity `List.map 4 && isFn (e.getArg! 2) `UInt8.toNat do return false
  let l := (e.getArg! 3).consumeMData
  unless l.isAppOfArity `Array.toList 2 do return false
  let d := (l.getArg! 1).consumeMData
  if d.isAppOfArity `ByteArray.data 1 then return (d.getArg! 0).consumeMData.isConstOf codeC
  if let .proj `ByteArray 0 b := d then return b.consumeMData.isConstOf codeC
  return false

/-- The certified shapes a published claim may apply, with the index of their code argument
(`true`: the argument is the byte list, as `Generic.Expected`'s, and `Certify.Generic.ExpectedUnder`'s,
`Generic.Expected` under each call's footprint premise: `ExpectedUnder {ws} P src spec bytes`). -/
def shapeCodeArg : List (Name × Nat × Bool) :=
  [(`SolidCore.Refinement.Shapes.Certified, 2, false),
   (`SolidCore.Refinement.Shapes.Functional, 2, false),
   (`SolidCore.Refinement.Shapes.Compiled, 2, false),
   (`SolidCore.Refinement.Shapes.OpenFunctional, 2, false),
   (`SolidCore.Verify.Generic.TranslationAt, 3, false),
   (`SolidCore.Verify.Generic.CertifiedAt, 3, false),
   (`SolidCore.Verify.Generic.Expected, 3, true),
   (`Certify.Generic.ExpectedUnder, 4, true)]

/-- The code argument of every certified shape applied in `e` (syntactically). -/
partial def shapeArgs (e : Expr) (acc : Array (Bool × Expr) := #[]) : Array (Bool × Expr) :=
  let acc := match shapeCodeArg.find? (fun (n, i, _) => e.isAppOf n && e.getAppNumArgs > i) with
    | some (_, i, b) => acc.push (b, e.getArg! i)
    | none => acc
  match e with
  | .app f a => shapeArgs a (shapeArgs f acc)
  | .lam _ t b _ | .forallE _ t b _ => shapeArgs b (shapeArgs t acc)
  | .letE _ t v b _ => shapeArgs b (shapeArgs v (shapeArgs t acc))
  | .mdata _ b | .proj _ _ b => shapeArgs b acc
  | _ => acc

/-- The first opcode of `bytes` (PUSH data skipped) that lets other code write the contract's
storage or recreates it: DELEGATECALL (0xf4), CALLCODE (0xf2), SELFDESTRUCT (0xff). -/
def foreignWriter? (bytes : List Nat) : Option (Nat × String) := Id.run do
  let arr := bytes.toArray
  let mut pc := 0
  for _ in [0:arr.size] do
    if h : pc < arr.size then
      let op := arr[pc]
      if op == 0xf4 then return some (pc, "DELEGATECALL")
      if op == 0xf2 then return some (pc, "CALLCODE")
      if op == 0xff then return some (pc, "SELFDESTRUCT")
      pc := if 0x60 ≤ op && op ≤ 0x7f then pc + 1 + (op - 0x5f) else pc + 1
    else break
  return none

/-- The fresh-byte gate's verdict (none when it passes): why it refuses, and whether that is the bytes
themselves (`runtimeBytes` is a list literal of other bytes than HEX's, the statement otherwise as
the generator writes it) rather than the statement's form or HEX. A `runtimeBytes` with an entry
outside 0..255 is malformed, not stale: it is refused as the statement's form before any byte is
compared. Only the first is the stale-byte
refusal (`Check.freshByteGate`); every other is `Check.statementForm`. The bytes are compared
last, so a refusal of the bytes says the rest of the gate passed. -/
def freshByteVerdict (senv : Environment) (ns stmtMod : Name) (sval : Expr) (hex : String) :
    Option (Bool × String) := Id.run do
  let rb := ns ++ `runtimeBytes
  let some want := hexBytes? hex | return some (false, "HEX is not lowercase hex")
  if want.isEmpty then return some (false, "HEX is empty")
  let some (.defnInfo d) := senv.find? rb | return some (false, s!"{stmtMod} does not define {rb}")
  unless senv.getModuleIdxFor? rb == senv.getModuleIdx? stmtMod do
    return some (false, s!"{rb} is not declared by {stmtMod}")
  let some got := natList? d.value | return some (false, s!"{rb} is not a list of canonical Nat literals")
  -- An entry outside 0..255 is no byte: the list is malformed, not stale bytes.
  if let some n := got.find? (· ≥ 256) then
    return some (false, s!"{rb} has an entry outside 0..255 ({n}), so it is not a byte list")
  let v := sval.consumeMData
  unless v.isAppOfArity ``And 2 do
    return some (false, "the statement is not a conjunction of the binding of the bytes and the claim")
  let bind := (v.getArg! 0).consumeMData
  let ty := (bind.getArg! 0).consumeMData
  unless bind.isAppOfArity ``Eq 3 && ty.isAppOfArity ``List 1 && (ty.getArg! 0).isConstOf ``Nat &&
      (bind.getArg! 2).consumeMData.isConstOf rb do
    return some (false, s!"the statement's first conjunct is not an equality of a List Nat with {rb}")
  let used := (v.getArg! 1).getUsedConstants
  unless used.contains rb || used.contains (ns ++ `code) do
    return some (false, s!"the statement's claim names neither {rb} nor {ns ++ `code}")
  -- The bytes the claim certifies are the bound ones: `code` is the statement module's own, built
  -- from `runtimeBytes` (pinned mode) or read back by the first conjunct (plain mode), and every
  -- certified shape the claim applies takes `code` (or, for Generic.Expected and ExpectedUnder,
  -- `runtimeBytes`).
  let codeC := ns ++ `code
  let some (.defnInfo cd) := senv.find? codeC | return some (false, s!"{stmtMod} does not define {codeC}")
  unless senv.getModuleIdxFor? codeC == senv.getModuleIdx? stmtMod do
    return some (false, s!"{codeC} is not declared by {stmtMod}")
  unless codeOfBytes cd.value rb || bytesOfCode (bind.getArg! 1) codeC do
    return some (false, s!"{codeC} is neither built from {rb} nor read back by the first conjunct")
  let args := shapeArgs (v.getArg! 1)
  if args.isEmpty then
    return some (false, "the claim applies no certified shape (Shapes.Certified, Functional, Compiled, OpenFunctional, Generic.TranslationAt, CertifiedAt, Expected or ExpectedUnder) to the bytes")
  for (isBytes, a) in args do
    let want := if isBytes then rb else codeC
    unless a.consumeMData.isConstOf want do
      return some (false, s!"a certified shape in the claim is applied to {a}, not {want}")
  -- Last, once the statement is as the generator writes it: the bytes themselves.
  unless got == want do
    return some (true, s!"{rb} ({got.length} bytes) is not the {want.length} bytes this run emitted")
  return none

/-- The fresh-byte gate (none when it passes, else why not): `runtimeBytes` of the statement module
is exactly HEX's bytes as a literal, and the statement `SVAL` is `L = runtimeBytes ∧ claim` with `L`
a `List Nat` and the claim naming `runtimeBytes` or `code`. -/
def freshByteGate (senv : Environment) (ns stmtMod : Name) (sval : Expr) (hex : String) :
    Option String := (freshByteVerdict senv ns stmtMod sval hex).map (·.2)

def usageText : String :=
  "REQUEST PROOF_MODULE [HEX] [--report FILE] | NAME PROOF_MODULE [HEX] [--report FILE] | --request REQUEST PROOF_MODULE [HEX] | --closure MODULE | --closure --request REQUEST; with a storage invariant, also --init HEX and (without a request) --ctor-args W,W,…"

/-- Detached: an enumeration. -/
instance : Detach Certify.Class := ⟨id⟩

/-- Detached: each name and text it carries. -/
instance : Detach Certify.Negative.Final.Refusal := ⟨fun
  | .notTheStatement t => .notTheStatement (Detach.detach t)
  | .missing n => .missing (Detach.detach n)
  | .foreignName n => .foreignName (Detach.detach n)
  | .axioms bad => .axioms (bad.map Detach.detach)
  | .kernel n m => .kernel (Detach.detach n) (Detach.detach m)
  | .resource n c m => .resource (Detach.detach n) c (Detach.detach m)
  | .alreadyPresent n => .alreadyPresent (Detach.detach n)
  | .notReplayable n w => .notReplayable (Detach.detach n) (Detach.detach w)⟩
/-- The deployment check-final bound an assumed storage invariant to (the `invariant_deployment` field
of its result): the run's creation bytes and constructor argument words, the lifecycle statements
that use them, the library declarations with the SHA-256 of each pinned file of the module each
comes from, and the SHA-256 of the pins file that pins them (Certify/Audit/LibraryTrust.lean). -/
structure InvariantDeployment where
  init_sha256 : String
  init_bytes : Nat
  ctor_args : Array String
  lifecycle : Array String
  library : Array LibraryTrust.Row
  library_pins_sha256 : String
  deriving ToJson, FromJson

/-- What the storage-invariant gate decided (`invariantGate`): its refusal, as what it says and its
class, with whether the fresh-byte gate made it and, if so, whether of the bytes themselves (so that
the refusal record names that check, as the main gate's does), or the deployment it bound
(`InvariantDeployment` as JSON; null when the statement assumes no storage invariant). Detached, so
that it outlives the statement module's environment. -/
structure InvariantVerdict where
  refusal? : Option (String × Certify.Class) := none
  byFreshGate : Bool := false
  stale : Bool := false
  deployment : JVal := .null
  deriving Inhabited

instance : Detach InvariantVerdict where
  detach v := InvariantVerdict.mk (Detach.detach v.refusal?) v.byFreshGate v.stale (Detach.detach v.deployment)

/-- The storage-invariant gate, in the statement module's environment SENV, on the statement value
SVAL and the premise audit's findings PFS: what binds an assumed `CleanHigh` to the run's bytes, its
deployment and the pinned library (the module docstring of Certify/Audit/Premises.lean, and
Verify/ShapeCleanHigh.lean). It runs where the premise audit does, since both read the statement's
expressions, and check-final reports its verdict where the premise audit's is reported. -/
def invariantGate (senv : Environment) (ns stmtMod : Name) (sval : Expr) (pfs : Array Premises.Finding)
    (hex? init? : Option String) (ctorArgs? : Option (List Nat)) : IO InvariantVerdict := do
  let refuse (msg : String) (cls : Certify.Class := .checkerRefused) : IO InvariantVerdict :=
    pure { refusal? := some (msg, cls) }
  -- A storage invariant holds of reachable storage only while the contract's own code is the only
  -- writer of its storage: refused for bytes that can run another's code on it or be recreated.
  -- The bytes scanned are the run's own (HEX, through the fresh-byte gate) and the very code of
  -- every certified shape whose valid calls assume the invariant.
  let invs := pfs.filter (fun f => f.kind == .invariant && f.position == "hypothesis")
  if invs.isEmpty then return {}
  let rb := ns ++ `runtimeBytes
  let some hex := hex?
    | return ← refuse s!"premises: a storage invariant is assumed, so check-final needs the run's bytes (HEX): the bytes it scans for DELEGATECALL, CALLCODE and SELFDESTRUCT must be the certified runtime" .bytecodeBound
  -- Only a refusal of the bytes themselves is the stale-byte refusal, as in the main gate.
  if let some (stale, why) := freshByteVerdict senv ns stmtMod sval hex then
    let c : Certify.Statement.FinalNeg.Check := if stale then .freshByteGate else .statementForm
    return { refusal? := some (s!"fresh-byte gate: {why}", c.cls), byFreshGate := true, stale }
  let some (.defnInfo d) := senv.find? rb
    | return ← refuse s!"premises: a storage invariant is assumed, but {stmtMod} defines no {rb} to check for DELEGATECALL, CALLCODE and SELFDESTRUCT"
  let some bytes := natList? d.value
    | return ← refuse s!"premises: {rb} is not a list literal"
  -- ⟨(runtimeBytes.map UInt8.ofNat).toArray⟩, as runtimeCode builds the code of a byte list
  let want := mkApp (mkConst ``ByteArray.mk) (mkApp2 (mkConst ``List.toArray [levelZero]) (mkConst ``UInt8)
    (mkApp4 (mkConst ``List.map [levelZero, levelZero]) (mkConst ``Nat) (mkConst ``UInt8) (mkConst ``UInt8.ofNat) (mkConst rb)))
  -- An occurrence in a bound claim's own valid calls runs no code: its shape's occurrence binds it.
  for f in invs.filter (·.invClaimOf?.isNone) do
    let some code := f.invCode?
      | return ← refuse s!"premises: the certified shape whose valid calls assume {f.premise} runs code that is not closed, so it is not bound to {rb}" .bytecodeBound
    let act : Meta.MetaM Bool := try Meta.withTransparency .default (Meta.isDefEq code want) catch _ => pure false
    let same ← match ← ((act.run' {} {}).toIO (← Premises.walkContext) { env := senv }).toBaseIO with
      | .ok (b, _) => pure b
      | .error _ => pure false
    unless same do
      return ← refuse s!"premises: the certified shape whose valid calls assume {f.premise} runs {code}, not the code of {rb}" .bytecodeBound
  if let some (pc, op) := foreignWriter? bytes then
    return ← refuse s!"premises: a storage invariant is assumed, but the runtime bytes contain {op} at {pc}, which lets code other than the contract's write its storage"
  -- The declarations that carry the invariant are the library's own, not ones a run declares
  -- under the same names: from the library's modules, and the same by content (below).
  let exact := invs.filter (·.invClaimOf?.isNone)
  let shapeMods : List (Name × Name) := [
    (`SolidCore.Verify.Generic.TranslationAt, `Verify.Generic.Expected),
    (`SolidCore.Verify.Generic.CertifiedAt, `Verify.Generic.Expected),
    (`SolidCore.Refinement.Shapes.Compiled, `Verify.ShapeGeneric),
    (`SolidCore.Refinement.Shapes.Certified, `Verify.Shapes)]
  let mut canon : List (Name × Name) := [(Premises.invariantClaim, `Verify.ShapeCleanHigh),
    (Premises.cleanValidName, `Verify.ShapeCleanHigh), (Premises.cleanHighName, `Verify.ShapeCleanHigh),
    (Premises.lifecycleClaim, `Verify.Lifecycle.Route)]
  for f in exact do
    if let some sn := f.invShape?.bind (·.1.getAppFn.constName?) then
      if let some m := shapeMods.lookup sn then canon := (sn, m) :: canon
  for (n, m) in canon do
    let declared := (senv.getModuleIdxFor? n).bind (senv.header.moduleNames[·.toNat]?)
    unless declared == some m do
      return ← refuse s!"premises: a storage invariant is assumed, but {n} is declared by {declared.getD `none}, not the library's {m}"
  -- The deployment the lifecycle statement proves is the run's: its creation code is the
  -- statement module's initBytes, which are the run's creation bytes (--init), and its
  -- constructor argument words are the run's (--ctor-args, or the request's).
  let some initHex := init?
    | return ← refuse s!"premises: a storage invariant is assumed, so check-final needs the run's creation code (--init HEX) to bind the deployment that starts it" .bytecodeBound
  let some initWant := hexBytes? initHex
    | return ← refuse "premises: --init is not lowercase hex" .bytecodeBound
  let ib := ns ++ `initBytes
  let some (.defnInfo di) := senv.find? ib
    | return ← refuse s!"premises: a storage invariant is assumed, but {stmtMod} defines no {ib}, the creation bytes its lifecycle statement runs" .bytecodeBound
  unless senv.getModuleIdxFor? ib == senv.getModuleIdx? stmtMod do
    return ← refuse s!"premises: {ib} is not declared by {stmtMod}" .bytecodeBound
  let some initGot := natList? di.value
    | return ← refuse s!"premises: {ib} is not a list literal" .bytecodeBound
  unless initGot == initWant do
    return ← refuse s!"premises: {ib} ({initGot.length} bytes) is not the {initWant.length} creation bytes of this run" .bytecodeBound
  let some ws := ctorArgs?
    | return ← refuse "premises: a storage invariant is assumed, so check-final needs the run's constructor arguments (--ctor-args, or the request's)" .bytecodeBound
  let initCode := mkApp (mkConst ``ByteArray.mk) (mkApp2 (mkConst ``List.toArray [levelZero]) (mkConst ``UInt8)
    (mkApp4 (mkConst ``List.map [levelZero, levelZero]) (mkConst ``Nat) (mkConst ``UInt8) (mkConst ``UInt8.ofNat) (mkConst ib)))
  let wsLit := toExpr ws
  for f in exact do
    let some (ic, wsE) := f.invLife?
      | return ← refuse s!"premises: the lifecycle statement that binds {f.premise} names creation code or arguments that are not closed" .bytecodeBound
    let act : Meta.MetaM (Bool × Bool) := do
      let eq (a b : Expr) : Meta.MetaM Bool := try Meta.withTransparency .default (Meta.isDefEq a b) catch _ => pure false
      return (← eq ic initCode, ← eq wsE wsLit)
    let (okI, okW) ← match ← ((act.run' {} {}).toIO (← Premises.walkContext) { env := senv }).toBaseIO with
      | .ok (b, _) => pure b
      | .error _ => pure (false, false)
    unless okI do
      return ← refuse s!"premises: the lifecycle statement that binds {f.premise} runs {ic}, not the code of {ib}" .bytecodeBound
    unless okW do
      return ← refuse s!"premises: the lifecycle statement that binds {f.premise} deploys with {wsE}, not the run's constructor arguments {ws}" .bytecodeBound
  -- Each declaration's module and everything that module imports are the pinned library's oleans,
  -- byte for byte (CERTIFY_LIBRARY_PINS): a module of the library's name, one shadowing a library
  -- import, or the library rebuilt from other sources is refused here.
  let names := canon.map (·.1) |>.eraseDups
  let (lib, pinsSha) ← match ← LibraryTrust.authenticate senv names with
    | .ok r => pure r
    | .error why => return ← refuse s!"premises: a storage invariant is assumed, but {why}" .bytecodeBound
  let dep : InvariantDeployment := {
    init_sha256 := Certify.Sha256.hexDigest ⟨(initWant.map UInt8.ofNat).toArray⟩
    init_bytes := initWant.length
    ctor_args := (ws.map toString).toArray
    lifecycle := (exact.filterMap (·.invLife?)).map fun (ic, w) => s!"{ic} {w}"
    library := lib
    library_pins_sha256 := pinsSha }
  return { deployment := Premises.jvalOf (toJson dep) }

/-- What check-final reads in the statement module's own environment, which it frees before the
next import: the statement's type and value, the premise audit of the value
(`Premises.auditIO`, as its findings and refusal) and, given HEX, the fresh-byte gate's verdict on it. -/
structure StmtFacts where
  type : Expr
  value? : Option Expr
  premises : Array JVal × Option String := (#[], none)
  fresh : Option (Bool × String) := none
  invariant : InvariantVerdict := {}
  deriving Inhabited

instance : Detach StmtFacts where
  detach f := StmtFacts.mk (Detach.detach f.type) (Detach.detach f.value?) (Detach.detach f.premises)
    (Detach.detach f.fresh) (Detach.detach f.invariant)

/-- The proof module's kernel replay (`Certify.Negative.Final.replayOn`) in environments of its own
(`withReplayEnvs`): its declarations, as the final module's closure resolves them, checked again on
the closure of its imports, once every name of that base is bound to the declaration the final
environment resolves it to (`Certify.Negative.Final.bindingRefusal?`). The refusal, if any,
as what it says and its class. -/
def replayVerdict (proofMod finalMod : Name) : IO (Option Certify.Negative.Final.Refusal) :=
  withReplayEnvs proofMod finalMod fun env base => do
    let some pIdx := env.getModuleIdx? proofMod
      | throw (IO.userError s!"{proofMod} is not in {finalMod}'s closure")
    let some fIdx := env.getModuleIdx? finalMod
      | throw (IO.userError s!"{finalMod} is not in its own closure")
    if let some refusal := Certify.Negative.Final.bindingRefusal? env base fIdx.toNat pIdx.toNat then
      return some refusal
    let names := (env.header.moduleData[pIdx.toNat]!).constNames
    let (r, _) ← (Certify.Negative.Final.replayOn env base.toKernelEnv names).toIO
      { fileName := "check-final", fileMap := default } { env }
    return match r with
      | .ok () => none
      | .error refusal => some refusal

open Certify.Statement.FinalNeg in
/-- The check and declaration of a refusal of the published theorem's checks
(`Certify.Negative.Final.Refusal`), as check-final's refusal record names them (`refusal`). -/
def refusalSite (finalThm : Name) : Certify.Negative.Final.Refusal → Check × Name
  | .notTheStatement _ => (.finalType, finalThm)
  | .missing n => (.other, n)
  | .foreignName n => (.foreignName, n)
  | .axioms _ => (.axiomAudit, finalThm)
  | .kernel n _ | .alreadyPresent n | .notReplayable n _ => (.kernelReplay, n)
  | .resource n .. => (.resource, n)

open Certify.Statement.FinalNeg in
/-- The checks, as the command's exit code and result fields.

Three environments are read, one at a time, each freed before the next is imported (`withEnv`),
so that the command needs the memory of the largest rather than of all three: the statement module's
(its checks, the premise audit and the fresh-byte gate, kept as `StmtFacts`), the proof module's
replay (`replayVerdict`, the final module's closure and the closure of the proof module's imports from
one load), and the final module's (every other check). Each refusal is reported where
the checks reach it, in the order they are listed in the module's header. -/
def check (name proofMod : String) (hex? : Option String) (modRoot : String := name)
    (init? : Option String := none) (ctorArgs? : Option (List Nat) := none) :
    IO (UInt32 × Array (String × JVal)) := do
  let cmd := "check-final"
  let stmtMod := (modRoot ++ ".Statement").toName
  let finalMod := (modRoot ++ ".Final").toName
  let proofMod := proofMod.toName
  let ns := ("Certified." ++ name ++ ".Final").toName
  let finalThm := ns ++ `final
  let stmt := ns ++ `Statement
  let base : Array (String × JVal) := #[("theorem", .str finalThm.toString), ("statement", .str stmt.toString)]
  -- Every refusal carries its record (`Certify.Statement.Refusal`): the check that refused, on
  -- which declaration, with that check's class; the statement-final-neg test credits only it.
  let no (msg : String) (more : Array (String × JVal) := #[]) (cls : Certify.Class := .checkerRefused)
      (site : Check × Name := (.other, .anonymous)) : IO (UInt32 × Array (String × JVal)) :=
    pure (1, #[("ok", .bool false), ("command", .str cmd), ("error", .str msg), ("class", .str cls.name),
      ("refusal", Premises.jvalOf (toJson (RefusalEntry.of site.2 site.1)))] ++ base ++ more)
  -- The statement's own environment: it must not see the proof module.
  if proofMod == stmtMod || proofMod == finalMod then
    return ← no s!"the proof module {proofMod} is not a module apart from {stmtMod} and {finalMod}"
  let stmtFacts : Except String StmtFacts ← withEnv #[stmtMod] fun senv => do
    if (senv.getModuleIdx? proofMod).isSome then
      return .error s!"{stmtMod} imports the proof module {proofMod}"
    if (senv.getModuleIdx? finalMod).isSome then
      return .error s!"{stmtMod} imports {finalMod}"
    let some sinfo := senv.find? stmt | return .error s!"{stmtMod} does not define {stmt}"
    unless sinfo matches .defnInfo _ do
      return .error s!"{stmt} is not a definition"
    let mut facts : StmtFacts := { type := sinfo.type, value? := sinfo.value? }
    if let some sval := sinfo.value? then
      -- The premise walk runs in the statement module's environment.
      let (pfs, perr?) ← Premises.auditIO senv sval #[] (some (ns ++ `satisfiable))
      facts := { facts with premises := (pfs.map (·.toJVal), perr?) }
      if let some hex := hex? then
        facts := { facts with fresh := freshByteVerdict senv ns stmtMod sval hex }
      -- The storage-invariant gate reads the premise audit's findings, so it runs here too, and only
      -- where the audit passed.
      if perr?.isNone then
        facts := { facts with invariant := ← invariantGate senv ns stmtMod sval pfs hex? init? ctorArgs? }
    return .ok facts
  let facts ← match stmtFacts with
    | .ok f => pure f
    | .error msg => return ← no msg
  -- The replay, kept until the checks reach it (an error, such as a proof module with no olean, only
  -- then: a final that does not import the proof module is refused before).
  let replay ← (replayVerdict proofMod finalMod).toBaseIO
  withEnv #[finalMod] fun env => do
    -- The independence above says something only of a module the final is built from.
    unless (env.getModuleIdx? proofMod).isSome do
      return ← no s!"{finalMod} does not import the proof module {proofMod}, so the statement's independence of it says nothing"
    let some info := env.find? finalThm | no s!"{finalMod} does not define {finalThm}" (site := (.other, finalThm))
    let .thmInfo t := info | no s!"{finalThm} is not a theorem" (site := (.other, finalThm))
    unless env.getModuleIdxFor? finalThm == env.getModuleIdx? finalMod do
      return ← no s!"{finalThm} is not declared by {finalMod}" (site := (.other, finalThm))
    unless env.getModuleIdxFor? stmt == env.getModuleIdx? stmtMod do
      return ← no s!"{stmt} is not declared by {stmtMod}" (site := (.other, stmt))
    unless t.type == .const stmt [] do
      return ← no s!"the type of {finalThm} is not exactly {stmt}: {t.type}" (site := (.finalType, finalThm))
    -- The statement's definition is the one the statement module compiled.
    let some sinfo' := env.find? stmt | no s!"{stmt} is missing from {finalMod}'s environment" (site := (.other, stmt))
    unless sinfo'.value? == facts.value? && sinfo'.type == facts.type do
      return ← no s!"{stmt} differs between {stmtMod} and {finalMod}"
    -- final_neg's attacks (`Certify.Negative.Final.check`): names under the statement's namespace
    -- that another module declares, and declarations of the proof module the kernel refuses when
    -- they are checked again (one added with the kernel check switched off).
    let some pIdx := env.getModuleIdx? proofMod
      | no s!"the proof module {proofMod} is not in {finalMod}'s closure"
    let stmtIdx := env.getModuleIdx? stmtMod
    let finIdx := env.getModuleIdx? finalMod
    let target : Certify.Negative.Final.Target := {
      final := finalThm, statement := stmt,
      owned := fun n => let i := env.getModuleIdxFor? n
        -- The companion's two names, and the auxiliary declarations its proof's elaboration adds
        -- under `satisfiable` (`satisfiable.match_1_1`, a matcher), from a module of the
        -- run; they are in satisfiable's closure, which the kernel replays.
        i == stmtIdx || i == finIdx || ((n == ns ++ `Satisfiable || (ns ++ `satisfiable).isPrefixOf n) &&
          (i.bind (env.header.moduleNames[·.toNat]?)).any (·.getRoot == finalMod.getRoot)),
      replay := (env.header.moduleData[pIdx.toNat]!).constNames }
    let (r, _) ← (Certify.Negative.Final.checkNames env target).toIO
      { fileName := "check-final", fileMap := default } { env }
    if let .error refusal := r then
      return ← no refusal.describe #[("replayed", .ofNat target.replay.size)] refusal.cls (refusalSite finalThm refusal)
    -- The replay's base held only what the proof module imports: none of its declarations, nor an
    -- unchecked original one of them refers to, was there before the kernel checked it again.
    if let some refusal ← IO.ofExcept replay then
      return ← no refusal.describe #[("replayed", .ofNat target.replay.size)] refusal.cls (refusalSite finalThm refusal)
    let (axs, _) ← (Lean.collectAxioms finalThm : CoreM (Array Name)).toIO
      { fileName := "check-final", fileMap := default } { env }
    let axList := JVal.strs (axs.toList.map toString)
    let bad := axs.toList.filter (fun a => !allowedAxioms.contains a)
    unless bad.isEmpty do
      return ← no s!"{finalThm} depends on axioms beyond propext, Classical.choice and Quot.sound: {bad}"
        #[("axioms", axList)] .axiomAudit (.axiomAudit, finalThm)
    -- The statement is in the result in full, so that the record shows what was proved. A statement
    -- that is True, or a proof of it that needs none of the three axioms, cannot be one of the
    -- published claims (each relates the exact bytecode's runs to a specification through classical
    -- reasoning), so either is refused: it is what a substituted trivial statement looks like.
    let some sval := facts.value? | no s!"{stmt} has no value"
    let svalJ : Array (String × JVal) := #[("statement_value", .str (toString sval)),
      ("statement_sha256", .str (digest (canon false sval))), ("axioms", axList)]
    if sval.consumeMData.isConstOf ``True then
      return ← no s!"{stmt} is True" svalJ
    if axs.isEmpty then
      return ← no s!"{finalThm} depends on no axiom at all: a published statement's proof uses propext, Classical.choice or Quot.sound" svalJ
    -- Non-vacuity (Certify/Audit/NonVacuity.lean): Satisfiable, outside the proof, is the instance
    -- of every hypothesis of the statement together, and satisfiable proves it with the three axioms.
    let nv ← NonVacuity.check env ns finalMod.getRoot proofMod finalMod sval allowedAxioms
    let nvRow : NonVacuity.Row := {
      «theorem» := (ns ++ `satisfiable).toString, statement := (ns ++ `Satisfiable).toString
      status := if nv.failure.isNone then "checked" else "failed", «class» := nv.failure.map (·.1)
      why := nv.failure.map (·.2), «instance» := nv.instance, axioms := nv.axioms }
    let svalJ := svalJ.push ("nonvacuity", Premises.jvalOf (toJson nvRow))
    if let some (cls, why) := nv.failure then
      return ← no s!"nonvacuity: {why}" svalJ ((Certify.Class.ofName? cls).getD .checkerRefused)
        (nonvacCheck cls, ns ++ `satisfiable)
    -- No premise the statement assumes instead of proving (Certify/Audit/Premises.lean): a runner
    -- premise only where the statement claims it, a witness premise only as covered by the checked
    -- non-vacuity companion. The walk ran in the statement module's environment (`StmtFacts`).
    let (pfs, perr?) := facts.premises
    let svalJ := svalJ.push ("premises", .arr pfs)
    if let some why := perr? then
      return ← no s!"premises: {why}" svalJ
    -- The storage-invariant gate (`invariantGate`), which ran in the statement module's environment.
    -- When the fresh-byte gate refused, its record names that gate's check as below: the stale-byte
    -- check on runtimeBytes, or the statement's form. The gate's other refusals are the premise
    -- audit's, and name no check a negative is made for.
    if let some (why, cls) := facts.invariant.refusal? then
      let fresh : Check × Name :=
        if facts.invariant.stale then (.freshByteGate, ns ++ `runtimeBytes) else (.statementForm, ns ++ `Statement)
      return ← no why svalJ cls (if facts.invariant.byFreshGate then fresh else (.other, .anonymous))
    let invDep := facts.invariant.deployment
    -- Every declaration of every module this run generated that the final reaches (the modules
    -- under NAME's root: the statement, the proofs, the stages, the joins and their obligations),
    -- not only the final's own closure: a declaration nothing uses still may not rest on sorryAx or
    -- an axiom the module declares.
    let root := finalMod.getRoot
    let (mods, decls, offenders) := guardModules env (·.getRoot == root) false
    let guardJ : JVal := .obj #[("root", .str root.toString), ("modules", .ofNat mods),
      ("declarations", .ofNat decls), ("offenders", .arr (offenders.extract 0 20 |>.map (·.toJson)))]
    unless offenders.isEmpty do
      return ← no s!"module axioms: {offenders.size} declaration(s) of {root} depend on axioms beyond propext, Classical.choice and Quot.sound: {"; ".intercalate (offenders.toList.take 20 |>.map (·.describe))}"
        (svalJ.push ("module_axioms", guardJ)) .axiomAudit (.axiomAudit, .anonymous)
    let mut fresh : JVal := .null
    if let some hex := hex? then
      -- The gate ran in the statement module's environment (`StmtFacts`).
      -- Only a refusal of the bytes themselves is the stale-byte refusal; the statement's form (or
      -- HEX) is another check, which no stale-byte negative may be credited with.
      if let some (stale, why) := facts.fresh then
        let c : Check := if stale then .freshByteGate else .statementForm
        return ← no s!"fresh-byte gate: {why}" (svalJ.push ("module_axioms", guardJ)) c.cls
          (c, if stale then ns ++ `runtimeBytes else stmt)
      fresh := .str s!"FRESH {ns ++ `runtimeBytes} = the {hex.length / 2} bytes this run emitted"
    -- The modules of final's closure, for the provenance check and the fingerprints: an olean
    -- records declarations without the kernel having to have checked them, so the types and axioms
    -- read here are only as good as the kernel replay of final's closure (`certify replay`).
    let rows ← moduleRows env
    return (0, #[("ok", .bool true), ("command", .str cmd)] ++ base ++ svalJ ++ #[
      ("module_axioms", guardJ), ("fresh", fresh), ("invariant_deployment", invDep),
      ("message", .str s!"{finalThm} : {stmt} (module {stmtMod}, which does not import {proofMod}); axioms {axs.toList}"),
      ("modules", .arr (rows.map (·.toJson)))])

/-- A field of a result, or null. -/
def field (fs : Array (String × JVal)) (k : String) : JVal :=
  (fs.find? (·.1 == k)).map (·.2) |>.getD .null

/-- The capability a `check_final` report names (`lean_report.capabilities`): check-final checks
each headline theorem's non-vacuity companion. -/
def nonvacuityCapability : String := "nonvacuity"

/-- The non-vacuity companion's theorem row in the report: the companion of `headline`. -/
def companionRow (headline : String) (r : NonVacuity.Row) : Certify.Schema.TheoremResult where
  name := r.«theorem»
  statement := some r.statement
  why := r.why
  axioms := r.axioms
  status := if r.status == "checked" then .checked else .failed
  failureClass := r.«class»
  companionOf := some headline

/-- The result as a `lean_report` (tool `check_final`): the final theorem, checked or failed
with why, its axioms and statement, the non-vacuity companion's row once check-final reached it,
and the checker's probes (the statement's value and digest, the companion, the premises, the
module-wide guard, the fresh-byte gate, the deployment an assumed storage invariant was bound to,
the modules of the closure). -/
def report (name : String) (code : UInt32) (fs : Array (String × JVal)) (modRoot : String := name)
    (documents : Option (Array Certify.Schema.DocumentRef) := none) : Certify.Schema.LeanReport :=
  let axioms := match field fs "axioms" with
    | .arr xs => xs.filterMap fun | .str a => some a | _ => none
    | _ => #[]
  let thm : Certify.Schema.TheoremResult := {
    name := "Certified." ++ name ++ ".Final.final"
    status := if code == 0 then .checked else .failed, axioms
    statement := if code == 0 then some ("Certified." ++ name ++ ".Final.Statement") else none
    why := match field fs "error" with | .str e => some e | _ => none
    failureClass := if code == 0 then none else
      some (match field fs "class" with | .str k => k | _ => Certify.Class.checkerRefused.name) }
  let probes := ["statement_value", "statement_sha256", "nonvacuity", "premises", "module_axioms", "fresh",
    "invariant_deployment", "modules"].filterMap fun k =>
    match field fs k with
    | .null => none
    | v => some (k, v.toJson)
  -- The non-vacuity companion's row, decoded once from its probe.
  let companion : Array Certify.Schema.TheoremResult :=
    match (fromJson? (field fs "nonvacuity").toJson : Except String NonVacuity.Row) with
    | .ok r => #[companionRow thm.name r]
    | .error _ => #[]
  -- What check-final read: its request, by path and digest, as a part's report names it; nothing
  -- without one, and the report says so.
  let probes := probes ++ match documents with
    | some ds => [("documents", toJson ds)]
    | none => [("documents_unbound",
        toJson "check-final ran on a run name without a request (REQUEST or --request), so it names no documents")]
  -- check-final enforces non-vacuity (`NonVacuity.check`): every report says so, refused or not.
  { module := modRoot ++ ".Final", tool := "check_final", theorems := #[thm] ++ companion, probes,
    capabilities := #[nonvacuityCapability] }

/-- The listing of a module's closure: `check-final --closure MODULE` (or `--closure --request REQUEST`,
NAME.Final of the request). -/
def runModules (m : String) : IO UInt32 := do
  let cmd := "modules"
  let rows ← moduleRows (← importEnv #[m.toName])
  emit 0 #[("ok", .bool true), ("command", .str cmd), ("module", .str m),
    ("modules", .arr (rows.map (·.toJson)))]

def run (rt : Runtime := .production) (args : List String) : IO UInt32 := do
  let cmd := "check-final"
  let (o, pos) ← match parseArgs [("--report", 1), ("--request", 1), ("--closure", 0), ("--init", 1), ("--ctor-args", 1)] args with
    | .ok r => pure r
    | .error e => return ← usage cmd s!"{e}; usage: {usageText}"
  if o.contains "--closure" then
    let m ← match optVal o "--request", pos, o.contains "--report" with
      | some req, #[], false => pure ((← readRequest req).1.moduleRoot ++ ".Final")
      | none, #[m], false => pure m
      | _, _, _ => return ← usage cmd "--closure MODULE | --closure --request REQUEST"
    return ← runModules m
  -- `check-final REQUEST PROOF_MODULE [HEX]`: the request names the run and its module root.
  -- The proof module is always given: the statement module's independence is checked against it.
  let (request?, pos) := match optVal o "--request", pos.toList with
    | none, r :: rest => if r.endsWith ".json" then (some r, rest) else (none, r :: rest)
    | q, a => (q, a)
  let (name?, root?, report?, docs?, reqArgs?) ← match request? with
    | some req =>
      -- Read once: the report's digest is that of the bytes the run's name and root come from.
      let (r, dir, sha) ← Certify.Schema.readRequestOnce req
      if rt.injects .swapRequest then
        IO.FS.writeBinFile req (← IO.FS.readBinFile (req ++ ".swap"))
      -- The report is `check_final.json` beside the request: the request's own `report` is the module
      -- plan's (`certify modules`). A negative control's modules are its own (`moduleRoot`).
      pure (some r.name, some r.moduleRoot, optVal o "--report" <|> some (dir / "check_final.json").toString,
        some #[({ kind := "certify_request", path := req, sha256 := sha } : Certify.Schema.DocumentRef)],
        some (r.constructorArgs.toList.map (·.val)))
    | none => pure (none, none, optVal o "--report", none, none)
  -- The run's constructor argument words: --ctor-args, which must agree with the request's.
  let flagArgs? : Option (Option (List Nat)) := (optVal o "--ctor-args").map fun s =>
    if s.isEmpty then some [] else (s.splitOn ",").mapM (·.toNat?)
  let ctorArgs? ← match flagArgs?, reqArgs? with
    | some none, _ => return ← usage cmd "--ctor-args takes words separated by commas"
    | some (some _), some _ =>
        return ← usage cmd "--ctor-args with a request: the request's constructor arguments are the run's; pass one or the other"
    | some (some ws), none => pure (some ws)
    | none, some rs => pure (if rs.all (0 ≤ ·) then some (rs.map Int.toNat) else none)
    | none, none => pure none
  let (name, proofMod, hex?) ← match name?, pos with
    | none, [n, p] | some n, [p] => pure (n, p, none)
    | none, [n, p, h] | some n, [p, h] => pure (n, p, some h)
    | _, _ => return ← usage cmd s!"PROOF_MODULE is required (the module whose proofs the statement module must not import); usage: {usageText}"
  let (code, fs) ← check name proofMod hex? (root?.getD name) (optVal o "--init") ctorArgs?
  if let some path := report? then writeReport path (report name code fs (root?.getD name) docs?)
  emit code fs

end Certify.Audit.CheckFinal
