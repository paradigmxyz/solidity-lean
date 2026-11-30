import Certify.Audit.Common
import Certify.Audit.Premises

/-! # `certify check-final`: the checker of a published statement

```
certify check-final NAME PROOF_MODULE [HEX] [--report FILE]
certify check-final REQUEST PROOF_MODULE [HEX] [--report FILE]
certify check-final --closure MODULE
```

PROOF_MODULE is required: the module whose proofs the final rests on (a module NAME.Final imports,
other than NAME.Statement and NAME.Final). Options are read strictly (`Certify.Audit.parseArgs`).

Run in the package after NAME.Statement and NAME.Final are built. It imports only Lean itself and
reads the compiled environments, so no declaration, alias, notation or macro of the proof module
reaches it. It refuses (exit 1) unless:
* Certified.NAME.Final.final is a theorem of module NAME.Final whose type is exactly the constant
  Certified.NAME.Final.Statement;
* Certified.NAME.Final.Statement is a definition of module NAME.Statement, and NAME.Statement's
  imports do not reach the proof module (nor NAME.Final);
* the axioms final depends on are among propext, Classical.choice and Quot.sound, and not none of
  them, and the statement is not True (its value is in the result as `statement_value`);
* every declaration of every module under NAME's root in final's closure (the run's generated
  modules: statement, proofs, stages, joins, obligations), used by final or not, depends only on
  those three axioms, so no unused lemma rests on sorryAx or a declared axiom;
* given HEX, the runtime bytecode this run's solar emitted (lowercase hex), the fresh-byte gate:
  Certified.NAME.Final.runtimeBytes is a definition of module NAME.Statement whose value is a list
  literal of exactly HEX's bytes, the statement is a conjunction whose first conjunct is an equality
  of a `List Nat` with that constant, and its second conjunct names `runtimeBytes` or `code`;
  `code` is the statement module's own, built from `runtimeBytes` or read back by the first
  conjunct, and every certified shape the claim applies (Shapes.Certified, Functional, Compiled,
  OpenFunctional, Generic.Expected) takes `code` (Expected: `runtimeBytes`) as its bytecode.

The result lists every module of final's closure (`modules`: its olean, `replay` or `trusted`,
its imports; see `Certify.Audit.moduleRows`). `--closure MODULE` prints only that listing for
MODULE's closure. -/

namespace Certify.Audit.CheckFinal

open Lean

/-- The natural number a literal denotes (`OfNat.ofNat _ (lit n) _` or a raw literal). -/
partial def natLit? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => if e.isAppOfArity ``OfNat.ofNat 3 then natLit? (e.getArg! 1) else none

/-- The numbers of a `List Nat` literal: a chain of `List.cons` ending in `List.nil`, with the
local definitions a long literal elaborates to (`have y := [..]; a :: .. :: y`) substituted. -/
partial def natList? (e : Expr) : Option (List Nat) :=
  let e := e.consumeMData
  if let .letE _ _ v b _ := e then natList? (b.instantiate1 v)
  else if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then do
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
(`true`: the argument is the byte list, as `Generic.Expected`'s). -/
def shapeCodeArg : List (Name × Nat × Bool) :=
  [(`SolidCore.Refinement.Shapes.Certified, 2, false),
   (`SolidCore.Refinement.Shapes.Functional, 2, false),
   (`SolidCore.Refinement.Shapes.Compiled, 2, false),
   (`SolidCore.Refinement.Shapes.OpenFunctional, 2, false),
   (`SolidCore.Verify.Generic.Expected, 3, true)]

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

/-- The fresh-byte gate (none when it passes, else why not): `runtimeBytes` of the statement module
is exactly HEX's bytes as a literal, and the statement `SVAL` is `L = runtimeBytes ∧ claim` with `L`
a `List Nat` and the claim naming `runtimeBytes` or `code`. -/
def freshByteGate (senv : Environment) (ns stmtMod : Name) (sval : Expr) (hex : String) :
    Option String := Id.run do
  let rb := ns ++ `runtimeBytes
  let some want := hexBytes? hex | return some "HEX is not lowercase hex"
  if want.isEmpty then return some "HEX is empty"
  let some (.defnInfo d) := senv.find? rb | return some s!"{stmtMod} does not define {rb}"
  unless senv.getModuleIdxFor? rb == senv.getModuleIdx? stmtMod do
    return some s!"{rb} is not declared by {stmtMod}"
  let some got := natList? d.value | return some s!"{rb} is not a list literal"
  unless got == want do
    return some s!"{rb} ({got.length} bytes) is not the {want.length} bytes this run emitted"
  let v := sval.consumeMData
  unless v.isAppOfArity ``And 2 do
    return some "the statement is not a conjunction of the binding of the bytes and the claim"
  let bind := (v.getArg! 0).consumeMData
  let ty := (bind.getArg! 0).consumeMData
  unless bind.isAppOfArity ``Eq 3 && ty.isAppOfArity ``List 1 && (ty.getArg! 0).isConstOf ``Nat &&
      (bind.getArg! 2).consumeMData.isConstOf rb do
    return some s!"the statement's first conjunct is not an equality of a List Nat with {rb}"
  let used := (v.getArg! 1).getUsedConstants
  unless used.contains rb || used.contains (ns ++ `code) do
    return some s!"the statement's claim names neither {rb} nor {ns ++ `code}"
  -- The bytes the claim certifies are the bound ones: `code` is the statement module's own, built
  -- from `runtimeBytes` (pinned mode) or read back by the first conjunct (plain mode), and every
  -- certified shape the claim applies takes `code` (or, for Generic.Expected, `runtimeBytes`).
  let codeC := ns ++ `code
  let some (.defnInfo cd) := senv.find? codeC | return some s!"{stmtMod} does not define {codeC}"
  unless senv.getModuleIdxFor? codeC == senv.getModuleIdx? stmtMod do
    return some s!"{codeC} is not declared by {stmtMod}"
  unless codeOfBytes cd.value rb || bytesOfCode (bind.getArg! 1) codeC do
    return some s!"{codeC} is neither built from {rb} nor read back by the first conjunct"
  let args := shapeArgs (v.getArg! 1)
  if args.isEmpty then
    return some "the claim applies no certified shape (Shapes.Certified, Functional, Compiled, OpenFunctional or Generic.Expected) to the bytes"
  for (isBytes, a) in args do
    let want := if isBytes then rb else codeC
    unless a.consumeMData.isConstOf want do
      return some s!"a certified shape in the claim is applied to {a}, not {want}"
  return none

def usageText : String :=
  "REQUEST PROOF_MODULE [HEX] [--report FILE] | NAME PROOF_MODULE [HEX] [--report FILE] | --request REQUEST PROOF_MODULE [HEX] | --closure MODULE | --closure --request REQUEST"

/-- The checks, as the command's exit code and result fields. -/
def check (name proofMod : String) (hex? : Option String) : IO (UInt32 × Array (String × JVal)) := do
  let cmd := "check-final"
  let stmtMod := (name ++ ".Statement").toName
  let finalMod := (name ++ ".Final").toName
  let proofMod := proofMod.toName
  let ns := ("Certified." ++ name ++ ".Final").toName
  let finalThm := ns ++ `final
  let stmt := ns ++ `Statement
  let base : Array (String × JVal) := #[("theorem", .str finalThm.toString), ("statement", .str stmt.toString)]
  let no (msg : String) (more : Array (String × JVal) := #[]) : IO (UInt32 × Array (String × JVal)) :=
    pure (1, #[("ok", .bool false), ("command", .str cmd), ("error", .str msg)] ++ base ++ more)
  -- The statement's own environment: it must not see the proof module.
  if proofMod == stmtMod || proofMod == finalMod then
    return ← no s!"the proof module {proofMod} is not a module apart from {stmtMod} and {finalMod}"
  let senv ← importEnv #[stmtMod]
  if (senv.getModuleIdx? proofMod).isSome then
    return ← no s!"{stmtMod} imports the proof module {proofMod}"
  if (senv.getModuleIdx? finalMod).isSome then
    return ← no s!"{stmtMod} imports {finalMod}"
  let some sinfo := senv.find? stmt | no s!"{stmtMod} does not define {stmt}"
  unless sinfo matches .defnInfo _ do
    return ← no s!"{stmt} is not a definition"
  let env ← importEnv #[finalMod]
  -- The independence above says something only of a module the final is built from.
  unless (env.getModuleIdx? proofMod).isSome do
    return ← no s!"{finalMod} does not import the proof module {proofMod}, so the statement's independence of it says nothing"
  let some info := env.find? finalThm | no s!"{finalMod} does not define {finalThm}"
  let .thmInfo t := info | no s!"{finalThm} is not a theorem"
  unless env.getModuleIdxFor? finalThm == env.getModuleIdx? finalMod do
    return ← no s!"{finalThm} is not declared by {finalMod}"
  unless env.getModuleIdxFor? stmt == env.getModuleIdx? stmtMod do
    return ← no s!"{stmt} is not declared by {stmtMod}"
  unless t.type == .const stmt [] do
    return ← no s!"the type of {finalThm} is not exactly {stmt}: {t.type}"
  -- The statement's definition is the one the statement module compiled.
  let some sinfo' := env.find? stmt | no s!"{stmt} is missing from {finalMod}'s environment"
  unless sinfo'.value? == sinfo.value? && sinfo'.type == sinfo.type do
    return ← no s!"{stmt} differs between {stmtMod} and {finalMod}"
  let (axs, _) ← (Lean.collectAxioms finalThm : CoreM (Array Name)).toIO
    { fileName := "check-final", fileMap := default } { env }
  let axList := JVal.strs (axs.toList.map toString)
  let bad := axs.toList.filter (fun a => !allowedAxioms.contains a)
  unless bad.isEmpty do
    return ← no s!"{finalThm} depends on axioms beyond propext, Classical.choice and Quot.sound: {bad}"
      #[("axioms", axList)]
  -- The statement is in the result in full, so that the record shows what was proved. A statement
  -- that is True, or a proof of it that needs none of the three axioms, cannot be one of the
  -- published claims (each relates the exact bytecode's runs to a specification through classical
  -- reasoning), so either is refused: it is what a substituted trivial statement looks like.
  let some sval := sinfo.value? | no s!"{stmt} has no value"
  let svalJ : Array (String × JVal) := #[("statement_value", .str (toString sval)), ("axioms", axList)]
  if sval.consumeMData.isConstOf ``True then
    return ← no s!"{stmt} is True" svalJ
  if axs.isEmpty then
    return ← no s!"{finalThm} depends on no axiom at all: a published statement's proof uses propext, Classical.choice or Quot.sound" svalJ
  -- No premise the statement assumes instead of proving (Certify/Audit/Premises.lean): a runner
  -- premise only where the statement claims it, a witness premise only with its satisfiable
  -- instance proved by a theorem of the run's modules that final's replay closure holds. The walk
  -- runs in the statement module's environment; the witnesses are read from final's.
  let closure ← match closureOf env finalThm with
    | .ok cl => pure cl
    | .error e => return ← no s!"premises: {e}" svalJ
  let (pfs, perr?) ← Premises.auditIO senv sval
    (Premises.candidatesIn env closure (·.getRoot == finalMod.getRoot))
  let svalJ := svalJ.push ("premises", .arr (pfs.map (·.toJVal)))
  if let some why := perr? then
    return ← no s!"premises: {why}" svalJ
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
      (svalJ.push ("module_axioms", guardJ))
  let mut fresh : JVal := .null
  if let some hex := hex? then
    if let some why := freshByteGate senv ns stmtMod sval hex then
      return ← no s!"fresh-byte gate: {why}" (svalJ.push ("module_axioms", guardJ))
    fresh := .str s!"FRESH {ns ++ `runtimeBytes} = the {hex.length / 2} bytes this run emitted"
  -- The modules of final's closure, for the provenance check and the fingerprints: an olean
  -- records declarations without the kernel having to have checked them, so the types and axioms
  -- read here are only as good as the kernel replay of final's closure (`certify replay`).
  let rows ← moduleRows env
  return (0, #[("ok", .bool true), ("command", .str cmd)] ++ base ++ svalJ ++ #[
    ("module_axioms", guardJ), ("fresh", fresh),
    ("message", .str s!"{finalThm} : {stmt} (module {stmtMod}, which does not import {proofMod}); axioms {axs.toList}"),
    ("modules", .arr (rows.map (·.toJson)))])

/-- A field of a result, or null. -/
def field (fs : Array (String × JVal)) (k : String) : JVal :=
  (fs.find? (·.1 == k)).map (·.2) |>.getD .null

/-- The result as a `lean_report` (tool `check_final`): the final theorem, checked or failed
with why, its axioms and statement, and the checker's probes (the statement's value, the
module-wide guard, the fresh-byte gate, the modules of the closure). -/
def report (name : String) (code : UInt32) (fs : Array (String × JVal)) : Certify.Schema.LeanReport :=
  let axioms := match field fs "axioms" with
    | .arr xs => xs.filterMap fun | .str a => some a | _ => none
    | _ => #[]
  let thm : Certify.Schema.TheoremResult := {
    name := "Certified." ++ name ++ ".Final.final"
    status := if code == 0 then .checked else .failed, axioms
    statement := if code == 0 then some ("Certified." ++ name ++ ".Final.Statement") else none
    why := match field fs "error" with | .str e => some e | _ => none
    failureClass := if code == 0 then none else some "check_final" }
  let probes := ["statement_value", "premises", "module_axioms", "fresh", "modules"].filterMap fun k =>
    match field fs k with
    | .null => none
    | v => some (k, v.toJson)
  { module := name ++ ".Final", tool := "check_final", theorems := #[thm], probes }

/-- The listing of a module's closure: `check-final --closure MODULE` (or `--closure --request REQUEST`,
NAME.Final of the request). -/
def runModules (m : String) : IO UInt32 := do
  let cmd := "modules"
  let rows ← moduleRows (← importEnv #[m.toName])
  emit 0 #[("ok", .bool true), ("command", .str cmd), ("module", .str m),
    ("modules", .arr (rows.map (·.toJson)))]

def run (args : List String) : IO UInt32 := do
  let cmd := "check-final"
  let (o, pos) ← match parseArgs [("--report", 1), ("--request", 1), ("--closure", 0)] args with
    | .ok r => pure r
    | .error e => return ← usage cmd s!"{e}; usage: {usageText}"
  if o.contains "--closure" then
    let m ← match optVal o "--request", pos, o.contains "--report" with
      | some req, #[], false => pure ((← readRequest req).1.name ++ ".Final")
      | none, #[m], false => pure m
      | _, _, _ => return ← usage cmd "--closure MODULE | --closure --request REQUEST"
    return ← runModules m
  -- `check-final REQUEST PROOF_MODULE [HEX]`: the request names the run and where its report goes.
  -- The proof module is always given: the statement module's independence is checked against it.
  let (request?, pos) := match optVal o "--request", pos.toList with
    | none, r :: rest => if r.endsWith ".json" then (some r, rest) else (none, r :: rest)
    | q, a => (q, a)
  let (name?, report?) ← match request? with
    | some req =>
      let (r, dir) ← readRequest req
      pure (some r.name, optVal o "--report" <|> some (dir / r.report).toString)
    | none => pure (none, optVal o "--report")
  let (name, proofMod, hex?) ← match name?, pos with
    | none, [n, p] | some n, [p] => pure (n, p, none)
    | none, [n, p, h] | some n, [p, h] => pure (n, p, some h)
    | _, _ => return ← usage cmd s!"PROOF_MODULE is required (the module whose proofs the statement module must not import); usage: {usageText}"
  let (code, fs) ← check name proofMod hex?
  if let some path := report? then writeReport path (report name code fs)
  emit code fs

end Certify.Audit.CheckFinal
