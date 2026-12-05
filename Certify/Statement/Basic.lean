import Lean
import Certify.Schema.Sha256

/-!
# The published statement, from data

The certify driver hands Lean one JSON object per run (`Config`): the run's name, the contract,
the runtime bytes its own solar emitted (hex), the shape manifest (`shape.json`) and, for the loop
route's expected statement, the source file and the stage export's directory. The commands of
`Certify.Statement.Command` turn it into the declarations of the run's `NAME.Statement` module
(`certify_statement`) and the theorem of `NAME.Final` (`certify_final`).

Every declaration is built here as syntax, by quotation; the only Lean text read is the shape's own
terms (its `valid`, `gas`, `proof` ... fields), parsed as terms in the module's environment after
the same checks the driver always made of them (`checkExpr`). Each term is built together with its
reading for the record (`T.txt`), so the record's statement is the statement elaborated.

This file states only *what* is stated; nothing here is trusted beyond that: the kernel checks the
binding of the bytes and the proof against the statement, and `check-final` reads the result.

## The shape manifest

`Config.shape` is a `Shape`: the statement part builds it from the request
(`Certify.Statement.Request.configOfRequest`), and the tests and `statement-final-neg` write it
inline. It is decoded once, by the derived readers of the records below, into typed fields; the
modes read those fields, never a key of the JSON. Each object of the shape is a `Keyed` record: its
value and the keys it had (a value that is no object is refused), which only the modes' exact
key-set checks read (`sameKeys`: final.py's
exact key sets, with its refusal messages). A key the shape does not name fails the decode only
where its value has the wrong type; a key the record does not know is kept in the key set, where
the checks that refuse it find it. Its keys:

* the claim: `kind`, `contract` and `fuel` (or `sem` and `prog`), `source_sem`, `valid`, `gas`, `env`,
  `env_ok`, `wide`, `admit`;
* the specification: `allowed`, `allowed_export`, `allowed_vacuity`, `post`, `spec_export`
  (`ctx`, `step`), `nonvacuous`, `vacuity`, `succeeds_witness` (`function`, `sel`, `arity`, `args`,
  `storage`);
* the expected statement: `statement`, `source_unit`, `source_contract`, `source_ast` (`file`,
  `namespace`, `contract`), `storage`, `entries` (`signature`, `fn`, `sel`, `arity`), `any_caller`
  (`module`, `proof`, `gas`), `generic` (the generic route's settings, `caller`, `check_sym`,
  `check_value_sym`, `runtime`, `style` among them);
* constructor arguments and bounds: `ctor_args` (`var`, `lt`), `ctor_returns` (`witness`),
  `pinned_bytes`, `pinned_module`, `iteration_bound` (`var`, `max`);
* the loop route: `parts` (each part's own keys, `expectedPartKeys` of Certify/Statement/Loop.lean), `expected`
  (`toolchain`, `inventory`, `inventory_module`), and `deployed`, which is refused;
* the modules and the record: `spec_modules`, `proof_module`, `proof`, `export_ns`, `spec`,
  `excluded`.
-/

set_option hygiene false

namespace Certify.Statement

open Lean Elab Command

/-! ## Refusals -/

/-- A refusal: the statement is not written. -/
def refuse {α} (msg : String) : CommandElabM α :=
  throwError (Json.compress (Json.mkObj [("ok", false), ("refused", "statement"), ("message", msg)]))

/-! ## Reading the shape -/

/-- The keys of a JSON object (none for any other value). -/
def _root_.Lean.Json.keys (j : Json) : List String :=
  match j with
  | .obj kvs => kvs.toList.map (·.1)
  | _ => []
def _root_.Lean.Json.nat? (j : Json) : Option Nat :=
  match j with
  | .num n => if n.exponent == 0 && n.mantissa ≥ 0 then some n.mantissa.toNat else none
  | _ => none
def _root_.Lean.Json.bool? (j : Json) : Option Bool := match j with | .bool b => some b | _ => none
/-- Python's truthiness of a JSON value (what @@shape.get(k)@@ tests). -/
def _root_.Lean.Json.truthy (j : Json) : Bool :=
  match j with
  | .null => false | .bool b => b | .str s => !s.isEmpty
  | .num n => n.mantissa != 0 | .arr a => !a.isEmpty | .obj kvs => kvs.size != 0
def sortKeys (ks : List String) : List String := ks.mergeSort (· ≤ ·)
/-- Whether the key set @@ks@@ is exactly @@want@@. -/
def sameKeyList (ks want : List String) : Bool := sortKeys ks == sortKeys want

/-- A shape object read once by its derived reader, with the keys it had: the exact key-set checks
(@@sameKeys@@) read only these, never a value by its key. -/
structure Keyed (α : Type) where
  val : α
  keys : List String
  deriving Inhabited

instance {α} [FromJson α] : FromJson (Keyed α) where
  fromJson? j := do
    let .obj kvs := j | throw s!"expected an object, not {j.compress}"
    return { val := ← fromJson? j, keys := kvs.toList.map (·.1) }

instance {α} [ToJson α] : ToJson (Keyed α) where
  toJson k := toJson k.val

/-- A record built in Lean, with the keys its JSON has. -/
def Keyed.of {α} [ToJson α] (v : α) : Keyed α := { val := v, keys := (toJson v).keys }

def sameKeys {α} (k : Keyed α) (ks : List String) : Bool := sameKeyList k.keys ks

/-- @@spec_export@@: the context and the step of the export's spec. -/
structure SpecExportShape where
  ctx : Option String := none
  step : Option String := none
  deriving FromJson, ToJson, Inhabited, BEq

/-- @@succeeds_witness@@: the witness call. -/
structure SucceedsWitnessShape where
  «function» : Option String := none
  sel : Option Nat := none
  arity : Option Nat := none
  args : Option (Array Nat) := none
  storage : Option (Array Nat) := none
  deriving FromJson, ToJson, Inhabited

/-- @@source_ast@@: the run's translated source module. -/
structure SourceAstShape where
  file : Option String := none
  «namespace» : Option String := none
  contract : Option String := none
  deriving FromJson, ToJson, Inhabited

/-- One of @@entries@@: an external function of the expected statement. -/
structure EntryShape where
  signature : Option String := none
  fn : Option String := none
  sel : Option Nat := none
  arity : Option Nat := none
  deriving FromJson, ToJson, Inhabited

/-- @@any_caller@@: the every-caller module, proof and gas bound. -/
structure AnyCallerShape where
  «module» : Option String := none
  proof : Option String := none
  gas : Option String := none
  deriving FromJson, ToJson, Inhabited

/-- @@generic.ctor@@: the constructor's argument words. -/
structure GenericCtorShape where
  args : Option (Array String) := none
  widths : Option (Array Nat) := none
  branches : Option Bool := none
  deriving FromJson, ToJson, Inhabited

/-- @@generic.spec_connect@@. -/
structure SpecConnectShape where
  ghost_fixed : Option Bool := none
  deriving FromJson, ToJson, Inhabited

/-- @@generic@@: the generic route's settings. The statement reads the caller route (@@caller@@,
@@check_sym@@, @@check_value_sym@@), the runtime tier (@@runtime@@, @@style@@) and which settings are
present; the rest is the route's own record. @@triples@@ and @@checks@@ are only tested for presence. -/
structure GenericShape where
  lowering : Option String := none
  ns : Option String := none
  style : Option String := none
  check : Option String := none
  check_value : Option String := none
  fns : Option String := none
  storage : Option String := none
  unroll : Option Bool := none
  runtime : Option Bool := none
  ctor : Option (Keyed GenericCtorShape) := none
  spec_connect : Option (Keyed SpecConnectShape) := none
  caller : Option String := none
  check_sym : Option String := none
  check_value_sym : Option String := none
  triples : Option Json := none
  checks : Option Json := none
  deriving FromJson, ToJson, Inhabited

/-- One of @@ctor_args@@: an argument word and its bound. -/
structure CtorArgShape where
  var : Option String := none
  lt : Option String := none
  deriving FromJson, ToJson, Inhabited

/-- @@ctor_returns@@: the words the constructor returns on. -/
structure CtorReturnsShape where
  witness : Option (Array Nat) := none
  deriving FromJson, ToJson, Inhabited

/-- @@iteration_bound@@: the bound variable and its maximum. -/
structure IterationBoundShape where
  var : Option String := none
  max : Option Nat := none
  deriving FromJson, ToJson, Inhabited

/-- A loop part's @@call@@: its call data and gas parts. @@limit@@ is @@["arg", i]@@ or
@@["slot", n]@@ (none for a literal limit, with its iteration count @@M@@). -/
structure CallShape where
  selector : Option Nat := none
  arity : Option Nat := none
  limit : Option (String × Nat) := none
  per_iteration_gas : Option Nat := none
  exit_gas : Option Nat := none
  M : Option Nat := none
  deriving FromJson, ToJson, Inhabited

/-- One of @@parts@@: a loop function's claim. -/
structure PartShape where
  «function» : Option String := none
  valid : Option String := none
  allowed : Option String := none
  allowed_export : Option Bool := none
  post : Option String := none
  spec_export : Option (Keyed SpecExportShape) := none
  nonvacuous : Option String := none
  vacuity : Option String := none
  allowed_vacuity : Option String := none
  gas : Option String := none
  iteration_bound : Option (Keyed IterationBoundShape) := none
  proof : Option String := none
  spec : Option String := none
  excluded : Option (Array String) := none
  call : Option (Keyed CallShape) := none
  no_spec : Option String := none
  deriving FromJson, ToJson, Inhabited

/-- @@expected.toolchain@@: the compile's metadata, kept for the record. -/
structure ToolchainShape where
  compiler : Option Json := none
  arguments : Option (Array String) := none
  evm_version : Option String := none
  optimization : Option String := none
  deriving FromJson, ToJson, Inhabited

/-- @@expected@@: the loop route's toolchain and the export's inventory ([name, selector] pairs). -/
structure ExpectedShape where
  toolchain : Option (Keyed ToolchainShape) := none
  inventory : Option (Array (String × Nat)) := none
  inventory_module : Option String := none
  deriving FromJson, ToJson, Inhabited

/-- The shape manifest, decoded once. Every key is optional: which ones a mode needs, and the
refusal when one is missing, are the mode's. -/
structure Shape where
  kind : Option String := none
  contract : Option String := none
  fuel : Option String := none
  sem : Option String := none
  prog : Option String := none
  source_sem : Option String := none
  valid : Option String := none
  gas : Option String := none
  env : Option (Array String) := none
  env_ok : Option String := none
  wide : Option String := none
  «admit» : Option String := none
  allowed : Option String := none
  allowed_export : Option Bool := none
  allowed_vacuity : Option String := none
  post : Option String := none
  spec_export : Option (Keyed SpecExportShape) := none
  nonvacuous : Option String := none
  vacuity : Option String := none
  succeeds_witness : Option (Keyed SucceedsWitnessShape) := none
  statement : Option String := none
  source_unit : Option String := none
  source_contract : Option String := none
  source_ast : Option (Keyed SourceAstShape) := none
  storage : Option String := none
  entries : Option (Array (Keyed EntryShape)) := none
  any_caller : Option (Keyed AnyCallerShape) := none
  generic : Option (Keyed GenericShape) := none
  ctor_args : Option (Array (Keyed CtorArgShape)) := none
  ctor_returns : Option (Keyed CtorReturnsShape) := none
  pinned_bytes : Option String := none
  pinned_module : Option String := none
  iteration_bound : Option (Keyed IterationBoundShape) := none
  parts : Option (Array (Keyed PartShape)) := none
  expected : Option (Keyed ExpectedShape) := none
  deployed : Option Json := none
  spec_modules : Option (Array String) := none
  proof_module : Option String := none
  proof : Option String := none
  export_ns : Option String := none
  spec : Option String := none
  excluded : Option (Array String) := none
  /-- Statement expected: each call's keccak256 footprint premise, a predicate on calls
  (`SolidCore.Spec.CallFootprintSep 8192 [rows]`, Certify/SpecConnect/Footprint.lean's `premiseText`),
  present exactly when the spec's functions read mappings. -/
  premise : Option String := none
  deriving FromJson, ToJson, Inhabited

def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdRest (c : Char) : Bool := c.isAlphanum || c == '_'
/-- final.py's NAME: `^[A-Za-z_][A-Za-z0-9_.?'!]*$` (ASCII). -/
def isLeanName (s : String) : Bool :=
  match s.toList with
  | c :: cs => (c.isAlpha && c.toNat < 128 || c == '_') &&
      cs.all fun c => (c.isAlphanum && c.toNat < 128) || "_.?'!".contains c
  | [] => false
/-- `^[A-Za-z_][A-Za-z0-9_]*$`. -/
def isIdent (s : String) : Bool :=
  match s.toList with
  | c :: cs => (c.isAlpha || c == '_') && c.toNat < 128 && cs.all fun c => (isIdRest c && c.toNat < 128)
  | [] => false
/-- `[A-Za-z][A-Za-z0-9_]*` (a contract name the exporter writes unquoted). -/
def isPlain (s : String) : Bool :=
  match s.toList with
  | c :: cs => c.isAlpha && c.toNat < 128 && cs.all fun c => (isIdRest c && c.toNat < 128)
  | [] => false

/-- final.py's BANNED words. -/
def banned : List String := ["sorry", "by", "decide", "native_decide", "admit", "axiom", "#eval", "#exit"]

/-- The words of `v` between blanks and parentheses (Python's `re.split(r"[\s()]+", v)`). -/
def words (v : String) : List String :=
  let (ws, cur) := v.foldl (fun (ws, cur) c =>
    if c.isWhitespace || c == '(' || c == ')' then (ws.push cur, "") else (ws, cur.push c)) (#[], "")
  (ws.push cur).toList

/-- A statement input is a term without tactics, commands or type ascriptions: no newline, colon,
semicolon or backtick, and no banned word between blanks and parentheses (final.py's EXPR and
BANNED). Its meaning is then checked by the kernel like the rest. -/
def exprOk (v : String) : Bool :=
  !v.isEmpty && v.all (fun c => c != '\n' && c != ':' && c != ';' && c != '`') &&
    !((words v).any (banned.contains ·))

/-- final.py's TRIVIAL: `fun x … => True`, written out (with parentheses and blanks around). -/
def isTrivial (v : String) : Bool := Id.run do
  let cs := (v.toList.dropWhile fun c => c == '(' || c.isWhitespace)
  let some rest := (if cs.take 3 == "fun".toList then some (cs.drop 3) else none) | return false
  unless rest.head?.any (·.isWhitespace) do return false
  let rest := rest.dropWhile fun c => c.isAlphanum || c == '_' || c.isWhitespace || (c.toNat ≥ 128 && c.isAlpha)
  unless rest.take 2 == "=>".toList do return false
  let rest := (rest.drop 2).dropWhile fun c => c == '(' || c.isWhitespace
  unless rest.take 4 == "True".toList do return false
  return (rest.drop 4).all fun c => c == ')' || c.isWhitespace

/-! ## The input -/

/-- One run's input to the statement commands. `shape` is the run's shape manifest, decoded once
into its records (`Shape`). -/
structure Config where
  /-- The run's name: the root of its modules (`NAME.Statement`, `NAME.Final`). -/
  name : String
  /-- The contract the statement is about. -/
  contract : String
  /-- The runtime bytecode the driver's solar emitted in this run, lowercase hex. -/
  hex : String
  /-- The shape manifest. -/
  shape : Keyed Shape
  /-- The loop route's expected statement: this run's source file, hashed here. -/
  source : Option String := none
  /-- The loop route's expected statement: the stage export's directory (default
  `Certified/NAME/gen/CONTRACT` beside the statement). -/
  gen : Option String := none
  /-- The root of the run's module names when it is not `name`: a negative control's
  `NAME.Negative.<id'>` (`CertifyRequest.moduleRoot`). The declarations stay under `Certified.NAME`. -/
  modules : Option String := none
  deriving FromJson, ToJson, Inhabited

/-! ## Terms with their reading -/

/-- A term of the statement, and how the record reads it (final.py's text of it, which is what the
record has always shown; its blanks do not matter, the record compares it with blanks collapsed). -/
structure T where
  stx : Term
  txt : String

instance : Inhabited T := ⟨⟨⟨Syntax.missing⟩, ""⟩⟩

/-- A name written as Lean writes it (`A.«b c».d`). -/
def nameOf (s : String) : Name := (Syntax.decodeNameLit ("`" ++ s)).getD (.mkSimple s)

def T.id (s : String) : T := ⟨mkIdent (nameOf s), s⟩
def T.num (n : Nat) : T := ⟨Syntax.mkNumLit (toString n), toString n⟩
def T.hexNum (n : Nat) (width : Nat := 0) : T :=
  let h := String.ofList (Nat.toDigits 16 n)
  let h := "".pushn '0' (width - h.length) ++ h
  ⟨Syntax.mkNumLit ("0x" ++ h), "0x" ++ h⟩
/-- A string literal (final.py's `lean_str` / `json.dumps` of plain ASCII). -/
def T.str (s : String) : T := ⟨Syntax.mkStrLit s, s.quote⟩
def T.paren (a : T) : CommandElabM T := do return ⟨← `(($a.stx)), "(" ++ a.txt ++ ")"⟩
/-- `f a₁ … aₙ` with the arguments already as they stand (parenthesized where final.py did). -/
def T.app (f : T) (args : Array T) : CommandElabM T := do
  if args.isEmpty then return f
  return ⟨⟨Syntax.mkApp f.stx (args.map (·.stx))⟩, f.txt ++ String.join (args.toList.map (" " ++ ·.txt))⟩
def T.and (a b : T) (sep := " ∧\n    ") : CommandElabM T := do
  return ⟨← `($a.stx ∧ $b.stx), a.txt ++ sep ++ b.txt⟩
def T.imp (a b : T) (sep := " →\n    ") : CommandElabM T := do
  return ⟨← `($a.stx → $b.stx), a.txt ++ sep ++ b.txt⟩
def T.eq (a b : T) : CommandElabM T := do return ⟨← `($a.stx = $b.stx), a.txt ++ " = " ++ b.txt⟩
def T.le (a b : T) : CommandElabM T := do return ⟨← `($a.stx ≤ $b.stx), a.txt ++ " ≤ " ++ b.txt⟩
def T.lt (a b : T) : CommandElabM T := do return ⟨← `($a.stx < $b.stx), a.txt ++ " < " ++ b.txt⟩
def T.not (a : T) : CommandElabM T := do return ⟨← `(¬ $a.stx), "¬ " ++ a.txt⟩
def T.list (xs : Array T) : CommandElabM T := do
  let es : Array Term := xs.map (·.stx)
  return ⟨← `([$es,*]), "[" ++ ", ".intercalate (xs.toList.map (·.txt)) ++ "]"⟩
def T.pow2 (w : Nat) : CommandElabM T := do
  return ⟨← `(2 ^ $(Syntax.mkNumLit (toString w))), s!"2 ^ {w}"⟩
/-- `∃ c, CONTRACT = .ok c ∧ BODY`. -/
def T.existsOk (contract body : T) (sep := " ∧\n      ") : CommandElabM T := do
  return ⟨← `(∃ c, $contract.stx = .ok c ∧ $body.stx), "∃ c, " ++ contract.txt ++ " = .ok c" ++ sep ++ body.txt⟩

/-! ## The run -/

/-- What the statement commands read of a run, after the checks every mode makes. -/
structure Run where
  cfg : Config
  /-- The shape manifest's records. -/
  shape : Shape
  /-- The shape manifest's own keys, for the checks that refuse a key a mode does not take. -/
  keys : List String
  /-- `Certified.NAME.Final`. -/
  ns : String
  /-- `Certified.NAME.gen.CONTRACT.Spec`. -/
  exportNs : String
  bytes : Array Nat

def Run.name (r : Run) : String := r.cfg.name
def Run.contract (r : Run) : String := r.cfg.contract
/-- The root of the run's module names (`NAME.Statement`, `NAME.Final`, ...). -/
def Run.modRoot (r : Run) : String := r.cfg.modules.getD r.cfg.name
/-- `_root_.Certified.NAME.Final.X`. -/
def Run.nsId (r : Run) (x : String) : T := T.id s!"_root_.{r.ns}.{x}"

/-- The bytes of lowercase hex, or none. -/
def hexBytes? (s : String) : Option (Array Nat) := Id.run do
  let digit (c : Char) : Option Nat :=
    if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48) else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87) else none
  let cs := s.toList.toArray
  if cs.isEmpty || cs.size % 2 != 0 then return none
  let mut out := #[]
  for i in [0:cs.size / 2] do
    let some a := digit cs[2*i]! | return none
    let some b := digit cs[2*i+1]! | return none
    out := out.push (16 * a + b)
  return some out

/-- A shape field that is a statement input, `key` its name in the manifest: present, checked
(`exprOk`), then parsed as a term in the module's environment. -/
def userTerm (key : String) (v? : Option String) : CommandElabM T := do
  let some v := v? | refuse s!"shape.json: {key} must be a term without tactics or commands, not null"
  unless exprOk v do refuse s!"shape.json: {key} must be a term without tactics or commands, not {v.quote}"
  match Parser.runParserCategory (← getEnv) `term v "<shape.json>" with
  | .ok stx => return ⟨⟨stx⟩, v⟩
  | .error e => refuse s!"shape.json: {key} does not parse as a term: {e}"

def userString (v : String) (what : String) : CommandElabM T := userTerm what (some v)

/-- The run's export namespace: shape.json's `export_ns` (the driver exports each run under its own,
`exportNsOfRun`), else solar's default for the contract. -/
def runExport (shape : Shape) (contract : String) : CommandElabM String := do
  let exported := shape.export_ns.getD ""
  let exported := if exported.isEmpty then
      s!"SolarTV.Export.{if isPlain contract then contract else "«" ++ contract ++ "»"}" else exported
  unless isLeanName ((exported.replace "«" "").replace "»" "") do refuse "shape.json: export_ns is not a Lean name"
  return exported

/-- The checks of the run's arguments every mode makes. -/
def Run.mk' (cfg : Config) : CommandElabM Run := do
  let some bytes := hexBytes? cfg.hex | refuse "--hex is not the lowercase hex of the bytecode"
  unless isLeanName cfg.name do refuse "--name is not a Lean name"
  unless isLeanName cfg.contract do refuse "--contract is not a Lean name"
  return { cfg, shape := cfg.shape.val, keys := cfg.shape.keys, ns := s!"Certified.{cfg.name}.Final",
           exportNs := s!"Certified.{cfg.name}.gen.{cfg.contract}.Spec", bytes }

/-! ## The declarations every statement has -/

/-- A declaration of the statement module, with its doc string. -/
structure Decl where
  cmd : Command
  doc : Option String := none

def mkDoc (s : String) : TSyntax `Lean.Parser.Command.docComment :=
  ⟨mkNode ``Lean.Parser.Command.docComment #[mkAtom "/--", mkAtom (s ++ "-/")]⟩

def runtimeDecls (r : Run) : CommandElabM (Array Command) := do
  let hexLit := Syntax.mkStrLit r.cfg.hex
  let elems : Array Term := r.bytes.map fun b => ⟨Syntax.mkNumLit ("0x" ++ String.ofList (Nat.toDigits 16 b))⟩
  let d1 ← `($(mkDoc " The runtime bytecode the pinned solar emitted in this run, as hex (for the reader). "):docComment
    def runtimeHex : String := $hexLit)
  let d2 ← `($(mkDoc " The same bytes, as numbers: what the statement binds. "):docComment
    def runtimeBytes : List Nat := [$elems,*])
  return #[d1, d2]

/-- `def code`: the fresh export's bytes. -/
def exportCodeDecl (export_ : String) (doc : String) : CommandElabM Command := do
  let m := mkIdent (nameOf (export_ ++ ".bytecode.map"))
  `($(mkDoc doc):docComment def code : ByteArray := ⟨($m UInt8.ofNat).toArray⟩)

/-- `code.data.toList.map (·.toNat) = runtimeBytes`. -/
def Run.binding (r : Run) : CommandElabM T := do
  let m := mkIdent (nameOf s!"_root_.{r.ns}.code.data.toList.map")
  let rb := r.nsId "runtimeBytes"
  return ⟨← `($m (·.toNat) = $rb.stx),
    s!"_root_.{r.ns}.code.data.toList.map (·.toNat) = _root_.{r.ns}.runtimeBytes"⟩

def Run.boundDecl (r : Run) : CommandElabM Command := do
  let b ← r.binding
  `(
    theorem bound : $b.stx := @of_decide_eq_true _ (instDecidableEqList _ _) (by decide +kernel))

def statementDecl (body : T) (doc : String := " **The published statement.** ") : CommandElabM Command :=
  `($(mkDoc doc):docComment def Statement : Prop := $body.stx)

end Certify.Statement
