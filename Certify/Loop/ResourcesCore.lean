import Lean
import Verify.Gas.FixedFuel.Gas
import Certify.Schema.Document
import Certify.Loop.Record
import Certify.Loop.Budget

/-!
# Loop route data: the fixed-fuel obligation and call shapes

The inputs the loop route's resource and composition commands share (`certify_loop_resources`,
`certify_loop_valid`, `certify_loop_join`, ...): the legacy fixed-fuel obligation, the call shape
and the term builders of the valid calls.
Every value here is untrusted: the commands state theorems about it that the kernel checks.

Refusals are structured: `refuseRecord step reason` throws an error whose message is the compact JSON
record `{"ok":false,"step":step,"reason":reason}`.
-/

namespace Certify.Loop

open Lean Elab Command

/-- The compact JSON refusal record. -/
def refusalText (step reason : String) : String :=
  (StepRefusal.json step reason).compress

/-- Refuses with a structured record. -/
def refuseRecord {m : Type → Type} {α : Type} [Monad m] [MonadError m] (step reason : String) : m α :=
  throwError (refusalText step reason)

/-- Reads a JSON input: the text itself when it starts with `{`, else the file at that path. -/
def readJsonInput (s : String) : IO Json := do
  let t ← if (s.toList.dropWhile Char.isWhitespace).head? == some '{' then pure s else IO.FS.readFile s
  match Certify.Schema.parseDocument t with
  | .ok j => pure j
  | .error e => throw (IO.userError s!"input is not JSON: {e}")

/-! ## fixed_fuel's obligation -/

/-- What fixed_fuel's obligation says of the loop. -/
structure LoopOf where
  limit : String
  deriving FromJson, Repr, Inhabited

/-- fixed_fuel's obligation (its JSON record, as the driver records it). -/
structure Obligation where
  header : Nat
  B : Nat
  X : Nat
  E : Nat
  M : Nat
  G : Nat
  bmax : Nat
  per_iteration_gas : Nat
  exit_gas : Nat
  verdict : String
  loop : LoopOf
  deriving FromJson, Repr, Inhabited

/-- The keys of a document's envelope that fixed_fuel's legacy record never has (it has a `kind`,
`legacyKind`). -/
def envelopeMarkers : List String := ["schema", "version", "body"]

/-- The `kind` fixed_fuel's legacy record writes. -/
def legacyKind : String := "fixed-fuel"

/-- Whether an input is fixed_fuel's legacy obligation by its explicit form: an object without any
of the envelope's markers (with any value, `null` included), whose `kind`, if it has one, is
`legacyKind`. Anything else is a document, read strictly: a malformed or partial envelope is
refused as one, never read as a legacy record. -/
def isLegacyForm (j : Json) : Bool :=
  match (fromJson? j : Except String (Std.TreeMap String Json compare)) with
  | .ok m => m.toList.all fun (k, v) =>
      !envelopeMarkers.contains k && (k != "kind" || v == Json.str legacyKind)
  | .error _ => false

/-- fixed_fuel's legacy obligation, from an input of the legacy record's form (`isLegacyForm`). -/
def Obligation.ofLegacy (j : Json) : Except String Obligation := do
  unless isLegacyForm j do
    .error "not a legacy obligation record: it has a document envelope's fields"
  fromJson? j

/-- `Verify.Gas.FixedFuel.verdictOf` on the obligation's numbers, evaluated. -/
def Obligation.verdict' (ob : Obligation) : Verify.Gas.FixedFuel.Verdict :=
  Verify.Gas.FixedFuel.verdictOf (some ob.M) ob.per_iteration_gas ob.exit_gas

/-- fixed_fuel's verdict, from `verdictOf`: `.ok G` when bounded, else `.error reason` with the
reason fixed_fuel.py records (`resource: out of gas: ...`). The obligation's own `G` and `verdict`
must agree with `verdictOf`, else the input is refused. -/
def Obligation.check (ob : Obligation) : Except String Nat :=
  match ob.verdict' with
  | .bounded G =>
    if G != ob.G || ob.verdict != "bounded" then
      .error s!"input: the obligation's G {ob.G} and verdict {ob.verdict} differ from verdictOf's bounded {G}"
    else .ok G
  | .outOfGas G =>
    if G != ob.G || ob.verdict != "out-of-gas" then
      .error s!"input: the obligation's G {ob.G} and verdict {ob.verdict} differ from verdictOf's out of gas {G}"
    else
      .error s!"resource: out of gas: the fixed bound {G} is at least 2^64 ({ob.M} iterations, {ob.loop.limit} limit, of at most {ob.B} blocks)"
  | .unsupported => .error "loop: no fixed-fuel bound"

/-! ## The valid calls -/

/-- The loop's limit: argument `index` of the call (the only kind the commands state). -/
structure Limit where
  kind : String := "arg"
  index : Nat := 0
  deriving FromJson, Repr, Inhabited

/-- The loop function's call shape. -/
structure CallShape where
  sel : Nat
  nargs : Nat
  limit : Limit := {}
  deriving FromJson, Repr, Inhabited

section
set_option hygiene false

/-- `a<i>`. -/
def argId (i : Nat) : Ident := mkIdent (Name.mkSimple s!"a{i}")

/-- The body of the valid calls with iteration bound `K` (loop_resources' and loop_final's `Valid`):
`∃ σ a0 .., a0 < 2 ^ 256 ∧ .. ∧ a<l> ≤ K ∧ call = { calldata := Abi.calldata sel [a0, ..], callvalue := 0, storage := σ }`. -/
def validBody (c : CallShape) : MacroM Term := do
  let args := (List.range c.nargs).map argId
  let sel := Syntax.mkNumLit (toString c.sel)
  let argsArr : Array Term := args.toArray.map fun a => ⟨a.raw⟩
  let eqn ← `(call = { calldata := Abi.calldata $sel [$argsArr,*], callvalue := 0, storage := σ })
  let lim ← `($(argId c.limit.index) ≤ K)
  let mut conj : List Term := []
  for a in args do conj := conj ++ [← `($a < 2 ^ 256)]
  conj := conj ++ [lim]
  let body ← conj.foldrM (fun c acc => `($c ∧ $acc)) eqn
  let body ← args.foldrM (fun a acc => `(∃ $a:ident, $acc)) body
  `(∃ σ, $body)

/-- The inhabitant `⟨_, [], 0, .., by decide, .., Nat.zero_le K, rfl⟩`. -/
def inhabitedTerm (c : CallShape) : MacroM Term := do
  let mut xs : Array Term := #[← `(_), ← `([])]
  for _ in [0:c.nargs] do xs := xs.push (Syntax.mkNumLit "0")
  for _ in [0:c.nargs] do xs := xs.push (← `(by decide))
  xs := xs.push (← `(Nat.zero_le K))
  xs := xs.push (← `(rfl))
  `(⟨$xs,*⟩)

end

/-- A name from a dotted string. -/
def nameOf (s : String) : Name := s.toName

/-- An identifier from a dotted string. -/
def identOf (s : String) : Ident := mkIdent (nameOf s)

/-- The error messages logged after the first `n` messages. -/
def errorsSince (n : Nat) : CommandElabM (List String) := do
  let msgs := (← get).messages.toList.drop n
  (msgs.filter (·.severity == .error)).mapM fun m => m.data.toString

/-- Elaborates one declaration, refusing at `step` with the declaration's name and its first error
when it does not check. The declaration is elaborated synchronously (`Elab.async false`), so its
proof's errors are in the message log when the command looks. -/
def elabDecl (step decl : String) (stx : Syntax) : CommandElabM Unit := do
  let n := (← get).messages.toList.length
  if decl == "section" || decl == "set_option" || decl == "end" then elabCommand stx
  else elabCommand (← `(command| set_option Elab.async false in $(⟨stx⟩)))
  match ← errorsSince n with
  | [] => pure ()
  | e :: _ => refuseRecord step s!"{decl}: {(e.splitOn "\n").headD e}"

/-- Refuses unless every axiom the constant depends on is one of Lean's three. -/
def checkAxioms (step : String) (c : Name) : CommandElabM Unit := do
  let axs ← liftCoreM (Lean.collectAxioms c)
  let bad := axs.filter (fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a))
  unless bad.isEmpty do
    refuseRecord step s!"{c} depends on axioms outside propext, Classical.choice, Quot.sound: {bad.toList}"

/-- Reads the JSON input of a command: a string literal (the JSON itself, or a path) or a constant
of type `Lean.Json` or `String`, evaluated in the interpreter. -/
def jsonOfSource (src : Syntax) : CommandElabM Json := do
  if let some s := src.isStrLit? then
    return ← readJsonInput s
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
  let ty : Option Expr := (← getEnv).find? c |>.map (·.type)
  let env ← getEnv
  let opts ← getOptions
  match ty with
  | some (Expr.const n _) =>
    if n == ``Lean.Json then
      match unsafe env.evalConst Json opts c with
      | .ok v => pure v
      | .error e => throwError e
    else if n == ``String then
      match unsafe env.evalConst String opts c with
      | .ok s => readJsonInput s
      | .error e => throwError e
    else throwError "the input constant must be a Lean.Json or a String"
  | _ => throwError "the input constant must be a Lean.Json or a String"

/-- Decodes a command's input. -/
def decode {α : Type} [FromJson α] (step : String) (j : Json) : CommandElabM α :=
  match fromJson? j with
  | .ok a => pure a
  | .error e => refuseRecord step s!"input: {e}"

end Certify.Loop
