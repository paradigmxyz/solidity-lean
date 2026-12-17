import Certify.Data.CallerRoute

/-!
# The non-vacuity witness of a certified run

The certified tier's published statement is non-vacuous only with a call the spec requires to
succeed. Which call, decided as generic.py decided it (`spec_witness`, then `synth_witness` with
its probe's runs, tools/certify/succeeds_witness.py):

1. a function with succeeds-if conditions (`@custom:succeeds-if`), mutating ones first: the
   statement is the export's, and the Shape part's `nonvacuous` theorem calls it on zero words,
   else on words 1 (`Certify.Shape.witnessWords`, which decides the words by proving the spec's
   conditions; the spec is not evaluated here);
2. otherwise, when some function has a spec (`@custom:requires` or `@custom:ensures`), the
   succeeds witness: the first function with a spec, mutating ones first, whose zero call (its
   selector on zero words, no value, from the constructor's slots written with 0) SolidCore's run
   (`Source.run`, at the erasure's fuel) succeeds. The statement's allowed statuses and
   postcondition then carry the witness clause (only the zero call, as succeeds_witness.py
   supports), and the Shape part proves that the call succeeds by the kernel's evaluation;
3. otherwise no witness: the run is refused, as generic.py refused it.

The functions are the `interface` document's, in the order of solc's ABI that generic.py read
them in (by name, then by selector), each with its mutability and the NatSpec tags of the
definition the selector dispatches to; a getter has no NatSpec of its own there (generic.py read
the tags of a function definition only).

The same decision is computed for the `shape` part and the statement (`configOfRequest`), each
from the run's built source unit (`<module>.Src.importedSourceUnit`) evaluated in the
interpreter, and recorded as the part's probe `succeeds_witness`. Nothing here is trusted: the
choice only decides which theorems the Shape module states, which the kernel checks. The
request's `succeeds_witness` can only confirm the choice (`checkRequest`): a different witness, or
one where the decision has none, is refused.
-/

namespace Certify.Data.Witness

open Lean Certify.Schema
open SolidCore.Refinement SolidCore.Solidity SolidCore.Solidity.Source

/-! ## The interface's functions -/

/-- One external function, as generic.py's `fns` held it. -/
structure Fn where
  name : String
  sig : String
  sel : Nat
  /-- Its head words (generic.py's `params`, the parameters' static words flattened). -/
  arity : Nat
  /-- Neither `view` nor `pure`. -/
  mutates : Bool
  /-- It has `@custom:requires` or `@custom:ensures`. -/
  specified : Bool
  /-- It has `@custom:succeeds-if` (or `@custom:succeeds_if`). -/
  succeeds : Bool
  deriving Repr, Inhabited, BEq

/-- Whether a function definition has one of the tags `tags`; a getter has none. -/
def tagged (f : Doc.Function) (tags : List String) : Bool :=
  f.kind == "function" && f.natspec.any (tags.contains ·.tag)

/-- An `interface` function (`Certify.Data.Doc.Function`) as a `Fn`. -/
def fnOfDoc (f : Doc.Function) : Fn :=
  { name := f.name, sig := f.signature, sel := f.selector,
    arity := f.inputs.foldl (fun n p => n + (p.words.map (·.size)).getD 1) 0,
    mutates := !(f.mutability == "view" || f.mutability == "pure"),
    specified := tagged f ["custom:ensures", "custom:requires"],
    succeeds := tagged f ["custom:succeeds-if", "custom:succeeds_if"] }

/-- The interface's functions in the order of solc's ABI (by name; one name's overloads by
selector, the order solc inserts them in). -/
def fnsOf (iface : Doc.Interface) : List Fn :=
  let lt (a b : Doc.Function) : Bool := a.name < b.name || (a.name == b.name && a.selector < b.selector)
  ((iface.functions.qsort lt).map fnOfDoc).toList

/-! ## The decision -/

/-- SolidCore's run of a zero call, as the probe printed it. -/
inductive Verdict where
  | success
  | revert
  /-- The run is undefined (out of fuel, the constructor reverts, or the interpreter fails). -/
  | none
  deriving Repr, Inhabited, BEq

def Verdict.text : Verdict → String
  | .success => "success"
  | .revert => "revert"
  | .none => "none"

/-- The decision. -/
inductive Choice where
  /-- A function with succeeds-if conditions: the statement is the export's. -/
  | succeedsIf (f : Fn)
  /-- The succeeds witness: `f`'s zero call. -/
  | zeroCall (f : Fn)
  /-- No witness, and why (the run is refused). -/
  | refused (why : String)
  deriving Repr, Inhabited, BEq

/-- The decision on the functions `fns`, with `zero f` SolidCore's run of `f`'s zero call, which
is evaluated only when no function has succeeds-if conditions, in candidate order until one
succeeds; with the verdicts it evaluated. -/
def choose (fns : List Fn) (zero : Fn → Verdict) : Choice × List (String × Verdict) := Id.run do
  if let some f := (fns.find? fun f => f.mutates && f.succeeds).orElse (fun _ => fns.find? (·.succeeds)) then
    return (.succeedsIf f, [])
  let specified := fns.filter (·.specified)
  if specified.isEmpty then
    return (.refused ("spec: no function has @custom:succeeds-if, so the spec's allowed statuses reject " ++
      "nothing and the certified statement's non-vacuity (a revert the spec rejects) cannot hold; add " ++
      "succeeds-if conditions, or certify the compiled tier"), [])
  let cands := specified.filter (·.mutates) ++ specified.filter (!·.mutates)
  let mut seen : Array (String × Verdict) := #[]
  for f in cands do
    let v := zero f
    seen := seen.push (f.sig, v)
    if v == .success then return (.zeroCall f, seen.toList)
  let shown := ", ".intercalate (seen.toList.map fun (s, v) => s!"{s}: {v.text}")
  return (.refused ("spec: no succeeds witness: no function has @custom:succeeds-if, and no spec'd " ++
    "function's zero call (zero words, no value, the constructor's slots written with 0) succeeds in " ++
    s!"SolidCore ({shown}); the spec may be vacuous there (the witness proofs support only the zero " ++
    "call); add succeeds-if conditions, or certify the compiled tier"), seen.toList)

/-- The decision as the report's probe: `{choice, function?, selector?, arity?, why?, runs}`. -/
def choiceJson (c : Choice) (seen : List (String × Verdict)) : Json :=
  let fnFields (f : Fn) : List (String × Json) :=
    [("function", Json.str f.name), ("selector", toJson f.sel), ("arity", toJson f.arity)]
  let base : List (String × Json) := match c with
    | .succeedsIf f => [("choice", Json.str "succeeds_if")] ++ fnFields f
    | .zeroCall f => [("choice", Json.str "zero_call")] ++ fnFields f
    | .refused why => [("choice", Json.str "none"), ("why", Json.str why)]
  Json.mkObj (base ++ [("runs", Json.mkObj (seen.map fun (s, v) => (s, Json.str v.text)))])

/-- The last component of `Contract.f`. -/
def shortName (s : String) : String := (s.splitOn ".").getLast!

/-- The request's `succeeds_witness` against the decision: it may only name the decision's zero
call, so it never adds a witness or changes it. -/
def checkRequest (req : CertifyRequest) (c : Choice) : Except String Unit :=
  match req.succeedsWitness, c with
  | none, _ => .ok ()
  | some w, .zeroCall f =>
    if shortName w.function == f.name && w.selector == f.sel && w.arity == f.arity &&
        w.args.size == f.arity && w.args.all (·.val == 0) && w.value.val == 0 then .ok ()
    else .error s!"the request's succeeds_witness ({w.function}, selector {w.selector}, arity {w.arity}) is not the run's: {f.name}'s zero call (selector {f.sel}, arity {f.arity})"
  | some w, .succeedsIf f =>
    .error s!"the request names the succeeds witness {w.function}, but the run's non-vacuity witness is {f.name}, a function with succeeds-if conditions"
  | some w, .refused why => .error s!"the request names the succeeds witness {w.function}, but the run has none: {why}"

/-! ## The evaluation -/

/-- What the decision evaluates: the run's source unit and contract, its functions and the erasure's
fuel (the probe's). -/
structure Probe where
  unit : SourceUnit
  contract : String
  fns : List Fn
  fuel : Nat := 4096

/-- The storage the zero call runs from: the slots SolidCore's constructor (no arguments, no value,
from the empty state) writes, each with 0; none when it does not return. -/
def zeroStorage (fuel : Nat) (c : TypeCheck.CheckedContract) : List (Nat × Nat) :=
  match TypeCheck.CheckedContract.constructWithContext? fuel c (SolidCore.Refinement.Wide.ctxOf c)
      SolidCore.Solidity.Source.State.empty SolidCore.Refinement.selfAddress 0 [] with
  | some (SolidCore.Solidity.Source.CallResult.returned d _) => d.storage.toList.map fun kv => (kv.1, 0)
  | _ => []

/-- SolidCore's run of `f`'s zero call. -/
def runZero (fuel : Nat) (c : TypeCheck.CheckedContract) (st : List (Nat × Nat)) (f : Fn) : Verdict :=
  match SolidCore.Refinement.Source.run fuel c ⟨Abi.calldata f.sel (List.replicate f.arity 0), 0, st⟩ with
  | some o => if o.success then .success else .revert
  | none => .none

/-- The decision on a probe. -/
def choiceOf (p : Probe) : Except String (Choice × List (String × Verdict)) := do
  let c ← match TypeCheck.CheckedInput.contract p.unit p.contract with
    | .ok c => pure c
    | .error _ => throw "SolidCore does not type-check the contract"
  let st := zeroStorage p.fuel c
  return choose p.fns (runZero p.fuel c st)

/-! ## In a part -/

open Lean Elab Command

/-- The probe from the run's built source unit (`<module>.Src.importedSourceUnit`) and the
request's `interface`. -/
def probeOfPart : PartM Probe := do
  let req := (← read).req
  let some iface ← PartM.document? Doc.Interface "interface"
    | throwError "succeeds witness: the request names no interface document"
  let facts ← PartM.document? Doc.SourceFacts "source_facts"
  let unitN := req.module.toName ++ `Src ++ `importedSourceUnit
  unless (← getEnv).contains unitN do
    throwError "succeeds witness: {unitN} is not in the environment (import the run's Source)"
  let unit ← Certify.Data.CallerRoute.evalConst SourceUnit unitN
  return { unit, contract := req.contract, fns := fnsOf iface,
           fuel := Certify.Data.CallerRoute.fuelOfFacts req facts }

/-- The run's non-vacuity witness in a part, recorded as the part's probe `succeeds_witness`, after
the request's `succeeds_witness` is checked against it. A `refused` decision is returned, for the
part to refuse with its own class. -/
def choiceOfPart : PartM Choice := do
  match choiceOf (← probeOfPart) with
  | .ok (c, seen) =>
    PartM.probe "succeeds_witness" (choiceJson c seen)
    if let .error e := checkRequest (← read).req c then throwError "succeeds witness: {e}"
    return c
  | .error e => throwError "succeeds witness: {e}"

end Certify.Data.Witness
