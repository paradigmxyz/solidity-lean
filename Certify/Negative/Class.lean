import Lean
import Certify.Class

/-! # Classes of a negative run's failures

The classes are `Certify.Class` (Certify/Class.lean), the `class` every part's `lean_report`
gives a failure. This file reads the failures `certify negative-worker` reports for a module it
elaborated: where each error is, the declaration of the command it belongs to, its runtime tag;
its class is `Class.ofPart`'s, with the tool the module's own report names when a part ran in it,
else the role its name gives (`toolOfModule`).

It also says where a failure counts: a mutant's `Obligation`, the module of the run (and the
theorem in it) that must refuse the mutant, or check for a control. -/

namespace Certify.Negative

/-- One error as the worker reports it: where, in which declaration's command, its runtime tag. -/
structure Failure where
  line : Nat
  column : Nat
  text : String
  /-- The declaration of the command the error belongs to (empty outside a declaration). -/
  decl : String := ""
  /-- The module the command is in. -/
  module : String := ""
  /-- The message's tag (`runtime.maxHeartbeats`, ...), or empty. -/
  tag : String := ""
  deriving Lean.ToJson, Lean.FromJson, Inhabited, Repr

/-- The class of one error. -/
def Failure.cls (f : Failure) : Class :=
  Class.ofPart { module := f.module, decl := f.decl, text := f.text, tag := f.tag,
                 kind := if f.tag == "worker" then "worker" else (refusalKind? f.text).getD "" }

/-- The classes of a run's errors, first error first, each once. -/
def classes (fs : Array Failure) : Array Class :=
  fs.foldl (init := #[]) fun acc f => if acc.contains f.cls then acc else acc.push f.cls

/-- What must refuse a mutant (or check, for a control): a module of the run, named relative to
the run's module root (`Proofs.Runs.<last>` is `<name>.Proofs.Runs.Evm5` in a run whose final EVM
IR is `Evm5`), and the theorems in it whose failure counts, each a last component (`walk_eq`) that
the run names in full in the namespace its part declares the module's theorems in (`Target`);
an empty list obliges the module itself (a pattern control, a check that names no theorem). A
control that must check lists the theorems it checks, one of which it must show checked: a module
that checks no theorem it names shows nothing. A stage's
mutants list both forms of the stage's proof: its run equation `<stage>_run` (the straight-line
route) and its cut-point simulation `<stage>_certified` (the cut-point route), so a refusal counts
only at the stage's own proof, never at another declaration of the module. Like a mutant's id, the
module and the theorems may hold the placeholders `obligationPlaceholders`: `<last>` the final EVM
IR, `<mir>` a lowered MIR stage after the first, `<last-mir>` the last lowered MIR stage, `<evmN>`
an EVM IR stage. In the module a
placeholder stands for the stage's file stem (`Proofs.Runs.Evm5`), in a theorem for its definition
(`evm5_run`, as `#certify run_evm5` names it). -/
structure Obligation where
  module : String
  theorems : Array String
  deriving Lean.ToJson, Lean.FromJson, BEq, Repr, Inhabited

/-- The placeholders an obligation's module and theorems may hold. -/
def obligationPlaceholders : List String := ["<last>", "<mir>", "<last-mir>", "<evmN>"]

/-- The placeholders `s` holds (each `<...>`), in order. -/
def placeholders (s : String) : List String :=
  ((s.splitOn "<").drop 1).map fun p => "<" ++ (p.splitOn ">").head! ++ ">"

/-- Refuses an obligation with an empty module, an empty theorem, one listed twice or one that is
not a last component (a theorem is named relative to its module's namespace, which the run fixes:
`Target`), or a placeholder outside `obligationPlaceholders`. -/
def Obligation.validate (o : Obligation) : Except String Unit := do
  if o.module.isEmpty then throw "the obligation names no module"
  if o.theorems.contains "" then throw "the obligation lists an empty theorem"
  if let some t := o.theorems.find? (·.contains '.') then
    throw s!"the obligation's theorem {t.quote} is not a last component: the run's namespace of its module names it in full"
  for h : k in [0:o.theorems.size] do
    if (o.theorems.extract 0 k).contains o.theorems[k] then
      throw s!"the obligation lists {o.theorems[k].quote} twice"
  for s in #[o.module] ++ o.theorems do
    for p in placeholders s do
      unless obligationPlaceholders.contains p do
        throw s!"the obligation {s.quote} holds {p}, not one of {obligationPlaceholders}"

/-- What a case's obligation names in its run, each in full: the module that must refuse the mutant
(or check, for a control), and the declarations in it whose failure counts there (one of which a
control must show checked). A declaration is named apart from its module, since a part declares
in a namespace of its own, not the module's (`#certify run_evm5` in `<name>.Proofs.Runs.Evm5`
declares `SolarTV.Milestone.<Name>.evm5_run`), and a failure counts only at exactly one of these
names: never at another declaration of the same last component, in another namespace. No
declarations: the module itself (a pattern control, a check that names no theorem). -/
structure Target where
  module : Lean.Name
  declarations : Array Lean.Name
  deriving Lean.ToJson, Lean.FromJson, BEq, Repr, Inhabited

/-- A module or declaration name as a report or the worker writes it (`Name.toString`, which
escapes a component that is not an identifier with «»), read back exactly; `none` for text that
is no name. -/
def nameOf? (s : String) : Option Lean.Name :=
  if s.isEmpty then none else Lean.Syntax.decodeNameLit ("`" ++ s)

end Certify.Negative
