import Certify.Audit.Common

/-! # `certify axioms`: the module-wide guard on generated modules

```
certify axioms ROOT MODULE...
```

Imports the built MODULEs (each under ROOT) with nothing but Lean loaded and refuses unless every
declaration of every module under ROOT they reach, used or not, depends only on propext,
Classical.choice and Quot.sound, and none is an axiom declaration, unsafe, or has its code replaced
by `@[extern]` or `@[implemented_by]`. It reads the compiled environment, not the source text:
`sorry` and `admit` leave `sorryAx`, `native_decide` and `bv_decide` leave `Lean.ofReduceBool`,
and a declared axiom is itself, so each is refused wherever it is, an unused lemma included. A
declaration added with the kernel check switched off is not visible here; the kernel replay
(`certify replay`) refuses it. -/

namespace Certify.Audit.Axioms

open Lean

def run (args : List String) : IO UInt32 := do
  let cmd := "axioms"
  let (o, pos) ← match parseArgs [("--report", 1)] args with
    | .ok r => pure r
    | .error e => return ← usage cmd s!"{e}; usage: ROOT MODULE... [--report FILE]"
  let report? := optVal o "--report"
  let root :: mods@(_ :: _) := pos.toList | usage cmd "ROOT MODULE... [--report FILE]"
  let root := root.toName
  let names := mods.map String.toName
  if let some m := names.find? (·.getRoot != root) then
    return ← usage cmd s!"{m} is not a module under {root}"
  let env ← importEnv names.toArray
  let (nmods, decls, bad) := guardModules env (·.getRoot == root) true
  -- The lean_report (tool axioms): each offending declaration failed, with why; the counts as a probe.
  if let some path := report? then
    writeReport path {
      module := root.toString, tool := "axioms"
      theorems := bad.map fun o => {
        name := o.decl.toString, status := .failed, axioms := (o.axioms.map toString).toArray
        why := some o.describe, failureClass := some "axioms" }
      probes := [("module_axioms", Json.mkObj [("root", root.toString), ("modules", nmods),
        ("declarations", decls), ("requested", toJson mods)])] }
  let base : Array (String × JVal) := #[("root", .str root.toString), ("modules", .ofNat nmods),
    ("declarations", .ofNat decls)]
  if nmods == 0 then
    return ← refuse cmd s!"no module of {root} in the environment" base
  unless bad.isEmpty do
    return ← refuse cmd s!"{bad.size} declaration(s) of {root} depend on axioms beyond propext, Classical.choice and Quot.sound or are not checked by the kernel: {"; ".intercalate (bad.toList.take 20 |>.map (·.describe))}"
      (base.push ("offenders", .arr (bad.extract 0 50 |>.map (·.toJson))))
  emit 0 (#[("ok", .bool true), ("command", .str cmd)] ++ base ++ #[
    ("message", .str s!"{decls} declarations in {nmods} modules of {root}: within propext, Classical.choice and Quot.sound")])

end Certify.Audit.Axioms
