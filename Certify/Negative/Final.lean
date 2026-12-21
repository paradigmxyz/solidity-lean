import Lean
import Certify.Class

/-! # The published theorem's checks that `final_neg.sh`'s hostile proof modules target

`final_neg.sh` wrote proof modules that try to publish a theorem without proving the statement:
a proof that is `sorryAx`, a non-vacuity witness that is `sorryAx`, declarations under the
statement's namespace that stand in for the names it uses, an alias that makes the statement's
name mean another proposition, a macro that rewrites the final theorem to state `True`, and a
theorem added with the kernel check switched off. `check` is what refuses each, read from the
environment: the final theorem's type is the statement constant itself; only the statement's and
the final theorem's modules declare names under the statement's namespace; the closure's axioms
are `propext`, `Classical.choice` and `Quot.sound`; and the proof module's declarations
check again in the kernel. `certify check-final` runs `check` on the built modules (the proof
module's declarations replayed on its imports), and the tests (`Certify/Tests/Negative/Final.lean`,
`Certify/Tests/Negative/FinalReplay.lean`) build each attack's environment and require its refusal
class.

The replay starts from a base holding only what the proof module imports and adds every one of its
declarations under its own name, in dependency order: a definition, theorem, opaque or axiom as
itself, an inductive type as its mutual block (whose constructors and recursors the kernel makes
again and must make as the module has them). A declaration the base already holds is refused: the
kernel would check it against itself, or against an unchecked original it still refers to. -/

namespace Certify.Negative.Final

open Lean

/-- Why the published theorem is refused. -/
inductive Refusal where
  /-- The final theorem's type is not the statement constant (an alias, a rewritten command). -/
  | notTheStatement (type : String)
  /-- No such final theorem or statement definition. -/
  | missing (name : Name)
  /-- A module other than the statement's and the final theorem's declares under its namespace. -/
  | foreignName (name : Name)
  /-- Axioms outside the allowed three (`sorryAx`). -/
  | axioms (bad : Array Name)
  /-- A declaration of the proof module does not check in the kernel. -/
  | kernel (name : Name) (message : String)
  /-- A declaration of the proof module is already in the replay's base, which must hold only the
  proof module's imports. -/
  | alreadyPresent (name : Name)
  /-- A declaration of the proof module the replay cannot add again: a kind no kernel declaration
  adds, or a constructor or recursor its inductive type's block does not give as the module has it. -/
  | notReplayable (name : Name) (why : String)
  /-- The kernel stopped at one of its resource limits (deep recursion, its deterministic timeout, its
  memory limit, an interrupt) checking a declaration of the proof module again, with the class of
  that limit: what stopped it says nothing of the declaration, so it is no refusal of it. -/
  | resource (name : Name) (cls : Class) (message : String)
  deriving Repr, BEq, Inhabited

/-- The class a refusal reports (`Certify.Class`). -/
def Refusal.cls : Refusal → Class
  | .notTheStatement _ | .missing _ | .foreignName _ => .checkerRefused
  | .axioms _ => .axiomAudit
  | .kernel .. | .alreadyPresent _ | .notReplayable .. => .kernelReplay
  | .resource _ c _ => c

/-- What a refusal says. -/
def Refusal.describe : Refusal → String
  | .notTheStatement ty => s!"the final theorem's type is not the statement constant: {ty}"
  | .missing n => s!"{n} is missing"
  | .foreignName n => s!"{n} is declared under the statement's namespace by a module other than the statement's and the final theorem's"
  | .axioms bad => s!"axioms outside propext, Classical.choice and Quot.sound: {bad.toList}"
  | .kernel n msg => s!"the kernel refuses {n} again: {msg}"
  | .alreadyPresent n => s!"{n} is already in the replay's base environment, which must hold only the proof module's imports"
  | .notReplayable n why => s!"{n} cannot be replayed: {why}"
  | .resource n c msg => s!"the kernel stopped at a resource limit ({c.name}) checking {n} again, which says nothing of it: {msg}"

/-- What to check. -/
structure Target where
  final : Name
  statement : Name
  /-- Whether a constant under the statement's namespace was declared by the statement's or the
  final theorem's module (for built modules: its module index is one of those two). -/
  owned : Name → Bool
  /-- The proof module's declarations, to check again in the kernel (in any order: the replay
  adds them in dependency order). -/
  replay : Array Name := #[]

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The kernel declaration of the mutual block of inductive types `all`, as `env` has them. -/
def inductDeclOf? (env : Environment) (all : List Name) : Option Declaration := do
  let vs ← all.mapM fun n => match env.find? n with
    | some (.inductInfo v) => some v
    | _ => none
  let v ← vs.head?
  let types ← vs.mapM fun v => do
    let ctors ← v.ctors.mapM fun c => match env.find? c with
      | some (.ctorInfo cv) => some ({ name := c, type := cv.type } : Constructor)
      | _ => none
    pure ({ name := v.name, type := v.type, ctors } : InductiveType)
  pure (.inductDecl v.levelParams v.numParams types v.isUnsafe)

/-- One step of the replay: the declaration that adds a constant again, the name of its block (the
first of a mutual block), and the constants its types and values use. -/
structure ReplayUnit where
  key : Name
  decl : Declaration
  uses : Array Name
  deriving Inhabited

/-- The step that adds `ci` again: itself for a definition, theorem, opaque or axiom (an unsafe or
partial definition with the mutual block it was declared in); its inductive type's block for an
inductive type, a constructor or a recursor. -/
def unitOf (env : Environment) (ci : ConstantInfo) : Except Refusal ReplayUnit := do
  let used (es : List Expr) : Array Name := es.foldl (fun acc e => acc ++ e.getUsedConstants) #[]
  let block (all : List Name) : Except Refusal ReplayUnit := do
    let some d := inductDeclOf? env all
      | throw (.notReplayable ci.name s!"its inductive block {all} is not in the environment")
    let es := all.foldl (init := []) fun acc n => match env.find? n with
      | some (.inductInfo v) => acc ++ v.type :: v.ctors.filterMap fun c => (env.find? c).map (·.type)
      | _ => acc
    return { key := all.headD ci.name, decl := d, uses := used es }
  match ci with
  | .defnInfo v =>
    if v.safety != .safe && v.all.length > 1 then
      let vs := v.all.filterMap fun n => match env.find? n with
        | some (.defnInfo w) => some w
        | _ => none
      unless vs.length == v.all.length do
        throw (.notReplayable ci.name s!"its mutual block {v.all} is not all definitions")
      return { key := v.all.headD v.name, decl := .mutualDefnDecl vs,
               uses := used (vs.foldl (fun acc w => acc ++ [w.type, w.value]) []) }
    return { key := v.name, decl := .defnDecl v, uses := used [v.type, v.value] }
  | .thmInfo v => return { key := v.name, decl := .thmDecl v, uses := used [v.type, v.value] }
  | .opaqueInfo v => return { key := v.name, decl := .opaqueDecl v, uses := used [v.type, v.value] }
  | .axiomInfo v => return { key := v.name, decl := .axiomDecl v, uses := used [v.type] }
  | .inductInfo v => block v.all
  | .ctorInfo v => match env.find? v.induct with
    | some (.inductInfo iv) => block iv.all
    | _ => throw (.notReplayable ci.name s!"its inductive type {v.induct} is not in the environment")
  | .recInfo v => block v.all
  | .quotInfo _ => throw (.notReplayable ci.name "a quotient primitive has no declaration")

/-- The steps that add `names` again, each once, every step after the steps of the names it uses. -/
def replayUnits (env : Environment) (names : Array Name) : Except Refusal (Array (ReplayUnit × Array Name)) := do
  let mut units : Array ReplayUnit := #[]
  let mut index : Std.HashMap Name Nat := {}
  let mut members : Array (Array Name) := #[]
  let mut keyOf : Std.HashMap Name Nat := {}
  for n in names do
    let some ci := env.find? n | throw (.missing n)
    let u ← unitOf env ci
    let i ← match index[u.key]? with
      | some i => pure i
      | none =>
        index := index.insert u.key units.size
        units := units.push u
        members := members.push #[]
        pure (units.size - 1)
    members := members.modify i (·.push n)
    keyOf := keyOf.insert n i
  -- Depth first, by an explicit stack: a step is emitted once every step it uses is.
  let mut state : Array Nat := Array.replicate units.size 0
  let mut order : Array Nat := #[]
  for root in [0:units.size] do
    if state[root]! != 0 then continue
    let mut stack : Array (Nat × Bool) := #[(root, false)]
    while !stack.isEmpty do
      let (i, done) := stack.back!
      stack := stack.pop
      if done then
        if state[i]! != 2 then
          state := state.set! i 2
          order := order.push i
        continue
      if state[i]! != 0 then continue
      state := state.set! i 1
      stack := stack.push (i, true)
      for c in units[i]!.uses do
        if let some j := keyOf[c]? then
          if j != i && state[j]! == 0 then stack := stack.push (j, false)
  return order.map fun i => (units[i]!, members[i]!)

/-- The class of a kernel error that is one of the kernel's resource limits, not a verdict on the
declaration: none for every other error. -/
def kernelResource? : Kernel.Exception → Option Class
  | .deepRecursion => some .recursionDepth
  | .deterministicTimeout => some .timeout
  | .excessiveMemory => some .memory
  | .interrupted => some .infrastructure
  | _ => none

/-- Adds `names` (declarations of `env`) again on `base`, in dependency order, each under its own
name: none may be in `base` already, each step must check in the kernel, and the constructors and
recursors an inductive block's step makes must be the ones `env` has. -/
def replayOn (env : Environment) (base : Kernel.Environment) (names : Array Name) :
    CoreM (Except Refusal Unit) := do
  let units ← match replayUnits env names with
    | .ok us => pure us
    | .error r => return .error r
  let mut kenv := base
  for (u, ns) in units do
    for n in ns do
      if (kenv.find? n).isSome then return .error (.alreadyPresent n)
    match kenv.addDecl {} u.decl with
    | .ok k => kenv := k
    | .error e =>
      let n := ns[0]?.getD u.key
      let msg ← (e.toMessageData {}).toString
      return .error <| match kernelResource? e with
        | some c => .resource n c msg
        | none => .kernel n msg
    for n in ns do
      let some ci := env.find? n | return .error (.missing n)
      let some ki := kenv.find? n
        | return .error (.notReplayable n "the kernel does not declare it when its block is added")
      let same : Bool := match ci, ki with
        | .recInfo a, .recInfo b => a.type == b.type && a.rules.map (·.rhs) == b.rules.map (·.rhs)
        | a, b => a.type == b.type && a.value? == b.value?
      unless same do
        return .error (.notReplayable n "the kernel declares it differently when its block is added")
  return .ok ()

/-- `check` without the replay: the final theorem's type, the names under the statement's
namespace and the final theorem's axioms, in `env`. -/
def checkNames (env : Environment) (t : Target) : CoreM (Except Refusal Unit) := do
  let some (.thmInfo fin) := env.find? t.final | return .error (.missing t.final)
  let some (.defnInfo _) := env.find? t.statement | return .error (.missing t.statement)
  unless fin.type.consumeMData == mkConst t.statement do
    return .error (.notTheStatement (toString fin.type))
  let ns := t.statement.getPrefix
  let foreign := env.constants.fold (init := none) fun acc n _ =>
    if acc.isNone && ns.isPrefixOf n && !t.owned n then some n else acc
  if let some n := foreign then return .error (.foreignName n)
  let axs ← withEnv env (collectAxioms t.final)
  let bad := axs.filter (!allowedAxioms.contains ·)
  unless bad.isEmpty do return .error (.axioms bad)
  return .ok ()

/-- Checks `t` in `env`; `base` is the kernel environment the proof module's declarations are
checked again on, which must hold only what the proof module imports (`replayOn`). -/
def check (env : Environment) (base : Kernel.Environment) (t : Target) : CoreM (Except Refusal Unit) := do
  match ← checkNames env t with
  | .error r => return .error r
  | .ok () => replayOn env base t.replay

/-- Whether `a` and `b`, two declarations of one name, are the same declaration: of one kind, with
the same universe parameters, type, value (a theorem's proof too) and block. -/
def sameDecl (a b : ConstantInfo) : Bool :=
  let kind : ConstantInfo → Nat
    | .axiomInfo _ => 0 | .defnInfo _ => 1 | .thmInfo _ => 2 | .opaqueInfo _ => 3
    | .quotInfo _ => 4 | .inductInfo _ => 5 | .ctorInfo _ => 6 | .recInfo _ => 7
  kind a == kind b && a.levelParams == b.levelParams && a.type == b.type &&
    a.value? (allowOpaque := true) == b.value? (allowOpaque := true) && a.isUnsafe == b.isUnsafe &&
    a.all == b.all

/-- The modules of `env` that module `i` reaches through its imports, `i` among them. -/
def closureOf (env : Environment) (i : Nat) : Std.HashSet Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut stack := #[i]
  while !stack.isEmpty do
    let j := stack.back!
    stack := stack.pop
    if seen.contains j then continue
    seen := seen.insert j
    for imp in (env.header.moduleData[j]?.map (·.imports)).getD #[] do
      if let some k := env.getModuleIdx? imp.module then
        unless seen.contains k.toNat do stack := stack.push k.toNat
  return seen

/-- The modules of `env` in the order `importEnv #[root]` imports them: depth first from `root`, each
after the modules it imports, in the order its header lists them (`importModulesCore`, which under a
root outside the module system visits every import, adds a module once, after its imports). -/
def importOrder (env : Environment) (root : Nat) : Array Nat := Id.run do
  let imports : Array (Array Nat) := env.header.moduleData.map fun d =>
    d.imports.filterMap fun imp => (env.getModuleIdx? imp.module).map (·.toNat)
  let mut seen : Std.HashSet Nat := {}
  let mut order : Array Nat := #[]
  -- Each frame: a module and the position of the next of its imports to visit.
  let mut stack : Array (Nat × Nat) := #[(root, 0)]
  seen := seen.insert root
  while !stack.isEmpty do
    let (j, k) := stack.back!
    let is := imports[j]?.getD #[]
    if h : k < is.size then
      stack := stack.set! (stack.size - 1) (j, k + 1)
      let c := is[k]
      unless seen.contains c do
        seen := seen.insert c
        stack := stack.push (c, 0)
    else
      stack := stack.pop
      order := order.push j
  return order

/-- The declaration an import resolves a name to from its declarations `ds`, in import order: each
replaces the one before unless it is an axiom and that one a theorem (`finalizeImport`, which takes
a later declaration that subsumes the earlier: of a theorem, another theorem of the same type, or
the axiom a theorem is exported as). -/
def resolved? (ds : Array ConstantInfo) : Option ConstantInfo :=
  ds.foldl (init := none) fun
    | none, d => some d
    | some prev, d => if d.isAxiom && prev.isTheorem then some prev else some d

/-- The constants `ci` names: in its type and value (a theorem's proof too), and the other members
of its block (an inductive type's constructors, a recursor's rules). -/
def usesOf (ci : ConstantInfo) : Array Name :=
  let es := ci.type :: (ci.value? (allowOpaque := true)).toList ++ match ci with
    | .recInfo v => v.rules.map (·.rhs)
    | _ => []
  let ns := es.foldl (fun acc e => acc ++ e.getUsedConstants) #[]
  match ci with
  | .inductInfo v => ns ++ v.all.toArray ++ v.ctors.toArray
  | .ctorInfo v => ns.push v.induct
  | .recInfo v => ns ++ v.all.toArray
  | _ => ns ++ ci.all.toArray

/-- The replay's binding to the final environment. `env` is the final module `finalIdx`'s closure, the
replay's base (`base`) the closure of the imports of the proof module `pIdx`, both from one import
state (`Certify.Audit.withReplayEnvs`): `env` holds the base's modules first, then the rest in the
order the final module's own import (`importEnv #[finalMod]`) adds them. An import lets several modules
declare a theorem of one type and resolves its name to the declaration of the module imported last,
so the two orders agree on every name the proof module or a module after the base declares, and the
replay reads the proof module's declarations in `env` as the final environment resolves them (one
the base declares too is refused, `alreadyPresent`). The base resolves a name to another declaration
than the final environment where the final module's import order (`importOrder`, `resolved?`) puts a
module after the base's declaring ones (Std proving again a theorem Init realized, `Nat.repeat.eq_def`)
or orders the base's own modules otherwise. The refusal, if a declaration the replay checks reaches
such a name, through the types and values (proofs too) of what it uses as the replay resolves them:
then the kernel checks the final environment's declarations of the proof module on the final
environment's declarations of everything they use. -/
def bindingRefusal? (env base : Environment) (finalIdx pIdx : Nat) : Option Refusal := Id.run do
  let data := env.header.moduleData
  -- The names a module declares after an earlier module did: an import keeps the first module's index.
  let mut again : NameSet := {}
  let mut i := 0
  for d in data do
    for n in d.constNames do
      if (env.getModuleIdxFor? n).map (·.toNat) != some i then again := again.insert n
    i := i + 1
  if again.isEmpty then return none
  let baseMods := (closureOf env pIdx).erase pIdx
  -- Their declarations in the final module's import order, and whether a module of the base declares
  -- one of them.
  let mut decls : Std.HashMap Name (Array (Name × ConstantInfo) × Bool) := {}
  for j in importOrder env finalIdx do
    let some d := data[j]? | continue
    for n in d.constNames, ci in d.constants do
      unless again.contains n do continue
      let (ds, inBase) := decls.getD n (#[], false)
      decls := decls.insert n (ds.push (env.header.moduleNames[j]?.getD .anonymous, ci), inBase || baseMods.contains j)
  -- The names the base resolves to another declaration than the final environment.
  let mut unbound : Std.HashMap Name (List Name) := {}
  for (n, ds, inBase) in decls.toList do
    unless inBase do continue
    let some fin := resolved? (ds.map (·.2)) | continue
    unless (base.find? n).any (sameDecl · fin) do unbound := unbound.insert n (ds.toList.map (·.1))
  if unbound.isEmpty then return none
  -- What the proof module's declarations reach, as the replay resolves it: the proof module's
  -- names in `env`, every other name in the base.
  let ownNames := (data[pIdx]?.map (·.constNames)).getD #[]
  let own : NameSet := ownNames.foldl (·.insert ·) {}
  let mut seen : NameSet := {}
  let mut stack : Array Name := ownNames
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some mods := unbound[n]? then
      return some (.notReplayable n s!"the replay's base resolves it to another declaration than the final environment, in the order the final module imports the modules {mods} that declare it")
    let some ci := if own.contains n then env.find? n else base.find? n | continue
    for c in usesOf ci do
      unless seen.contains c do stack := stack.push c
  return none

end Certify.Negative.Final
