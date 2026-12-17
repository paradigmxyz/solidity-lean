import Lean

/-!
# Declaration dump for comparing generated modules (copy of Certify/Tests/Loop/Dump.lean that imports without running initializers, so it runs under lean --run)

`lake env lean --run Certify/Tests/Loop/Dump.lean MODULE... -- PREFIX...` imports the modules and
prints one JSON line per constant whose name starts with one of the prefixes and that one of the
named modules declares: its name, kind, a structural hash of its type and of the type's full
printed form (binder names included), and for a definition the same of its value. Two builds of
the same declarations (the driver's module and a command's module) compare by diffing their
dumps. Auxiliary constants (internal names, matchers, equation lemmas) are marked `aux`. A dump
that selects nothing (no module, a module the import lacks, a prefix or a whole selection with no
declaration) prints nothing and exits 2, so it never compares equal as evidence.
-/

open Lean Meta

def kindOf : ConstantInfo → String
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"

def exprJson (pre : String) (e : Expr) : List (String × Json) :=
  [(pre ++ "_hash", toJson (hash e).toNat), (pre ++ "_str_hash", toJson (hash (toString e)).toNat)]

def main (args : List String) : IO UInt32 := do
  let (mods, rest) := args.span (· != "--")
  let prefixes := (rest.drop 1).map String.toName
  initSearchPath (← findSysroot)
  let r ← (importModules (mods.toArray.map fun m => { module := m.toName }) {} (loadExts := false)).toBaseIO
  if let .error e := r then
    IO.eprintln s!"dump: the import fails: {e}"; return 2
  let .ok env := r | return 2
  let modIdxs := mods.filterMap fun m => env.getModuleIdx? m.toName
  let mut out : Array (String × Json) := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless modIdxs.contains idx do continue
    unless prefixes.isEmpty || prefixes.any (·.isPrefixOf n) do continue
    let aux := n.isInternal || isAuxRecursor env n || isNoConfusion env n || Meta.isMatcherCore env n
    let ctx : Core.Context := { fileName := "<dump>", fileMap := default, maxHeartbeats := 0 }
    let st : Core.State := { env }
    let (fmt, _) ← (Meta.MetaM.run' (ppExpr ci.type)).toIO ctx st
    let ty := toString fmt
    let tyShort := if ty.length > 600 then (ty.take 600).toString ++ "…" else ty
    let val := match ci with
      | .defnInfo d => exprJson "value" d.value
      | _ => []
    let j := Json.mkObj ([("name", toJson n.toString), ("kind", toJson (kindOf ci)), ("aux", toJson aux),
      ("levels", toJson (ci.levelParams.map Name.toString))] ++ exprJson "type" ci.type ++ val ++
      [("type_pp", toJson tyShort)])
    out := out.push (n.toString, j)
  -- A dump of nothing compares equal to any other dump of nothing: every named module must be
  -- imported, and every prefix, and the dump as a whole, must select a declaration.
  if mods.isEmpty then
    IO.eprintln "dump: no module named"; return 2
  for m in mods do
    if (env.getModuleIdx? m.toName).isNone then
      IO.eprintln s!"dump: {m} is not a module of the import"; return 2
  if out.isEmpty then
    IO.eprintln "dump: no declaration selected"; return 2
  for p in prefixes do
    unless out.any fun (s, _) => s == p.toString || s.startsWith (p.toString ++ ".") do
      IO.eprintln s!"dump: the prefix {p} selects no declaration"; return 2
  for (_, j) in out.qsort (fun a b => a.1 < b.1) do
    IO.println j.compress
  return 0
