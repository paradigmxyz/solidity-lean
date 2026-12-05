import Lean

/-! Test tool: compares the constants two sets of modules add (by name, kind, universe parameters,
type, value and reducibility hints), the modules of today's exported text against the modules of
`#certify`. Prints one JSON line. Run: `lake env lean --run Certify/Tests/Data/Compare.lean
<config.json>` with `{"orig": [...], "new": [...], "label": ...}`. -/

open Lean

def constsOf (env : Environment) (mods : Array Name) : Std.HashMap Name ConstantInfo := Id.run do
  let mut m : Std.HashMap Name ConstantInfo := {}
  for i in [0:env.header.moduleNames.size] do
    if mods.contains env.header.moduleNames[i]! then
      for n in env.header.moduleData[i]!.constNames do
        if let some c := env.find? n then
          unless n.isInternalDetail && !(n.toString.splitOn "_proof_").length > 1 do
            m := m.insert n c
  return m


/-- The first subterm where two terms differ, by a walk over both. -/
partial def firstDiff (a b : Expr) : Option (Expr × Expr) :=
  if a == b then none else
  match a, b with
  | .app f x, .app g y => (firstDiff f g).orElse fun _ => firstDiff x y
  | .mdata _ x, .mdata _ y => firstDiff x y
  | .lam _ t x _, .lam _ u y _ => (firstDiff t u).orElse fun _ => firstDiff x y
  | .forallE _ t x _, .forallE _ u y _ => (firstDiff t u).orElse fun _ => firstDiff x y
  | .letE _ t v x _, .letE _ u w y _ => ((firstDiff t u).orElse fun _ => firstDiff v w).orElse fun _ => firstDiff x y
  | .proj _ i x, .proj _ j y => if i == j then firstDiff x y else some (a, b)
  | _, _ => some (a, b)


/-- `e` with the private names of module `src` renamed to module `dst`'s (`_private.<module>.0...`):
a test module's name differs from the run's, and private auxiliaries (match splitters) carry it. -/
def renamePrivate (src dst : Name) (e : Expr) : Expr :=
  let pre := Name.mkNum (privateHeader ++ src) 0
  let pre' := Name.mkNum (privateHeader ++ dst) 0
  e.replace fun
    | .const n us => if pre.isPrefixOf n then some (.const (n.replacePrefix pre pre') us) else none
    | _ => none

def kindOf : ConstantInfo → String
  | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

def hintsOf : ConstantInfo → String
  | .defnInfo d => match d.hints with
    | .opaque => "opaque" | .abbrev => "abbrev" | .regular h => s!"regular {h}"
  | _ => ""

/-- The tool's configuration, decoded once. -/
structure Config where
  orig : Array String := #[]
  new : Array String := #[]
  label : Json := Json.null
  deriving FromJson

unsafe def main (args : List String) : IO UInt32 := do
  let cfg : Config ← IO.ofExcept (Json.parse (← IO.FS.readFile args[0]!) >>= fromJson?)
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let o := cfg.orig.map (·.toName)
  let n := cfg.new.map (·.toName)
  let envO ← importModules (o.map fun m => { module := m }) {} (loadExts := false)
  let envN ← importModules (n.map fun m => { module := m }) {} (loadExts := false)
  let co := constsOf envO o
  let cn := constsOf envN n
  let mut same : Array String := #[]
  let mut diff : Array Json := #[]
  for (k, a) in co.toList do
    match cn.get? k with
    | none => diff := diff.push (Json.mkObj [("name", toString k), ("why", "missing in new")])
    | some b =>
      let mut why : Array String := #[]
      if kindOf a != kindOf b then why := why.push s!"kind {kindOf a} vs {kindOf b}"
      if a.levelParams != b.levelParams then why := why.push "level params"
      if a.type != b.type then why := why.push "type"
      let ren (e : Expr) : Expr := (o.zip n).foldl (fun e (x, y) => renamePrivate y x e) e
      if a.value? (allowOpaque := true) != (b.value? (allowOpaque := true)).map ren then
        let d := match a.value? (allowOpaque := true), (b.value? (allowOpaque := true)).map ren with
          | some x, some y => match firstDiff x y with
            | some (p, q) => s!"value: {(toString p).take 300} vs {(toString q).take 300}"
            | none => "value"
          | _, _ => "value"
        why := why.push d
      if hintsOf a != hintsOf b then why := why.push s!"hints {hintsOf a} vs {hintsOf b}"
      if why.isEmpty then same := same.push (toString k)
      else diff := diff.push (Json.mkObj [("name", toString k), ("why", toJson why)])
  for (k, _) in cn.toList do
    unless co.contains k do diff := diff.push (Json.mkObj [("name", toString k), ("why", "extra in new")])
  IO.println (Json.mkObj [("label", cfg.label), ("identical", toJson same.size),
    ("identical_names", toJson (same.qsort (· < ·))), ("diff", Json.arr diff)]).compress
  return 0
