import Lean
import Certify.Audit.Json
import Certify.Schema.Document

/-! # What the audit commands share

The axioms a published result may rest on, the constant closure the kernel replays, the module-wide
axiom guard, the listing of a module's import closure, and the JSON line every command prints. -/

namespace Certify.Audit

open Lean

/-- The only axioms a certified result may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Their names, sorted, as the receipts list them. -/
def allowedAxiomNames : List String := ["Classical.choice", "Quot.sound", "propext"]

/-- Prints a command's one JSON object on stdout and returns its exit code. -/
def emit (code : UInt32) (fields : Array (String × JVal)) : IO UInt32 := do
  IO.println (JVal.obj fields).compact
  return code

/-- A refusal (exit 1): `{"ok": false, "command": .., "error": .., ..}`. -/
def refuse (cmd msg : String) (extra : Array (String × JVal) := #[]) : IO UInt32 :=
  emit 1 (#[("ok", .bool false), ("command", .str cmd), ("error", .str msg)] ++ extra)

/-- Runs a command, turning an exception (a missing module or file, an unreadable request) into
its refusal, so that it still prints one JSON object. -/
def catching (cmd : String) (act : IO UInt32) : IO UInt32 := do
  try act catch e => emit 1 #[("ok", .bool false), ("command", .str cmd), ("error", .str (toString e))]

/-- A usage or input error (exit 2). -/
def usage (cmd msg : String) : IO UInt32 :=
  emit 2 #[("ok", .bool false), ("command", .str cmd), ("error", .str "usage"), ("message", .str msg)]

/-- The options and positional arguments of a command line, read strictly: SPEC lists every
option the command knows with the number of values it takes. An argument that starts with `-` must
be exactly one of SPEC's options (no abbreviation), each given at most once and followed by all of
its values, none of which may itself start with `--`; anything else is an error, so that no option
is ever ignored, guessed or cut short. -/
def parseArgs (spec : List (String × Nat)) (args : List String) :
    Except String (Std.HashMap String (List String) × Array String) :=
  go args {} #[]
where
  go : List String → Std.HashMap String (List String) → Array String →
      Except String (Std.HashMap String (List String) × Array String)
    | [], acc, pos => .ok (acc, pos)
    | a :: rest, acc, pos =>
      if a.startsWith "-" then
        match spec.lookup a with
        | none => .error s!"unknown option {a}"
        | some k =>
          if acc.contains a then .error s!"{a} is given twice"
          else
            let vals := rest.take k
            if vals.length < k then .error s!"{a} takes {k} value(s), got {vals.length}"
            else match vals.find? (·.startsWith "--") with
              | some v => .error s!"{a} takes {k} value(s), got the option {v}"
              | none => go (rest.drop k) (acc.insert a vals) pos
      else go rest acc (pos.push a)
  termination_by l _ _ => l.length

/-- The one value of option OPT, if given. -/
def optVal (o : Std.HashMap String (List String)) (opt : String) : Option String :=
  o[opt]?.bind (·.head?)

/-- The lowercase hex SHA-256 of a string's UTF-8 bytes. -/
def sha256Hex (s : String) : String := Certify.Sha256.hexDigest s.toUTF8

/-- The lowercase hex SHA-256 of a file's bytes. -/
def sha256File (p : System.FilePath) : IO String :=
  return Certify.Sha256.hexDigest (← IO.FS.readBinFile p)

/-- A value of this module's ordered JSON as Lean's. -/
partial def JVal.toJson : JVal → Lean.Json
  | .null => .null
  | .bool b => .bool b
  | .num n => .num n
  | .str s => .str s
  | .arr xs => .arr (xs.map JVal.toJson)
  | .obj kvs => Lean.Json.mkObj (kvs.toList.map fun (k, v) => (k, JVal.toJson v))

/-- Lean's JSON as this module's, every object's keys sorted. -/
partial def JVal.ofJson : Lean.Json → JVal
  | .null => .null
  | .bool b => .bool b
  | .num n => if n.exponent == 0 then .num n.mantissa else .str (toString n)
  | .str s => .str s
  | .arr xs => .arr (xs.map JVal.ofJson)
  | .obj kvs => .obj ((kvs.toArray.map fun (k, v) => (k, JVal.ofJson v)).qsort (fun a b => a.1 < b.1))

/-- Writes the document of kind KIND around BODY (Certify.Schema's envelope) in the interchange's
canonical form: every object's keys sorted, two-space indentation, a final newline, so that its
bytes depend on its content only. -/
def writeDocument (path : System.FilePath) (kind : String) (body : Lean.Json) : IO Unit :=
  IO.FS.writeFile path ((JVal.ofJson (Certify.Schema.envelope kind body)).pretty ++ "\n")

/-- Writes a `lean_report` document (Certify.Schema): what a check found of MODULE. -/
def writeReport (path : System.FilePath) (r : Certify.Schema.LeanReport) : IO Unit :=
  writeDocument path "lean_report" (Lean.toJson r)

/-- A certify request (Certify.Schema), read from its path: NAME and the directory its paths are
relative to. -/
def readRequest (path : String) : IO (Certify.Schema.CertifyRequest × System.FilePath) :=
  Certify.Schema.readRequest path

/-- The environment of the given modules, read from their oleans with nothing but Lean loaded (no
declaration, notation or extension of theirs runs here). -/
def importEnv (mods : Array Name) : IO Environment := do
  initSearchPath (← findSysroot)
  importModules (mods.map ({ module := · })) {} (loadExts := false)

/-- A path with its symbolic links resolved, as a string. -/
def realPathStr (p : System.FilePath) : IO String :=
  return (← IO.FS.realPath p).toString

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

/-! ## The constant closure -/

/-- Constants the kernel reaches without a mention in a term: the types of literals and what it
unfolds a string literal into. Seeding them keeps a literal's type from being unknown. -/
def kernelSeeds : List Name :=
  [``Nat, ``String, ``String.ofList, ``Char, ``Char.ofNat, ``List.cons, ``List.nil, ``Eq]

/-- The constants a constant needs present to be checked, or generated with it by the kernel. -/
def neighbours (find : Name → Option ConstantInfo) (ci : ConstantInfo) : Array Name := Id.run do
  let mut out := ci.getUsedConstantsAsSet.toArray
  match ci with
  | .inductInfo v =>
    for n in v.all do
      out := out.push n
      out := out.push (Name.str n "rec")
      if let some (.inductInfo w) := find n then out := out ++ w.ctors.toArray
  | .ctorInfo v => out := out.push v.induct
  | .recInfo v => out := out ++ v.all.toArray
  | _ => pure ()
  return out

/-- An inductive block's constants share the group of the block's first inductive. -/
def groupOf (find : Name → Option ConstantInfo) (ci : ConstantInfo) : Name :=
  let first (n : Name) : Name :=
    match find n with
    | some (.inductInfo v) => v.all.headD n
    | _ => n
  match ci with
  | .inductInfo v => v.all.headD ci.name
  | .ctorInfo v => first v.induct
  | .recInfo v => first (v.all.headD ci.name)
  | _ => ci.name

/-- The closure of `root`: every constant its type and value mention and theirs, down to Init,
with each inductive's whole mutual block, constructors and recursors, and the kernel's seeds.
Fails on a constant missing from the environment and on an unsafe or partial one (the kernel
replay would skip it). -/
def closureOf (find : Name → Option ConstantInfo) (root : Name) : Except String (Std.HashMap Name ConstantInfo) := do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root] ++ kernelSeeds.toArray
  let mut closure : Std.HashMap Name ConstantInfo := {}
  while todo.size > 0 do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := find n
      | throw s!"{n}, needed by the closure of {root}, is not in the environment"
    if ci.isUnsafe || ci.isPartial then
      throw s!"{n} in the closure of {root} is unsafe or partial: the kernel replay would skip it"
    closure := closure.insert n ci
    for m in neighbours find ci do
      unless seen.contains m do todo := todo.push m
  return closure

/-! ## The module-wide axiom guard -/

/-- The axioms constant `c` depends on, transitively, computed from the declarations' own types and
values in ENV (not from the axiom tables an olean records), memoized across constants. A constant
being visited reads as having none, which only cuts the cycles between an inductive type and its
constructors. -/
partial def axiomsOf (env : Environment) (c : Name) : StateM (NameMap NameSet) NameSet := do
  if let some s := (← get).find? c then return s
  modify (·.insert c {})
  let (own, deps) : NameSet × Array Name := match env.find? c with
    | some (.axiomInfo v) => (NameSet.empty.insert c, v.type.getUsedConstants)
    | some (.defnInfo v) => ({}, v.type.getUsedConstants ++ v.value.getUsedConstants)
    | some (.thmInfo v) => ({}, v.type.getUsedConstants ++ v.value.getUsedConstants)
    | some (.opaqueInfo v) => ({}, v.type.getUsedConstants ++ v.value.getUsedConstants)
    | some (.ctorInfo v) => ({}, v.type.getUsedConstants)
    | some (.recInfo v) => ({}, v.type.getUsedConstants)
    | some (.inductInfo v) => ({}, v.type.getUsedConstants ++ v.ctors.toArray)
    | some (.quotInfo _) | none => ({}, #[])
  let mut acc := own
  for d in deps do
    for a in (← axiomsOf env d) do
      acc := acc.insert a
  modify (·.insert c acc)
  return acc

/-- A declaration of a guarded module that fails the guard, and why. -/
structure Offender where
  decl : Name
  module : Name
  /-- Its axioms beyond the three, when that is why. -/
  axioms : List Name := []
  /-- What else is wrong with it: `axiom` (it is an axiom declaration), `unsafe`, `extern` or
  `implemented_by` (its code is not its definition). -/
  what : List String := []

def Offender.toJson (o : Offender) : JVal :=
  .obj #[("declaration", .str o.decl.toString), ("module", .str o.module.toString),
    ("axioms", JVal.strs (o.axioms.map toString)), ("what", JVal.strs o.what)]

/-- The module-wide guard over the modules of ENV that SEL selects, every declaration of each (its
own constants, auxiliary ones included, used or not): each depends only on propext,
Classical.choice and Quot.sound (so no `sorry`, `native_decide` or `bv_decide`, whose proofs rest
on `sorryAx` and `Lean.ofReduceBool`, and no declared axiom); with STRICT also none is an axiom
declaration, unsafe, or has its code replaced (`@[extern]`, `@[implemented_by]`). Returns the
numbers of modules and declarations checked and the offenders. -/
def guardModules (env : Environment) (sel : Name → Bool) (strict : Bool) :
    Nat × Nat × Array Offender := Id.run do
  let mut cache : NameMap NameSet := {}
  let mut mods := 0
  let mut decls := 0
  let mut bad := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless sel m do continue
    mods := mods + 1
    for ci in d.constants do
      decls := decls + 1
      let (axs, cache') := (axiomsOf env ci.name).run cache
      cache := cache'
      let extra := axs.toList.filter (fun a => !allowedAxioms.contains a)
      let mut what := []
      if strict then
        if ci matches .axiomInfo _ then what := what ++ ["axiom"]
        if ci.isUnsafe then what := what ++ ["unsafe"]
        if isExtern env ci.name then what := what ++ ["extern"]
        if (Compiler.implementedByAttr.getParam? env ci.name).isSome then
          what := what ++ ["implemented_by"]
      unless extra.isEmpty && what.isEmpty do
        bad := bad.push { decl := ci.name, module := m, axioms := extra, what }
  return (mods, decls, bad)

/-- One offender as the earlier checker worded it. -/
def Offender.describe (o : Offender) : String :=
  let parts := (if o.axioms.isEmpty then [] else [s!"depends on {o.axioms}"]) ++ o.what.map (s!"is {·}")
  s!"{o.decl} (module {o.module}) {" and ".intercalate parts}"

/-! ## The module closure -/

/-- One module of a closure: its olean and whether the toolchain or a trusted upstream package
holds it. -/
structure ModuleRow where
  module : Name
  path : String
  trusted : Bool
  imports : List Name

def ModuleRow.toJson (r : ModuleRow) : JVal :=
  .obj #[("module", .str r.module.toString), ("path", .str r.path),
    ("kind", .str (if r.trusted then "trusted" else "replay")),
    ("imports", JVal.strs (r.imports.map toString))]

/-- Every module of ENV, imports first. Trusted: the toolchain's own library and the upstream lake
packages `CERTIFY_TRUSTED_ROOTS="DIR=Root,Root;DIR=Root;..."` names (a module is trusted only when
its olean is under one of these directories and its name under one of that package's roots);
without the variable nothing outside the toolchain is. Every other module (this package's, its path
dependencies, EthLib, any olean found elsewhere) is marked for replay. -/
def moduleRows (env : Environment) : IO (Array ModuleRow) := do
  let sysLib ← IO.FS.realPath ((← findSysroot) / "lib" / "lean")
  let spec := (← IO.getEnv "CERTIFY_TRUSTED_ROOTS").getD ""
  let pkgs : List (String × List String) := (spec.splitOn ";").filterMap fun e =>
    match e.splitOn "=" with
    | [d, rs] => if d.isEmpty then none else some (d, rs.splitOn ",")
    | _ => none
  let under (d f : String) : Bool := f.startsWith (d ++ "/")
  let mut rows := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    let path ← realPathStr (← findOLean m)
    let root := m.getRoot.toString
    let trusted := under sysLib.toString path ||
      pkgs.any (fun (dir, roots) => under dir path && roots.contains root)
    rows := rows.push { module := m, path, trusted, imports := d.imports.toList.map (·.module) }
  return rows

end Certify.Audit
