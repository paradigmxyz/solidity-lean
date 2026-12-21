import Lean
import Certify.Audit.Common

/-! # The library declarations a storage invariant rests on, bound to the pinned library's oleans

A statement that assumes `CleanHigh` (Certify/Audit/Premises.lean) is proved by the library's
`StorageInvariant`, `cleanValid` and `CleanHigh` (Verify/ShapeCleanHigh.lean), the lifecycle
statement (Verify/Lifecycle/Route.lean) and a certified shape. Their names and declaring modules
say nothing on their own, and neither does where their oleans live: a run can compile a module of
the library's name that declares, under the same names, a lifecycle statement that proves no
deployment, put a module of the name of one the library imports earlier on the search path, or
rebuild the library's own modules from other sources in place.

So the pinned library is named by content, of every file Lean loads for a module: `.olean`, and for
a module of the module system `.olean.server` and `.olean.private` (`readModuleDataPartsOfMod` in
Lean's Environment.lean, which loads them whenever they exist, and whose private part carries the
bodies of non-exposed definitions: replacing it alone changes a loaded definition while `.olean` stays
byte for byte the same), and `.ir.sig` and `.ir` (`readIRPartsOfMod`).
`certify pin-library MODULE...`, run against the pinned library's build, writes its pins: for each
module in the import closure of MODULE... (the toolchain's own modules aside, see below), which of
those files it has and the SHA-256 of each. check-final reads the pins from the file
`CERTIFY_LIBRARY_PINS` names, and requires the module that declares each declaration the invariant
rests on, and every module it imports, directly or not, to be pinned, with exactly the pinned files
and each file's exact bytes: a file the pins lack, a pinned file that is missing, or any changed byte
is refused.
Without the variable no library is pinned and the invariant is refused. The result reports the pins
file's own SHA-256, so a reader can match it to the pins published with the library.

The toolchain's modules (`Init`, `Std`, `Lean`, `Lake` under the sysroot's `lib/lean`) are not
pinned: they are the checker's own, the ones it runs with, and the same rule every other check here
uses. A module counts as the toolchain's only when every file Lean loads for it (`parts`, named from
the `.olean` the search path finds) is a file in a directory under the sysroot's `lib/lean`, not a
symbolic link: a run's directory earlier on the search path can hold a module of a toolchain name
whose `.olean` links to the toolchain's while its `.olean.private` is the run's own, and Lean loads
that one. The walk goes on through the toolchain's modules too, since one of them can import a
module the run shadows.

NOTE: the files are hashed after check-final imported them, from the paths Lean derives from the
search path. A run that swaps a file and restores it while check-final runs is not caught: the
machine check-final runs on is trusted, as it is for every other check here. -/

namespace Certify.Audit.LibraryTrust

open Lean

/-- The kind of the pins this version writes and reads. -/
def pinsKind : String := "certify_library_pins_v2"

/-- One file Lean loads for a module: its part (`olean`, `olean.server`, `olean.private`, `ir.sig`,
`ir`) and its SHA-256. -/
structure File where
  part : String
  sha256 : String
  deriving ToJson, FromJson, BEq

/-- One pinned module: its name and its files, in `parts` order. -/
structure Pin where
  module : String
  files : Array File
  deriving ToJson, FromJson

/-- The pins `certify pin-library` writes (kind `certify_library_pins_v2`: version 1 pinned the
`.olean` alone). -/
structure Pins where
  kind : String := pinsKind
  modules : Array Pin
  deriving ToJson, FromJson

/-- One declaration bound to the pinned library: its module and that module's files. -/
structure Row where
  name : String
  module : String
  files : Array File
  deriving ToJson, FromJson

/-- The files Lean may load for a module whose `.olean` is OLEAN, by part, in this order. -/
def parts (olean : System.FilePath) : Array (String × System.FilePath) :=
  #[("olean", olean), ("olean.server", olean.addExtension "server"),
    ("olean.private", olean.addExtension "private"), ("ir.sig", olean.withExtension "ir.sig"),
    ("ir", olean.withExtension "ir")]

/-- The files a module has, among `parts`, with their SHA-256. -/
def filesOf (olean : System.FilePath) : IO (Array File) := do
  let mut out := #[]
  for (part, f) in parts olean do
    if ← f.pathExists then
      out := out.push { part, sha256 := ← sha256File f }
  return out

/-- The toolchain's modules: those whose olean is under the sysroot's `lib/lean`. -/
def toolchainLib : IO String := do
  return (← IO.FS.realPath ((← findSysroot) / "lib" / "lean")).toString ++ "/"

/-- Whether every file Lean loads for the module whose `.olean` is OLEAN, as the search path finds it,
is the toolchain's: each of its `parts` that exists is a file, not a symbolic link, in a directory
under SYS (the module docstring). -/
def inToolchain (sys : String) (olean : System.FilePath) : IO Bool := do
  for (_, f) in parts olean do
    if ← f.pathExists then
      let some dir := f.parent | return false
      let some name := f.fileName | return false
      let real ← realPathStr f
      unless real == s!"{← realPathStr dir}/{name}" && real.startsWith sys do return false
  return true

/-- The modules of ENV, imports first, each with the path of its `.olean` as Lean finds it (the
other parts are named from it, as Lean names them), its imports and whether it is the toolchain's. -/
def modulesOf (env : Environment) : IO (Array (Name × System.FilePath × List Name × Bool)) := do
  let sys ← toolchainLib
  let mut out := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    let olean ← findOLean m
    out := out.push (m, olean, d.imports.toList.map (·.module), ← inToolchain sys olean)
  return out

/-- The modules of ENV outside the toolchain, imports first, each with its `.olean`'s path and its
imports. -/
def libraryModules (env : Environment) : IO (Array (Name × System.FilePath × List Name)) := do
  return (← modulesOf env).filterMap fun (m, olean, imports, tc) => if tc then none else some (m, olean, imports)

/-- The pins of every module of ENV outside the toolchain (`certify pin-library`). -/
def pinsOf (env : Environment) : IO Pins := do
  let mut out := #[]
  for (m, olean, _) in ← libraryModules env do
    out := out.push { module := m.toString, files := ← filesOf olean }
  return { modules := out }

/-- The rows of NAMES, and the pins file's SHA-256, when each one's module and that module's whole
import closure outside the toolchain are pinned with exactly their files and each file's exact bytes
(the module docstring), else why not. -/
def authenticate (env : Environment) (names : List Name) : IO (Except String (Array Row × String)) := do
  let some file := (← IO.getEnv "CERTIFY_LIBRARY_PINS").filter (!·.isEmpty)
    | return .error "no library is pinned (CERTIFY_LIBRARY_PINS names no pins file from certify pin-library)"
  let bytes ← try IO.FS.readBinFile file catch e => return .error s!"the pins file {file} cannot be read: {e}"
  let some text := String.fromUTF8? bytes | return .error s!"the pins file {file} is not UTF-8"
  let pins ← match Json.parse text >>= fromJson? (α := Pins) with
    | .ok p => pure p
    | .error e => return .error s!"the pins file {file} is not certify pin-library's: {e}"
  unless pins.kind == pinsKind do
    return .error s!"the pins file {file} is not certify pin-library's (kind {pins.kind})"
  let pinned : Std.HashMap String (Array File) := pins.modules.foldl (init := {}) fun m p => m.insert p.module p.files
  let mods ← modulesOf env
  let byName : Std.HashMap Name (System.FilePath × List Name × Bool) :=
    mods.foldl (init := {}) fun m (n, p, i, tc) => m.insert n (p, i, tc)
  -- Each module's files are hashed once.
  let mut digest : Std.HashMap Name (Array File) := {}
  let mut out := #[]
  for n in names do
    let some m := (env.getModuleIdxFor? n).bind (env.header.moduleNames[·.toNat]?)
      | return .error s!"{n} is declared by no module"
    let mut seen : Std.HashSet Name := {}
    let mut todo := [m]
    while !todo.isEmpty do
      let k := todo.head!
      todo := todo.tail!
      if seen.contains k then continue
      seen := seen.insert k
      let some (olean, imports, tc) := byName[k]?
        | return .error s!"{n} is declared by {m}, whose closure names {k}, a module this environment does not have"
      -- A toolchain module: not pinned, but its imports are walked (the module docstring).
      if tc then
        todo := imports ++ todo
        continue
      let via := if k == m then "" else s!" imports {k}, which"
      let some want := pinned[k.toString]?
        | return .error s!"{n} is declared by {m}, which{via} is not a module of the pinned library ({olean})"
      let got ← match digest[k]? with
        | some d => pure d
        | none => do
          let d ← filesOf olean
          digest := digest.insert k d
          pure d
      unless got.map (·.part) == want.map (·.part) do
        return .error s!"{n} is declared by {m}, which{via} is not the pinned library's: it has the files {got.map (·.part)} beside {olean}, the pinned module {want.map (·.part)}"
      for g in got, w in want do
        unless g.sha256 == w.sha256 do
          return .error s!"{n} is declared by {m}, which{via} is not the pinned library's: its {g.part} has SHA-256 {g.sha256}, the pinned one {w.sha256} ({olean})"
      todo := imports ++ todo
    out := out.push { name := n.toString, module := m.toString, files := digest[m]?.getD #[] }
  return .ok (out, Certify.Sha256.hexDigest bytes)

/-- `certify pin-library MODULE... [--out FILE]`: the pins of the import closure of MODULE..., read
from the search path (the pinned library's build), as JSON on stdout or in FILE. -/
def runPin (args : List String) : IO UInt32 := do
  let cmd := "pin-library"
  let (o, pos) ← match parseArgs [("--out", 1)] args with
    | .ok r => pure r
    | .error e => return ← usage cmd s!"{e}; usage: MODULE... [--out FILE]"
  if pos.isEmpty then return ← usage cmd "MODULE... [--out FILE]: at least one module"
  let env ← importEnv (pos.map (·.toName))
  let pins ← pinsOf env
  let text := (toJson pins).compress
  match optVal o "--out" with
  | some f =>
    IO.FS.writeFile f text
    emit 0 #[("ok", .bool true), ("command", .str cmd), ("pins", .str f),
      ("sha256", .str (Certify.Sha256.hexDigest text.toUTF8)), ("modules", .num pins.modules.size)]
  | none =>
    IO.println text
    return 0

end Certify.Audit.LibraryTrust
