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

So the pinned library is named by content. `certify pin-library MODULE...`, run against the pinned
library's build, writes its pins: the SHA-256 of the olean of each module in the import closure of
MODULE... (the toolchain's own modules aside, see below). check-final reads the pins from the file
`CERTIFY_LIBRARY_PINS` names, and requires the module that declares each declaration the invariant
rests on, and every module it imports, directly or not, to be pinned with its olean's exact bytes.
Without the variable no library is pinned and the invariant is refused. The result reports the pins
file's own SHA-256, so a reader can match it to the pins published with the library.

The toolchain's modules (`Init`, `Std`, `Lean`, `Lake` under the sysroot's `lib/lean`) are not
pinned: they are the checker's own, the ones it runs with, and the same rule every other check here
uses. -/

namespace Certify.Audit.LibraryTrust

open Lean

/-- One pinned module: its name and the SHA-256 of its olean. -/
structure Pin where
  module : String
  sha256 : String
  deriving ToJson, FromJson

/-- The pins `certify pin-library` writes. -/
structure Pins where
  kind : String := "certify_library_pins"
  modules : Array Pin
  deriving ToJson, FromJson

/-- One declaration bound to the pinned library: its module and that module's olean's SHA-256. -/
structure Row where
  name : String
  module : String
  olean_sha256 : String
  deriving ToJson, FromJson

/-- The toolchain's modules: those whose olean is under the sysroot's `lib/lean`. -/
def toolchainLib : IO String := do
  return (← IO.FS.realPath ((← findSysroot) / "lib" / "lean")).toString ++ "/"

/-- The modules of ENV outside the toolchain, imports first, each with its olean's path. -/
def libraryModules (env : Environment) : IO (Array (Name × String × List Name)) := do
  let sys ← toolchainLib
  let mut out := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    let path ← realPathStr (← findOLean m)
    unless path.startsWith sys do
      out := out.push (m, path, d.imports.toList.map (·.module))
  return out

/-- The pins of every module of ENV outside the toolchain (`certify pin-library`). -/
def pinsOf (env : Environment) : IO Pins := do
  let mut out := #[]
  for (m, path, _) in ← libraryModules env do
    out := out.push { module := m.toString, sha256 := ← sha256File path }
  return { modules := out }

/-- The rows of NAMES, and the pins file's SHA-256, when each one's module and that module's whole
import closure outside the toolchain are pinned with their olean's exact bytes (the module
docstring), else why not. -/
def authenticate (env : Environment) (names : List Name) : IO (Except String (Array Row × String)) := do
  let some file := (← IO.getEnv "CERTIFY_LIBRARY_PINS").filter (!·.isEmpty)
    | return .error "no library is pinned (CERTIFY_LIBRARY_PINS names no pins file from certify pin-library)"
  let bytes ← try IO.FS.readBinFile file catch e => return .error s!"the pins file {file} cannot be read: {e}"
  let some text := String.fromUTF8? bytes | return .error s!"the pins file {file} is not UTF-8"
  let pins ← match Json.parse text >>= fromJson? (α := Pins) with
    | .ok p => pure p
    | .error e => return .error s!"the pins file {file} is not certify pin-library's: {e}"
  unless pins.kind == "certify_library_pins" do
    return .error s!"the pins file {file} is not certify pin-library's (kind {pins.kind})"
  let pinned : Std.HashMap String String := pins.modules.foldl (init := {}) fun m p => m.insert p.module p.sha256
  let mods ← libraryModules env
  let byName : Std.HashMap Name (String × List Name) := mods.foldl (init := {}) fun m (n, p, i) => m.insert n (p, i)
  -- Each olean is hashed once.
  let mut digest : Std.HashMap Name String := {}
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
      -- A toolchain module: not pinned (the module docstring).
      let some (path, imports) := byName[k]? | continue
      let via := if k == m then "" else s!" imports {k}, which"
      let some want := pinned[k.toString]?
        | return .error s!"{n} is declared by {m}, which{via} is not a module of the pinned library ({path})"
      let got ← match digest[k]? with
        | some d => pure d
        | none => do
          let d ← sha256File path
          digest := digest.insert k d
          pure d
      unless got == want do
        return .error s!"{n} is declared by {m}, which{via} is not the pinned library's: its olean {path} has SHA-256 {got}, the pinned one {want}"
      todo := imports ++ todo
    out := out.push { name := n.toString, module := m.toString, olean_sha256 := digest[m]?.getD "" }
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
