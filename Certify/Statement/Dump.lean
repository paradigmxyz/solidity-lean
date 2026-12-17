import Certify.Statement.Command
import Certify.Audit.Canon

/-!
# Comparing statement modules

`dump` reads a built statement module's environment and gives, for every declaration the module
declares, the SHA-256 of a canonical printing of its type and of its value: every constructor of the
expression written out with constant names, universe levels, literals, binder kinds and binder names
(macro scopes erased, since a hygienic binder's name carries the counter of the file that made it
and nothing else), so two modules whose declarations have equal digests have the same expressions up
to those counters. It also gives the digests with the binder names as they stand, and the record the
module's `certify_statement` stored, if any. The printing and the digest are
`Certify.Audit.canon`'s, so a statement's value digest here is its `statement_sha256`. The driver's
old modules and the command's are dumped the same way and compared.
-/

namespace Certify.Statement

open Lean
open Certify.Audit (canon digest)

/-- The declarations module `mod` declares, each with its kind and the digests of its type and value
(canonical, and with raw binder names), and the record its statement command stored. -/
def dumpModule (env : Environment) (mod : Name) : Json := Id.run do
  let some idx := env.getModuleIdx? mod | return Json.mkObj [("error", s!"no module {mod}")]
  let mut out : Array (String × Json) := #[]
  for ci in env.header.moduleData[idx.toNat]!.constants do
    let kind := match ci with
      | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
      | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .quotInfo _ => "quot"
    let v := ci.value? (allowOpaque := true)
    out := out.push (toString ci.name, Json.mkObj [("name", toString ci.name), ("kind", kind),
      ("type", digest (canon false ci.type)), ("value", (v.map (digest ∘ canon false)).getD ""),
      ("type_raw", digest (canon true ci.type)), ("value_raw", (v.map (digest ∘ canon true)).getD ""),
      ("levels", toString ci.levelParams)])
  let recs := (recordExt.getModuleEntries env idx).toList.map fun (n, j) =>
    Json.mkObj [("namespace", toString n), ("record", (Json.parse j).toOption.getD (.str j))]
  return Json.mkObj [("module", toString mod),
    ("imports", Json.arr (env.header.moduleData[idx.toNat]!.imports.map (Json.str ∘ toString ∘ (·.module)))),
    ("decls", Json.arr ((out.qsort fun a b => (Json.str a.1).compress < (Json.str b.1).compress).map (·.2))),
    ("records", Json.arr recs.toArray)]

/-- `statement-dump MODULE OUT`: the dump of a built module, written to OUT as JSON. -/
unsafe def dumpMainImpl (args : List String) : IO UInt32 := do
  match args with
  | [m, outPath] =>
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let env ← importModules #[{ module := m.toName }] {} (loadExts := true)
    IO.FS.writeFile outPath (dumpModule env m.toName).pretty
    return 0
  | _ =>
    IO.println "usage: statement-dump MODULE OUT"
    return 2

@[implemented_by dumpMainImpl] opaque dumpMain : List String → IO UInt32

end Certify.Statement
