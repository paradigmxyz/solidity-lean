import Lean
import Certify.Audit.Common

/-! # The library declarations a storage invariant rests on, bound to the pinned library's oleans

A statement that assumes \`CleanHigh\` (Certify/Audit/Premises.lean) is proved by the library's
\`StorageInvariant\`, \`cleanValid\` and \`CleanHigh\` (Verify/ShapeCleanHigh.lean), the lifecycle
statement (Verify/Lifecycle/Route.lean) and a certified shape. Their names and declaring modules
say nothing on their own: a run can compile a module of the library's name that declares, under
the same names, a lifecycle statement that proves no deployment, or put a module of the name of
one the library imports earlier on the search path, so that the library's own olean loads against
it. So check-final requires each declaration's module, and every module it imports, directly or
not, to be an olean of the pinned library: under a directory \`CERTIFY_TRUSTED_ROOTS\` names for its
root (\`moduleRows\`, the same rule the provenance check and the replay use), or the toolchain's.
Without the variable nothing outside the toolchain is the pinned library, and the invariant is
refused. -/

namespace Certify.Audit.LibraryTrust

open Lean

/-- One declaration bound to the pinned library: its module and that module's olean. -/
structure Row where
  name : String
  module : String
  olean : String
  deriving ToJson, FromJson

/-- The rows of \`names\` when each one's module and that module's whole import closure are oleans of
the pinned library (the module docstring), else why not. -/
def authenticate (env : Environment) (names : List Name) : IO (Except String (Array Row)) := do
  let rows ← moduleRows env
  let byName : Std.HashMap Name ModuleRow := rows.foldl (init := {}) fun m r => m.insert r.module r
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
      let some r := byName[k]?
        | return .error s!"{n}'s module {m} imports {k}, which has no olean here"
      unless r.trusted do
        return .error s!"{n} is declared by {m}, which{if k == m then "" else s!" imports {k}, which"} is not an olean of the pinned library ({r.path}; CERTIFY_TRUSTED_ROOTS)"
      todo := r.imports ++ todo
    out := out.push { name := n.toString, module := m.toString, olean := (byName[m]?.map (·.path)).getD "" }
  return .ok out

end Certify.Audit.LibraryTrust
