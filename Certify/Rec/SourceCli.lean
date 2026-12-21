import Lean
import Certify.Rec.Source

/-!
# `lake exe certify rec-source`

`rec-source bind COMMITTED_MODULE COMMITTED_NS REQUEST` imports the committed module and checks
that the committed AST namespace is the front end's AST of the contract of the `certify_request`
REQUEST (`Certify.Rec.Source.bindRequest`): the `solc_ast` document is the one the request names,
read through it (the SHA-256 the request names), solc's AST of the request's source by the pinned
solc, whose bytes the request's source file holds; the front end generates its AST from that
document, and the committed namespace declares exactly it, its recorded source the bytes' SHA-256.
No AST is read from a path the request does not name. It prints the binding's record and exits 0,
or prints the refusal `{"ok":false,"step":"source","reason":…}` and exits 2.
-/

namespace Certify.Rec.Source

open Lean

/-- A usage error, printed as JSON; exit 2. -/
def usageError (msg : String) : IO UInt32 := do
  IO.println (Json.compress (Json.mkObj [("ok", false), ("error", "usage"), ("message", msg)]))
  return 2

def runCli : List String → IO UInt32
  | ["bind", cmod, cns, request] => do
    initSearchPath (← findSysroot)
    let env ← importModules #[{ module := cmod.toName }, { module := `Certify.Rec.Source }] {}
      (loadExts := false)
    match ← bindRequest env cns.toName request with
    | .error r => IO.println r.render; return 2
    | .ok j => IO.println j.compress; return 0
  | _ => usageError "rec-source bind COMMITTED_MODULE COMMITTED_NS REQUEST"

/-- The arguments of `lake exe certify rec-source`, as `certify help` lists them. -/
def usage : String := "bind COMMITTED_MODULE COMMITTED_NS REQUEST"

end Certify.Rec.Source
