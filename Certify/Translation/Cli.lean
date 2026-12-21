import Certify.Audit.Common
import Certify.Audit.Runtime

/-!
# Loader for the translation commands

Like the loop commands, import a fixed library at run time. No name in the
input can select a module, a declaration or a tactic. The proof producer
needs elaborator extensions; the separate replay starts in an empty kernel.
-/

namespace Certify.Translation.Cli
open Lean

def usage : String :=
  let tail := " [--infer Z3] [--contract NAME] [--from-source | --policy JSON | --source-policy JSON] [-- OPTIONS...] | "
  "compile SOLAR-CERTIFY FILE-OR-CLOSURE" ++ tail ++
    "translate SOLAR-CERTIFY FILE-OR-CLOSURE" ++ tail ++
    "(compile-creation | check-creation) SOLAR-CERTIFY FILE-OR-CLOSURE WORDS" ++ tail ++
    "check REQUEST SHA256 | (batch | probe) MANIFEST SHA256 | " ++
    "record NEW-DIR (compile | translate | compile-creation | check-creation | check | batch) ... | " ++
    "propose NEW-DIR BATCH SHA256 | resume DRAFT INPUTS-SHA256 PROOF-SHA256 NEW-DIR [...] | " ++
    "verify DIR INPUTS-SHA256 [DIR INPUTS-SHA256 ...]"

abbrev Runner := Environment → List String → IO UInt32

def run (args : List String) : IO UInt32 := Audit.catching "translation" do
  let vars ← Audit.fixtureVarsSet
  unless vars.isEmpty do return ← Audit.refuse "translation" "fixture cgroup roots are not permitted"
  match args with
  | "compile" :: _ :: _ :: _ | "translate" :: _ :: _ :: _
  | "check-creation" :: _ :: _ :: _ :: _
  | "record" :: _ :: _ :: _ | "verify" :: _ :: _ :: _
  | ["propose", _, _, _] | "resume" :: _ :: _ :: _ :: _ :: _
  | ["probe", _, _] | ["check", _, _] | ["batch", _, _] => pure ()
  | _ => return ← Audit.usage "translation" usage
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let env ← importModules #[{ module := `Certify.Translation.Entry }] {} (loadExts := true)
  -- Execution of the fixed proof search is untrusted. The output always
  -- depends on the same in-memory declarations passing the replay.
  let load := unsafe env.evalConstCheck Runner {} ``Runner `Certify.Translation.run
  let runner ← IO.ofExcept load
  runner env args

end Certify.Translation.Cli
