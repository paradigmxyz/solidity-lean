import Lean.Data.Json
import Certify.Schema.Document

/-!
# The backend's output (`backend_output`)

The backend proof modules a run composes with its stages: each module's Lean name, its file
(relative to the document) and its SHA-256, in build order, and the EVM fork they are stated for.
The driver builds them; the parts of `Certify.Backend` read their declarations from the
environment of the module that imports them, after this reader checks every file's digest.
-/

namespace Certify.Backend

open Lean Certify.Schema

/-- One backend proof module. -/
structure BackendModule where
  name : String
  path : String
  sha256 : String
  deriving Repr, Inhabited, FromJson

/-- The body of a `backend_output` document, decoded once (its whole shape is checked against
`Schema.Form.backendOutput` when it is read). -/
structure BackendOutput where
  fork : String
  modules : Array BackendModule
  deriving Repr, Inhabited, FromJson

/-- The request's `backend_output`, after the document's digest and every module file's digest
check, with the directory its module paths are relative to; `none` when the request names none. -/
def readBackendOutput (req : CertifyRequest) (dir : System.FilePath) :
    IO (Option (BackendOutput × System.FilePath)) := do
  match req.documents.filter (·.kind == "backend_output") with
  | #[] => return none
  | #[d] =>
    let path := dir / d.path
    let body ← readChecked path "backend_output" d.sha256
    let out ← IO.ofExcept (fromJson? body : Except String BackendOutput)
    let base := path.parent.getD dir
    for m in out.modules do
      let file := base / m.path
      let got := Sha256.hexDigest (← IO.FS.readBinFile file)
      unless got == m.sha256 do
        throw <| IO.userError s!"backend module {m.name} ({file}): SHA-256 {got}, the backend_output names {m.sha256}"
    return some (out, base)
  | _ => throw <| IO.userError "the request names several backend_output documents"

end Certify.Backend
