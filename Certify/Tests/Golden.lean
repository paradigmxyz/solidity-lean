import Certify.Stages.AsmCert
import Certify.Data.Spec
import Certify.Loop.Leaves
import Certify.Loop.InferJson
import SolidCore.Refinement.Solar.AssembleRec

/-! # Golden documents written by Lean

Three schema 2.4 documents that Lean's own writers produce from Lean values: an `asm_cert` whose
recursive checker's frames (`AssembleRec.Frames`, Lean's derived encoding) have two calls, a
`spec_export` whose function's ghost transition (`ghost_sets`, as solar-verify's export states it, with
the bundle's `FnSpec.ghostSets` empty) and constructor have ghost assignments, and the while route's
source `loop_leaves` with its header and its loop. Each is the full document as its writer writes it
(`Certify.Schema.documentText`: the envelope, keys sorted, two-space indentation, a final newline).

The documents are written to `.lake/certify-golden/`, checked against the committed copies under
`Certify/Tests/golden/` byte for byte, read back with the readers (and their kind's form), and
the values read back are the values written. solar's schema crate keeps the same files
(`crates/certify-schema/tests/lean/`) and re-emits them byte for byte. -/

open Lean Certify Certify.Schema

namespace Certify.Tests.Golden

open SolidCore.Refinement.Solar in
deriving instance ToJson, FromJson for AssembleRec.Frames

def digest (c : Char) : String := String.ofList (List.replicate 64 c)

/-! ## `frames.json` -/

/-- A recursive function's frames: its blocks, a call whose return label keeps three words below
the callee with its caller's label at position 0, and a call that keeps none. -/
def frames : SolidCore.Refinement.Solar.AssembleRec.Frames :=
  { blocks := [0, 1, 2], calls := [(2, [some true, none, some false], some 0), (3, [], none)] }

def framesCert : Certify.Stages.AsmCertCert :=
  { offsets := [0, 49], needs := [0, 0], top := "96", turned := [], costs := [31, 3], types := [[], []],
    rets := [], env := false, reads := false, calls := false, creates := false }

def framesBody : Json := Json.mkObj [("stage", "Evm6.json"), ("stage_sha256", digest 'f'),
  ("bytecode_sha256", digest 'b'), ("route", "recursive"), ("cert", toJson framesCert),
  ("maxs", toJson [4, 2]), ("knowns", Json.null), ("ctxs", Json.null), ("frames", toJson frames),
  ("skipped", toJson ([] : List Nat)), ("gas_bound", toJson (some "1502803"))]

/-! ## `ghost_sets.json` -/

open SolidCore.Spec in
/-- A function spec; its ghost transition is the contract's (`fnGhostSets`), as the export states it. -/
def fnSpec : FnSpec :=
  { name := "Vault.deposit", selector := 3065306917, params := [.uint 256], rets := [], payable := false,
    requires := [], ensures := [], succeedsIf := [], ghostSets := [] }

open SolidCore.Spec in
/-- The function's ghost transition, by name and selector: two ghost assignments, in program order. -/
def fnGhostSets : List (String × Nat × List Certify.SpecConnect.GhostSet) :=
  [("Vault.deposit", 3065306917,
    [("calls", [.env .sender], .bin .add (.ghost "calls" [.env .sender]) (.lit 1)),
      ("total", [], .bin .add (.ghost "total" []) (.arg 0))])]

open SolidCore.Spec in
def ctorSpec : CtorSpec where
  params := []
  requires := []
  ensures := []

open SolidCore.Spec in
def contractSpec : ContractSpec where
  name := "Vault"
  fns := []
  invariants := []
  ghosts := ["calls", "total"]
  specs := [fnSpec]
  ctor := some ctorSpec

open SolidCore.Spec in
def bundle : Bundle where
  spec := contractSpec
  fuel := 64

open SolidCore.Spec in
/-- The constructor's ghost assignments. -/
def ctorGhostSets : List (String × List SolidCore.Spec.Term × SolidCore.Spec.Term) :=
  [("deployed", [], .lit 1), ("owner", [], .env .sender)]

open Certify.SpecConnect.SpecJson in
def ghostBody : Json := Json.mkObj [
  ("manifest", Json.mkObj [("source", "Vault.sol"), ("sourceSha256", digest '5'), ("compiler", "0.8.39"),
    ("options", toJson ([] : List String)), ("bytecodeSha256", "")]),
  ("contracts", Json.arr #[Json.mkObj [("name", "Vault"), ("bundle", toJson bundle),
    ("facts", Json.arr #[]), ("ctor_refused", Json.null), ("ghost_refused", Json.arr #[]),
    ("ghost_sets", toJson fnGhostSets),
    ("ctor_ghost_sets", toJson ctorGhostSets), ("ctor_ghost_sets_declared", true),
    ("ctor_export", Json.null)]]),
  ("trusted", toJson ([] : List String)), ("closure", Json.null)]

/-! ## `while_header.json` -/

open SolidCore.Refinement.Generic

/-- A while loop over two header words `i, s` (`while (i < n) { s += i; i++; }`): its exit words
are the header words' values after the loop, `n` and the sum's word. -/
def names : List String := ["i", "s"]
def params : List String := ["n"]
def exits : List WExpr := [.arg 0, .bin .add (.arg 2) (.arg 1)]
def steps : List WExpr := [.bin .add (.arg 1) (.lit 1), .bin .add (.arg 2) (.arg 1)]
def inits : List WExpr := [.lit 0, .lit 0]

open Certify.Loop.Leaves (wordJ) in
def header : Certify.Loop.Leaves.WhileHeaderJ :=
  { names := names.toArray, params := params.toArray, exits := exits.toArray.map wordJ,
    steps := steps.toArray.map wordJ, inits := inits.toArray.map wordJ }

def whileBody : Except String Certify.Loop.Leaves.LoopLeaves :=
  Certify.Loop.Leaves.body (some "Sum.run") 0 3758407082 1 2
    [[(.bin .lt (.arg 1) (.arg 0), true)], [(.bin .lt (.arg 1) (.arg 0), false)]]
    [([], .back inits)]
    [([(.bin .lt (.arg 1) (.arg 0), false)], .exit (.halt true [] [(.lit 0, .arg 1), (.lit 1, .arg 2)] [])),
     ([(.bin .lt (.arg 1) (.arg 0), true)], .back steps)]
    (some (.halt true [] [(.lit 0, exits.getD 0 (.lit 0)), (.lit 1, exits.getD 1 (.lit 0))] [])) "while source" (some header)

/-! ## Writing, comparing and reading back -/

def golden : System.FilePath := "Certify/Tests/golden"
def out : System.FilePath := ".lake/certify-golden"

/-- Writes the document, and checks the committed copy is its bytes. -/
def emit (file kind : String) (body : Json) : IO Bool := do
  IO.FS.createDirAll out
  let text := documentText kind body
  IO.FS.writeFile (out / file) text
  let committed ← (IO.FS.readFile (golden / file)).toBaseIO
  return match committed with
    | .ok t => t == text
    | .error _ => false

/-- A committed golden document, read as a request's reference reads it. -/
def readGolden (file kind : String) : IO Json := do
  let p := golden / file
  readChecked p kind (Sha256.hexDigest (← IO.FS.readBinFile p))

/-- info: true -/
#guard_msgs in #eval show IO Unit from do
  let ok ← emit "frames.json" "asm_cert" framesBody
  -- One typed read of the document, at its version; the frames are that read's.
  let p := golden / "frames.json"
  let a ← readAsmCertChecked p (Sha256.hexDigest (← IO.FS.readBinFile p))
  let d ← IO.ofExcept (a.toDoc.mapError (·.message))
  let some f := d.frames | throw (IO.userError "no frames")
  IO.println (ok && d.route == .recursive && f.blocks == frames.blocks && f.calls == frames.calls)

/-- info: true -/
#guard_msgs in #eval show IO Unit from do
  let ok ← emit "ghost_sets.json" "spec_export" ghostBody
  let b ← readGolden "ghost_sets.json" "spec_export"
  let cs ← IO.ofExcept (Certify.SpecConnect.readContractExports b)
  let some c := cs.head? | throw (IO.userError "no contract")
  IO.println (ok && cs.length == 1 && toJson c.bundle == toJson bundle &&
    (c.ctorGhostSets.map toJson) == some (toJson ctorGhostSets) &&
    (c.ghostSets.map toJson) == some (toJson fnGhostSets) && c.ghostRefused.isEmpty &&
    (c.bundle.spec.specs.map (·.ghostSets.length)) == [0])

/-- info: true -/
#guard_msgs in #eval show IO Unit from do
  let body ← IO.ofExcept whileBody
  let ok ← emit "while_header.json" "loop_leaves" (toJson body)
  let b ← readGolden "while_header.json" "loop_leaves"
  let l ← IO.ofExcept (Certify.Loop.Leaves.LoopLeaves.ofBody b)
  let some h := l.header | throw (IO.userError "no header")
  let words (ws : Array Certify.Loop.InferJson.WordJ) : IO (List WExpr) :=
    IO.ofExcept (ws.toList.mapM (·.toWExpr))
  IO.println (ok && b == toJson body && (← words h.exits) == exits && (← words h.steps) == steps &&
    (← words h.inits) == inits && h.names.toList == names && h.params.toList == params && exits.length == 2)

end Certify.Tests.Golden
