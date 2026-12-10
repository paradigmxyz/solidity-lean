import Certify.Loop.Leaves
import Certify.Loop.InferJson
import Certify.Loop.Cut

/-! Tests of the loop route's schema documents against the schema crate's fixtures
(`crates/certify-schema/tests/fixtures`): the `loop_leaves` Lean writes for the fixture's leaves
is the fixture's body, field for field; the fixture is checked against the shape the while route's
source writer (`whileSource`) gives its documents; and the fixture's `loop_candidate` reads as the
invariants it spells. -/

open Lean SolidCore.Refinement.Generic Verify.LoopSource.Equiv Verify.LoopSource.Equiv.Inv

/-- The fixture's leaves (`Bump.bump`): one case `arg 0 ≠ 0`, the entry back with `0`, the
iteration that exits with a plain success when `arg 0 = 0`, over two header words. -/
def fixtureCut : Cut where
  fn := 0
  head := 1
  ids := []
  mem := []
  writes := []
  nhw := 2
  cases := [[(WExpr.arg 0, true)]]
  fuel := 0

open Certify.Loop.Leaves in
/-- The fixture's header (the while route's source loop): two names, one parameter, and an exit
word, a step and an initial word per name. -/
def fixtureHeader : WhileHeaderJ :=
  { names := #["i", "s"], params := #["n"], exits := #[wordJ (.arg 0), wordJ (.arg 1)],
    steps := #[wordJ (.bin .add (.arg 1) (.lit 1)), wordJ (.bin .add (.arg 2) (.arg 1))],
    inits := #[wordJ (.lit 0), wordJ (.lit 0)] }

/-- The fixture's target tree: a success writing the second header word to slot `0`. -/
def fixtureTree : Tree := .halt true [] [(.lit 0, .arg 2)] []

/-- info: true -/
#guard_msgs in #eval show IO Unit from do
  let p : System.FilePath := "Certify/Tests/fixtures/loop_leaves.json"
  let fixture ← Certify.Schema.readChecked p "loop_leaves" (Certify.Sha256.hexDigest (← IO.FS.readBinFile p))
  let body ← IO.ofExcept (Certify.Loop.Leaves.body (some "Bump.bump") 0 1807200729 1 fixtureCut.nhw fixtureCut.cases
    [([], .back [.lit 0])] [([(.arg 0, false)], .exit (.halt true [] [] []))] (some fixtureTree) "while source"
    (some fixtureHeader))
  IO.println (toJson body == fixture &&
    (Certify.Schema.checkForm "loop_leaves" Certify.Schema.Form.loopLeaves (toJson body)).isOk)

open Certify.Loop.Leaves in
/-- Where a `while source` body departs from the shape `Certify.Loop.Leaves.whileSource` writes: a
header of `nhw` names, exits, steps and inits; the two cases of the loop condition; the entry back
with the inits; the iteration's first leaf exiting with header word `j` (`arg (nargs + j)`) written to
slot `j` and its last leaf back with the steps; and the target tree writing exit word `j` to slot
`j`. -/
def whileSourceDepartures (b : LoopLeaves) : List String := Id.run do
  let h := b.header.getD default
  let halt (ws : Array (Certify.Loop.InferJson.WordJ × Certify.Loop.InferJson.WordJ)) : TreeJ :=
    .halt true #[] ws 0
  let mut out := []
  for (k, n) in [("names", h.names.size), ("exits", h.exits.size), ("steps", h.steps.size),
      ("inits", h.inits.size)] do
    unless n == b.nhw do out := out ++ [s!"header.{k}: {n} words, nhw {b.nhw}"]
  unless b.cases.size == 2 do out := out ++ [s!"cases: {b.cases.size}, not the condition's two"]
  unless b.entry.map (toJson ·.out) == #[toJson (OutJ.back h.inits)] do
    out := out ++ ["entry: not one leaf back with the inits"]
  let it := b.iteration
  let hdr := (List.range b.nhw).toArray.map fun j => (wordJ (.lit j), wordJ (.arg (b.nargs + j)))
  unless it[0]?.map (toJson ·.out) == some (toJson (OutJ.exit (halt hdr))) do
    out := out ++ ["iteration: the first leaf does not exit writing the header words"]
  unless it.back?.map (toJson ·.out) == some (toJson (OutJ.back h.steps)) do
    out := out ++ ["iteration: the last leaf is not back with the steps"]
  let tgt := ((List.range b.nhw).zip h.exits.toList).toArray.map fun (j, e) => (wordJ (.lit j), e)
  unless b.tree.map toJson == some (toJson (halt tgt)) do out := out ++ ["tree: does not write the exit words"]
  return out

-- Lean's own while-source shape (the golden document, as `whileSource` writes it) has none.
/-- info: [] -/
#guard_msgs in #eval show IO Unit from do
  let p : System.FilePath := "Certify/Tests/golden/while_header.json"
  let b ← Certify.Schema.readChecked p "loop_leaves" (Certify.Sha256.hexDigest (← IO.FS.readBinFile p))
  IO.println (whileSourceDepartures (← IO.ofExcept (Certify.Loop.Leaves.LoopLeaves.ofBody b)))

-- The schema's fixture is illustrative: it reads under the form, but is not a while source
-- `whileSource` would write (its header is the writer's; its leaves and tree are not).
/-- info: [cases: 1, not the condition's two, entry: not one leaf back with the inits, iteration: the first leaf does not exit writing the header words, iteration: the last leaf is not back with the steps, tree: does not write the exit words] -/
#guard_msgs in #eval show IO Unit from do
  let p : System.FilePath := "Certify/Tests/fixtures/loop_leaves.json"
  let b ← Certify.Schema.readChecked p "loop_leaves" (Certify.Sha256.hexDigest (← IO.FS.readBinFile p))
  IO.println (whileSourceDepartures (← IO.ofExcept (Certify.Loop.Leaves.LoopLeaves.ofBody b)))

-- The leaves of a route without a header write `header` as `null`, and still have every field.
/-- info: true -/
#guard_msgs in #eval show IO Unit from do
  let body ← IO.ofExcept (Certify.Loop.Leaves.body (some "Bump.bump") 0 1807200729 1 fixtureCut.nhw fixtureCut.cases
    [([], .back [.lit 0])] [([(.arg 0, false)], .exit (.halt true [] [] []))] (some (.halt true [] [] [])) "erasure")
  IO.println (body.header.isNone &&
    (Certify.Schema.checkForm "loop_leaves" Certify.Schema.Form.loopLeaves (toJson body)).isOk)

/-- An output byte the schema's `u8` cannot hold is refused. -/
example : (Certify.Loop.Leaves.obyteJ (.lit 256)).isOk = false := by decide

/-- info: true -/
#guard_msgs in #eval show IO Unit from do
  let p : System.FilePath := "Certify/Tests/fixtures/loop_candidate.json"
  let b ← Certify.Schema.readChecked p "loop_candidate" (Certify.Sha256.hexDigest (← IO.FS.readBinFile p))
  let (src, mir) ← IO.ofExcept (Certify.Loop.InferJson.candidateOfDocument b)
  IO.println (src == some ([.le (.init 0) (.arg 0)], .arg 0) &&
    mir == ([.or (.fact .caller true) (.lt (.lit 1) (.arg 0))], .arg 0))

-- The schema's `mod` (2.4) is the fragment's `BinOp.mod` both ways: a word `"op": "mod"` converts to
-- it, and Lean writes it back as `"mod"`; as the MIR's `MOD`, the cut certificate's facts take it.
/-- info: true -/
#guard_msgs in #eval show IO Unit from do
  let j := Json.mkObj [("bin", Json.mkObj [("a", "caller"), ("b", "caller"), ("op", "mod")])]
  let w ← IO.ofExcept (fromJson? j : Except String Certify.Loop.InferJson.WordJ)
  let e ← IO.ofExcept w.toWExpr
  IO.println (e == .bin .mod .caller .caller &&
    (toJson (Certify.Loop.InferJson.WordJ.ofWExpr e)).compress == j.compress &&
    Certify.Loop.binOpOf? .mod == some .mod)
