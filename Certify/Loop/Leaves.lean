import Certify.Loop.While
import Certify.Loop.InferJson
import Certify.Schema.Document

/-!
# `loop_leaves`: a loop function's cut-point leaves, as the schema's document (2.4)

What Lean computes of a loop function for the driver's invariant inference, which reads it and
writes the function's `loop_candidate`: the cut certificate's `cases`, the leaves of the check
from the entry to the header (`entry`) and of one iteration (`iteration`), and the outcomes the
route states the loop against (`tree`): the erased tree (`tree_source` `erasure`, as
`GenInfer.exportLeaves` wrote it) or the while erasure's tree (`while`, `GenWhile.probe`'s MIR
file). The words, formulas, leaves and trees are the schema's (`crates/certify-schema/src/
invariant.rs`), constructor for constructor: externally tagged, fields by name, numbers that may
exceed `2 ^ 53` (`lit`'s `n`, `init`'s `slot`) as decimal strings, a log as its count.

The values are computed by the same functions the obligation modules check (`Cut.check`,
`srcOfErasure`, `whileData`), evaluated in the interpreter; nothing here is trusted: the
candidates the inference writes are checked by the kernel in the obligation modules.

The while route has a second document, `GenWhile.probe`'s source file (`whileSource`): the source
loop as a cut-point system over the source header's words, with the target tree writing the exit
words (`tree_source` `while source`) and the header (`WhileHeader`): its names, the function's
parameters, the exit words (`exits`, one per header word), the steps and the initial words, built as
`GenWhile.srcJson` builds them. Every field is written, `null` when it has no value.
-/

namespace Certify.Loop.Leaves

open Lean SolidCore.Refinement.Generic Verify.LoopSource.Equiv
open Certify.Loop.InferJson (WordJ)

/-! ## The document, as the schema writes it -/

/-- A path fact (`invariant::Fact`). -/
structure FactJ where
  e : WordJ
  b : Bool
  deriving FromJson, ToJson, Repr, Inhabited

/-- An output byte (`invariant::OByte`); a literal is a byte. -/
inductive OByteJ where
  | lit (b : Nat)
  | byteOf (e : WordJ) (i : Nat)
  deriving FromJson, ToJson, Repr, Inhabited

/-- The outcomes (`invariant::Tree`): a log as its count. -/
inductive TreeJ where
  | halt (ok : Bool) (out : Array OByteJ) (writes : Array (WordJ × WordJ)) (logs : Nat)
  | ite (c : WordJ) (t e : TreeJ)
  deriving FromJson, ToJson, Repr, Inhabited

/-- Where a leaf goes (`invariant::Out`). -/
inductive OutJ where
  | exit (tree : TreeJ)
  | back (words : Array WordJ)
  deriving FromJson, ToJson, Repr, Inhabited

/-- A leaf: its facts and where it goes (`invariant::Leaf`). -/
structure LeafJ where
  facts : Array FactJ
  out : OutJ
  deriving FromJson, ToJson, Repr, Inhabited

/-- The while route's source header (`invariant::WhileHeader`). -/
structure WhileHeaderJ where
  names : Array String
  params : Array String
  exits : Array WordJ
  steps : Array WordJ
  inits : Array WordJ
  deriving FromJson, ToJson, Repr, Inhabited

/-- A `loop_leaves` document's body (`invariant::LoopLeaves`). -/
structure LoopLeaves where
  «function» : Option String
  selector : Nat
  loop : Nat
  nargs : Nat
  nhw : Nat
  cases : Array (Array FactJ)
  entry : Array LeafJ
  iteration : Array LeafJ
  tree : Option TreeJ
  tree_source : Option String
  header : Option WhileHeaderJ
  deriving FromJson, ToJson, Repr, Inhabited

/-- A `loop_leaves` document's body, after checking its whole shape (`Schema.Form.loopLeaves`). -/
def LoopLeaves.ofBody (body : Json) : Except String LoopLeaves := do
  Certify.Schema.checkForm "loop_leaves" Certify.Schema.Form.loopLeaves body
  fromJson? body

/-! ## From the fragment's values -/

/-- A word (`WExpr`). -/
def wordJ : WExpr → WordJ := WordJ.ofWExpr

/-- An output byte (`OByte`); a literal must be a byte. -/
def obyteJ : OByte → Except String OByteJ
  | .lit b => if b < 256 then .ok (.lit b) else .error s!"output byte {b} is not below 256"
  | .byteOf e i => .ok (.byteOf (wordJ e) i)

/-- The outcomes (`Tree`). -/
def treeJ : Tree → Except String TreeJ
  | .halt ok out ws ls => do
    return .halt ok (← out.toArray.mapM obyteJ) (ws.toArray.map fun w => (wordJ w.1, wordJ w.2)) ls.length
  | .ite c t e => do return .ite (wordJ c) (← treeJ t) (← treeJ e)

/-- Path facts. -/
def factsJ (K : Facts) : Array FactJ :=
  K.toArray.map fun p => { e := wordJ p.1, b := p.2 }

/-- A leaf: its facts and where it goes. -/
def leafJ (l : Facts × Out) : Except String LeafJ := do
  let out ← match l.2 with
    | .exit T => pure (OutJ.exit (← treeJ T))
    | .back hs => pure (OutJ.back (hs.toArray.map wordJ))
  return { facts := factsJ l.1, out }

/-- The document's body: the leaves of the loop `loop`, its index in the contract's
`source_facts.loops` as the request's route names it. -/
def body (fn : Option String) (loop sel nargs nhw : Nat) (cases : List Facts) (le li : List (Facts × Out))
    (T : Option Tree) (src : String) (header : Option WhileHeaderJ := none) : Except String LoopLeaves := do
  return { «function» := fn, selector := sel, loop, nargs, nhw,
           cases := cases.toArray.map factsJ,
           entry := ← le.toArray.mapM leafJ, iteration := ← li.toArray.mapM leafJ,
           tree := ← T.mapM treeJ, tree_source := some src, header }

/-- The erasure route's leaves (`GenInfer.exportLeaves`'s checks and reasons, in its order). -/
def erasure (stage0 : SolarTV.MIR.Lowered.Module) (cut : Cut) (c? : GenObl.Checked) (sel nargs fuel : Nat)
    (fn : Option String) (loop : Nat) : Except String LoopLeaves := do
  let cfg := Certify.Loop.Obl.cfgOf stage0 cut c? sel nargs fuel
  let some (le, li) := cfg.cut.check .off cfg.stage0 cfg.sel cfg.nargs
    | throw "cut.check is none: the certificate does not match the MIR"
  let src ← GenObl.srcOfErasure cfg
  body fn loop sel nargs cut.nhw cut.cases le li (some src.T) "erasure"

/-- The while route's MIR leaves with the while erasure's tree (`GenWhile.probe`'s MIR file, its
checks and reasons, in its order). -/
def «while» (stage0 : SolarTV.MIR.Lowered.Module) (cut : Cut) (c? : GenObl.Checked) (sel nargs fuel : Nat)
    (fn : Option String) (loop : Nat) : Except String LoopLeaves := do
  let cfg := Certify.Loop.Obl.cfgOf stage0 cut c? sel nargs fuel
  let (_, _, _, _, Te) ← Verify.LoopSource.Invariant.GenWhile.whileData cfg
  let some (le, li) := cfg.cut.check .off cfg.stage0 cfg.sel cfg.nargs
    | throw "cut.check is none: the certificate does not match the MIR"
  body fn loop sel nargs cut.nhw cut.cases le li (some (GenObl.loopTree Te)) "while"

/-- The while route's source loop as a cut-point system (`GenWhile.probe`'s source file, as
`GenWhile.srcJson` builds it): entry, the words before the loop; iteration, a zero condition exits
with the header words written to slots `0, 1, …`, a guard that fires reverts, else the step; the
target tree writing the exit words; and the header. -/
def whileSource (stage0 : SolarTV.MIR.Lowered.Module) (cut : Cut) (c? : GenObl.Checked) (sel nargs fuel : Nat)
    (fn : Option String) (loop : Nat) : Except String LoopLeaves := do
  let cfg := Certify.Loop.Obl.cfgOf stage0 cut c? sel nargs fuel
  let (E, fd, wd, _, _) ← Verify.LoopSource.Invariant.GenWhile.whileData cfg
  let b := wd.base E
  let len := wd.len
  let steps := Verify.LoopSource.Invariant.GenWhile.stepsOf wd
  let inits := Verify.LoopSource.Invariant.GenWhile.initsOf wd
  let hdr : Writes := (List.range len).map fun j => (.lit j, .arg (b + j))
  let tgt : Writes := (List.range len).map fun j => (.lit j, wd.exitθ j)
  let le : List (Facts × Out) := [(E.facts, .back inits)]
  let gli : List (Facts × Out) := (List.range wd.gs.length).map fun i =>
    ([(wd.c, true)] ++ (wd.gs.take i).map (·, false) ++ [(wd.gs.getD i (.lit 0), true)],
      .exit (.halt false [] [] []))
  let li : List (Facts × Out) := [([(wd.c, false)], .exit (.halt true [] hdr []))] ++ gli ++
    [([(wd.c, true)] ++ wd.gs.map (·, false), .back steps)]
  let cases : List Facts := [[(wd.c, true)], [(wd.c, false)]]
  let header : WhileHeaderJ := {
    names := (Verify.LoopSource.Invariant.GenWhile.namesOf wd.S1).toArray,
    params := (fd.params.map (·.name)).toArray,
    exits := wd.exit.toArray.map wordJ, steps := steps.toArray.map wordJ, inits := inits.toArray.map wordJ }
  body fn loop sel b len cases le li (some (.halt true [] tgt [])) "while source" (some header)

end Certify.Loop.Leaves
