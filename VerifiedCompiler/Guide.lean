import VerifiedCompiler.Compiler

/-!
Untrusted intermediate values for a faster reduction of the same claim.
Produce a flat stream of data tokens, never Lean text. A verifier checks
each tree against the literal source or candidate bytes before using it.
-/
open SolarTV WordVM EvmRules LedgerVM Harvest
open LedgerVM.Language

namespace VerifiedCompiler.Guide

private def op {α : Type} [Repr α] (tag : String) (x : α) : String :=
  tag ++ ((reprStr x).splitOn ".").getLast?.getD ""

private def signal : Signal → List String → List String
  | .arg i, ts => ("a" ++ toString i.val) :: ts
  | .literal w, ts => ("n" ++ toString w.toNat) :: ts
  | .unary k x, ts => op "u" k :: signal x ts
  | .binary k x y, ts => op "b" k :: signal x (signal y ts)
  | .triple k x y z, ts => op "t" k :: signal x (signal y (signal z ts))

private def stop : Harvest.Exit → List String → List String
  | .refuse, ts => "R" :: ts
  | .panic x, ts => "P" :: signal x ts
  | .give xs, ts => ("G" ++ toString xs.length) :: xs.foldr signal ts

private def tree : Tree → List String → List String
  | .halt x, ts => stop x ts
  | .ask c x y, ts => "Q" :: signal c (tree x (tree y ts))

private def plan : EffectTree.Plan → List String → List String
  | .finish x, ts => stop x ts
  | .branch c x y, ts => "Q" :: signal c (plan x (plan y ts))
  | .read b k r rest, ts =>
    ("L" ++ toString b) :: signal k (toString r.val :: plan rest ts)
  | .write b k v rest, ts =>
    ("S" ++ toString b) :: signal k (signal v (plan rest ts))
  | .digest xs r rest, ts =>
    ("D" ++ toString xs.length) :: xs.foldr signal (toString r.val :: plan rest ts)

private def pair (x y : Tree) := [tree x [], tree y []]

private def ordinary {α : Type} {f : Language.Front α} (k : Circuit f)
    (m : Image) (n : Nat) : Option (List (List String)) := do
  let layout := Steps.table f m.source
  return pair (← sourceTree k m.source layout) (← nativeTree m layout n)

private def propose (profile : String) (m : Image) (n : Nat) :
    Option (List (List String)) := do
  match profile with
  | "scalar" => ordinary (fast scalarFile) m n
  | "arithmetic" => ordinary (Width.Path.target (Width.Path.allWidths false)) m n
  | "packed" => ordinary (Packing.optimize (Width.Path.allWidths false)) m n
  | "product" => ordinary Product.compiler m n
  | "indexed" =>
    let p ← Indexed.read m.source
    return [tree (Indexed.compiler.tree p) []]
  | "keyed" =>
    let p ← Variable.parse m.source
    let hs := guesses ⟨Keyed.layout 0, p.entries⟩
    let x ← Reaching.sourceTree m.source p.field.base
    let y ← Reaching.targetTree m p.field.base hs n
    return pair x y
  | "nested" =>
    let p ← Cascades.sourceTree m.source
    return pair p.semantics (← Cascades.runCode m p n)
  | "vector" =>
    let p ← EffectTree.program ArrayReader.front m.source
    let q ← EffectTree.extract m n
    return [plan p [], plan q []]
  | _ => none

private def bytes (file : String) : IO Bytes := do
  return (← IO.FS.readBinFile file).data.toList.map UInt8.toBitVec

def prepare (profile source init code gas steps : String) : IO UInt32 := do
  let some g := gas.toNat? | throw <| IO.userError "invalid gas budget"
  let some t := steps.toNat? | throw <| IO.userError "invalid step budget"
  let m : Image := ⟨← bytes source, ⟨← bytes init, ← bytes code⟩, ⟨g,t⟩⟩
  for row in (propose profile m 800).getD [] do
    IO.println (String.intercalate " " row)
  return 0

end VerifiedCompiler.Guide

def main : List String → IO UInt32
  | [profile, source, init, code, gas, steps] =>
    VerifiedCompiler.Guide.prepare profile source init code gas steps
  | _ => throw <| IO.userError "usage: Guide.lean PROFILE SOURCE CREATION RUNTIME GAS STEPS"
