import Certify.Translation.While
import Verify.LoopSource.Invariant.Discover
import Certify.Loop.Obl

/-!
# Finding invariants for two independently checked loops

Use the source interpreter and MIR cut to propose data for separate
inductive proofs. The source and MIR need not have the same header size,
slot order, comparisons or temporary words. They must agree on the same
tree. All guesses, including the exit and the number of fresh words, are
checked in the kernel, independently of trace generation.
-/

namespace Certify.Translation.Cyclic
open SolidCore.Solidity SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Refinement.Universal Verify.LoopSource Verify.LoopSource.Equiv
open Verify.LoopSource.Invariant.GenWhile

structure Induction where
  wd : Invariant.WhileData
  I : List Inv.F
  μ : WExpr
  ss : List Inv.Seq

/-- Extend the existing candidate pool with bounds on increasing words
and conserved sums of words moving in opposite directions. Integer
equality (not equality modulo the word size) rules out wraparound. -/
def directions (n count : Nat) (le li : List (Facts × Out)) : List Inv.F × List WExpr := Id.run do
  let some (_, initial) := Inv.entryOf le | return ([], [])
  let back := Inv.backs li
  if back.isEmpty then return ([], [])
  let ks := List.range count
  let up := ks.filter fun i => Inv.steps n li i 1
  let down := ks.filter fun i =>
    back.all fun b => b.2[i]? == some (.bin .sub (Inv.hw n i) (.lit 1))
  let sums := up.flatMap fun i => down.filterMap fun j => do
    return Inv.F.lin (Inv.hw n i) (← initial[i]?) (← initial[j]?) (Inv.hw n j)
  let bounds := (back.flatMap (·.1)).filterMap fun p =>
    match p with
    | (.bin .lt (.arg i) e, true) =>
      if n ≤ i ∧ i - n ∈ up then some (WExpr.arg i, e) else none
    | (.bin .gt e (.arg i), true) =>
      if n ≤ i ∧ i - n ∈ up then some (WExpr.arg i, e) else none
    | _ => none
  return (sums ++ bounds.map (fun (x, y) => .le x y),
    down.map (Inv.hw n) ++ bounds.map (fun (x, y) => .bin .sub y x))

/-- The loop's condition and step supply a cut on the source side too.
Check every arithmetic guard, even if the compiler eliminated it. -/
def sourcePlan (E : EraseEnv) (wd : Invariant.WhileData) : Except String Induction := do
  let n := wd.base E
  let le := [(E.facts, Out.back (initsOf wd))]
  let li := [((wd.c, true) :: wd.gs.map (·, false), Out.back (stepsOf wd))]
  let (fs, ms) := directions n wd.len le li
  let vals := Inv.traceVals n le li (smallCalls n) 20
  let I := ((Inv.cands n wd.len le li ++ fs).filter fun h => vals.all (Inv.holdsB · h)).eraseDups
  let some μ := (Inv.measures n li ++ ms).find? fun e =>
      vals.all fun σ => match Inv.leafAt σ li with
        | some (.back hs) => decide ((Inv.sub n hs e).eval σ < e.eval σ)
        | _ => true
    | throw "no decreasing source measure"
  let some ss := Invariant.whileSeqs E wd I μ
    | throw "fresh source words escape the loop"
  return ⟨wd, I, μ, ss⟩

def whileGoal (m : SolarTV.MIR.Lowered.Module) (cut : Cut) (c : TypeCheck.CheckedContract)
    (k : Subject.Key) (fuel : Nat) : Except String (Certify.Loop.Obl.Goal × Induction) := do
  let some fn := c.core.findFunctionBySelector? k.1 | throw "no source function"
  let some widths := widthsOfT fn.params fn.paramAbiCleanups | throw "unsupported ABI"
  let K := callerFact :: argFacts widths 0
  let E := { envOf c.core with facts := K }
  let some (.inl (S, cnd, body)) := findLoop E 64 64 [fn.body] (initFrom fn)
    | throw "no reachable while loop"
  let initial ← dataOf E S cnd body
  let wd := { initial with exit := ← exitOf E initial }
  let some b := Invariant.eraseWhile E wd fuel fn.body (initFrom fn) | throw "while erasure"
  let some out := brTreeR fn K b | throw "unsupported return"
  let Te := paramGuards widths 0 out
  let induction ← sourcePlan E wd
  let some (le, li) := cut.check .off m k.1 k.2 | throw "invalid lowered cut"
  return (⟨le, li, b, Te, GenObl.loopTree Te⟩, induction)

def planWhile (m : SolarTV.MIR.Lowered.Module) (cut : Cut) (c : TypeCheck.CheckedContract)
    (k : Subject.Key) (fuel : Nat) : Except String (Certify.Loop.Obl.Plan × Induction) := do
  let (g, induction) ← whileGoal m cut c k fuel
  let (extras, ranks) := directions k.2 cut.nhw g.le g.li
  let plan ← Certify.Loop.Obl.planFor k.2 cut g.le g.li g.b g.Te g.T
    (smallCalls k.2) extras ranks
  return (plan, induction)

end Certify.Translation.Cyclic
