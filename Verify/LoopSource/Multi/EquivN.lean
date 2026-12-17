import Verify.LoopSource.Multi.EquivA
import Verify.LoopSource.Multi.RunN

/-!
# The source side of equivalence for a loop one block down

`srcShows_whileN`: `SrcShows` (`EquivA.lean`) for the front end's body shape, from `runtime_run_cleanN`, with the
observable the tree at the source's own end valuation (`srcVal … (bothGo bpre0 bpre)`).
-/

namespace Verify.LoopSource.Multi
open SolarTV SolarTV.Machine SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Solidity.Source Verify.LoopSource.Generic
open SolidCore.Refinement.Generic.Loop Verify.LoopSource.Invariant

/-- **The source shows its tree at its own end** on every valid call of a body whose loop is a block down. -/
theorem srcShows_whileN {c : SolidCore.Solidity.TypeCheck.CheckedContract} {sel : Nat}
    (hsel : sel < 2 ^ 32) {fn : FunctionDef}
    (hfind : c.core.findFunctionBySelector? sel = some fn) {ws : List Nat}
    (hw : widthsOf fn.params fn.paramAbiCleanups = some ws)
    (hret : fn.returns.all wordBinding = true) {wd : WhileData} {I : Val → Val → Prop}
    {μ : Val → Val → Nat} (ho : OblA { envOf c.core with facts := argFacts ws 0 } wd I μ)
    {n : Nat} {cnd : Expr} {body : Stmt} (hk : wd.k + loopFuel ≤ n)
    (hchk : checkA { envOf c.core with facts := argFacts ws 0 } wd cnd body = true)
    {f0 f : Stmt → SymState → Option Br}
    (hf0 : ∀ ctx s S b, f0 s S = some b →
      StmtRuns { envOf c.core with facts := argFacts ws 0 } (n + 2) ctx s S b)
    (hf : ∀ ctx s S b, f s S = some b →
      StmtRuns { envOf c.core with facts := argFacts ws 0 } (n + 1) ctx s S b)
    {pre0 pre post : List Stmt}
    (hbody : fn.body = .block (pre0 ++ [.block (pre ++ .whileLoop cnd body :: post)]))
    {S0 : SymState} {bpre0 bpre bpost bI bfull : Br}
    (hpre0 : eraseSeq f0 pre0 (initState fn).push = some bpre0) (hends0 : endsAt S0 bpre0 = true)
    (hpre : eraseSeq f pre S0.push = some bpre) (hends : endsAt wd.S1 bpre = true)
    (hpost : eraseSeq f post (wd.H { envOf c.core with facts := argFacts ws 0 }) = some bpost)
    (hbelow0 : condsBelow (wd.base { envOf c.core with facts := argFacts ws 0 }) bpre0 = true)
    (hbelow : condsBelow (wd.base { envOf c.core with facts := argFacts ws 0 }) bpre = true)
    (hI : bpre.bind (fun _ => some bpost) = some bI)
    (hfull : bpre0.bind (fun _ => some (bI.mapS SymState.pop)) = some bfull)
    {T : Tree} (hT : brTree fn (argFacts ws 0) (bfull.mapS SymState.pop) = some T) :
    SrcShows (n + 3) c sel fn ws (fun ρ => (T.eval (srcVal { envOf c.core with facts := argFacts ws 0 }
      wd (bothGo bpre0 bpre) ρ)).obs) := by
  intro σ args ⟨hlen, hargs, hclean⟩
  have hdec := decode_args hw args hlen hargs
  rw [ite_eq_left hclean] at hdec
  exact runtime_run_cleanN hsel hfind hw hret ho hk hchk hf0 hf hbody hpre0 hends0 hpre hends hpost
    hbelow0 hbelow hI hfull hT args hlen hargs hclean hdec

/-- info: 'Verify.LoopSource.Multi.srcShows_whileN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms srcShows_whileN

end Verify.LoopSource.Multi
