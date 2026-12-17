import Certify.Translation.PairSearch
import Certify.Translation.Proof
import Certify.Loop.Cut

/-!
# Checking a proposed source invariant

Share the cut-point sequent discharge tactic. It proves individual goals.
Separately require conversion from the re-computed source obligations to
this exact ordered list. Neither a duplicate nor an omitted goal is trusted.
-/

namespace Certify.Translation.Cyclic
open Lean Meta Elab Command
open Verify.LoopSource.Equiv

def declareSeqs (ns : Name) (qs : List Inv.Seq) : CommandElabM Unit := do
  let id := mkIdent ns
  let uniq := qs.eraseDups
  let terms ← liftTermElabM <| Certify.Loop.Obl.seqTerms uniq (qs.map uniq.idxOf)
  Certify.Loop.inNamespace id terms
  Certify.Loop.inNamespace id (← Certify.Loop.Obl.validCmds ns 0 1 true)
  Certify.Loop.inNamespace id #[← Certify.Loop.Obl.validOf ns "v"]

private def proveSeqs (hashes : Expr) (ns describe result : Name) (args : Array Expr) (qs : List Inv.Seq) :
    MetaM Expr := do
  let src := ns ++ `inferred
  liftM <| liftCommandElabM (declareSeqs src qs)
  let ss := mkConst (src ++ `ss)
  let ty := mkApp (mkConst ``List [0]) (mkConst ``Inv.Seq)
  let ok ← viaTables (ns ++ `source) hashes (mkApp (mkConst ``Option [0]) ty)
    (mkAppN (mkConst describe) args) (mkApp2 (mkConst ``Option.some [0]) ty ss)
  return mkAppN (mkConst result) (args ++ #[ss, ok, mkConst (src ++ `valid)])

def proveWhile (hashes : Expr) (ns : Name) (subject key tree : Expr) (p : Induction) : MetaM Expr :=
  proveSeqs hashes ns ``Subject.describeWhile ``Subject.sourceAt_while
    #[subject, key, toExpr p.wd, toExpr p.I, toExpr p.μ, tree] p.ss

deriving instance ToExpr for Paired.Hint

def provePair (hashes : Expr) (ns : Name) (subject key : Expr) (cut : Cut) (p : Paired.Plan) : MetaM Expr :=
  proveSeqs hashes ns ``Subject.describePair ``Subject.pairedEntry
    #[subject, key, Certify.Loop.cutExpr cut, toExpr p.path, toExpr p.loop, toExpr p.hint] p.ss

end Certify.Translation.Cyclic
