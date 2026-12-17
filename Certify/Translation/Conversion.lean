import Certify.Translation.LinkClaim
import Certify.Translation.Install
import Certify.Translation.While
import Certify.Translation.Paired
import Certify.Translation.SourceFile
import Verify.VC.KernelIdx
import SolidCore.Refinement.KernelCopies
import SolidCore.Refinement.KernelRfl

/-!
# Checking selectors and event topics once

A source file may use the same hash computations in its type checker, its
constructor and several entry points. The fast functions here are *parameters*
to conversions in the library. The kernel requires actual equations to
instantiate them. Only the tables and their proofs depend on the input.
No selector or event hash is trusted.
-/

namespace Certify.Translation.Conversion
open Lean Meta SolidCore.Refinement.Kernel SolidCore.Solidity.Source

structure Hashes where
  selector : String → Nat
  topic : String → Nat
  selectorEq : ABI.selectorFromSignature = selector
  topicEq : Keccak.digestWord = topic

theorem Hashes.selector.eq (p : Hashes) : ABI.selectorFromSignature = p.selector :=
  p.selectorEq

theorem Hashes.topic.eq (p : Hashes) : Keccak.digestWord = p.topic :=
  p.topicEq

/-- Hash maps use an independent conversion, valid on either word width. -/
def Hashes.bucket (_ : Hashes) := @SolidCore.Verify.VC.mkIdxK

theorem Hashes.bucket.eq (p : Hashes) : @Std.DHashMap.Internal.mkIdx = p.bucket :=
  SolidCore.Verify.VC.mkIdx_eq

def Hashes.direct : Hashes := ⟨_, _, rfl, rfl⟩

/-- Compile the conversion DAG once for the library. Affected definitions
and their equations are functions of `p`; unaffected ones are shared as
before. Each root is the original computation, not a relaxed check. -/
private def prefixName := `Certify.Translation.Conversion.Shared

set_option maxHeartbeats 5500000 in
run_cmd Lean.Elab.Command.liftTermElabM do
  let subst := Std.HashMap.ofList [
    (``ABI.selectorFromSignature, ``Hashes.selector),
    (``Keccak.digestWord, ``Hashes.topic),
    (``Std.DHashMap.Internal.mkIdx, ``Hashes.bucket)]
  withLocalDeclD `p (mkConst ``Hashes) fun p => do
    let copies : StateRefT SubstState MetaM Unit := do
      for checker in [``Subject.check, ``Subject.checkedCore, ``Subject.loweringCore,
                      ``Subject.installCheck, ``Link.check, ``Link.installedMap, ``Link.written,
                      ``Subject.ready, ``Subject.lowering,
                      ``Subject.describes, ``Subject.describeWhile, ``Subject.describePair,
                      ``SourceFile.resolve, ``Policy.initialSlots] do
        let some _ ← cloneSubst (mkConst checker)
          | throwError "missing conversion for {checker}"
        pure ()
    copies.run' { pre := prefixName, modPre := prefixName, subst, params := #[p] }

/-- Instantiate the conversion equation for this operation. -/
private def converted (hashes term : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let .const f [] := term.getAppFn | throwError "expected a monomorphic checker"
  let key := cloneName f []
  let name := if (← getEnv).contains (prefixName ++ key) then prefixName ++ key else key
  let eq := mkConst (eqName name)
  let mut h := if (← inferType eq).isForall then mkApp eq hashes else eq
  for arg in term.getAppArgs do h ← mkCongrFun h arg
  let some (_, _, fast) := (← inferType h).eq? | throwError "missing checker equation"
  return (fast, h)

/-- Both sides build the same abstract map. Check the two conversions
against one another without computing a native string hash. -/
def agreement (hashes type lhs rhs : Lean.Expr) : MetaM Lean.Expr := do
  let (a, ha) ← converted hashes lhs
  let (b, hb) ← converted hashes rhs
  let back := mkApp4 (mkConst ``Eq.symm [1]) type rhs b hb
  return mkAppN (mkConst ``Eq.trans [1]) #[type, lhs, a, rhs, ha, back]

/-- The generated proof is checked against the original term and the exact
result, not just its replacement. The `Eq.refl` on the right requires full
kernel conversion. -/
def equality (hashes type term expected : Lean.Expr) : MetaM Lean.Expr := do
  let (fast, h) ← converted hashes term
  let yes := mkApp2 (mkConst ``Eq.refl [1]) type expected
  return mkAppN (mkConst ``Eq.trans [1]) #[type, term, fast, expected, h, yes]

theorem check (s : Subject)
    (h : Shared.Certify.Translation.Subject.check.kclone Hashes.direct s = true) :
    s.check = true :=
  (congrFun (Shared.Certify.Translation.Subject.check.kclone.eq Hashes.direct) s).trans h

theorem install (s : Subject) (x : CreationInput)
    (h : Shared.Certify.Translation.Subject.installCheck.kclone Hashes.direct s x = true) :
    s.installCheck x = true :=
  (congrFun (congrFun (Shared.Certify.Translation.Subject.installCheck.kclone.eq
    Hashes.direct) s) x).trans h

/-- info: 'Certify.Translation.Conversion.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check

/-- info: 'Certify.Translation.Conversion.install' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms install

end Certify.Translation.Conversion
