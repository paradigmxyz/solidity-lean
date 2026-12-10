import Certify.Shape.Common
import Certify.SpecToBytecode.Ctor
import Verify.Generic.CtorWords
import Verify.Generic.CtorLoop
import SolidCore.Refinement.Solar.AssembleCheckFast

/-! # `#certify shape "<request>"` for constructor arguments

The shape part (Certify/Shape/Part.lean) for a request with `constructor_widths`: shape_gen.py's
`Shape.lean` with `generic.ctor`, built by applying `Certify.SpecToBytecode.compiledArgs_of_refines`.
In namespace `<module>.Shape`: the declarations every shape module has (`declareBase`),
`contract_ok` (from the Lowering module's `ctorReturns_witness`), `claim` (on every argument list
of the parameters' widths on which the constructor returns, the compiled shape of SolidCore deployed
with those words) and `published` (the claim, and the witness argument list on which the
constructor returns). Separate from `Certify.Shape`: `Verify.Generic.CtorWords` and the call
route's `Verify.ShapeCall` declare the same auxiliary constant, so no module imports both. Module
plan: `NAME.Shape` is `import Certify.Shape.Ctor`, the Lowering module, `NAME.Proofs.Stages`, the
export's `Manifest` and `Bytecode`; then `#certify shape "<request>"`. -/

namespace Certify.Shape

open Lean Elab Command Meta Term Certify.Schema
open Certify.Stages (i num natList)

/-- The numbers of a `List Nat` literal. -/
partial def natListLit? (e : Expr) : Option (List Nat) :=
  let e := e.consumeMData
  if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then do
    let h ← natLit? (e.getArg! 1)
    let t ← natListLit? (e.getArg! 2)
    pure (h :: t)
  else none

/-- `#certify shape` with constructor arguments. -/
def shapeCtorPart : PartM Unit := do
  let req := (← read).req
  let widths := req.constructorWidths
  if widths.isEmpty then refusePart "input" "the request has no constructor widths: Certify.Shape's part composes it"
  unless req.tier == .compiled do
    refusePart "shape" "constructor arguments are composed on the compiled tier by this part"
  let r ← readRun
  let st ← readStages r
  let (route, cd, gasDoc, ctx?) ← readAsmCert
  if route == "K" then
    refusePart "shape" "the checker with constants known across blocks has no constructor-argument composition"
  if route == "XK" then
    refusePart "shape" "the checker with known contexts (route knownContexts) has no constructor-argument composition"
  let env ← getEnv
  let L := r.low
  for n in [`deployed_of, `ctorWidths, `storageOf, `check_stage0, `checkValue_stage0, `ctorReturns_witness] do
    unless env.contains (L ++ n) do
      refusePart "input" s!"{L ++ n} is not in the environment (the constructor-word Lowering module; a constructor whose erasure does not branch is not composed by this part)"
  -- The argument list the Lowering module proves the constructor returns on.
  let some wci := env.find? (L ++ `ctorReturns_witness) | refusePart "input" "unreachable"
  let some wit := natListLit? wci.type.getAppArgs.back! | refusePart "input" s!"{L}.ctorReturns_witness: not on a literal argument list"
  let ns := r.root ++ `Shape
  let aux := ns ++ `_aux
  let opens := #[i `SolidCore.Refinement, i `SolidCore.Refinement.Solar, i `SolarTV]
  let (K, baseNames) ← declareBase ns aux st route cd gasDoc ctx? opens
  let Lc := i (L ++ `contract?)
  let Lf := i (L ++ `fuel)
  let As : Array Ident := (Array.range widths.size).map fun k => i (Name.mkSimple s!"A{k}")
  let hs : Array Ident := (Array.range widths.size).map fun k => i (Name.mkSimple s!"h{k}")
  let AsT : Array Term := As.map fun a => ⟨a.raw⟩
  let wsT ← `([$AsT,*])
  let Kt := num K
  let concl ← `(∃ c, $Lc = .ok c ∧
      SolidCore.Refinement.Shapes.Compiled (solidCoreFromArgs callerAddress $Lf $wsT) c code
        (SolidCore.Refinement.Shapes.genericValid ($(i (L ++ `fns))) ($(i (L ++ `storageOf)) $wsT)) (fun _ => $Kt))
  let mut body ← `(Generic.CtorReturns $Lf $Lc $wsT → $concl)
  for k in (List.range widths.size).reverse do
    body ← `($(As[k]!) < 2 ^ $(num widths[k]!) → $body)
  let claimT ← `(∀ ($As* : Nat), $body)
  -- Every argument word below 2 ^ 256 and clean for the constructor's widths: the premises' bounds.
  let lifts ← hs.mapM fun h => `(tactic| exact Nat.lt_of_lt_of_le $h (Nat.pow_le_pow_right (by decide) (by decide)))
  let mut split ← `(tactic| (subst ha; $(lifts.back!)))
  for k in (List.range (widths.size - 1)).reverse do
    split ← `(tactic| (rcases ha with rfl | ha; $(lifts[k]!):tactic; $split))
  let bounds ← hs.mapM fun h => `(Nat.le_of_lt_succ $h)
  -- Each parameter's cleanness as its bound (`Generic.argOk_lt`) at the largest word of its bit
  -- width, `2 ^ N - 1`: an address's 160 bits and a narrow `uintN`'s, not only 256.
  let mut uws : Array Nat := #[]
  for b in widths do
    let w := 2 ^ b - 1
    if b ≤ 256 && !uws.contains w then uws := uws.push w
  let okLemmas ← uws.mapM fun w =>
    `(Lean.Parser.Tactic.simpLemma| Generic.argOk_lt (w := $(num w)) (h := by decide))
  let boundT ← if bounds.size == 1 then pure bounds[0]! else `(⟨$bounds,*⟩)
  let backend ← backendTerm st.backend aux
  let witT ← natList wit
  inNs ns opens do
    declare (ns ++ `contract_ok) "source" (← `(command|
      theorem $(i `contract_ok) : ∃ c, $Lc = .ok c := ($(i (L ++ `ctorReturns_witness))).imp fun _ h => h.1))
    declare (ns ++ `claim) "shape" (← `(command|
      theorem $(i `claim) : $claimT := by
        intro $As* $hs* hR
        have hall : ∀ a ∈ $wsT, a < 2 ^ 256 := by
          intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          $split:tactic
        have hcl : Generic.argsClean $(i (L ++ `ctorWidths)) $wsT = true := by
          simp only [Generic.argsClean, $(i (L ++ `ctorWidths)):ident, $okLemmas,*, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
          exact $boundT
        exact Certify.SpecToBytecode.compiledArgs_of_refines (wds := $(i (L ++ `ctorWidths))) (W := $(i (L ++ `ctorWrites)))
          (fun _ hc => ⟨($(i (L ++ `deployed_of)) hc).1, ($(i (L ++ `deployed_of)) hc).2.1⟩) (by decide)
          $(i (L ++ `check_stage0)) $(i (L ++ `checkValue_stage0)) $backend $(i (ns ++ `ends)) $(i (ns ++ `check_ok))
          $(i (ns ++ `gas_le)) (by decide) $wsT rfl hall hcl hR))
    declare (ns ++ `published) "shape" (← `(command|
      theorem $(i `published) : ($claimT) ∧ Generic.CtorReturns $Lf $Lc $witT :=
        ⟨$(i (ns ++ `claim)), $(i (L ++ `ctorReturns_witness))⟩))
  for n in baseNames ++ #[`contract_ok, `claim, `published] do recordDecl (ns ++ n)
  PartM.probe "gas_bound" (toJson K)

syntax "certify_shape_ctor_part " str : command
elab_rules : command
  | `(certify_shape_ctor_part $r) => runPart "shape" r.getString shapeCtorPart
macro_rules | `(#certify shape $r) => `(certify_shape_ctor_part $r)

end Certify.Shape
