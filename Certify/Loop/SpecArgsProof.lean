import Certify.Loop.ResourcesCore
import SolidCore.Refinement.KernelRfl

/-!
# `certify_loop_spec_args_proof` and `certify_loop_spec_args_final`

The command forms of solar's `loop_final.py` `spec_args_modules` proof and final modules
(`NAME.SpecArgs.Proof`, `NAME.SpecArgs.Final`):

* `certify_loop_spec_args_proof`: `creation_at` (the symbolic creation frame on this run's init code,
  one kernel evaluation for every word), `creation_store` (the creation's storage is SolidCore's
  constructor storage on the same word: `Sym.storesAgree`, kernel-checked, and
  `Sym.storeOf_eq_storageOf`), `valid_eq` and `claim` (`LoopSpecArgs.holds_args` and `nonvac_args`
  over the constructor's storage, rewritten to the creation's). The same names, statements and tactic
  scripts as the Python's text, except that `hcl`'s simp set also has `Generic.argOk_max`: at this
  solidity-lean (`argOk` no longer unfolds to a `decide`) the Python's `simp only [argsClean, ..]; omega`
  leaves `argOk` and `omega` fails, so loop_final.py's module does not build.
* `certify_loop_spec_args_final`: `<statement ns>.final`, the statement's three conjuncts from
  `bound`, the loop final and `claim`; refused unless it depends on Lean's three axioms only.
-/

namespace Certify.Loop.SpecArgsProof

open Lean Elab Command
open Certify.Loop

set_option hygiene false

/-- `_root_.<s>`. -/
def rootId (s : String) : Ident := mkIdent (`_root_ ++ s.toName)

/-- `certify_loop_spec_args_proof`'s input. -/
structure ProofInput where
  /-- The proof's namespace, `Certified.<name>.SpecArgs.Proof`. -/
  ns : String
  /-- The statement's namespace, `Certified.<name>.SpecArgs.Final`. -/
  statement : String
  /-- The bridge's module namespace, `Certified.<name>.LoopSpecArgs`. -/
  lsa : String
  contract : String
  /-- `Certified.<name>.Src.importedSourceUnit`. -/
  source : String
  /-- `Certified.<name>.gen.<C>.Spec.<C>`. -/
  bundle : String
  deriving FromJson, Repr, Inhabited

def runProof (j : Json) : CommandElabM Unit := do
  let r : ProofInput ← decode "spec_args" j
  let S (s : String) := mkIdent (r.statement ++ "." ++ s).toName
  let L (s : String) := mkIdent (r.lsa ++ "." ++ s).toName
  let Y (s : String) := rootId ("Verify.Lifecycle.Creation.Sym." ++ s)
  let B := rootId r.bundle
  let specs := rootId (r.bundle ++ ".spec.specs")
  let src := rootId r.source
  let cname := Syntax.mkStrLit r.contract
  -- The proofs' recursion depth, never above the request's.
  let depthT := Syntax.mkNumLit (toString (← recDepthBudget 100000))
  let cmds : Array (String × Syntax) ← liftMacroM do
    let mut out : Array (String × Syntax) := #[]
    out := out.push ("allB_eq", ← `(command| set_option maxRecDepth $depthT in
      theorem allB_eq : $(Y "allArgsCheck") $(S "frameFuel") $(S "init") 1 = true := by decide +kernel))
    out := out.push ("pre_nil", ← `(command| set_option maxRecDepth $depthT in
      theorem pre_nil : $(Y "specPre") $(S "frameFuel") $(S "init") 1 = [] := by decide +kernel))
    out := out.push ("code_consts", ← `(command| set_option maxRecDepth $depthT in
      theorem code_consts : $(Y "consts") ($(Y "specCode") $(S "frameFuel") $(S "init") 1) = some $(S "code.data.toList") := by
        decide +kernel))
    out := out.push ("creation_at", ← `(command|
      theorem creation_at {A0 : Nat} (hA0 : A0 < 2 ^ 256) :
          SolidCore.Refinement.Deploys (Verify.Lifecycle.initArgs $(S "init") [A0]) $(S "code") ($(S "creationStore") A0) := by
        have h := $(Y "deploys_allArgs") allB_eq [BitVec.ofNat 256 A0] rfl (by rw [pre_nil]; intro e he; cases he)
        rw [$(Y "codeOf_of_consts"):term code_consts,
          $(Y "ba_ext"):term (a := $(Y "ba") $(S "code.data.toList")) (b := $(S "code")) ($(Y "ba_data") _)] at h
        simpa only [$(S "creationStore"):term, List.map_cons, List.map_nil, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA0] using h))
    out := out.push ("agreeV", ← `(command|
      def agreeV : Bool := $(Y "storesAgree") ($(Y "specStore") $(S "frameFuel") $(S "init") 1) $(L "ctorWrites")))
    out := out.push ("agree_eq", ← `(command| kernel_rfl agree_eq agreeV true))
    out := out.push ("creation_store", ← `(command|
      theorem creation_store {A0 : Nat} (hA0 : A0 < 2 ^ 256) : $(S "creationStore") A0 = $(L "storageOf") [A0] := by
        have h := $(Y "storeOf_eq_storageOf") agree_eq [BitVec.ofNat 256 A0]
        simpa only [$(S "creationStore"):term, List.map_cons, List.map_nil, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA0, $(L "storageOf"):term] using h))
    out := out.push ("valid_eq", ← `(command|
      theorem valid_eq {A0 : Nat} (hA0 : A0 < 2 ^ 256) : $(S "valid") A0 = $(L "validArgs") [A0] := by
        unfold $(S "valid"):ident
        rw [creation_store hA0]
        rfl))
    out := out.push ("claim", ← `(command| set_option maxRecDepth $depthT in
      theorem claim (A0 : Nat) (hA0 : A0 < 2 ^ 256) :
          SolidCore.Refinement.Deploys (Verify.Lifecycle.initArgs $(S "init") [A0]) $(S "code") ($(S "creationStore") A0) ∧
            ∃ c, _root_.SolidCore.Solidity.TypeCheck.CheckedInput.contract $src $cname = .ok c ∧
              SolidCore.Spec.Holds (SolidCore.Refinement.solidCoreFromArgs SolidCore.Refinement.callerAddress (2 ^ 256 + 8) [A0]) c
                ($(S "valid") A0) $B SolidCore.Refinement.Shapes.ctxOfCall SolidCore.Refinement.Shapes.idStep ∧
              ∃ call, $(S "valid") A0 call ∧ ∃ fs ∈ $specs, ∃ (args : List Int) (pre : SolidCore.Spec.State),
                SolidCore.Spec.Pre $B fs (SolidCore.Refinement.Shapes.ctxOfCall call) pre call args := by
        refine ⟨creation_at hA0, ?_⟩
        obtain ⟨c, hc⟩ := $(L "checks")
        have hl : [A0].length = $(L "ctorWidths").length := rfl
        have ha : ∀ a ∈ [A0], a < 2 ^ 256 := fun a h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rw [h]; exact hA0
        have hcl : SolidCore.Refinement.Generic.argsClean $(L "ctorWidths") [A0] = true := by
          simp only [SolidCore.Refinement.Generic.argsClean, SolidCore.Refinement.Generic.argOk_max, $(L "ctorWidths"):term, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
          omega
        have h := $(L "holds_args") hc [A0] hl ha hcl ($(L "returns") [A0] hl ha hcl)
        obtain ⟨call, hv, hpre⟩ := $(L "nonvac_args") [A0]
        rw [valid_eq hA0]
        exact ⟨c, hc, h, call, hv, hpre⟩))
    pure out
  let nsId := identOf r.ns
  elabCommand (← `(command| namespace $nsId))
  elabCommand (← `(command| open EthLib.Base))
  for (d, stx) in cmds do
    elabDecl "spec_args" d stx
  checkAxioms "spec_args" (nameOf r.ns ++ `claim)
  elabCommand (← `(command| end $nsId))

syntax (name := loopSpecArgsProof) "certify_loop_spec_args_proof " (str <|> ident) : command

@[command_elab loopSpecArgsProof]
def elabLoopSpecArgsProof : CommandElab := fun stx => do runProof (← jsonOfSource stx[1])

/-- `certify_loop_spec_args_final`'s input. -/
structure FinalInput where
  /-- The statement's namespace, `Certified.<name>.SpecArgs.Final`. -/
  statement : String
  /-- The proof's namespace, `Certified.<name>.SpecArgs.Proof`. -/
  proof : String
  /-- The loop final, `Certified.<name>.Final.final`. -/
  final : String
  deriving FromJson, Repr, Inhabited

def runFinal (j : Json) : CommandElabM Unit := do
  let r : FinalInput ← decode "spec_args" j
  let fin := mkIdent (r.statement ++ ".final").toName
  let stx ← `(command|
    theorem $fin : $(rootId (r.statement ++ ".Statement")) :=
      ⟨$(rootId (r.statement ++ ".bound")), $(rootId r.final), fun A0 hA0 => $(rootId (r.proof ++ ".claim")) A0 hA0⟩)
  elabDecl "spec_args" "final" stx
  checkAxioms "spec_args" (r.statement ++ ".final").toName

syntax (name := loopSpecArgsFinal) "certify_loop_spec_args_final " (str <|> ident) : command

@[command_elab loopSpecArgsFinal]
def elabLoopSpecArgsFinal : CommandElab := fun stx => do runFinal (← jsonOfSource stx[1])

end Certify.Loop.SpecArgsProof
