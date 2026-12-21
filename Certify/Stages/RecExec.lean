import Lean
import Certify.Stages.Run
import Certify.Stages.AsmCert
import SolidCore.Refinement.Solar.AssembleRec

/-! # The recursive route's Execution

The module solar's tools/certify/certify.py `rec_execution` wrote for a program with one recursive
function: `AssembleRec.checkF` on the driver's certificate and frames (an `asm_cert` document of the
route `recursive`), the run's bound at the heads read off the last stage's cut-point simulation
(`reach_cut`), and the bytecode run as the final EVM IR and the first lowered MIR end.

The heads (the recursive function's entry and the blocks it resumes at after its recursive calls)
are the cut points of the final EVM IR in that simulation, read from `<last>_cutB`; the relation of
each cut point (`<last>_rels`) gives the bound, its words named by peeling its existentials. The
case of a head (certify.py:348's `rcases hx with rfl | .. <;> rfl`) is one `certify_vc` goal. -/

namespace Certify.Stages

open Lean Elab Command Meta

/-- A natural number literal. -/
def natLit? (e : Expr) : Option Nat :=
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => n.rawNatLit?
  | _ => e.rawNatLit?

/-- The literals `k` of the tests `x.1 == k` in a cut-point test's definition. -/
partial def cutBlocks (e : Expr) : List Nat :=
  match e with
  | .app .. =>
    let here := match e.getAppFnArgs with
      | (``BEq.beq, #[_, _, _, r]) => (natLit? r).toList
      | _ => []
    here ++ e.getAppArgs.toList.flatMap cutBlocks ++ (if e.getAppFn.isApp then cutBlocks e.getAppFn else [])
  | .lam _ t b _ => cutBlocks t ++ cutBlocks b
  | .mdata _ b => cutBlocks b
  | _ => []

/-- The elements of a list literal. -/
partial def listElems (e : Expr) : Option (List Expr) :=
  match e.getAppFnArgs with
  | (``List.cons, #[_, h, t]) => (h :: ·) <$> listElems t
  | (``List.nil, #[_]) => some []
  | _ => none

/-- The number of existentials a relation `fun x x' => ∃ .., ..` opens with, or `none`. -/
def relBinders (r : Expr) : Option Nat :=
  let rec go (e : Expr) (n : Nat) (fuel : Nat) : Nat :=
    match fuel, e.getAppFnArgs with
    | k + 1, (``Exists, #[_, .lam _ _ b _]) => go b (n + 1) k
    | _, _ => n
  match r with
  | .lam _ _ (.lam _ _ b _) _ => let n := go b 0 1000; if n == 0 then none else some n
  | _ => none

/-- The pattern `rfl` (substitute): unhygienic, since a quoted `rfl` is a fresh name to `rcases`. -/
def rflI : Ident := mkIdent `rfl

/-- A tuple pattern `⟨p, ..⟩` of identifiers, `_` and `-` (written `"_"` and `"-"`). -/
def tuplePat (xs : List String) : CommandElabM (TSyntax `Lean.Parser.Tactic.rcasesPatMed) := do
  let ps ← xs.toArray.mapM fun x : String => match x with
    | "_" => `(Lean.Parser.Tactic.rcasesPatLo| _)
    | "-" => `(Lean.Parser.Tactic.rcasesPatLo| -)
    | "rfl" => `(Lean.Parser.Tactic.rcasesPatLo| $rflI:ident)
    | x => `(Lean.Parser.Tactic.rcasesPatLo| $(mkIdent (Name.mkSimple x)):ident)
  `(Lean.Parser.Tactic.rcasesPatMed| ⟨$ps,*⟩)

/-- The recursive route's Execution, in namespace `N`, from the export `gen`, the stages'
namespace `M` (the last stage's cut-point simulation and `<label>_certified`) and the driver's
`asm_cert` document of the route `recursive`. -/
def recExecution (gen : Name) (label N M : Name) (d : AsmCertDoc) : CommandElabM Unit := do
  let ps ← programStages gen
  let some (some first) := ps[0]? | refuse { kind := "input", message := "the first lowered MIR is not in the environment" }
  let some (some last) := ps.back? | refuse { kind := "input", message := "the final EVM IR is not in the environment" }
  let some (some prev) := ps[ps.size - 2]? | refuse { kind := "input", message := "the stage before the final EVM IR is not in the environment" }
  let some fr := d.frames | refuse { kind := "input", message := "asm_cert: the route recursive without frames" }
  let D := last.short
  let cutB := M ++ D.appendAfter "_cutB"
  let relsN := M ++ D.appendAfter "_rels"
  let env ← getEnv
  let some (.defnInfo cb) := env.find? cutB
    | refuse { kind := "input", message := s!"{cutB} is not in the environment: import the last stage's cut-point simulation" }
  let heads := (cutBlocks cb.value).eraseDups.mergeSort (· ≤ ·)
  if heads.isEmpty then refuse { kind := "input", message := s!"{cutB} tests no block" }
  let some (.defnInfo rd) := env.find? relsN
    | refuse { kind := "input", message := s!"{relsN} is not in the environment" }
  let some rels := (match rd.value with | .lam _ _ b _ => listElems b | _ => none)
    | refuse { kind := "input", message := s!"{relsN} is not a list of relations" }
  let binders := rels.map relBinders
  let nb := last.blocks
  if heads.any (· ≥ nb) || d.cert.maxs.length != nb then
    refuse { kind := "input", message := "asm_cert: the heads or maxs do not fit the final EVM IR" }
  let hx := mkIdent `hx
  let hP := mkIdent `hP
  let hPy := mkIdent `hPy
  let x := mkIdent `x
  let p := i last.defn
  let pv := i prev.defn
  let oo := mkIdent `o
  let call := mkIdent `call
  let sim := i (M ++ D.appendAfter "_sim")
  let cutA := i (M ++ D.appendAfter "_cutA")
  let cutBI := i cutB
  let cutBmk := i (M ++ D.appendAfter "_cutB_mk")
  let relsI := i relsN
  -- `x.1 = h₀ ∨ x.1 = h₁ ∨ ..`
  let alts ← match heads.reverse with
    | [] => unreachable!
    | h :: hs => hs.foldlM (fun acc k => `($x.1 = $(num k) ∨ $acc)) (← `($x.1 = $(num h)))
  -- One case per relation: the first configurations' (no cut point), or a cut point's bound.
  let caseTac := fun (b : Option Nat) => do
    match b with
    | none => `(tactic| (obtain ⟨-, $rflI:ident⟩ := $hPy:ident; simp at $hx:ident))
    | some n =>
      let peel ← (List.replicate n ()).toArray.mapM fun _ => `(tactic| obtain ⟨_, $hPy:ident⟩ := $hPy:ident)
      let last ← tuplePat ["-", "rfl", "-", "h1", "-"]
      let fin ← `(tactic| obtain $last:rcasesPatMed := $hPy:ident)
      let tail ← #[
        `(tactic| simp only [SolidCore.Refinement.Solar.AssembleLoop.maxH, $(i `maxs):ident, List.length_cons]),
        `(tactic| simp), `(tactic| omega)].mapM id
      let ts := peel ++ #[fin] ++ tail
      `(tactic| ($ts;*))
  let mut cases : Array (TSyntax `tactic) := #[]
  for (b, k) in binders.zipIdx do
    let t ← caseTac b
    if k + 1 < binders.length then
      cases := cases.push (← `(tactic| rcases $hP:ident with $rflI:ident | $hP:ident))
      cases := cases.push (← `(tactic| · $t:tactic))
    else
      cases := cases.push (← `(tactic| obtain $rflI:ident := $hP:ident))
      cases := cases.push t
  let A := ``SolidCore.Refinement.Solar.Assemble.Cert
  let framesT ← do
    let calls ← fr.calls.toArray.mapM fun (t, keep, pos) => do
      `(($(num t), $(← tyList keep), $(← optNat pos)))
    `({ blocks := $(← natList fr.blocks), calls := [$calls,*] : SolidCore.Refinement.Solar.AssembleRec.Frames })
  let L := label
  let s0 := i first.defn
  let code := i `code
  let cert := i `cert
  let maxs := i `maxs
  let headsI := i `heads
  let checkOk := i `check_ok
  let headsOk := i `heads_ok
  let bytecodeN := i (L.appendAfter "_bytecode")
  let certified := i (M ++ L.appendAfter "_certified")
  let cmds : Array Command := #[
    ← `(command| def $code : ByteArray := ⟨($(i (gen ++ `bytecode)).map UInt8.ofNat).toArray⟩),
    ← `(command| def $cert : $(i A) := $(← certTerm d.cert)),
    ← `(command| def $maxs : List Nat := $(← natList d.cert.maxs)),
    ← `(command| def $headsI : List Nat := $(← natList heads)),
    ← `(command| def $(i `frames) : SolidCore.Refinement.Solar.AssembleRec.Frames := $framesT),
    ← `(command|
      theorem $checkOk : SolidCore.Refinement.Solar.AssembleRec.checkF $p $code $cert $maxs $headsI $(i `frames) = true :=
        SolidCore.Refinement.Solar.AssembleRec.checkF_of_checkFS (by decide +kernel)),
    ← `(command| theorem $headsOk ($oo : SolarTV.Machine.Oracle) ($call : SolarTV.Call) :
        SolidCore.Refinement.Solar.AssembleRec.HeadsOk $oo $call $p $maxs $headsI := by
      intro k $x hk hlt hhd
      have hS : SolarTV.CutPoint.Sim (SolarTV.EVM.Program.block $oo $call $pv) $cutA
          (SolarTV.EVM.Program.block $oo $call $p) $cutBI SolarTV.Machine.Agree
          (fun x x' => ∃ P ∈ $relsI $call, P x x') := ($sim $oo).sim $call trivial
      have $hx : $alts := by simp [$headsI:ident] at hhd; omega
      rcases Nat.eq_zero_or_pos k with $rflI:ident | hk1
      · simp only [SolarTV.CutPoint.steps, Option.some.injEq, Sum.inr.injEq] at hk
        subst hk
        simp at $hx:ident
      have hcut : $cutBI $x = true := by
        obtain ⟨b, st, s⟩ := $x
        simp only at $hx:ident
        certify_vc [$cutBmk:ident]
      obtain ⟨y, P, $hP, $hPy⟩ := SolidCore.Refinement.Solar.AssembleRec.reach_cut hS k (0, [], SolarTV.Machine.State.initial $call)
        (0, [], SolarTV.Machine.State.initial $call) (($sim $oo).start $call trivial) $x hk1 hk hcut
      simp only [$relsI:ident, List.mem_cons, List.not_mem_nil, or_false] at $hP:ident
      ($cases;*)),
    ← `(command| theorem $bytecodeN ($oo : SolarTV.Machine.Oracle) (ho : SolidCore.Refinement.Solar.Assemble.Cert.env $cert = true → SolidCore.Refinement.Solar.Assemble.OracleOk $oo)
        (he : SolidCore.Refinement.Solar.Assemble.Cert.reads $cert = true → SolidCore.Refinement.Solar.Assemble.EnvOk $oo) ($call : SolarTV.Call) (n : Nat)
        (ends : ∃ r, SolarTV.Machine.iterate (SolarTV.EVM.Program.block $oo $call $p) n (0, [], SolarTV.Machine.State.initial $call) =
          some r)
        {gas : Nat} (hg : SolidCore.Refinement.Solar.AssembleLoop.gasBoundL $cert n ≤ gas)
        (obs : SolarTV.Observable) (hrun : (SolarTV.evmirSem $oo).run $p $call = some obs) :
        SolidCore.Refinement.Final.Target.runWith gas $code $call = some obs :=
      SolidCore.Refinement.Solar.AssembleRec.stage_of_checkF_gas $checkOk $oo ho he $call ($headsOk $oo $call) n ends hg obs hrun),
    ← `(command| theorem $(i (L.appendAfter "_bytecode_of_mir")) ($oo : SolarTV.Machine.Oracle) (ho : SolidCore.Refinement.Solar.Assemble.Cert.env $cert = true → SolidCore.Refinement.Solar.Assemble.OracleOk $oo)
        (he : SolidCore.Refinement.Solar.Assemble.Cert.reads $cert = true → SolidCore.Refinement.Solar.Assemble.EnvOk $oo) ($call : SolarTV.Call) (r : SolarTV.Machine.Halt × SolarTV.Machine.State)
        (hends : SolarTV.MIR.Lowered.moduleLayer.Ends $oo $s0 $call r) :
        ∃ r' n, SolarTV.Machine.Agree r r' ∧ ∀ gas, SolidCore.Refinement.Solar.AssembleLoop.gasBoundL $cert n ≤ gas →
          SolidCore.Refinement.Final.Target.runWith gas $code $call = some (SolarTV.Machine.observe $call r'.2 r'.1) := by
      obtain ⟨r', ⟨n, hn⟩, hag⟩ := $certified $oo $call trivial r hends
      refine ⟨r', n, hag, fun gas hg => $bytecodeN $oo ho he $call n ⟨r', hn⟩ hg _ ?_⟩
      change (SolarTV.EVM.Program.layer.result $oo $p $call).map _ = _
      rw [SolarTV.EVM.Program.layer.result_of_ends ⟨n, hn⟩]
      rfl)]
  inNamespace N #[i `SolarTV, i gen, i `SolidCore.Refinement.Solar.AssembleRec] cmds
  checkAxioms (N ++ `check_ok)
  checkAxioms (N ++ L.appendAfter "_bytecode")
  checkAxioms (N ++ L.appendAfter "_bytecode_of_mir")

end Certify.Stages
