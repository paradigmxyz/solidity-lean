import Verify.Translation
import Verify.ShapeGeneric
import SolidCore.Refinement.Solar.AssembleKnown
import SolidCore.Refinement.Solar.AssembleCheckFast
import SolidCore.Refinement.Universal.Layout

/-!
# Assembly for partial programs

One checker for both ordinary and known-stack certificates. We extract a block count
from each terminating EVM IR execution, *not* from a global gas or termination analysis.
This theorem therefore applies to code with unbounded loops as well.
-/

namespace SolidCore.Refinement.Universal
open SolarTV SolarTV.Machine SolidCore.Refinement.Solar

structure Assembly where
  cert : Assemble.Cert
  maxs : List Nat
  known : Option (List AssembleLoop.Known)
  /-- Blocks that retain a transfer to the next block. These hints are not trusted. -/
  retained : List Nat := []

namespace Assembly

def reference (a : Assembly) (p : Assemble.Program) (code : ByteArray) : Bool :=
  match a.known with
  | none => AssembleLoop.checkL (Layout.view a.retained p) code a.cert a.maxs
  | some kn => AssembleLoop.checkK (Layout.view a.retained p) code a.cert a.maxs kn

open SolarTV.Assembly Assemble AssembleLoop

/-- As in `checkLS`, walk the remaining bytes, not the original list from the
beginning for every offset. This applies equally to known stack entries:
they change the block check but not decoding or jump targets. -/
def check (a : Assembly) (p : Assemble.Program) (code : ByteArray) : Bool :=
  let q := Layout.view a.retained p
  let c := a.cert
  match a.known with
  | none => checkLS q code c a.maxs
  | some kn =>
    walkS c.offset (bytesOf code) 0 (lower q c) && blocksOkK q c a.maxs kn 0 q.blocks &&
      decide (c.need 0 = 0) && decide (c.top % 32 = 0) && decide (c.top ≤ 2 ^ 32) &&
      decide (code.size < 2 ^ 32) && KLe [] (entryK kn 0)

/-- No assumption of acceptance: the fast path also rejects every negative
that the reference rejects, for arbitrary program data and layout hints. -/
theorem check_eq (a : Assembly) (p : Assemble.Program) (code : ByteArray) :
    a.check p code = a.reference p code := by
  let q := Layout.view a.retained p
  let c := a.cert
  have hw : walkS c.offset (bytesOf code) 0 (lower q c) =
      (SolarTV.Assembly.walk (bytesOf code) c.offset 0 (lower q c)).isSome := by
    simpa using walkS_drop (bytesOf code) c.offset (lower q c) 0 (Nat.zero_le _)
  have lab : (SolarTV.Assembly.walk (bytesOf code) c.offset 0 (lower q c)).isSome = true →
      labelsValid q c code = true := labelsValid_of_walk
  dsimp only [q, c] at hw lab
  unfold check reference
  cases a.known <;> simp only [checkLS, checkL, checkK, hw]
  all_goals
    cases h : (SolarTV.Assembly.walk (bytesOf code) a.cert.offset 0
      (lower (Layout.view a.retained p) a.cert)).isSome
    · simp
    · simp [lab h]

/-- info: 'SolidCore.Refinement.Universal.Assembly.check_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_eq

def bound (a : Assembly) (n : Nat) : Nat := AssembleLoop.gasBoundL a.cert n

variable {a : Assembly} {p : Assemble.Program} {code : ByteArray}

theorem forward (hc : a.check p code = true) {call : Call} {n : Nat} {r : Halt × State}
    (hit : EVM.Program.run Shapes.oracle p call n = some r) {gas : Nat}
    (hg : a.bound n ≤ gas) :
    Final.Target.runWith gas code call = some (observe call r.2 r.1) := by
  have hit' := (Layout.run_view Shapes.oracle call p a.retained n).trans hit
  rw [check_eq] at hc
  unfold reference at hc
  split at hc
  · exact AssembleLoop.forward_of_checkL hc Shapes.oracle (fun _ => Shapes.oracle_ok.1)
      (fun _ => Shapes.oracle_ok.2) call n r hit' hg
  · exact AssembleLoop.forward_of_checkK hc Shapes.oracle (fun _ => Shapes.oracle_ok.1)
      (fun _ => Shapes.oracle_ok.2) call n r hit' hg

theorem within (hc : a.check p code = true) (valid : Call → Prop) (gas : Nat) :
    Final.Within (evmirSem Shapes.oracle) (Final.ethLibWith gas) p code valid := by
  suffices h : Final.Within (evmirSem Shapes.oracle) (Final.ethLibWith gas)
      (Layout.view a.retained p) code valid from
    fun call hv obs ran => (h call hv obs ran).imp
      (fun e => (Layout.sem_view Shapes.oracle call p a.retained).symm.trans e) id
  rw [check_eq] at hc
  unfold reference at hc
  split at hc
  · exact AssembleLoop.within_of_checkL hc Shapes.oracle (fun _ => Shapes.oracle_ok.1)
      valid gas (fun _ => Shapes.oracle_ok.2)
  · exact AssembleLoop.within_of_checkK hc Shapes.oracle (fun _ => Shapes.oracle_ok.1)
      valid gas (fun _ => Shapes.oracle_ok.2)

/-- No termination witness or gas cap is required, even on cyclic programs. -/
theorem translated (hc : a.check p code = true) {valid : Call → Prop}
    (inh : ∃ call, valid call) :
    Shapes.Translated (evmirSem Shapes.oracle) p code valid := by
  refine ⟨inh, within hc valid, ?_⟩
  intro call _ obs hr
  change (EVM.Program.layer.sem Shapes.oracle).run p call = some obs at hr
  simp only [Layer.sem, Option.map_eq_some_iff] at hr
  obtain ⟨r, res, rfl⟩ := hr
  obtain ⟨n, ran⟩ := EVM.Program.layer.ends_of_result res
  exact ⟨a.bound n, fun _ hg => forward hc (call := call) (n := n) ran hg⟩

/-- info: 'SolidCore.Refinement.Universal.Assembly.translated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms translated

end Assembly
end SolidCore.Refinement.Universal
