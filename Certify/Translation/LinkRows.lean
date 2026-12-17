import Certify.Translation.LinkMir
import SolidCore.Refinement.Universal.Check

/-!
# The original rows under the deployed oracle

Symbolic checking consumes linked views, not an oracle supplied by the user.
The view commutes with execution at every fuel. At the checked call the
caller and hash facts also make the result independent of the other queries
of the two oracles. This yields an observation of each *original* row.
-/

namespace Certify.Translation.Link
open SolarTV SolarTV.Machine SolidCore.Refinement SolidCore.Refinement.Generic
open SolidCore.Refinement.Universal

abbrev Words := List (Nat × Nat)

def values (ws : Words) (id : Nat) : EvmRules.Word :=
  BitVec.ofNat 256 ((ws.lookup (id % 2 ^ 256)).getD 0)

def oracle (a : Nat) (ws : Words) : Oracle :=
  let base := oracleFrom a
  { base with env := fun name world args =>
      if name = "immutable" then
        match args with
        | [i] => values ws i.toNat
        | _ => base.env name world args
      else base.env name world args }

theorem agrees (a : Nat) (ws : Words) : Agrees (oracle a ws) (values ws) := by
  intro i
  simp [immutableValue, oracle, values, BitVec.toNat_ofNat]

theorem ok {a : Nat} (ws : Words) (h : a < 2 ^ 160) : FromOk a (oracle a ws) :=
  ⟨(fromOk h).caller, (fromOk h).hash⟩

def row (v : Values) : Row → Row
  | .mir m => .mir (Mir.fill v m)
  | .evm p => .evm (Stack.fill v p)

def path (v : Values) (p : Path) : Path :=
  ⟨Mir.fill v p.first, p.middle.map (row v), Stack.fill v p.last⟩

theorem rows (v : Values) (p : Path) :
    (Row.mir p.first :: p.tail).map (row v) =
      Row.mir (path v p).first :: (path v p).tail := by
  simp only [path, Path.tail, List.map_cons, List.map_append, List.map_nil, row]

private theorem layer_eq (l : Layer) (p q : l.Prog) (o : Oracle) (call : Call)
    (h : ∀ n, l.run o p call n = l.run o q call n) :
    (l.sem o).run p call = (l.sem o).run q call := by
  have eq : l.result o p call = l.result o q call := by
    cases hp : l.result o p call with
    | some r =>
      obtain ⟨n, hit⟩ := l.ends_of_result hp
      exact (l.result_of_ends ⟨n, (h n).symm.trans hit⟩).symm
    | none =>
      cases hq : l.result o q call with
      | none => rfl
      | some r =>
        obtain ⟨n, hit⟩ := l.ends_of_result hq
        exact hp.symm.trans (l.result_of_ends ⟨n, (h n).trans hit⟩)
  simp only [Layer.sem, eq]

theorem original {v : Values} {o : Oracle} (h : Agrees o v) (call : Call) (r : Row) :
    (row v r).run o call = r.run o call := by
  cases r with
  | mir m =>
    exact layer_eq MIR.Lowered.moduleLayer (Mir.fill v m) m o call (Mir.run_fill h call m)
  | evm p =>
    exact layer_eq EVM.Program.layer (Stack.fill v p) p o call (Stack.run_fill h call p)

variable {q : Query} {ρ : Val} {call : Call} {a : Nat} {p : Path} {ws : Words}

theorem runPath (hf : q.facts ρ call) (he : EnvAsk q.env (oracleFrom a) ρ)
    (he' : EnvAsk q.env (oracle a ws) ρ) (h : (path (values ws) p).check q = true) :
    ∃ r, EVM.Program.run (oracleFrom a) (path (values ws) p).last call q.fuel = some r ∧
      Row.run (oracleFrom a) call (.mir (path (values ws) p).first) = some (observe call r.2 r.1) ∧
      ∀ t ∈ Row.mir p.first :: p.tail, t.run (oracle a ws) call = some (observe call r.2 r.1) := by
  obtain ⟨r, run, unlinked⟩ := Path.sound hf he h
  obtain ⟨s, _, linked⟩ := Path.sound hf he' h
  have first := unlinked _ List.mem_cons_self
  have other := linked _ List.mem_cons_self
  refine ⟨r, run, first, ?_⟩
  unfold Path.check at h
  split at h <;> try contradiction
  rename_i tree htree
  have same := other.symm.trans ((Row.sound hf he' htree).trans
    ((Row.sound hf he htree).symm.trans first))
  intro t ht
  rw [← original (agrees a ws)]
  apply Eq.trans _ same
  apply linked
  rw [← rows]
  exact List.mem_map.mpr ⟨t, ht, rfl⟩

def specialize (ws : Words) (w : Certificate) : Certificate :=
  { w with path := path (values ws) w.path }

/-- One execution of the assembled view joins the *unmodified* MIR and EVM IR
rows under the immutable environment, for both zero and nonzero value. -/
theorem runs {c : SolidCore.Solidity.TypeCheck.CheckedContract} {w : Certificate}
    (ha : a < 2 ^ 160) (sel : ∀ f ∈ selectors c, f.sel < 2 ^ 32)
    (check : (selectors c).all (specialize ws w).trace = true) (hc : Certificate.valid c call) :
    ∃ r, EVM.Program.run (oracleFrom a) (specialize ws w).path.last call w.blocks = some r ∧
      Row.run (oracleFrom a) call (.mir (specialize ws w).path.first) = some (observe call r.2 r.1) ∧
      ∀ t ∈ Row.mir w.path.first :: w.path.tail, t.run (oracle a ws) call = some (observe call r.2 r.1) := by
  obtain ⟨σ, value, _, hv, f, hf, args, n, clean, rfl⟩ := hc
  have ht := List.all_eq_true.mp check f hf
  simp only [Certificate.trace, Bool.and_eq_true, ← n] at ht
  have he := (fromOk ha).envAsk ha args (slotValue σ)
  have he' := (ok ws ha).envAsk ha args (slotValue σ)
  by_cases h : value = 0
  · subst value
    exact runPath (q := ⟨f.sel, args.length, false, .allSym, w.blocks⟩)
      (p := w.path) (callFactsFrom f.sel (sel f hf) args clean σ a) he he' ht.1
  · exact runPath (q := ⟨f.sel, args.length, true, .allSym, w.blocks⟩)
      (p := w.path) (callFactsFromValue f.sel (sel f hf) args clean σ a h hv) he he' ht.2

end Certify.Translation.Link
