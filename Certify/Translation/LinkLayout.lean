import Certify.Translation.LinkSource
import Certify.Translation.LinkRows
import SolarTV.Stages.Link

/-!
# Authenticate the runtime template and the relocation table

A deployment is not a proof about a zero-filled template. Walk the original
code, recompute the location and width of every hole, and require the linked
bytes to be the exact returned code. Also check assembly on that actual code.
-/

namespace Certify.Translation.Link
open SolidCore.Solidity SolidCore.Refinement SolidCore.Refinement.Universal
open SolidCore.Refinement.Solar SolarTV.Assembly

/-- Literal input data. No supplied value for a hole, proof or proposition. -/
structure Plan where
  template : List Nat
  bindings : List (Nat × String)
  holes : List (Nat × Nat × Nat)
  deriving Repr

def Plan.positions (l : Plan) : List Placeholder :=
  l.holes.map fun (id, pc, width) => ⟨id, pc, width⟩

/-- Include every read, even in an unreachable block. A malformed read or an
unknown slot must not get the total function's default zero. -/
private def covers (ids : List Nat) : Row → Bool
  | .mir m => m.functions.all fun f => f.blocks.all fun b => b.insts.all fun
    | .effect (some _) (.immutable id 32 .word) [] => ids.contains id
    | .effect _ (.immutable ..) _ => false
    | _ => true
  | .evm p => p.blocks.all fun b => b.all fun
    | .effect (.immutable id 32 .word) 0 => ids.contains id
    | .effect (.immutable ..) _ => false
    | _ => true

def Plan.wordsWith (l : Plan) (p : Universal.Path) (fields : List Source.ImmutableField)
    (read : Lookup) : Option Words := do
  let ids := l.bindings.map Prod.fst
  let names := l.bindings.map Prod.snd
  guard (!ids.isEmpty && (ids.all (· < 2 ^ 256)) &&
    decide ids.Nodup && decide names.Nodup && fields.all (fun f => names.contains f.name))
  guard ((Row.mir p.first :: p.tail).all (covers ids))
  l.bindings.mapM fun (id, name) => do return (id, ← initialized fields read name)

def Plan.words (l : Plan) (p : Universal.Path) (fields : List Source.ImmutableField)
    (d : Source.State) : Option Words :=
  l.wordsWith p fields d.immutable?

/-- The only difference from ordinary item lowering is retaining the word
read as a marker. Labels, branch inversion and fallthrough use the assembly
checker's decisions. Both this walk and the ordinary linked walk must pass. -/
private def marked (p : Assemble.Program) (c : Assemble.Cert) (b : Nat) :
    List Assemble.Instr → List Item
  | [] => []
  | i :: rest =>
    match Assemble.turnedElse c b i rest with
    | some e => [.op 0x15, .pushLabel e, .op 0x57]
    | none =>
      if Assemble.dropped p b i rest then [] else
      let here := match i with
        | .effect (.immutable id 32 .word) 0 => [Item.immutable id 32]
        | _ => Assemble.lowerInstr i
      here ++ marked p c b rest

def items (w : Certificate) : List Item :=
  let p := Layout.view w.assembly.retained w.path.last
  let c := w.assembly.cert
  (p.blocks.mapIdx fun b is =>
    (if Assemble.isTarget p c b then [Item.label b] else []) ++ marked p c b is).flatten

def natural (ws : Words) (id : Nat) := (values ws id).toNat

def Plan.check (l : Plan) (w : Certificate) (ws : Words) (code : ByteArray) : Bool :=
  let cs := items w
  let offset := w.assembly.cert.offset
  match SolarTV.Assembly.walk l.template offset 0 cs with
  | none => false
  | some stream =>
    decide (l.positions = placeholdersOf stream cs) &&
    decide (Assemble.bytesOf code = link l.template l.positions (natural ws))

/-- The decoded instruction at every offset, not just the content of the
positions the manifest happened to list. -/
def Plan.Bound (l : Plan) (w : Certificate) (ws : Words) (code : ByteArray) : Prop :=
  ∃ stream, Walk l.template w.assembly.cert.offset 0 (items w) stream ∧
    l.positions = placeholdersOf stream (items w) ∧
    Assemble.bytesOf code = link l.template l.positions (natural ws) ∧
    decodeFrom (Assemble.bytesOf code) (l.template.length + 1) 0 =
      linkedStream (natural ws) stream (items w)

theorem Plan.bound {l : Plan} {w : Certificate} {ws : Words} {code : ByteArray}
    (ok : l.check w ws code = true) : l.Bound w ws code := by
  unfold check at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i stream walked
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  have hw := SolarTV.Assembly.walk_sound walked
  refine ⟨stream, hw, ok.1, ok.2, ?_⟩
  rw [ok.2, ok.1]
  exact decodes_linked hw (walk_placed hw) (natural ws)

end Certify.Translation.Link
