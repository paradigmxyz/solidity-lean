import SolidCore.Refinement.Universal.Assembly

/-!
# Known stack suffixes across effects

A backend may keep the return size beneath a hash and a storage read.
Neither effect changes that word. Their actual outputs must *not* be
marked known; nor may a continuation read a word that has been popped.
-/

namespace Certify.Tests.Assembly
open SolidCore.Refinement.Solar.Assemble SolidCore.Refinement.Solar.AssembleLoop

private def c : Cert := { offsets := [0], needs := [0], top := 64, env := true }

private def data (n : Nat) : List Ty := List.replicate n (some false)
private def w (n : Nat) : Option Word := some (BitVec.ofNat 256 n)

private def finish (p : Program) (h : Nat) (ks : Known) (ts : List Ty) (k : Nat) : Bool :=
  blockStepK p c [0] [] 0
    (fun h' rest ts' k' => blockStepK p c [0] [] 0
      (fun _ after _ _ => after == [w 0, w 32]) h' rest ts' k' (.op .store))
    h ks ts k (.effect .sload 1)

private def check (p : Program) (known : Known) : Bool :=
  blockStepK p c [0] [] 0 (finish p) 5 known (data 5) 4 (.effect .keccak256 2)

-- A prepared stack held [offset, size, destination, offset, length]. After
-- SHA3 and SLOAD, storing the result at the destination consumes two words.
-- Require an explicit swap, since SLOAD pushes its result on top.
private def afterRead (p : Program) (h : Nat) (ks : Known) (ts : List Ty) (k : Nat) : Bool :=
  blockStepK p c [0] [] 0 (fun _ newKs _ _ =>
    newKs == [none, w 0, w 32]) h ks ts k (.effect .sload 1)

example (p : Program) : blockStepK p c [0] [] 0 (afterRead p) 4
    [w 0, w 64, w 0, w 32] (data 4) 2 (.effect .keccak256 2) = true := by rfl

example (p : Program) : blockStepK p c [0] [] 0 (afterRead p) 4
    [w 0, w 64, w 0, none] (data 4) 2 (.effect .keccak256 2) = false := by rfl

example (p : Program) : blockStepK p c [0] [] 0 (afterRead p) 4
    [w 0, w 65, w 0, w 32] (data 4) 2 (.effect .keccak256 2) = false := by rfl

-- The storage value cannot masquerade as a known store destination.
example (p : Program) : check p [w 0, w 64, w 0, w 0, w 32] = false := by rfl

-- SSTORE consumes exactly two operands. POP discards the known top.
example (p : Program) : blockStepK p c [0] [] 0 (fun _ ks _ _ => ks == [w 13])
    3 [w 0, w 9, w 13] (data 3) 1 (.effect .sstore 2) = true := by rfl

example (p : Program) : blockStepK p c [0] [] 0 (fun _ ks _ _ => ks == [w 13])
    2 [w 0, w 13] (data 2) 1 (.op (.stack .pop)) = true := by rfl

end Certify.Tests.Assembly
