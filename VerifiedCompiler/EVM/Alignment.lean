import VerifiedCompiler.EVM.Words

set_option Elab.async false

section

namespace Align
open SolarTV SolarTV.EVM.State EvmRules Compact
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000

def skip (x : Byte) := if 0x60 ≤ x.toNat ∧ x.toNat ≤ 0x7f then x.toNat-0x5f else 0

/-- Reaching the end of an aligned prefix does not lose any future
destination. The quantified input can include arbitrary code before the prefix. -/
def Aligned (xs : List Byte) : Prop :=
  ∀ (a b : List Byte) (pc : Nat), pc ∈ jumpDestinations b.length (a++(xs++b)) (a++xs).length →
      pc ∈ jumpDestinations (xs++b).length (a++(xs++b)) a.length

theorem empty : Aligned [] := by simp [Aligned]

theorem one (op : Byte) (immediates : List Byte) (eq : skip op = immediates.length) :
    Aligned (op :: immediates) := by
  intro a b pc h
  let code := a++(op::immediates++b)
  have extra : pc ∈ jumpDestinations (b.length+immediates.length) code (a++op::immediates).length := by
    simpa only [code,List.append_nil] using (Gate.scans h [] immediates.length)
  have pos : a.length < code.length := by simp [code]
  have here : code[a.length]? = some op := by simp [code]
  change pc ∈ jumpDestinations ((immediates++b).length+1) code a.length
  rw [jumpDestinations,ite_eq_right (Nat.not_le.mpr pos),here,Option.getD_some]
  have next : a.length + 1 + skip op = (a++op::immediates).length := by
    rw [eq,List.length_append,List.length_cons];omega
  unfold skip at next
  simp only [next,List.length_append,Nat.add_comm immediates.length b.length]
  rw [List.length_append] at extra
  split
  · exact List.mem_cons_of_mem _ extra
  · exact extra

theorem byte (x : Byte) (empty : skip x = 0) : Aligned [x] := one x [] empty

theorem push (x : Word) : Aligned (Compact.emit x) := by
  apply one
  have len := Compact.short x
  rw [skip,opByte _ len]
  split <;> omega

theorem Aligned.join {xs ys : List Byte} (hx : Aligned xs) (hy : Aligned ys) :
    Aligned (xs++ys) := by
  intro a b pc h
  simp only [List.append_assoc] at h ⊢
  apply hx
  have tail := hy (a++xs) b pc
  simp only [List.append_assoc] at tail
  exact tail h

theorem target (a b : List Byte) (dst : Word)
    (aligned : Aligned a) (pin : dst.toNat = a.length) :
    validJump (a++0x5b::b) dst = true := by
  have hit : a.length ∈ jumpDestinations ((0x5b::b).length) (a++0x5b::b) a.length := by
    rw [List.length_cons,jumpDestinations]
    simp
  have reach := aligned [] (0x5b::b) a.length
  simp only [List.nil_append,List.length_nil] at reach
  rw [validJump,pin,List.contains_iff_mem]
  exact reach hit
end Align

end

section

namespace Twin
open SolarTV SolarTV.EVM.State EvmRules Compact
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

structure Tag where
  a : Byte
  b : Byte
  c : Byte
  d : Byte
  deriving DecidableEq

def Tag.key (s : Tag) := Gate.bytes4 [s.a,s.b,s.c,s.d]

end Twin

end

section

namespace Align
open SolarTV SolarTV.EVM.State EvmRules Compact Twin
set_option maxHeartbeats 1600000

theorem extract : Aligned Gate.read :=
  (byte 0x5f (by decide)).join ((byte 0x35 (by decide)).join
    ((one 0x60 [0xe0] (by decide)).join (byte 0x1c (by decide))))

end Align

end

section

namespace Twin
open SolarTV SolarTV.Execution EvmRules
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

def Tag.bytes (s : Tag) : List Byte := [s.a,s.b,s.c,s.d]

theorem atIndex (bs : List Byte) (i j : Nat) (a : i < 4) (b : j < 8) :
    (Gate.bytes4 bs).getLsbD ((3-i)*8+j) = (bs[i]?.getD 0).getLsbD j := by
  let k := (3-i)*8+j
  have s : 4-1-k/8=i := by unfold k;omega
  have m : k%8=j := by unfold k;omega
  have l : k < 32 := by unfold k;omega
  have p := Gate.nthInput bs 4 i a
  have len : (readBytes bs 0 4).length = 4 := by simp [readBytes]
  change (Gate.bytes4 bs).getLsbD k = _
  rw [Gate.bytes4,← BitVec.flattenList_eq_flattenListFast]
  simp only [BitVec.getLsbD_setWidth,BitVec.getLsbD_flattenList,len]
  simp [s,m,l,p,show k < 256 by omega]

theorem equalPrefix (xs ys : List Byte) (a : 4 ≤ xs.length) (b : 4 ≤ ys.length)
    (same : Gate.bytes4 xs = Gate.bytes4 ys) :
    xs.take 4 = ys.take 4 := by
  apply List.ext_getElem
  · simp [List.length_take,Nat.min_eq_left a,Nat.min_eq_left b]
  intro i hx hy
  have v : i < 4 := by simpa [List.length_take,Nat.min_eq_left a] using hx
  rw [List.getElem_take,List.getElem_take]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have q := (atIndex xs i j v hj).symm.trans (congrArg
      (fun x : Word => x.getLsbD ((3-i)*8+j)) same |>.trans (atIndex ys i j v hj))
  simpa only [List.getElem?_eq_getElem (show i < xs.length by omega),
    List.getElem?_eq_getElem (show i < ys.length by omega),Option.getD_some] using q

theorem keep (bs : List Byte) : Gate.bytes4 (bs.take 4) = Gate.bytes4 bs := by
  have r : readBytes (bs.take 4) 0 4 = readBytes bs 0 4 := by
    apply List.ext_getElem?
    intro i
    by_cases h : i < 4
    · rw [Gate.nthInput _ _ _ h,Gate.nthInput _ _ _ h]
      simp [h]
    · rw [List.getElem?_eq_none (by simp [readBytes];omega),
          List.getElem?_eq_none (by simp [readBytes];omega)]
  unfold Gate.bytes4
  rw [r]

theorem tagMatch (bs : List Byte) (s : Tag) (long : 4 ≤ bs.length) :
    Gate.bytes4 bs = s.key ↔ bs.take 4 = s.bytes := by
  constructor
  · intro h
    exact equalPrefix bs s.bytes long (by simp [Tag.bytes]) h
  · intro h
    rw [←keep bs,h]
    rfl
end Twin

end
