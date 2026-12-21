import VerifiedCompiler.EVM.Calldata

set_option Elab.async false

section

/-! The initialization image returns the bytes of the runtime verbatim;
the CALLVALUE gate rejects prior to deployment. -/
namespace Boot
open SolarTV SolarTV.EVM.State EvmRules Compact
set_option maxRecDepth 14000
set_option maxHeartbeats 760000

def asWord (n : Nat) : Word := BitVec.ofNat 256 n
def small (n : Nat) : Byte := BitVec.ofNat 8 n
def start : List Byte := [0x34,0x60,0x0d,0x57]
def alloc (n : Nat) : List Byte := [0x60,small n,0x80,0x60,0x11,0x5f]
def wrap (n : Nat) : List Byte := start++alloc n++[0x39,0x5f,0xf3]
def image (code : List Byte) : List Byte := wrap code.length++Gate.fail++code

theorem tiny (n : Nat) (b : n < 256) : (asWord n).toNat = n := by
  rw [asWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem pos (n : Nat) (lo : 1 ≤ n) (hi : n < 256) : asWord n ≠ 0 := by
  intro e
  have h := tiny n hi
  rw [e] at h
  change 0=n at h
  omega

theorem smallPush (n : Nat) (lo : 1 ≤ n) (hi : n < 256) :
    Compact.emit (asWord n) = [0x60,small n] := by
  have z : asWord n >>> (8:Nat) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,tiny _ hi,Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hi
  have low : (asWord n).setWidth 8 = small n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,tiny _ hi,small,BitVec.toNat_ofNat]
  have now : data (asWord n) = [small n] := by
    rw [data,digits,ite_eq_right (pos n lo hi),z,low,digits,ite_eq_left rfl]
    rfl
  rw [Compact.emit,now]
  rfl

theorem past (pre code : List Byte) :
    readBytes (pre++code) pre.length code.length = code := by
  apply List.ext_getElem
  · simp [readBytes]
  intro i ha hb
  simp only [readBytes,List.getElem_map,List.getElem_range,List.getElem?_append_right
      (Nat.le_add_right _ _),Nat.add_sub_cancel_left,List.getElem?_eq_getElem hb,Option.getD_some]

def words (n : Nat) := (n+31)/32
def base (n : Nat) : List Byte := List.replicate (32*words n) 0
def copied (code : List Byte) : List Byte := writeBytes (base code.length) 0 code

theorem huge (code : List Byte) : (copied code).length = 32*words code.length := by
  simp [copied,base]

theorem enough (n : Nat) : n ≤ 32*words n := by unfold words;omega
theorem complete (code : List Byte) : readBytes (copied code) 0 code.length = code := by
  apply Execution.readBytes_writeBytes_same
  rw [base,List.length_replicate,Nat.zero_add]
  exact enough _

theorem blank (n : Nat) (hi : n < 256) : expand [] 0 n = .ok (base n) := by
  have step : requiredWords [] 0 n=words n := by
    simp [requiredWords,memoryWords,words];omega
  rw [expand,step,ite_eq_right (by unfold words;omega)]
  simp [base]

theorem price (n : Nat) (hi : n < 256) : memoryCharge [] 0 n = 3*words n := by
  have h : requiredWords [] 0 n=words n := by
    simp [requiredWords,memoryWords,words];omega
  have short : words n ≤ 8 := by unfold words;omega
  have small := Nat.mul_le_mul short short
  rw [memoryCharge,h,memoryCost,Nat.div_eq_of_lt (show words n*words n<512 by omega)]
  rfl

end Boot

end

section

namespace Boot
open SolarTV SolarTV.EVM.State EvmRules
set_option maxRecDepth 9000
set_option maxHeartbeats 1100000

private theorem follow {code : List Byte} {n i : Nat} (op : Byte) (pc next : Nat)
    (b : code[pc]? = some op)
    (e : pc + 1 + (if 0x60 ≤ op.toNat ∧ op.toNat ≤ 0x7f then op.toNat - 0x5f else 0) = next)
    (later : i ∈ jumpDestinations n code next) :
    i ∈ jumpDestinations (n+1) code pc := by
  rw [jumpDestinations,ite_eq_right (show ¬pc ≥ code.length by
    intro o
    rw [List.getElem?_eq_none o] at b; contradiction)]
  simp only [b,Option.getD_some,e]
  split <;> simp [later]

theorem label (n : Nat) : validJump (wrap n ++ Gate.fail) 13 = true := by
  let xs := wrap n ++ Gate.fail
  rw [validJump,List.contains_iff_mem]
  change 13 ∈ jumpDestinations 17 xs 0
  refine follow 0x34 0 1 rfl rfl ?_
  refine follow 0x60 1 3 rfl rfl ?_
  refine follow 0x57 3 4 rfl rfl ?_
  refine follow 0x60 4 6 rfl rfl ?_
  refine follow 0x80 6 7 rfl rfl ?_
  refine follow 0x60 7 9 rfl rfl ?_
  refine follow 0x5f 9 10 rfl rfl ?_
  refine follow 0x39 10 11 rfl rfl ?_
  refine follow 0x5f 11 12 rfl rfl ?_
  refine follow 0xf3 12 13 rfl rfl ?_
  rw [jumpDestinations,ite_eq_right (show ¬13 ≥ xs.length by change ¬13 ≥ 17;decide)]
  simp only [show xs[13]? = some 0x5b from rfl, Option.getD_some]
  rw [ite_eq_left (show (0x5b:Byte).toNat=0x5b by rfl)]
  exact List.mem_cons_self

theorem paid (code : List Byte) : validJump (image code) 13 = true := by
  unfold image
  exact Gate.dest (label code.length) code
end Boot

end

section

namespace Boot
open SolarTV SolarTV.EVM.State EvmRules Compact
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000

def copyPrice : Opcode := ⟨true,3,3,3,0⟩

variable {cfg : Config} (p : Gate.Prices cfg) (w : Journal) (f : Frame)
    (pre post : List Byte) (g : Nat)
include p

theorem atCopy (n : Word) :
    let fr := place f pre (0x39::post) [0,17,n,n] g
    instruction cfg w fr = decodeHead cfg w fr 0x39 copyPrice := by
  have loc : (pre++(0x39::post))[pre.length]? = some 0x39 := by simp
  have within : ¬pre.length ≥ (pre++(0x39::post)).length := by simp
  have now : cfg.fork.atLeast .amsterdam = false := by rw [p.fork];rfl
  have opcode : available cfg (0x39:Byte).toNat = copyPrice := p.copy
  dsimp only
  rw [onByte]
  simp only [place,within,↓reduceIte,loc,Option.getD_some,opcode]
  rw [splitDecoder]
  simp only [copyPrice,Bool.not_true,Bool.false_eq_true,↓reduceIte,now,Bool.false_and,
    ]
  rfl

def charge (n : Nat) := 3+3*words n+3*words n

theorem move (code : List Byte) (enough : code.length < 256) (fresh : f.memory = [])
    (at17 : readBytes (pre++0x39::post) 17 code.length = code) :
    let n := asWord code.length
    instruction cfg w (place f pre (0x39::post) [0,17,n,n] (g+charge code.length)) =
      .ok (.next w (place {f with memory:=copied code} (pre++[0x39]) post [n] g)) := by
  let n := asWord code.length
  let r := place f pre (0x39::post) [0,17,n,n] (g+charge code.length)
  dsimp only
  rw [atCopy p w f pre post _ n]
  change (withMemory w r (3+3*((n.toNat+31)/32)) 0 n.toNat fun y =>
    next w {y with memory:=writeBytes y.memory 0 (readBytes y.code 17 n.toNat)} [n]) = _
  have val : n.toNat = code.length := tiny _ enough
  rw [val]
  have mc : 3+3*((code.length+31)/32)+memoryCharge r.memory 0 code.length =
      charge code.length := by
    rw [show r.memory=[] from fresh,price _ enough]
    rfl
  have ok : expand r.memory 0 code.length = .ok (base code.length) := by
    rw [show r.memory=[] from fresh]; exact blank _ enough
  have gasOk : ¬ r.gas < charge code.length := Nat.not_lt.mpr (Nat.le_add_left _ _)
  simp only [withMemory,mc,gasOk,↓reduceIte,ok,Bind.bind,Except.bind]
  simp only [next,r,place,at17,Nat.add_sub_cancel,List.append_assoc,List.cons_append,List.nil_append,
    List.length_append,List.length_cons,List.length_nil]
  rfl
end Boot

end
