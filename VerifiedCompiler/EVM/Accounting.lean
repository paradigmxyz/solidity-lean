import VerifiedCompiler.EVM.Push

set_option Elab.async false

section

namespace Compact
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 6200000
set_option maxRecDepth 14000

def opInfo (base inputs outputs : Nat) : Opcode :=
  {available := true,base,inputs,outputs,dynamic := 0}

structure Book (cfg : Config) : Prop where
  fork : cfg.fork = .osaka
  zero : available cfg 0x5f = opInfo 2 0 1
  push : ∀ n, 1 ≤ n → n ≤ 32 → available cfg (0x5f+n) = opInfo 3 0 1
  complement : available cfg 0x19 = opInfo 3 1 1
  shiftL : available cfg 0x1b = opInfo 3 2 1
  shiftR : available cfg 0x1c = opInfo 3 2 1
  mul : available cfg 2 = opInfo 5 2 1
  div : available cfg 4 = opInfo 5 2 1

def place (f : Frame) (pre code : List Byte) (stk : List Word) (g : Nat) : Frame :=
  {f with code := pre ++ code, pc := pre.length, stack := stk, gas := g}

variable {cfg : Config} (book : Book cfg) (j : Journal) (f : Frame) (pre post : List Byte)
    (stk : List Word) (g : Nat)
include book

theorem headStep (op : Byte) (price a b : Nat)
    (table : available cfg op.toNat = opInfo price a b)
    (room : a ≤ stk.length) (fit : stk.length-a+b ≤ 1024) :
    instruction cfg j (place f pre (op::post) stk g) =
      decodeHead cfg j (place f pre (op::post) stk g) op (opInfo price a b) := by
  have atpc : (pre++(op::post))[pre.length]? = some op := by simp
  have within : ¬pre.length ≥ (pre++(op::post)).length := by simp
  have preFork : cfg.fork.atLeast .amsterdam = false := by rw [book.fork]; rfl
  rw [onByte]
  simp only [place,within,↓reduceIte,atpc,Option.getD_some,table]
  rw [splitDecoder]
  simp only [opInfo, Bool.not_true, Bool.false_eq_true, ↓reduceIte, preFork, Bool.false_and,
    Nat.not_lt_of_le room, Nat.not_lt_of_le fit, decide_false, Bool.false_or]

theorem zeroStep (room : stk.length < 1024) :
    instruction cfg j (place f pre (0x5f::post) stk (g+2)) =
      .ok (.next j (place f (pre++[0x5f]) post (0::stk) g)) := by
  rw [headStep book j f pre post stk _ 0x5f 2 0 1 book.zero (by omega) (by omega)]
  have step : ∀ t : Frame, ¬t.gas < 2 →
      decodeHead cfg j t 0x5f (opInfo 2 0 1) =
        next j {t with gas:=t.gas-2} (0 :: t.stack) := by
    intro t enough
    change (if t.gas < 2 then stepExhausted j else
      next j {t with gas:=t.gas-2} (0::t.stack)) = _
    rw [ite_eq_right enough]
  rw [step _ (show ¬g+2<2 by omega)]
  simp [place,next]

omit book in
theorem pushIsLiteral (n : Nat) (h : n ≤ 32) :
    pureOp (0x5f + n) = none := by
  have all : ∀ i : Fin 33, pureOp (0x5f + i.val) = none := by decide
  exact all ⟨n,by omega⟩

theorem literalStep (x : Word) (ne : x ≠ 0) (room : stk.length < 1024) :
    instruction cfg j (place f pre (emit x ++ post) stk (g+3)) =
      .ok (.next j (place f (pre++emit x) post (x::stk) g)) := by
  let n := (data x).length
  have hi : n ≤ 32 := short x
  have lo : 1 ≤ n := by
    have p := mt (empty x).mp ne
    exact List.length_pos_iff.mpr p
  have op := book.push n lo hi
  have pin := opByte n hi
  rw [← pin] at op
  change instruction cfg j (place f pre (opPush n :: (data x ++ post)) stk (g+3)) = _
  rw [headStep book j f pre (data x ++ post) stk _ (opPush n) 3 0 1 op (by omega) (by omega)]
  have bytes : pushValue (pre ++ opPush n :: (data x ++ post)) pre.length n = x := by
    have q := load pre post x
    rw [List.append_assoc] at q
    exact q
  have range : 0x60 ≤ 0x5f+n ∧ 0x5f+n ≤ 0x7f := by omega
  have index : 0x5f+n-0x5f = n := by omega
  simp only [decodeHead,opInfo,pin,pushIsLiteral n hi,range,↓reduceIte,
    place,show ¬g+3<3 by omega,index,bytes,Nat.add_sub_cancel]
  simp [emit,n,List.append_assoc,Nat.add_assoc,Nat.add_comm 1]

end Compact

end

section

/-! Forward byte execution, with exact continuation, work, charge and stack. -/
namespace Compact
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000

inductive Path (cfg : Config) (j : Journal) : Nat → Frame → Frame → Prop
  | nil {s} : Path cfg j 0 s s
  | cons {a b c : Frame} {n : Nat}
      (step : instruction cfg j a = .ok (.next j b)) (later : Path cfg j n b c) :
      Path cfg j (n+1) a c

variable {cfg : Config} {j : Journal} {x y z : Frame} {n m : Nat}

theorem Path.chain (p : Path cfg j n x y) (q : Path cfg j m y z) : Path cfg j (n+m) x z := by
  induction p with
  | nil => simpa using q
  | cons step _ ih =>
    rw [Nat.succ_add]
    exact .cons step (ih q)

theorem Path.continueRun (p : Path cfg j n x y) (fuel : Nat) {out : Result}
    (e : run fuel cfg j y = .ok out) :
    run (fuel+n) cfg j x = .ok {out with work:=out.work+n} := by
  induction p with
  | nil => exact e
  | @cons a b c n step _ ih =>
    rw [Nat.add_succ,run_next (fuel+n) step,ih e]
    rfl

def Acts (cfg : Config) (code : List Byte) (cost steps : Nat)
    (before after : List Word) : Prop :=
  ∀ (j : Journal) (f : Frame) (pre rest : List Byte) (gas : Nat),
    Path cfg j steps (place f pre (code++rest) before (gas+cost))
      (place f (pre++code) rest after gas)

variable {a b : List Byte} {s r u : List Word} {i k : Nat}

theorem splitAct (h : Acts cfg a i n s r) (g : Acts cfg b k m r u) :
    Acts cfg (a++b) (i+k) (n+m) s u := by
  intro j f pre rest gas
  have both := (h j f pre (b++rest) (gas+k)).chain (g j f (pre++a) rest gas)
  simpa only [List.append_assoc,Nat.add_assoc,Nat.add_comm k i] using both

def pushedPrice (x : Word) : Nat := if x = 0 then 2 else 3

theorem literalAct (t : Book cfg) (s : List Word) (x : Word) (room : s.length < 1024) :
    Acts cfg (emit x) (pushedPrice x) 1 s (x::s) := by
  intro j f pre rest g
  by_cases h : x = 0
  · subst x
    exact .cons (zeroStep t j f pre rest s g room) .nil
  · rw [pushedPrice,ite_eq_right h]
    exact .cons (literalStep t j f pre rest s g x h room) .nil

theorem arithmetic (t : Book cfg) (byte : Byte) (op : EVM.Op) (p inputs : Nat)
    (table : available cfg byte.toNat = opInfo p inputs 1)
    (decode : pureOp byte.toNat = some op) (inexp : byte.toNat ≠ 10)
    (enough : inputs ≤ s.length) (room : s.length-inputs+1 ≤ 1024)
    (ev : ∀ ctx, EVM.step ctx op s = some r) :
    Acts cfg [byte] p 1 s r := by
  intro j f pre rest g
  refine .cons ?_ .nil
  change instruction cfg j (place f pre (byte::rest) s (g+p)) = _
  rw [headStep t _ _ _ _ _ _ _ _ _ _ table enough room]
  simp only [decodeHead,decode,opInfo,place,inexp,↓reduceIte,Nat.add_zero,ev,Nat.sub_zero,
    show ¬g+p<p by omega,Nat.add_sub_cancel]
  simp [next]

end Compact

end

section

namespace Compact
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

def full : Word := ~~~(0:Word)

theorem shlEquation (s : Nat) (x : Word) (small : s < 256) :
    Evm.shl (BitVec.ofNat 256 s) x = x <<< s := by
  have sm : s < 2^256 := by omega
  have val : (BitVec.ofNat 256 s).toNat = s := Nat.mod_eq_of_lt sm
  have ok : (BitVec.ofNat 256 s).ult 256 = true := BitVec.ult_iff_toNat_lt.mpr
    (show _ < 256 by simpa only [val] using small)
  simp only [Evm.shl,ok,Bool.cond_true,BitVec.shiftLeft_ofNat_eq,Nat.mod_eq_of_lt sm]

end Compact

end
