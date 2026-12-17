import VerifiedCompiler.Codegen.Words

set_option Elab.async false

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact

/-! Solidity Panic(uint256), not an empty or reason-insensitive revert.
    The ABI selector occupies the final four bytes of slot zero. -/
def magic : Word := 0x4e487b71
def report (w : Word) : List Byte := [0x4e,0x48,0x7b,0x71] ++ wordBytes w

theorem loadError (w : Word) : readBytes (flatten [magic,w]) 28 36 = report w := by
  let m := flatten [magic,w]
  have len : m.length = 64 := byteCount _
  have found : readBytes m 28 36 = m.drop 28 := by
    apply List.ext_getElem
    · simp [readBytes,len]
    intro i hi hj
    have lim : 28+i < m.length := by simp at hj;omega
    simp [readBytes,List.getElem?_eq_getElem lim]
  rw [found]
  change (wordBytes magic ++ wordBytes w).drop 28 = _
  rw [List.drop_append_of_le_length (by rw [Execution.wordBytes_length];decide)]
  rfl

variable {c : Config} {stk : List Word}

theorem abort (k : Schedule c) (j : Journal) (f : Frame) (a b : List Byte)
    (w : Word) (g : Nat) (fit : stk.length ≤ 1024) :
    instruction c j (place (stamped f [magic,w]) a (0xfd::b) (28::36::stk) g) =
      .ok (.done ⟨.reverted,report w,j,g,0⟩) := by
  rw [headStep k.toBook _ _ _ _ _ _ 0xfd _ _ _ k.rv (by simp) (by simp;omega)]
  let st := place (stamped f [magic,w]) a (0xfd::b) (28::36::stk) g
  change (withMemory j st 0 28 36 fun q =>
    .ok (.done ⟨.reverted,readBytes q.memory 28 36,j,q.gas,0⟩)) = _
  have len : st.memory.length = 64 := byteCount _
  have same : requiredWords st.memory 28 36 = memoryWords st.memory := by
    rw [requiredWords,memoryWords,len]
    rfl
  have no : 0 + memoryCharge st.memory 28 36 = 0 := by
    rw [memoryCharge,same,Nat.sub_self]
  have ok : expand st.memory 28 36 = .ok st.memory := by
    simp only [expand,same,memoryWords,len]
    rfl
  have out : readBytes st.memory 28 36 = report w := loadError _
  simp only [withMemory,no,Nat.not_lt_zero,↓reduceIte,ok,Bind.bind,Except.bind,Nat.sub_zero]
  rw [out]
  rfl

def abortCode : Piece := ((push 36).join (push 28)).join (inst 0xfd 0)

theorem endError (k : Schedule c) (f : Frame) (w : Word) (fit : stk.length+2 < 1024) :
    Ends c (stamped f [magic,w]) abortCode stk false (report w) := by
  have a : Runs c (stamped f [magic,w]) ((push 36).join (push 28)) stk (28::36::stk) :=
    Runs.pair (pushRuns k _ (by omega)) (pushRuns k _ (by simp;omega))
  refine a.thenEnd ?_
  intro j pre post g fuel
  exact run_done fuel (abort k j f pre post w g (by omega))

def saveError := ((push (pointer 1)).join (write 1)).join abortCode

theorem fillError (k : Schedule c) (f : Frame) (w : Word) (fit : stk.length+2 < 1024) :
    Ends c (stamped f [magic]) saveError (w::stk) false (report w) := by
  intro j pre post g fuel
  let n := push (pointer 1)
  have first := (pushRuns (f:=stamped f [magic]) (stk:=w::stk) k (pointer 1) (by simp;omega))
     j pre (0x52::(abortCode.bytes++post)) ((g+abortCode.gas)+(write 1).gas)
  have second := Path.cons (storeNext k f [magic] w (by simp) fit j (pre++n.bytes)
    (abortCode.bytes++post) (g+abortCode.gas)) .nil
  have done := endError k f w fit j ((pre++n.bytes)++[0x52]) post g fuel
  have merged := (first.chain second).continueRun (fuel+abortCode.steps) done
  simpa only [saveError,Piece.join,write,inst,n,push,List.append_assoc,List.cons_append,
    List.nil_append,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using merged

def panic := (save 0 (.literal magic)).join saveError

theorem panicExit (k : Schedule c) (f : Frame) (w : Word)
    (fit : stk.length+3 < 1024) (clear : f.memory = []) :
    Ends c f panic (w::stk) false (report w) := by
  have put := store k f (.literal magic) (xs:=[]) (stk:=w::stk) (by simp)
    (by simp;omega) (by simp [Signal.depth];omega)
  have ok := put.thenEnd (fillError k f w (stk:=stk) (by omega))
  rw [show stamped f [] = f by simp [stamped,flatten,←clear]] at ok
  exact ok

end WordVM

end

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact

/-! Fixed-width offsets avoid relying on a guessed layout fixpoint.
    Payloads may contain arbitrary bytes, including apparent JUMPDESTs. -/
def padded : Nat → Word → List Byte
  | 0, _ => []
  | n+1, w => padded n (w >>> 8) ++ [w.setWidth 8]

@[simp] theorem paddedSize (n : Nat) (x : Word) : (padded n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [padded,ih]

theorem wordRoundtrip (n : Nat) (x : Word) (bound : x.toNat < 256^n) :
    (padded n x).foldl putByte 0 = x := by
  induction n generalizing x with
  | zero =>
    have e : x = 0 := BitVec.eq_of_toNat_eq (by simp at bound; exact bound)
    rw [e];rfl
  | succ n ih =>
    have h : (x >>> 8).toNat < 256^n := by
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
      rw [Nat.pow_succ] at bound
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).2 bound
    rw [padded,List.foldl_append,ih _ h]
    exact snocWord x

def address (n : Nat) : Piece := ⟨0x61 :: padded 2 (Series.w n),3,1⟩

@[simp] theorem addressSize (n : Nat) : (address n).bytes.length = 3 := by
  simp [address]

theorem decodedAddress (pre post : List Byte) (n : Nat) (bound : n < 65536) :
    pushValue (pre ++ 0x61 :: (padded 2 (Series.w n) ++ post)) pre.length 2 = Series.w n := by
  unfold pushValue
  have h := inside (pre++[0x61]) (padded 2 (Series.w n)) post
  simp only [List.length_append,List.length_cons,List.length_nil,paddedSize,
    List.append_assoc,List.cons_append,List.nil_append] at h
  rw [h]
  exact wordRoundtrip 2 (Series.w n) (by
    change n % 2^256 < 65536
    rw [Nat.mod_eq_of_lt (by omega)]
    exact bound)

theorem addressActs {c : Config} (k : Schedule c) (n : Nat) (stk : List Word)
    (bound : n < 65536) (room : stk.length < 1024) :
    Acts c (address n).bytes 3 1 stk (Series.w n :: stk) := by
  intro j f pre post g
  refine .cons ?_ .nil
  change instruction c j (place f pre (0x61 :: (padded 2 (Series.w n) ++ post)) stk (g+3)) = _
  have op := k.push 2 (by decide) (by decide)
  rw [headStep k.toBook j f pre (padded 2 (Series.w n) ++ post) stk _ 0x61 3 0 1 op
      (by omega) (by omega)]
  have decode : pureOp (0x61 : Byte).toNat = none := rfl
  have range : 0x60 ≤ (0x61 : Byte).toNat ∧ (0x61 : Byte).toNat ≤ 0x7f := by decide
  have index : (0x61 : Byte).toNat-0x5f = 2 := rfl
  simp only [decodeHead,opInfo,decode,range,↓reduceIte,
    place,show ¬g+3<3 by omega,index,decodedAddress pre post n bound,Nat.add_sub_cancel]
  simp [address,List.append_assoc,Nat.add_assoc]

def Exact (p : Piece) := Align.Aligned p.bytes
theorem Exact.join {a b : Piece} (x : Exact a) (y : Exact b) : Exact (a.join b) :=
  Align.Aligned.join x y
theorem goodAddress (d : Nat) : Exact (address d) :=
  Align.one 0x61 _ (by rw [paddedSize];rfl)
theorem goodPush (d : Word) : Exact (push d) := Align.push d
theorem goodInst (d : Byte) (fee : Nat) (o : Align.skip d = 0) :
    Exact (inst d fee) := Align.byte d o

theorem soundEncoding (e : Signal) : Exact e.emit := by
  induction e with
  | arg i => exact (goodPush _).join (goodInst _ _ (by decide))
  | literal x => exact goodPush x
  | unary k x ix => exact ix.join (goodInst k.code _ (by cases k <;> decide))
  | binary k x y ix iy => exact (iy.join ix).join (goodInst k.code _ (by cases k <;> decide))
  | triple k x y z ix iy iz =>
    exact ((iz.join iy).join ix).join (goodInst k.code _ (by cases k <;> decide))

theorem storeCorrect (n : Nat) (e : Signal) : Exact (save n e) :=
  ((soundEncoding e).join (goodPush _)).join (goodInst 0x52 _ (by decide))

theorem storesCorrect (n : Nat) (es : List Signal) : Exact (storeAll n es) := by
  induction es generalizing n with
  | nil => exact Align.empty
  | cons e es ih => exact (storeCorrect n e).join (ih (n+1))

theorem answerCorrect (es : List Signal) : Exact (answer es) :=
   (storesCorrect _ _).join (((goodPush _).join (goodPush 0)).join (goodInst 0xf3 _ (by decide)))

theorem errorCorrect : Exact panic :=
  (storeCorrect _ _).join (((goodPush _).join (goodInst 0x52 _ (by decide))).join
    (((goodPush 36).join (goodPush 28)).join (goodInst 0xfd _ (by decide))))

end WordVM

end

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact

/-! Relocatable conditionals with an explicit entry stack. A jump
    cannot point into an immediate, even for a selector with zeroes.
    Work and gas are chosen by the branch actually executed. -/
def StopsAt (c : Config) (f : Frame) (pc : Nat) (p : Piece)
    (stack : List Word) (ok : Bool) (out : List Byte) : Prop :=
  ∀ (j : Journal) (pre post : List Byte) (g fuel : Nat),
    pre.length = pc → Align.Aligned pre →
    SolarTV.EVM.State.run (fuel+p.steps) c j (place f pre (p.bytes ++ post) stack (g+p.gas)) =
      .ok ⟨if ok then .success else .reverted,out,j,g,p.steps⟩

variable {c : Config} {f : Frame} {pc : Nat} {p q : Piece}
    {xs ys stk : List Word} {ok : Bool} {out : List Byte}

theorem terminal (h : Ends c f p stk ok out) : StopsAt c f pc p stk ok out :=
   fun j a b g n _ _ => h j a b g n

theorem Runs.attach (u : Runs c f p xs ys) (aligned : Exact p)
    (v : StopsAt c f (pc+p.bytes.length) q ys ok out) :
    StopsAt c f pc (p.join q) xs ok out := by
  intro j pre post g fuel len a
  have endp := v j (pre++p.bytes) post g fuel (by simp [len]) (a.join aligned)
  have join := (u j pre (q.bytes++post) (g+q.gas)).continueRun (fuel+q.steps) endp
  simpa only [Piece.join,List.append_assoc,Nat.add_assoc,Nat.add_comm q.gas p.gas,
     Nat.add_comm q.steps p.steps] using join

def flag (d : Nat) := (address d).join (inst 0x57 10)

theorem flagGood (d : Nat) : Exact (flag d) :=
  (goodAddress d).join (goodInst 0x57 10 (by decide))

@[simp] theorem flagLen (d : Nat) : (flag d).bytes.length = 4 := by
  simp [flag,Piece.join,inst]

def label := inst 0x5b 1

theorem goLabel (k : Schedule c) (f : Frame) (fit : stk.length ≤ 1024) :
    Runs c f label stk stk := by
  intro j pre post g
  exact .cons (Gate.label k.toPrices j f pre post g stk fit) .nil

theorem flagZero (k : Schedule c) (f : Frame) (d : Nat) (bound : d < 65536)
    (fit : stk.length+2 ≤ 1024) : Runs c f (flag d) (0::stk) stk := by
  refine Runs.pair (Runs.pure _ (addressActs k d _ bound (by simp;omega))) ?_
  intro j pre post g
  exact .cons (Gate.noJump k.toPrices j f pre post g stk (Series.w d) (by omega)) .nil

def dest (pc : Nat) (p : Piece) := pc + 4 + p.bytes.length
def front (pc : Nat) (p : Piece) := (flag (dest pc p)).join p
def choose (pc : Nat) (p q : Piece) (x : Word) : Piece :=
  ⟨(front pc p).bytes ++ (0x5b :: q.bytes),
   13 + (if x = 0 then p.gas else 1+q.gas),
   2 + (if x = 0 then p.steps else 1+q.steps)⟩

theorem exactChoice (pc : Nat) (x : Word) (a : Exact p) (b : Exact q) :
    Exact (choose pc p q x) :=
  ((flagGood _).join a).join ((goodInst 0x5b 1 (by decide)).join b)

theorem chooseZero (k : Schedule c) (f : Frame) (p q : Piece)
    (bound : dest pc p < 65536) (fit : stk.length+2 ≤ 1024)
    (right : StopsAt c f (pc+4) p stk ok out) :
    StopsAt c f pc (choose pc p q 0) (0::stk) ok out := by
  intro j pre post g fuel len aligned
  have h := (flagZero k f _ bound fit).attach (pc:=pc) (flagGood _) (q:=p)
     (by rw [flagLen];exact right) j pre ((0x5b :: q.bytes) ++ post) g fuel len aligned
  simp only [choose,front,Piece.join,flag,address,inst,ite_true,List.append_assoc] at h ⊢
  exact h

theorem goRight (k : Schedule c) (j : Journal) (f : Frame) (n : Nat)
    (stk : List Word) (x : Word) (nz : x ≠ 0) (pre : List Byte)
    (post : List Byte) (p : Piece)
    (fit : stk.length + 2 ≤ 1024) (align : Align.Aligned pre) (body : Exact p)
    (len : pre.length = pc) (bound : dest pc p < 65536) :
    Path c j 2
      (place f pre ((front pc p).bytes ++ 0x5b::post) (x::stk) (n+13))
      (place f (pre++(front pc p).bytes) (0x5b::post) stk n) := by
  let d := dest pc p
  let a := pre ++ (front pc p).bytes
  have good : Align.Aligned a := align.join ((flagGood _).join body)
  have eq : (Series.w d).toNat = a.length := by
    have rd : (Series.w d).toNat = d := Nat.mod_eq_of_lt (by unfold d;omega)
    rw [rd]
    simp only [a,front,Piece.join,List.length_append,len,flagLen,dest,d,Nat.add_assoc]
  have yes := Align.target a post _ good eq
  have jump := Gate.takeJump k.toPrices j f (pre++(address d).bytes)
    (p.bytes++(0x5b::post)) n stk (Series.w d) x (by omega) a (0x5b::post)
    nz (by simp [a,front,flag,Piece.join,inst,List.append_assoc,d]) eq yes
  have pushIt := addressActs k d (x::stk) bound (by simp;omega) j f pre
    (0x57::(p.bytes++(0x5b::post))) (n+10)
  have chain := pushIt.chain (Path.cons jump .nil)
  simpa only [a,d,front,flag,Piece.join,inst,List.append_assoc,List.cons_append,List.nil_append,
      Nat.add_assoc] using chain

theorem chooseNonzero (k : Schedule c) (f : Frame) (p q : Piece) (x : Word)
    (nz : x ≠ 0) (bound : dest pc p < 65536) (fit : stk.length+2 ≤ 1024)
    (good : Exact p) (fail : StopsAt c f (dest pc p + 1) q stk ok out) :
    StopsAt c f pc (choose pc p q x) (x::stk) ok out := by
  intro j pre post g fuel len aligned
  let before := pre++(front pc p).bytes
  have ge : Align.Aligned before := aligned.join ((flagGood _).join good)
  have loc : before.length = dest pc p := by
    simp [before,front,Piece.join,len,dest,Nat.add_assoc]
  have destPath := (goLabel k f (stk:=stk) (by omega)).attach
    (pc:=dest pc p) (goodInst 0x5b 1 (by decide)) fail
  have tail := destPath j before post g fuel loc ge
  have hop := goRight k j f (g+(1+q.gas)) stk x nz pre (q.bytes++post)
     p fit aligned good len bound
  have final := hop.continueRun (fuel+(1+q.steps)) (by
     simpa only [Piece.join,label,inst,List.append_assoc,List.cons_append,List.nil_append] using tail)
  simpa only [choose,nz,↓reduceIte,List.append_assoc,List.cons_append,
      Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using final

end WordVM

end
