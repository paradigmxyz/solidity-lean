import VerifiedCompiler.EVM.Storage

set_option Elab.async false

section

/-! Extending a well-scanned prefix cannot invalidate a jump destination.
The scanner is the EVM model's own scanner; in particular, 0x5b in PUSH
data is not a label. This proof does not trust a table from the optimizer. -/
namespace Gate
open SolarTV SolarTV.EVM.State EvmRules Compact
set_option maxRecDepth 17000
set_option maxHeartbeats 5400000

theorem scans {fuel pc goal : Nat} {code : List Byte}
    (h : goal ∈ jumpDestinations fuel code pc)
    (tail : List Byte) (extra : Nat) :
    goal ∈ jumpDestinations (fuel + extra) (code ++ tail) pc := by
  induction fuel generalizing pc with
  | zero => simp [jumpDestinations] at h
  | succ n ih =>
    rw [jumpDestinations] at h
    by_cases inside : pc < code.length
    · have inside' : pc < (code++tail).length := by simp; omega
      rw [ite_eq_right (Nat.not_le.mpr inside)] at h
      rw [Nat.succ_add, jumpDestinations, ite_eq_right (Nat.not_le.mpr inside'),
        List.getElem?_append_left inside]
      dsimp only at h ⊢
      split at h <;> rename_i test
      · rw [ite_eq_left test]
        cases List.mem_cons.mp h with
        | inl e => exact List.mem_cons.mpr (.inl e)
        | inr later => exact List.mem_cons.mpr (.inr (ih later))
      · rw [ite_eq_right test]
        exact ih h
    · simp only [ite_eq_left (Nat.le_of_not_lt inside), List.not_mem_nil] at h

theorem dest {p : Word} {code : List Byte} (h : validJump code p = true) (tail : List Byte) :
    validJump (code++tail) p = true := by
  simp only [validJump,List.contains_iff_mem,List.length_append] at h ⊢
  exact scans h tail tail.length

def first : List Byte := [0x34,0x60,0x1d,0x57]
def read : List Byte := [0x5f,0x35,0x60,0xe0,0x1c]
def get : List Byte := [0x80,0x63,0x3f,0xa4,0xf2,0x45,0x14,0x60,0x21,0x57]
def set : List Byte := [0x80,0x63,0xb8,0xe0,0x10,0xde,0x14,0x60,0x2a,0x57]
def fail : List Byte := [0x5b,0x5f,0x5f,0xfd]
def load (t : Bool) : Byte := if t then 0x5c else 0x54
def getter (t : Bool) : List Byte := [0x5b,0x5f,load t,0x5f,0x52,0x60,0x20,0x5f,0xf3]
def header (t : Bool) : List Byte := first ++ read ++ get ++ set ++ fail ++ getter t ++ [0x5b]

theorem rejects (t : Bool) (tail : List Byte) :
    validJump (header t ++ tail) 29 = true := by
  apply dest
  cases t <;> decide

theorem returns (t : Bool) (tail : List Byte) :
    validJump (header t ++ tail) 33 = true := by
  apply dest
  cases t <;> decide

theorem updates (t : Bool) (tail : List Byte) :
    validJump (header t ++ tail) 42 = true := by
  apply dest
  cases t <;> decide
end Gate

end

section

namespace Gate
open SolarTV SolarTV.EVM.State EvmRules Compact
set_option maxRecDepth 20000
set_option maxHeartbeats 8500000

/-- Only table entries reachable by the compiler are constrained. -/
structure Prices (cfg : Config) : Prop extends Plus cfg where
  cv : available cfg 0x34 = opInfo 2 0 1
  cd : available cfg 0x35 = opInfo 3 1 1
  eq : available cfg 0x14 = opInfo 3 2 1
  ji : available cfg 0x57 = opInfo 10 2 0
  jd : available cfg 0x5b = opInfo 1 0 0
  rt : available cfg 0xf3 = opInfo 0 2 0
  rv : available cfg 0xfd = opInfo 0 2 0
  ms : available cfg 0x52 = opInfo 3 2 0
  loads : ∀ t, ∃ price, available cfg (load t).toNat = opInfo price 1 1
  copy : available cfg 0x39 = ⟨true,3,3,3,0⟩

variable {cfg : Config} (p : Prices cfg) (w : Journal) (f : Frame)
    (pre post : List Byte) (g : Nat) (s : List Word)
include p

theorem payment (room : s.length < 1024) :
    instruction cfg w (place f pre (0x34::post) s (g+2)) =
      .ok (.next w (place f (pre++[0x34]) post (f.environment.value::s) g)) := by
  rw [headStep p.toBook _ _ _ _ _ _ 0x34 _ _ _ p.cv (by omega) (by omega)]
  let input := place f pre (0x34::post) s (g+2)
  change (if g+2 < 2 then stepExhausted w else
    next w {input with gas:=g+2-2} (f.environment.value::s)) = _
  rw [ite_eq_right (by omega)]
  simp [input,place,next]

theorem calldata (room : s.length < 1024) :
    instruction cfg w (place f pre (0x35::post) (0::s) (g+3)) =
      .ok (.next w (place f (pre++[0x35]) post (readWord f.environment.input 0::s) g)) := by
  rw [headStep p.toBook _ _ _ _ _ _ 0x35 _ _ _ p.cd (by simp) (by simp;omega)]
  let input := place f pre (0x35::post) (0::s) (g+3)
  change (if g+3 < 3 then stepExhausted w else
    next w {input with gas:=g+3-3} (readWord f.environment.input 0::s)) = _
  rw [ite_eq_right (by omega)]
  simp [input,place,next]

theorem label (room : s.length ≤ 1024) :
    instruction cfg w (place f pre (0x5b::post) s (g+1)) =
      .ok (.next w (place f (pre++[0x5b]) post s g)) := by
  rw [headStep p.toBook _ _ _ _ _ _ 0x5b _ _ _ p.jd (by omega) (by omega)]
  let input := place f pre (0x5b::post) s (g+1)
  change (if g+1 < 1 then stepExhausted w else
    next w {input with gas:=g+1-1} s) = _
  rw [ite_eq_right (by omega)]
  simp [input,place,next]

theorem jump (d c : Word) (room : s.length ≤ 1024) :
    instruction cfg w (place f pre (0x57::post) (d::c::s) (g+10)) =
      if c = 0 then .ok (.next w (place f (pre++[0x57]) post s g))
      else if validJump (pre++0x57::post) d = true then
        .ok (.next w {f with code:=pre++0x57::post,pc:=d.toNat,stack:=s,gas:=g})
      else stepFailed w := by
  rw [headStep p.toBook _ _ _ _ _ _ 0x57 _ _ _ p.ji (by simp) (by simp;omega)]
  let input := place f pre (0x57::post) (d::c::s) (g+10)
  change (if g+10 < 10 then stepExhausted w else
    if true && c == 0 then next w {input with gas:=g+10-10} s else
    if !validJump input.code d then stepFailed w else
    .ok (.next w {input with stack:=s, pc:=d.toNat,gas:=g+10-10})) = _
  rw [ite_eq_right (by omega)]
  simp only [input,place,next,Nat.add_sub_cancel,List.append_assoc,List.cons_append,
    List.nil_append,List.length_append,List.length_cons,List.length_nil]
  cases h : validJump (pre++0x57::post) d <;> by_cases z : c=0 <;> simp [z]

theorem takeJump (d c : Word) (room : s.length ≤ 1024)
    (before after : List Byte) (nonzero : c ≠ 0)
    (same : pre++0x57::post=before++after)
    (idx : d.toNat=before.length) (valid : validJump (before++after) d = true) :
    instruction cfg w (place f pre (0x57::post) (d::c::s) (g+10)) =
      .ok (.next w (place f before after s g)) := by
  rw [jump p w f pre post g s d c room, ite_eq_right nonzero, same, ite_eq_left valid,idx]
  rfl

theorem noJump (d : Word) (room : s.length ≤ 1024) :
    instruction cfg w (place f pre (0x57::post) (d::0::s) (g+10)) =
      .ok (.next w (place f (pre++[0x57]) post s g)) := by
  rw [jump p w f pre post g s d _ room,ite_eq_left rfl]

theorem isEq (a b : Word) (room : s.length < 1024) :
    Acts cfg [0x14] 3 1 (a::b::s) ((if a = b then 1 else 0)::s) := by
  apply arithmetic p.toBook 0x14 .eq 3 2 p.eq rfl (by decide) (by simp) (by simp;omega)
  intro ctx
  by_cases e : a = b <;> simp [EVM.step,Evm.eq,e]

end Gate

end

section

namespace Gate
open SolarTV SolarTV.EVM.State EvmRules Compact
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000

def selector (bs : List Byte) : Word := Evm.shr 224 (readWord bs 0)
def peek : Word := 0x3fa4f245
def poke : Word := 0xb8e010de
def arms (v : Word) (dest : Word) : List Byte :=
  [0x80] ++ Compact.emit v ++ [0x14] ++ Compact.emit dest ++ [0x57]

theorem armGet : get = arms peek 33 := by decide
theorem armSet : set = arms poke 42 := by decide
theorem distinct : peek ≠ poke := by decide

variable {cfg : Config} (p : Prices cfg) (w : Journal) (f : Frame)
   (a b : List Byte) (g : Nat)
include p

theorem extract :
    Path cfg w 4 (place f a (read++b) [] (g+11))
      (place f (a++read) b [selector f.environment.input] g) := by
  have step : Acts cfg [0x1c] 3 1 [224,readWord f.environment.input 0] [selector f.environment.input] :=
    arithmetic p.toBook 0x1c .shr 3 2 p.shiftR rfl (by decide) (by simp) (by simp) (fun _ => rfl)
  have l : Compact.emit 224 = [0x60,0xe0] := by decide
  let v := readWord f.environment.input 0
  have pushed := literalStep p.toBook w f (a++[0x5f,0x35]) (0x1c::b) [v] (g+3) 224
    (by decide) (by simp)
  rw [l] at pushed
  refine .cons (zeroStep p.toBook w f a (0x35::0x60::0xe0::0x1c::b) [] (g+9) (by simp)) ?_
  refine .cons (calldata p w f _ (0x60::0xe0::0x1c::b) (g+6) [] (by simp)) ?_
  simp only [List.append_assoc,List.cons_append,List.nil_append,read]
  refine .cons pushed ?_
  have last := step w f (a++[0x5f,0x35,0x60,0xe0]) b g
  rw [List.append_assoc] at last
  rw [List.append_assoc]
  exact last

def front (d : Word) : List Byte := [0x34] ++ Compact.emit d
def compare (key d : Word) : List Byte := [0x80] ++ Compact.emit key ++ [0x14] ++ Compact.emit d

theorem paymentTest (d : Word) (ne : d ≠ 0) :
    Path cfg w 2 (place f a (front d ++ b) [] (g+5))
      (place f (a++front d) b [d,f.environment.value] g) := by
  refine .cons (payment p w f a (Compact.emit d++b) (g+3) [] (by decide)) ?_
  simp only [front,←List.append_assoc]
  exact .cons (literalStep p.toBook w f _ b [f.environment.value] g d ne (by simp)) .nil

theorem armTest (key dest x : Word) (large : key ≠ 0) (positive : dest ≠ 0) :
    Path cfg w 4 (place f a (compare key dest++b) [x] (g+12))
      (place f (a++compare key dest) b [dest,if key = x then 1 else 0,x] g) := by
  have twice := duplicate p.toPlus x [] (by decide)
  have lit := literalAct p.toBook [x,x] key (by simp)
  have eqn := isEq p [x] key x (by simp)
  have target := literalAct p.toBook [if key = x then 1 else 0,x] dest (by simp)
  have test := splitAct (splitAct (splitAct twice lit) eqn) target
  simp only [pushedPrice,large,positive,↓reduceIte] at test
  exact test w f a b g

end Gate

end
