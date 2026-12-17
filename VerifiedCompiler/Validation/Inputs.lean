import VerifiedCompiler.Source.Compiler

set_option Elab.async false

section

namespace Harvest
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact WordVM

/-! Symbolic inputs for an actual scheduled EVM program. The last
    three register names are reserved for the payment, calldata length
    and word at zero. All other registers read ABI slots, padded with
    zero exactly as CALLDATALOAD does. No assumptions on well-formed
    inputs are made when interpreting a block. -/

abbrev cap := 65533
def image (e : Env) : WordVM.Input := fun i =>
  if i < cap then Tape.args e.input i
  else if i = cap then e.value
  else if i = cap+1 then Series.w e.input.length
  else readWord e.input 0

def coin : Signal := .arg ⟨cap,by decide⟩
def width : Signal := .arg ⟨cap+1,by decide⟩
def headWord : Signal := .arg ⟨cap+2,by decide⟩
def headKey : Signal := .binary .shr (.literal 224) headWord

theorem envEq (e : Env) (n : Nat) (fits : n ≤ cap) :
    instantiate (image e) (WordVM.initial n) = arguments n e.input := by
  funext i
  simp only [instantiate,WordVM.initial,arguments]
  by_cases h : i < n
  · rw [dite_eq_left (by unfold cap at *;omega),ite_eq_left h,ite_eq_left h]
    change image e i = _
    rw [image,ite_eq_left (Nat.lt_of_lt_of_le h fits)]
    rfl
  · rw [ite_eq_right h]
    split <;> simp [Signal.eval]

abbrev Stack := List Signal
def showAt (e : Env) (s : Stack) : List Word := s.map (Signal.eval (image e))
theorem count (e : Env) (s : Stack) : (showAt e s).length = s.length := List.length_map _

def un (op : Unary) : Signal → Signal
  | .literal x => .literal (op.apply x)
  | x => .unary op x

def bin (op : Binary) : Signal → Signal → Signal
  | .literal x,.literal y => .literal (op.apply x y)
  | x,y => .binary op x y

theorem unaryEq (a : WordVM.Input) (op : Unary) (x : Signal) :
    (un op x).eval a = op.apply (x.eval a) := by cases x <;> rfl

theorem binaryEq (a : WordVM.Input) (op : Binary) (x y : Signal) :
    (bin op x y).eval a = op.apply (x.eval a) (y.eval a) := by
  cases x <;> cases y <;> rfl

end Harvest

end

section

namespace Harvest
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact WordVM

/-! Re-read arithmetic and stack instructions directly from the
    deployed bytes. No source or IR operation list is trusted. -/
inductive Atom where
  | const (x : Word)
  | unary (op : Unary)
  | binary (op : Binary)
  | triple (op : Triple)
  | dup (i : Fin 16)
  | swap (i : Fin 16)
  | pop | payment | word | size | label

namespace Atom

def code : Atom → Piece
  | .const k => push k
  | .unary k => inst k.code k.gas
  | .binary k => inst k.code k.gas
  | .triple k => inst k.code k.gas
  | .dup i => inst (BitVec.ofNat 8 (128+i.val)) 3
  | .swap i => inst (BitVec.ofNat 8 (144+i.val)) 3
  | .pop => inst 0x50 2
  | .payment => inst 0x34 2
  | .word => inst 0x35 3
  | .size => inst 0x36 2
  | .label => inst 0x5b 1

def address (w : Word) : Option Signal :=
  if w = 0 then some headWord else
  let i := (w.toNat - 4)/32
  if h : i < cap then
    if w = Series.w (Tape.parameter i) then some (.arg ⟨i,by unfold cap at h;omega⟩)
    else none
  else none

def act : Atom → Stack → Option Stack
  | .const v,stk => some (.literal v::stk)
  | .unary k,x::stk => some (un k x::stk)
  | .binary k,x::y::stk => some (bin k x y::stk)
  | .triple k,x::y::z::stk => some (.triple k x y z::stk)
  | .dup i,stk => (stk[i.val]?).map (·::stk)
  | .swap i,x::stk => (stk[i.val]?).map (fun y => y :: stk.set i.val x)
  | .pop,_::stk => some stk
  | .payment,stk => some (coin::stk)
  | .word,.literal w::stk => (address w).map (·::stk)
  | .size,stk => some (width::stk)
  | .label,stk => some stk
  | _,_ => none

variable {c : Config} (k : Schedule c) (f : Frame)
include k

theorem loaded {v x} (a : address v = some x) (stk : List Word)
    (h : stk.length+1 < 1024) :
    Runs c f (.word : Atom).code (v::stk) (x.eval (image f.environment)::stk) := by
  intro j pre post g
  unfold address at a
  split at a
  next z =>
    subst v
    cases a
    exact .cons (Gate.calldata k.toPrices j f pre post g stk (by omega)) .nil
  next =>
    dsimp only at a
    split at a
    next fit =>
      split at a
      next eq =>
        cases a
        let i := (v.toNat-4)/32
        change i < cap at fit
        change Path _ _ _ _ (place _ _ _ (image f.environment i::_) _)
        rw [image,ite_eq_left fit]
        have step := Tape.read k.toTariff j f pre post g i stk
          (by unfold Tape.parameter; unfold cap at fit;omega) (by simpa using h)
        rw [←show v = Series.w (Tape.parameter i) from eq] at step
        exact .cons step .nil
      contradiction
    contradiction

/-- This statement quantifies over the actual gas and position, including
    byte suffixes never interpreted as code. It accounts for the stack
    depth of each intermediate operation, not just its net effect. -/
theorem carries {a : Atom} {s t : Stack} (room : s.length < 1024)
    (ok : act a s = some t) :
    Runs c f a.code (showAt f.environment s) (showAt f.environment t) := by
  let e := f.environment
  let u := image e
  have fit : (showAt f.environment s).length < 1024 := by rw [count]; exact room
  cases a with
  | const x =>
    cases ok
    exact pushRuns k _ fit
  | payment =>
    cases ok
    intro j pre post g
    exact .cons (Gate.payment k.toPrices j f pre post g _ fit) .nil
  | size =>
    cases ok
    intro j pre post g
    exact .cons (Fused.cdSize k.toFused j f pre post g _ fit) .nil
  | label =>
    cases ok
    intro j pre post g
    exact .cons (Gate.label k.toPrices j f pre post g _ (Nat.le_of_lt fit)) .nil
  | dup i =>
    simp only [act,Option.map_eq_some_iff] at ok
    obtain ⟨x,hit,rfl⟩ := ok
    apply Runs.pure
    exact Tape.duplicate k.toTariff i (showAt e s) (x.eval u) fit
      (by simp [showAt,hit,u,e])
  | pop =>
    cases s with
    | nil => contradiction
    | cons x xs =>
      cases ok
      exact Runs.pure _ (Tape.discard k.toTariff _ _ fit)
  | swap i =>
    cases s with
    | nil => contradiction
    | cons x xs =>
      simp only [act,Option.map_eq_some_iff] at ok
      obtain ⟨y,hit,rfl⟩ := ok
      have z := Tape.exchange k.toTariff i (x.eval u) (y.eval u) (showAt e xs)
        (by simpa [showAt] using room) (by simp [showAt,hit,u,e])
      apply Runs.pure
      simpa only [showAt,List.map_cons,List.map_set,u,e,code,inst] using z
  | word =>
    cases s with
    | nil => contradiction
    | cons x xs =>
      cases x <;> try contradiction
      simp only [act,Option.map_eq_some_iff] at ok
      obtain ⟨y,hit,rfl⟩ := ok
      exact loaded k f hit (showAt e xs) (by simpa [showAt] using room)
  | unary op =>
    cases s with
    | nil => contradiction
    | cons x xs =>
      cases ok
      simp only [showAt,List.map_cons,unaryEq]
      exact Runs.pure _ (Unary.acts k op _ _ (Nat.le_of_lt fit))
  | binary op =>
    match s with
    | x::y::xs =>
      cases ok
      simp only [showAt,List.map_cons,binaryEq]
      exact Runs.pure _ (Binary.acts k op _ _ _ (Nat.le_of_lt fit))
    | [] | [_] => contradiction
  | triple op =>
    match s with
    | x::y::z::xs =>
      cases ok
      exact Runs.pure _ (Triple.acts k op _ _ _ _ (Nat.le_of_lt fit))
    | [] | [_] | [_,_] => contradiction

end Atom

/-- Consume exactly the bytes of a verified primitive. Unsupported
    spellings cannot turn into an alternative operation. -/
abbrev Bytes := List Byte

def remove (code actual : Bytes) : Option Bytes :=
  if actual.take code.length == code then some (actual.drop code.length)
  else none

theorem removed {code actual rest} (h : remove code actual = some rest) :
    actual = code ++ rest := by
  unfold remove at h
  split at h
  next same =>
    cases h
    exact (List.take_append_drop code.length actual).symm.trans
      (congrArg (· ++ actual.drop code.length) (eq_of_beq same))
  contradiction

def suggest (b : Byte) (rest : Bytes) : Option Atom :=
  match b.toNat with
  | 0x01 => some (.binary .add)
  | 0x02 => some (.binary .mul)
  | 0x03 => some (.binary .sub)
  | 0x04 => some (.binary .div)
  | 0x05 => some (.binary .sdiv)
  | 0x06 => some (.binary .mod)
  | 0x07 => some (.binary .smod)
  | 0x08 => some (.triple .addmod)
  | 0x09 => some (.triple .mulmod)
  | 0x0b => some (.binary .signextend)
  | 0x10 => some (.binary .lt)
  | 0x11 => some (.binary .gt)
  | 0x12 => some (.binary .slt)
  | 0x13 => some (.binary .sgt)
  | 0x14 => some (.binary .eq)
  | 0x15 => some (.unary .isZero)
  | 0x16 => some (.binary .band)
  | 0x17 => some (.binary .bor)
  | 0x18 => some (.binary .bxor)
  | 0x19 => some (.unary .inv)
  | 0x1a => some (.binary .byte)
  | 0x1b => some (.binary .shl)
  | 0x1c => some (.binary .shr)
  | 0x1d => some (.binary .sar)
  | 0x1e => some (.unary .clz)
  | 0x34 => some .payment
  | 0x35 => some .word
  | 0x36 => some .size
  | 0x50 => some .pop
  | 0x5b => some .label
  | n =>
    if 95 ≤ n && n ≤ 127 then
      let w := (rest.take (n-95)).foldl (fun x v => x*256 + v.toNat) 0
      some (.const (Series.w w))
    else if h : 128 ≤ n ∧ n < 144 then some (.dup ⟨n-128,by omega⟩)
    else if h : 144 ≤ n ∧ n < 160 then some (.swap ⟨n-144,by omega⟩)
    else none

end Harvest

end

section

namespace Harvest
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact WordVM

/-! Every edge is a single priced EVM transition. Rebuilding the
    complete byte array at jumps makes destination validation insensitive
    to the path taken, including intervening PUSH immediates. -/
structure Cursor where
  pre : Bytes
  post : Bytes
  stk : Stack

def Cursor.frame (q : Cursor) (f : Frame) (g : Nat) : Frame :=
  place f q.pre q.post (showAt f.environment q.stk) g

structure Move where
  point : Cursor
  cost : Nat

def Takes (c : Config) (f : Frame) (q : Cursor) (m : Move) : Prop :=
  ∀ (j : Journal) (g : Nat), Path c j 1 (q.frame f (g+m.cost)) (m.point.frame f g)

def bump (q : Cursor) (a : Atom) : Option Move := do
  guard (q.stk.length < 1024)
  let s ← a.act q.stk
  let rest ← remove a.code.bytes q.post
  return ⟨⟨q.pre++a.code.bytes,rest,s⟩,a.code.gas⟩

def transfer (code : Bytes) (stk : Stack) (fee : Nat) (v : Word) : Option Move :=
  if v.toNat ≤ code.length ∧ validJump code v = true then
    some ⟨⟨code.take v.toNat,code.drop v.toNat,stk⟩,fee⟩
  else none

def advance (q : Cursor) : Option Move := do
  let op::rest := q.post | none
  if op = 0x56 then
    let .literal d::s := q.stk | none
    guard (s.length+1 ≤ 1024)
    transfer (q.pre ++ q.post) s 8 d
  else bump q (← suggest op rest)

structure Fork where
  guard : Signal
  yes : Move
  no : Move

def targets (q : Cursor) : Option Fork := do
  let op::rest := q.post | none
  guard (op = 0x57)
  let .literal d::b::s := q.stk | none
  guard (s.length+2 ≤ 1024)
  let yes ← transfer (q.pre++q.post) s 10 d
  return ⟨b,yes,⟨⟨q.pre++[op],rest,s⟩,10⟩⟩

namespace Walk
variable {c : Config} (k : Schedule c) (f : Frame)
include k

theorem consume {q a m} (ok : bump q a = some m) : Takes c f q m := by
  cases q with
  | mk pre post stk =>
    simp only [bump,guard,Option.bind_eq_bind,Option.pure_def] at ok
    split at ok
    next small =>
      simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at ok
      obtain ⟨s,hs,rest,hrest,rfl⟩ := ok
      obtain rfl := removed hrest
      intro j g
      have h := Atom.carries k f small hs j pre rest g
      have n : a.code.steps = 1 := by cases a <;> rfl
      rw [n] at h
      exact h
    contradiction

theorem goes {pre post : Bytes} {s : Stack} {d : Word} {m : Move}
    (room : s.length+1 ≤ 1024)
    (jump : transfer (pre++0x56::post) s 8 d = some m) :
    Takes c f ⟨pre,0x56::post,.literal d::s⟩ m := by
  unfold transfer at jump
  split at jump
  next hit =>
    cases jump
    intro j g
    refine .cons ?_ .nil
    have a := CursorVM.straightJump k.toNative j f pre post
      (showAt f.environment s) d g (by rw [count];exact room) hit.2
    simp only [Cursor.frame,showAt,List.map_cons,Signal.eval,place,
      List.take_append_drop,List.length_take,Nat.min_eq_left hit.1] at a ⊢
    exact a
  contradiction

theorem moved {q m} (ok : advance q = some m) : Takes c f q m := by
  obtain ⟨pre,_|⟨op,rest⟩,stk⟩ := q
  · contradiction
  simp only [advance] at ok
  split at ok
  next isJ =>
    subst op
    split at ok
    next =>
      simp only [guard,Option.bind_eq_bind,Option.pure_def] at ok
      split at ok
      next fit => exact goes k f fit ok
      contradiction
    contradiction
  next =>
    obtain ⟨_,_,move⟩ := Option.bind_eq_some_iff.mp ok
    exact consume k f move

theorem land {pre post : Bytes} {s : Stack} {d : Word} {b : Signal} {m : Move}
    (room : s.length+2 ≤ 1024)
    (jump : transfer (pre++0x57::post) s 10 d = some m)
    (ne : b.eval (image f.environment) ≠ 0) :
    Takes c f ⟨pre,0x57::post,.literal d::b::s⟩ m := by
  unfold transfer at jump
  split at jump
  next hit =>
    cases jump
    intro j g
    refine .cons ?_ .nil
    let text := pre ++ (0x57:Byte)::post
    exact Gate.takeJump k.toPrices j f pre post g (showAt f.environment s) d
      (b.eval (image f.environment)) (by rw [count];omega)
      (text.take d.toNat) (text.drop d.toNat) ne (List.take_append_drop _ _).symm
      (by rw [List.length_take,Nat.min_eq_left hit.1])
      (by rw [List.take_append_drop]; exact hit.2)
  contradiction

theorem divide {q r} (ok : targets q = some r) :
    (r.guard.eval (image f.environment) ≠ 0 → Takes c f q r.yes) ∧
    (r.guard.eval (image f.environment) = 0 → Takes c f q r.no) := by
  obtain ⟨pre,_|⟨op,rest⟩,stk⟩ := q
  · contradiction
  simp only [targets,guard,Option.bind_eq_bind,Option.pure_def] at ok
  split at ok
  next isJ =>
    subst op
    simp only [Option.bind_some] at ok
    split at ok
    next _ d b s =>
      split at ok
      next fit =>
        simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at ok
        obtain ⟨m,found,rfl⟩ := ok
        refine ⟨land k f fit found,?_⟩
        intro zero j g
        refine .cons ?_ .nil
        change b.eval (image f.environment) = 0 at zero
        simp only [Cursor.frame,showAt,List.map_cons,Signal.eval,zero]
        exact Gate.noJump k.toPrices j f pre rest g _ d (by simp;omega)
      contradiction
    contradiction
  contradiction
end Walk
end Harvest

end
