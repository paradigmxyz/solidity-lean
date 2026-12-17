import VerifiedCompiler.Codegen.FeeSchedule

set_option Elab.async false

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact

/-! Pure register-free expression compiler. The order of evaluation of
    this total IR has no side effects. It is not the source's error order. -/
structure Piece where
  bytes : List Byte
  gas   : Nat
  steps : Nat

def Piece.join (a b : Piece) : Piece :=
  ⟨a.bytes ++ b.bytes, a.gas + b.gas, a.steps + b.steps⟩

def push (x : Word) : Piece := ⟨emit x, pushedPrice x, 1⟩
def inst (k : Byte) (fee : Nat) : Piece := ⟨[k],fee,1⟩

inductive Signal where
  | arg (i : Fin 65536)
  | literal (x : Word)
  | unary (op : Unary) (x : Signal)
  | binary (op : Binary) (x y : Signal)
  | triple (op : Triple) (x y z : Signal)

def Signal.eval (a : Nat → Word) : Signal → Word
  | .arg i => a i
  | .literal x => x
  | .unary op x => op.apply (x.eval a)
  | .binary op x y => op.apply (x.eval a) (y.eval a)
  | .triple op x y z => op.apply (x.eval a) (y.eval a) (z.eval a)

def Signal.depth : Signal → Nat
  | .arg _ | .literal _ => 1
  | .unary _ x => x.depth
  | .binary _ x y => max y.depth (x.depth+1)
  | .triple _ x y z => max z.depth (max (y.depth+1) (x.depth+2))

def Signal.emit : Signal → Piece
  | .arg i => (push (Series.w (Tape.parameter i))).join (inst 0x35 3)
  | .literal x => push x
  | .unary op x => x.emit.join (inst op.code op.gas)
  | .binary op x y => (y.emit.join x.emit).join (inst op.code op.gas)
  | .triple op x y z => ((z.emit.join y.emit).join x.emit).join (inst op.code op.gas)

def Runs (c : Config) (f : Frame) (p : Piece) (xs ys : List Word) : Prop :=
  ∀ (j : Journal) (pre post : List Byte) (g : Nat),
    Path c j p.steps (place f pre (p.bytes ++ post) xs (g+p.gas))
      (place f (pre ++ p.bytes) post ys g)

variable {c : Config} {f : Frame} {x y : Piece} {stk mid last : List Word}

theorem Runs.pair (u : Runs c f x stk mid) (v : Runs c f y mid last) :
    Runs c f (x.join y) stk last := by
  intro j pre post g
  have t := (u j pre (y.bytes++post) (g+y.gas)).chain (v j (pre++x.bytes) post g)
  simpa only [Piece.join,List.append_assoc,Nat.add_assoc,Nat.add_comm y.gas x.gas] using t

theorem Runs.pure (p : Piece) (u : Acts c p.bytes p.gas p.steps stk last) : Runs c f p stk last :=
  fun j => u j f

theorem pushRuns (k : Schedule c) (w : Word) (h : stk.length < 1024) :
    Runs c f (push w) stk (w::stk) :=
  Runs.pure _ (literalAct k.toBook stk w h)

theorem depth_pos (e : Signal) : 0 < e.depth := by
  induction e <;> simp only [Signal.depth] <;> omega

theorem value (k : Schedule c) (f : Frame) (e : Signal) (stk : List Word)
    (h : stk.length + e.depth < 1024) :
    Runs c f e.emit stk (e.eval (Tape.args f.environment.input) :: stk) := by
  induction e generalizing stk with
  | literal x => exact pushRuns k x (by omega)
  | arg i =>
    refine Runs.pair (pushRuns k _ (by omega)) ?_
    intro j pre post g
    have b := i.isLt
    exact .cons (Tape.read k.toTariff j f pre post g i stk
      (by unfold Tape.parameter;omega) (by simp [Signal.depth] at *;omega)) .nil
  | unary op x ih =>
    have := depth_pos x
    simp only [Signal.depth] at h
    exact Runs.pair (ih stk h) (Runs.pure _ (Unary.acts k op _ _ (by omega)))
  | binary op x y ix iy =>
    have := depth_pos x
    simp only [Signal.depth] at h
    refine Runs.pair (Runs.pair (iy _ (by omega)) (ix _ (by simp;omega))) ?_
    exact Runs.pure _ (Binary.acts k op _ _ _ (by omega))
  | triple op x y z ix iy iz =>
    have := depth_pos x
    simp only [Signal.depth] at h
    refine Runs.pair (Runs.pair (Runs.pair (iz _ (by omega))
      (iy _ (by simp;omega))) (ix _ (by simp;omega))) ?_
    exact Runs.pure _ (Triple.acts k op _ _ _ _ (by omega))

end WordVM

end

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact

/-! Write arbitrarily many returned words, without keeping the result
    tuple on the stack. Includes all memory charges in execution order. -/
def flatten (ys : List Word) := ys.flatMap wordBytes
def stamped (f : Frame) (ys : List Word) : Frame := {f with memory := flatten ys}
def env0 : Nat → Word := fun _ => 0

theorem flattenAsResult (ys : List Word) :
    Tape.result env0 (ys.map Tape.imm) = flatten ys := by
  induction ys with
  | nil => rfl
  | cons x ys ih =>
    change wordBytes x ++ Tape.result env0 (ys.map Tape.imm) = wordBytes x ++ flatten ys
    rw [ih]

theorem atZero (ys : List Word) :
    Tape.memory env0 0 (ys.map Tape.imm) = flatten ys := by
  cases ys with
  | nil => rfl
  | cons x xs => exact flattenAsResult (x::xs)

theorem byteCount (ys : List Word) : (flatten ys).length = 32*ys.length := by
  rw [← flattenAsResult,Tape.resultLength,List.length_map]

theorem fullRead (ys : List Word) : readBytes (flatten ys) 0 (32*ys.length) = flatten ys := by
  have h := Tape.readFinal env0 0 (ys.map Tape.imm)
  rw [List.length_map, Tape.filled,flattenAsResult] at h
  exact h

def Save (c : Config) (f : Frame) (p : Piece) (xs ys : List Word) (stk : List Word) : Prop :=
  ∀ (j : Journal) (pre post : List Byte) (g : Nat),
    Path c j p.steps (place (stamped f xs) pre (p.bytes ++ post) stk (g+p.gas))
      (place (stamped f ys) (pre ++ p.bytes) post stk g)

variable {c : Config} {f : Frame} {p q : Piece} {xs ys zs stk : List Word}

theorem Save.join (u : Save c f p xs ys stk) (v : Save c f q ys zs stk) :
    Save c f (p.join q) xs zs stk := by
  intro j pre post g
  have t := (u j pre (q.bytes++post) (g+q.gas)).chain (v j (pre++p.bytes) post g)
  simpa only [Piece.join,List.append_assoc,Nat.add_assoc,Nat.add_comm q.gas p.gas] using t

def pointer (idx : Nat) := Series.w (Tape.writeAt 0 idx)
def write (idx : Nat) := inst 0x52 (Tape.fee 0 idx .save)
def save (idx : Nat) (e : Signal) := (e.emit.join (push (pointer idx))).join (write idx)

theorem storeNext (k : Schedule c) (f : Frame) (xs : List Word) (x : Word)
    (room : xs.length < 2048) (fit : stk.length+2 < 1024) (j : Journal)
    (pre post : List Byte) (g : Nat) :
    instruction c j (place (stamped f xs) pre (0x52::post)
      (pointer xs.length::x::stk) (g+(write xs.length).gas)) =
      .ok (.next j (place (stamped f (xs++[x])) (pre++[0x52]) post stk g)) := by
  have h := Tape.put env0 0 (xs.map Tape.imm) k.toTariff j f pre post g
    (Tape.imm x) stk (by simpa) fit
  rw [List.length_map,atZero,show xs.map Tape.imm ++ [Tape.imm x] =
    (xs++[x]).map Tape.imm by simp, atZero] at h
  exact h

theorem store (k : Schedule c) (f : Frame) (e : Signal)
    (room : xs.length < 2048) (fit : stk.length+2 < 1024)
    (depth : stk.length + e.depth < 1024) :
    Save c f (save xs.length e) xs (xs++[e.eval (Tape.args f.environment.input)]) stk := by
  intro j pre post g
  let first := e.emit.join (push (pointer xs.length))
  have a := (value k (stamped f xs) e stk depth).pair
    (pushRuns k (pointer xs.length) (by simp;omega))
  have both := (a j pre (0x52::post) (g+(write xs.length).gas)).chain
     (Path.cons (storeNext k f xs _ room fit j (pre++first.bytes) post g) .nil)
  unfold save
  change Path _ _ (first.steps+1)
    (place _ _ ((first.bytes ++ [0x52]) ++ post) _ (g+(first.gas+(write xs.length).gas)))
    (place _ (pre++(first.bytes++[0x52])) _ _ _)
  rw [List.append_assoc,←List.append_assoc pre, Nat.add_comm first.gas,←Nat.add_assoc]
  exact both

def storeAll (i : Nat) : List Signal → Piece
  | [] => ⟨[],0,0⟩
  | e::es => (save i e).join (storeAll (i+1) es)

def outputs (a : Nat → Word) (es : List Signal) := es.map (fun e => e.eval a)

theorem storeMany (k : Schedule c) (f : Frame) (es : List Signal)
    (room : xs.length + es.length ≤ 2048) (fit : stk.length+2 < 1024)
    (depth : ∀ e ∈ es, stk.length + e.depth < 1024) :
    Save c f (storeAll xs.length es) xs (xs++outputs (Tape.args f.environment.input) es) stk := by
  induction es generalizing xs with
  | nil =>
    intro j pre post g
    simp only [outputs,List.map_nil,List.append_nil,storeAll,List.nil_append,Nat.add_zero]
    exact .nil
  | cons e es ih =>
    rw [List.length_cons] at room
    let x := e.eval (Tape.args f.environment.input)
    have first := store k f e (xs:=xs) (by omega) fit (depth e (by simp))
    have second := ih (xs:=xs++[x]) (by simp;omega) (fun a h => depth a (by simp [h]))
    have all := first.join second
    simp only [List.length_append,List.length_cons,List.length_nil,outputs,
      List.append_assoc,List.cons_append,List.nil_append] at all
    exact all

end WordVM

end

section

namespace WordVM
open SolarTV SolarTV.EVM.State EvmRules StepVC
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact

def reply (n : Nat) : Piece :=
  ((push (Series.w (32*n))).join (push 0)).join (inst 0xf3 0)

def answer (es : List Signal) := (storeAll 0 es).join (reply es.length)

def Ends (c : Config) (f : Frame) (p : Piece) (stack : List Word) (ok : Bool)
    (out : List Byte) : Prop :=
  ∀ (j : Journal) (pre post : List Byte) (g fuel : Nat),
    SolarTV.EVM.State.run (fuel+p.steps) c j (place f pre (p.bytes ++ post) stack (g+p.gas)) =
      .ok ⟨if ok then .success else .reverted,out,j,g,p.steps⟩

variable {c : Config} {f : Frame} {p q : Piece} {xs ys stk : List Word}
  {ok : Bool} {out : List Byte}

theorem Save.thenEnd (u : Save c f p xs ys stk)
    (v : Ends c (stamped f ys) q stk ok out) :
    Ends c (stamped f xs) (p.join q) stk ok out := by
  intro j pre post g fuel
  have endp := v j (pre++p.bytes) post g fuel
  have join := (u j pre (q.bytes++post) (g+q.gas)).continueRun (fuel+q.steps) endp
  simpa only [Piece.join,List.append_assoc,Nat.add_assoc,Nat.add_comm q.gas p.gas,
     Nat.add_comm q.steps p.steps] using join

theorem Runs.thenEnd (u : Runs c f p xs ys) (v : Ends c f q ys ok out) :
    Ends c f (p.join q) xs ok out := by
  intro j pre post g fuel
  have endp := v j (pre++p.bytes) post g fuel
  have join := (u j pre (q.bytes++post) (g+q.gas)).continueRun (fuel+q.steps) endp
  simpa only [Piece.join,List.append_assoc,Nat.add_assoc,Nat.add_comm q.gas p.gas,
     Nat.add_comm q.steps p.steps] using join

theorem complete (k : Schedule c) (f : Frame) (ys : List Word)
    (size : ys.length ≤ 2048) (fit : stk.length+2 < 1024) :
    Ends c (stamped f ys) (reply ys.length) stk true (flatten ys) := by
  have a : Runs c (stamped f ys) ((push (Series.w (32*ys.length))).join (push 0))
      stk (0 :: Series.w (32*ys.length) :: stk) :=
    Runs.pair (pushRuns k _ (by omega)) (pushRuns k _ (by simp;omega))
  refine a.thenEnd ?_
  intro j pre post g fuel
  have final := Gate.giveBack k.toPrices j (stamped f ys) pre post stk g
    (32*ys.length) (by simp [stamped,byteCount])
    (by simp [stamped,byteCount]) (by simp only [stamped,byteCount];omega)
    (by omega) (by omega)
  have r : readBytes (stamped f ys).memory 0 (32*ys.length) = flatten ys := fullRead ys
  rw [r] at final
  exact run_done fuel final

theorem returns (k : Schedule c) (f : Frame) (es : List Signal)
    (clear : f.memory = []) (size : es.length ≤ 2048) (fit : stk.length+2 < 1024)
    (depth : ∀ e ∈ es, stk.length + e.depth < 1024) :
    Ends c f (answer es) stk true (flatten (outputs (Tape.args f.environment.input) es)) := by
  have path := storeMany k f es (xs:=[]) (by simpa) fit depth
  rw [List.nil_append] at path
  have ex := complete k f (outputs (Tape.args f.environment.input) es) (by simpa [outputs]) fit
  rw [show (outputs (Tape.args f.environment.input) es).length = es.length by simp [outputs]] at ex
  have done := path.thenEnd ex
  rw [show stamped f [] = f by simp [stamped,flatten,←clear]] at done
  exact done

end WordVM

end
