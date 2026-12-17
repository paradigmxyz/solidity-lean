import VerifiedCompiler.Validation.Inputs

set_option Elab.async false

section

namespace Harvest
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact WordVM

/-! Solidity Panic(uint256), including its payload. Here the concrete
    emitter writes the second word before the first one. The memory cost
    is therefore different from the simple word compiler's two writes. -/

def early (x : Word) := List.replicate 32 (0:Byte) ++ wordBytes x

theorem finishEarly (x y : Word) :
    writeBytes (early x) 0 (wordBytes y) = flatten [y,x] := by
  change writeBytes (List.replicate 32 0 ++ wordBytes x) 0 (wordBytes y) =
    flatten [y,x]
  have eq : flatten [y,x] = wordBytes y ++ wordBytes x := by simp [flatten]
  rw [eq]
  generalize hz : List.replicate 32 (0:Byte) = zeros
  have len : zeros.length = 32 := by simp [←hz]
  apply List.ext_getElem
  · simp [len]
  intro i hi hj
  simp only [Execution.writeBytes,List.getElem_mapIdx]
  by_cases lt : i < 32
  · have mem : i < (wordBytes y).length := by simpa
    simp [lt,List.getElem_append_left]
  · have le : 32 ≤ i := Nat.le_of_not_gt lt
    simp [lt,le,len,List.getElem_append_right]

theorem expandFirst (x : Word) :
    writeBytes (List.replicate 64 0) 32 (wordBytes x) = early x := by
  exact Series.tailCopy (List.replicate 32 0) (List.replicate 32 0)
    (wordBytes x) (by simp)

variable {c : Config} (k : Schedule c) (j : Journal) (f : Frame)
   (a b : Bytes) (g : Nat) (x : Word) (s : List Word) (fit : s.length+2 < 1024)
include k fit

theorem high (empty : f.memory = []) :
    instruction c j (place f a (0x52::b) (32::x::s) (g+9)) =
      .ok (.next j (place {f with memory:=early x} (a++[0x52]) b s g)) := by
  rw [headStep k.toBook j _ a b _ (g+9) 0x52 _ _ _ k.ms (by simp) (by simp;omega)]
  let u := place f a (0x52::b) (32::x::s) (g+9)
  change (withMemory j u 3 32 32 fun q => SolarTV.EVM.State.next j
    {q with memory:=writeBytes q.memory 32 (wordBytes x)} s) = _
  have h : u.memory=[] := empty
  have charge : 3+memoryCharge u.memory 32 32 = 9 := by rw [h];rfl
  have add : expand u.memory 32 32 = .ok (List.replicate 64 0) := by rw [h];rfl
  simp only [withMemory,charge,show ¬ u.gas < 9 by change ¬g+9<9; omega,
    ↓reduceIte,add,Bind.bind,Except.bind,expandFirst]
  simp [place,u,SolarTV.EVM.State.next]

theorem low (y : Word) :
    instruction c j (place {f with memory:=early x} a (0x52::b) (0::y::s) (g+3)) =
      .ok (.next j (place (stamped f [y,x]) (a++[0x52]) b s g)) := by
  rw [headStep k.toBook j _ a b _ (g+3) 0x52 _ _ _ k.ms (by simp) (by simp;omega)]
  let u := place {f with memory:=early x} a (0x52::b) (0::y::s) (g+3)
  change (withMemory j u 3 0 32 fun q => SolarTV.EVM.State.next j
    {q with memory:=writeBytes q.memory 0 (wordBytes y)} s) = _
  have n : u.memory.length=64 := by
    change (early x).length = _
    simp [early,Execution.wordBytes_length]
  have same : requiredWords u.memory 0 32 = memoryWords u.memory := by
    rw [requiredWords,memoryWords,n];rfl
  have charge : 3+memoryCharge u.memory 0 32 = 3 := by
    rw [memoryCharge,same,Nat.sub_self]
  have add : expand u.memory 0 32 = .ok (early x) := by
    simp only [expand,same,memoryWords,n];rfl
  simp only [withMemory,charge,show ¬ u.gas < 3 by change ¬g+3<3; omega,
    ↓reduceIte,add,Bind.bind,Except.bind,finishEarly]
  simp [u,place,SolarTV.EVM.State.next,stamped]

variable {t : List Word} {p : Piece} {q : Frame} {out : Bytes}

omit k fit in
theorem written (src : Frame) (stk : List Word) (g0 : Nat)
    (step : ∀ world pre post gas, instruction c world
      (place src pre (0x52::post) stk (gas+g0)) =
      .ok (.next world (place q (pre++[0x52]) post t gas)))
    (endp : Ends c q p t false out) :
    Ends c src ((inst 0x52 g0).join p) stk false out := by
  intro world pre post gas fuel
  have path : Path c world 1
      (place src pre (0x52::(p.bytes ++ post)) stk (gas + p.gas + g0))
      (place q (pre++[0x52]) (p.bytes++post) t (gas+p.gas)) :=
    .cons (step world pre _ _) .nil
  have a := path.continueRun (fuel+p.steps) (endp world (pre++[0x52]) post gas fuel)
  simpa only [Piece.join,inst,List.cons_append,List.nil_append,Nat.add_assoc,
    Nat.add_comm p.gas g0,Nat.add_comm p.steps 1] using a

def spill : Piece := (push 32).join ((inst 0x52 9).join (
    ((push magic).join (push 0)).join ((inst 0x52 3).join abortCode)))

theorem spilled (empty : f.memory = []) :
    Ends c f spill (x::s) false (report x) := by
  refine Runs.thenEnd (pushRuns k 32 (by simp;omega)) ?_
  refine written f _ 9 (fun w pre post gas => high k w f pre post gas x s fit empty) ?_
  have prefixRun : Runs c {f with memory:=early x} ((push magic).join (push 0)) s (0::magic::s) :=
    Runs.pair (pushRuns k _ (by omega)) (pushRuns k _ (by simp;omega))
  refine prefixRun.thenEnd ?_
  exact written _ _ 3 (fun w pre post gas => low k w f pre post gas x s fit magic) (endError k f x fit)

end Harvest

end

section

namespace Harvest
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

open Compact WordVM

/-! The memory abstraction is an ordered sequence of full word stores.
    A terminal may consume precisely those words. A different write or
    return range is a refusal, not a truncated equivalence. -/
structure Machine where
  atPC : Cursor
  output : Stack

def Machine.memory (m : Machine) (f : Frame) :=
  stamped f (showAt f.environment m.output)

def Machine.frame (m : Machine) (f : Frame) (g : Nat) :=
  m.atPC.frame (m.memory f) g

structure Edge where
  next : Machine
  gas : Nat

def stepTo (c : Config) (f : Frame) (m : Machine) (edge : Edge) : Prop :=
  ∀ j g, Path c j 1 (m.frame f (g+edge.gas)) (edge.next.frame f g)

def liftEdge (s : Stack) (hop : Move) : Edge := ⟨⟨hop.point,s⟩,hop.cost⟩

def commit (m : Machine) : Option Edge := do
   let rest ← remove [0x52] m.atPC.post
   let .literal dst::x::s := m.atPC.stk | none
   guard (m.output.length < 2048 ∧ s.length+2 < 1024 ∧ dst = pointer m.output.length)
   return ⟨⟨⟨m.atPC.pre ++ [0x52],rest,s⟩,m.output ++ [x]⟩,(write m.output.length).gas⟩

def march (m : Machine) : Option Edge :=
   match advance m.atPC with
   | some r => some (liftEdge m.output r)
   | none => commit m

namespace Walk
variable {c : Config} (k : Schedule c) (f : Frame)
include k

theorem stored {m edge} (good : commit m = some edge) :
    stepTo c f m edge := by
  obtain ⟨⟨pre,post,stk⟩,out⟩ := m
  simp only [commit,Option.bind_eq_bind,Option.bind_eq_some_iff] at good
  obtain ⟨rest,seen,ok⟩ := good
  obtain rfl := removed seen
  split at ok
  next _ dst x s =>
    simp only [guard,Option.pure_def] at ok
    split at ok
    next fit =>
      obtain ⟨room,limit,rfl⟩ := fit
      cases ok
      intro j gas
      refine .cons ?_ .nil
      have a := storeNext (stk:=showAt f.environment s) k f (showAt f.environment out)
        (x.eval (image f.environment)) (by rw [count];exact room)
        (by rw [count];exact limit) j pre rest gas
      rw [count] at a
      simpa only [Machine.frame,Cursor.frame,Machine.memory,showAt,stamped,
        List.map_append,List.map_cons,List.map_nil,Signal.eval,List.cons_append,
        List.nil_append] using a
    contradiction
  contradiction

theorem ordinary {m edge} (ok : march m = some edge) : stepTo c f m edge := by
  unfold march at ok
  cases h : advance m.atPC with
  | none => rw [h] at ok; exact stored k f ok
  | some a =>
    rw [h] at ok
    cases ok
    exact moved k (m.memory f) h

end Walk

/-! A halted leaf records the exact outcome, not only a return word.
    Failed branches may not export effects from the successful branch. -/
inductive Exit where
  | refuse
  | panic (why : Signal)
  | give (xs : Stack)

namespace Exit
def outcome (a : Input) : Exit → Observation
  | .refuse => deny
  | .panic w => ⟨false,report (w.eval a)⟩
  | .give xs => ⟨true,flatten (xs.map (Signal.eval a))⟩

def part : Exit → Piece
  | .refuse => reject
  | .panic _ => spill
  | .give xs => reply xs.length

end Exit

def verifiedAt (m : Machine) (x : Exit) : Bool :=
  (remove x.part.bytes m.atPC.post).isSome

def replyAt (m : Machine) : Option Exit :=
  if m.output.length ≤ 2048 ∧ verifiedAt m (.give m.output) = true then some (.give m.output)
  else none

def recognized (m : Machine) : Option Exit :=
  if m.atPC.stk.length+2 < 1024 then
    if m.output.isEmpty = true ∧ verifiedAt m .refuse = true then some .refuse else
    match m.atPC.stk with
    | x::_ =>
        if m.output.isEmpty = true ∧ verifiedAt m (.panic x) = true then some (.panic x)
        else replyAt m
    | [] => replyAt m
  else none

structure Budget where
  gas : Nat
  steps : Nat

def RunsTo (c : Config) (f : Frame) (m : Machine) (b : Budget) (out : Observation) : Prop :=
  ∀ j g fuel,
    SolarTV.EVM.State.run (fuel+b.steps) c j (m.frame f (g+b.gas)) =
      .ok ⟨if out.ok then .success else .reverted,out.bytes,j,g,b.steps⟩

def Exit.budget (x : Exit) : Budget := ⟨x.part.gas,x.part.steps⟩

namespace Halt
theorem matched {m : Machine} {x : Exit} {c : Config} {f : Frame}
    (hit : verifiedAt m x = true)
    (done : Ends c (m.memory f) x.part (showAt f.environment m.atPC.stk)
      (x.outcome (image f.environment)).ok (x.outcome (image f.environment)).bytes) :
    RunsTo c f m x.budget (x.outcome (image f.environment)) := by
  obtain ⟨tail,good⟩ := Option.isSome_iff_exists.mp hit
  intro j g fuel
  unfold Machine.frame Cursor.frame
  rw [removed good]
  exact done j _ _ g fuel

variable {c : Config} (k : Schedule c) (f : Frame)
include k

theorem denyProof (m : Machine) (h : m.output = [])
    (room : m.atPC.stk.length+2 < 1024) (hit : verifiedAt m .refuse = true) :
    RunsTo c f m Exit.refuse.budget deny := by
  refine matched (x:=.refuse) hit ?_
  intro j pre tail g fuel
  exact Gate.fails k.toPrices j (m.memory f) pre tail g fuel (showAt f.environment m.atPC.stk)
    (by rw [count];omega) (by simp [Machine.memory,h,showAt,stamped,flatten])

theorem panicProof (m : Machine) (h : m.output = [])
    (room : m.atPC.stk.length+2 < 1024)
    {x xs} (eq : m.atPC.stk = x::xs) (hit : verifiedAt m (.panic x) = true) :
    RunsTo c f m (Exit.panic x).budget ((Exit.panic x).outcome (image f.environment)) := by
  refine matched hit ?_
  rw [eq] at room ⊢
  exact spilled k (m.memory f) (x.eval (image f.environment)) (showAt f.environment xs)
    (by rw [count];simp at room;omega) (by simp [Machine.memory,h,showAt,stamped,flatten])

theorem okProof (m : Machine) (h : m.output.length ≤ 2048)
    (room : m.atPC.stk.length+2 < 1024)
    (hit : verifiedAt m (.give m.output) = true) :
    RunsTo c f m (Exit.give m.output).budget ((Exit.give m.output).outcome (image f.environment)) := by
  refine matched hit ?_
  have a := complete (stk:=showAt f.environment m.atPC.stk) k f (showAt f.environment m.output)
    (by rw [count];exact h) (by rw [count];exact room)
  rw [count] at a
  exact a

theorem halted {m : Machine} {x : Exit} (ok : recognized m = some x) :
    RunsTo c f m x.budget (x.outcome (image f.environment)) := by
  have yes (check : m.output.length ≤ 2048 ∧ verifiedAt m (.give m.output) = true)
      (room : m.atPC.stk.length+2 < 1024) :=
    okProof k f m check.1 room check.2
  unfold recognized replyAt at ok
  split at ok
  next room =>
    split at ok
    next refusal =>
      cases ok
      exact denyProof k f m (List.isEmpty_iff.mp refusal.1) room refusal.2
    next =>
      split at ok
      next why rest h =>
        split at ok
        next panic =>
          cases ok
          exact panicProof k f m (List.isEmpty_iff.mp panic.1) room h panic.2
        split at ok
        next good => cases ok; exact yes good room
        contradiction
      next =>
        split at ok
        next good => cases ok;exact yes good room
        contradiction
  contradiction

end Halt

end Harvest

end
