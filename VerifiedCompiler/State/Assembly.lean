import VerifiedCompiler.State.Emitter

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Emit

/-! Verified linking across absolute conditional jumps. The embedded
    address is the position of a genuine JUMPDEST, never an immediate.
    Charge the most expensive branch, whichever the caller takes. -/

def Executes (c : Config) (o : Start) (pc : Nat) (p : Piece) (t : Tree) :=
   ∀ pre post, List.length pre = pc → Align.Aligned pre →
      RunsAt c o (pcAt pre (p.bytes++post) [] []) (initial o.layout) (spec p t)

def forks (pc : Nat) (left right : Piece) : Piece :=
   ⟨(front pc left).bytes ++ 0x5b :: right.bytes,
    13 + max left.gas (1 + right.gas), 2 + max left.steps (1 + right.steps)⟩

theorem placed (pc : Nat) {p q : Piece} (x : Exact p) (y : Exact q) :
    Exact (forks pc p q) := exactChoice pc 0 x y

theorem distance (pc : Nat) (p q : Piece) :
    pc + (forks pc p q).bytes.length = dest pc p + 1 + q.bytes.length := by
  simp only [forks,front,Piece.join,List.length_append,List.length_cons,flagLen,dest]
  omega

variable {c : Config} {o : Start} {pc : Nat} {v : Signal} {x y : Tree}
    {p q : Piece} {pre post : Bytes} {d : Bool}

variable (k : Schedule c)
include k

theorem left (len : pre.length = pc) (aligned : Align.Aligned pre)
    (small : dest pc p < 65536) (zero : v.eval o.args = 0)
    (run : Executes c o (pc+4) p x) :
    RunsAt c o (pcAt pre ((forks pc p q).bytes++post) [v] [])
      (initial o.layout) (spec (forks pc p q) x) := by
  let r := flag (dest pc p)
  have t := run (pre++r.bytes) (0x5b::(q.bytes++post))
     (by simp [len,r]) (aligned.join (flagGood _))
  have z : Block c o (initial o.layout) r [v] [] [] [] := by
     refine ordinary ?_
     simp only [showStack,List.map_cons,List.map_nil,zero]
     exact flagZero k (memory o []) _ small (by decide)
  have rj := z pre _ _ t
  rw [show (forks pc p q).bytes++post =
      r.bytes ++ (p.bytes ++ (0x5b::(q.bytes++post))) by
        simp only [forks,front,r,Piece.join,List.append_assoc,List.cons_append]]
  refine weaken rj ?_ rfl
  change 13+p.gas ≤ 13+max p.gas (1+q.gas) ∧ 2+p.steps ≤ 2+max p.steps (1+q.steps)
  omega

theorem right (len : pre.length = pc) (aligned : Align.Aligned pre)
    (small : dest pc p < 65536) (nz : v.eval o.args ≠ 0)
    (body : Exact p) (run : Executes c o (dest pc p+1) q x) :
    RunsAt c o (pcAt pre ((forks pc p q).bytes++post) [v] [])
      (initial o.layout) (spec (forks pc p q) x) := by
  let pre' := pre++(front pc p).bytes
  have aligned' : Align.Aligned pre' := aligned.join ((flagGood _).join body)
  have pos : pre'.length = dest pc p := by
    simp only [pre',front,dest,Piece.join,List.length_append,len,flagLen,Nat.add_assoc]
  have last := run (pre'++label.bytes) post (by simp [pos,label,inst])
     (aligned'.join (goodInst 0x5b 1 (by decide)))
  have lab : Block c o (initial o.layout) label [] [] [] [] :=
      ordinary (goLabel k _ (by simp))
  have t := lab pre' _ _ last
  let jump : Piece := ⟨(front pc p).bytes,13,2⟩
  have u : RunsAt c o (pcAt pre ((forks pc p q).bytes++post) [v] [])
        (initial o.layout) (goal jump (goal label (spec q x))) := by
    apply attach jump _ t
    intro j g
    rw [atPC,atPC]
    have step := goRight k j (memory o []) g [] (v.eval o.args) nz pre
      (q.bytes++post) p (by decide) aligned body len small
    simpa only [forks,List.append_assoc,List.cons_append,showStack,List.map_cons,List.map_nil,
      jump,label,inst,List.nil_append,pre'] using step
  refine weaken u ?_ rfl
  change 13+(1+q.gas) ≤ 13+max p.gas (1+q.gas) ∧ 2+(1+q.steps) ≤ 2+max p.steps (1+q.steps)
  omega

omit k in
theorem select (t : Signal) (l r : Tree) (d : Bool) (a : Input) :
    (mask d (.ask t l r)).eval a =
       if t.eval a = 0 then (mask d r).eval a else (mask d l).eval a := by
  cases d <;> simp only [mask,Bool.false_eq_true,ite_true,ite_false,Tree.eval]
  split <;> split <;> rfl

theorem decideBranch (ok : o.layout.Valid) (admitted : feasible o.layout 0 v = true)
    (body : Exact p) (small : dest (pc+(term o.layout v).bytes.length) p < 65536)
    (yes : Executes c o (dest (pc+(term o.layout v).bytes.length) p+1) q (mask d x))
    (no : Executes c o (pc+(term o.layout v).bytes.length+4) p (mask d y)) :
    Executes c o pc ((term o.layout v).join
       (forks (pc+(term o.layout v).bytes.length) p q)) (mask d (.ask v x y)) := by
  intro pre post len prior
  let t := term o.layout v
  let f := forks (pc+t.bytes.length) p q
  have length : (pre++t.bytes).length = pc+t.bytes.length := by simp [len]
  have valid : Align.Aligned (pre++t.bytes) := prior.join (aligned _ _)
  have transition : RunsAt c o (pcAt (pre++t.bytes) (f.bytes++post) [v] [])
       (initial o.layout) (spec f (mask d (.ask v x y))) := by
    by_cases zero : v.eval o.args = 0
    · refine weaken (left (q:=q) (post:=post) k length valid small zero no) ⟨(Nat.le_refl _),(Nat.le_refl _)⟩ ?_
      simp only [spec,select,ite_eq_left zero]
    refine weaken (right (post:=post) k length valid small zero body yes) ⟨(Nat.le_refl _),(Nat.le_refl _)⟩ ?_
    simp only [spec,select,ite_eq_right zero]
  obtain ⟨refs,depth⟩ := (Bool.and_eq_true _ _).mp admitted
  have r := expression (a:=[]) (xs:=[]) k ok v refs
     (of_decide_eq_true depth) pre (f.bytes++post) _ transition
  simpa only [Piece.join,List.append_assoc,t,f,goal,spec] using r

end Emit
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Emit

/-! Total recursive emission for an arbitrary finite circuit.
    Admissibility checks syntax, register use and resource limits,
    not whether a symbolic interpreter succeeds on the emitted bytes. -/

structure Artifact where
  piece : Piece
  fits : Bool

def physical (l : Layout) : Tree → Nat → Bool → Artifact
  | .halt x, _, d => ⟨endpoint l d x,safeEnd l d x⟩
  | .ask v yes no, pc, d =>
    if v = frozen ∧ yes = fault then physical l no pc true else
    let prefixCode := term l v
    let here := pc + prefixCode.bytes.length
    let a := physical l no (here+4) d
    let b := physical l yes (dest here a.piece + 1) d
    ⟨prefixCode.join (forks here a.piece b.piece),
     feasible l 0 v && a.fits && b.fits⟩

theorem alignment (l : Layout) (t : Tree) (pc : Nat) (d : Bool) :
    Exact (physical l t pc d).piece := by
  induction t generalizing pc d with
  | halt x => exact terminalExact _ _ _ _
  | ask v yes no iy ino =>
    rw [physical]
    split
    · exact ino _ _
    exact (aligned _ _).join (placed _ (ino _ _) (iy _ _))

theorem compileTree {c : Config} {o : Start} (sched : Schedule c)
    (ok : o.layout.Valid) (t : Tree) (pc : Nat) (d : Bool)
    (sized : pc + (physical o.layout t pc d).piece.bytes.length ≤ 24576)
    (scope : (physical o.layout t pc d).fits = true) :
    Executes c o pc (physical o.layout t pc d).piece (mask d t) := by
   induction t generalizing pc d with
   | halt x =>
     intro pre post _ _
     exact readyEnd sched ok scope _ _
   | ask v yes no iy ino =>
     rw [physical] at sized scope ⊢
     split at sized
     next h =>
       rw [ite_eq_left h] at scope ⊢
       obtain ⟨rfl' ,rfl''⟩ := h
       subst v;subst yes
       intro pre post len aligned
       have carried := ino pc true sized scope pre post len aligned
       refine weaken carried ⟨(Nat.le_refl _),(Nat.le_refl _)⟩ ?_
       cases d
       · rfl
       exact (collapse true no o.args).symm
     next h =>
       rw [ite_eq_right h] at scope ⊢
       dsimp only at sized scope ⊢
       let front := term o.layout v
       let here := pc + front.bytes.length
       let a := physical o.layout no (here+4) d
       let b := physical o.layout yes (dest here a.piece + 1) d
       have bound : here + (forks here a.piece b.piece).bytes.length ≤ 24576 := by
         simp only [Piece.join,List.length_append] at sized
         unfold here
         rw [Nat.add_assoc]
         exact sized
       rw [distance] at bound
       obtain ⟨⟨feasibleV,validA⟩,validB⟩ := (by
         simpa only [Bool.and_eq_true] using scope :
           (feasible o.layout 0 v = true ∧ a.fits = true) ∧ b.fits = true)
       have fitsA : here+4+a.piece.bytes.length ≤ 24576 := by unfold dest at bound;omega
       have fitsB : dest here a.piece + 1 + b.piece.bytes.length ≤ 24576 := bound
       have branch : dest here a.piece < 65536 := by omega
       exact decideBranch sched ok feasibleV (alignment _ _ _ _) branch
         (iy _ _ fitsB validB) (ino _ _ fitsA validA)

def build (l : Layout) (t : Tree) := physical l t 0 false
def budget (p : Piece) : Budget := ⟨p.gas,p.steps⟩

theorem execution {c} (fees : Schedule c) {l : Layout} (valid : l.Valid) {t : Tree}
    (fit : (build l t).fits = true) (bound : (build l t).piece.bytes.length ≤ 24576)
    (w : Journal) (e : Env) (fuel g : Nat)
    (enough : (build l t).piece.steps ≤ fuel) (funded : (build l t).piece.gas ≤ g) :
    ∃ r, run fuel c w {environment:=e,code:=(build l t).piece.bytes,gas:=g} = .ok r ∧
      More (budget (build l t).piece) g r l w e.address (t.eval (atEntry l w e)) := by
  let o : Start := ⟨l,w,{environment:=e,code:=[],gas:=0}⟩
  have issued := compileTree (o:=o) fees valid t 0 false
    (by rw [Nat.zero_add]; exact bound) fit [] [] rfl Align.empty
  rw [List.append_nil] at issued
  exact issued w (entered valid e w) fuel g enough funded

theorem models {c} (fees : Schedule c) {l : Layout} (valid : l.Valid)
    {f : WordVM.Reader.File} (arity : Symbolic.fits f = true)
    (fit : (build l (Symbolic.program l f)).fits = true)
    (bound : (build l (Symbolic.program l f)).piece.bytes.length ≤ 24576) :
    let p := (build l (Symbolic.program l f)).piece
    Models l (budget p) p.bytes c (Source.interpret l f) := by
  intro p w e n g ready paid
  obtain ⟨size,work,gas⟩ := paid
  have step := execution fees valid fit bound w e n g work gas
  obtain ⟨r,run,t,frame,fee⟩ := step
  refine ⟨settled w r,?_,settles ready ⟨?_,frame,fee⟩⟩
  · rw [Persistent.invoke,ready.1,SolarTV.EVM.State.execute,run]
    rfl
  rw [Symbolic.read valid arity _ _ size] at t
  exact t

end Emit
end LedgerVM

end
