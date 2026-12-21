import VerifiedCompiler.Control.Effects

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
namespace Flow
open WordVM Width Packing
open LedgerVM.Source (Proceed use reply)

/-! A symbolic continuation carries the ordinary, break and continue
edges. The same assignment and exit rules serve straight-line code,
nested loops and both kinds of state. -/

abbrev Next := Width.Handler → Width.Handler → Width.Handler → Width.Handler

def Follows (a : Input) (l : Layout) (compiled : Next) (source : Run) :=
   ∀ {k done step x y z}, Respects a l k x → Respects a l done y → Respects a l step z →
       Respects a l (compiled k done step) (source x y z)

def countDown (body : Next) (idx start : Nat) : Nat → Width.Handler → Width.Handler
   | 0,k => k
   | n+1,k =>
      let after := countDown body idx (start+1) n k
      fun s p => body after k after (record s idx (.literal (Series.w start))) p

theorem unrolled {a : Input} {l : Layout} {c : Next} {t : Run} (body : Follows a l c t)
   (index start count : Nat) {k j} (ok : Respects a l k j) :
    Respects a l (countDown c index start count k) (enumerate t index start count j) := by
   induction count generalizing start with
   | zero => exact ok
   | succ n next =>
      intro s p w agreement
      simp only [countDown,enumerate,body (next (start+1)) ok (next (start+1)) _ _ _ agreement,insert]
      rfl

def defend (panics : Bool) : Width.Handler :=
   if panics then fun _ _ => .halt (.panic (.literal 1)) else reject

theorem defends (l : Layout) (a : Input) (panics : Bool) :
    Respects a l (defend panics) (fun _ _ => assertOrRequire panics) := by
   intro s p w matchState
   cases panics <;> rfl

def compile (fs : Context) (n : Nat) (kit : Path.Rule) : Stmt → Next
   | .nop,k,_,_ => k
   | .abort,_,_,_ => reject
   | .out,_,done,_ => done
   | .again,_,_,step => step
   | .load xs es,k,_,_ => multiple fs n kit xs es k
   | .require panics e,k,_,_ => condition fs n kit e k (defend panics)
   | .give es,_,_,_ => finish fs n kit es
   | .chain x y,k,done,step => compile fs n kit x (compile fs n kit y k done step) done step
   | .branch e x y,k,done,step => condition fs n kit e
        (compile fs n kit x k done step) (compile fs n kit y k done step)
   | .range i start count body,k,_,_ => countDown (compile fs n kit body) i start count k

theorem control (d : World) (a : Input) (kit : Path.Rule) (safe : kit.valid a)
    (stat : frozen.eval a = if d.readonly then 1 else 0) (s : Stmt) :
    Follows a (Packing.table d.fields) (compile d.fields d.arity kit s) (denote d s) := by
   induction s <;> intro k done step x y z ok br inc
   case nop => exact ok
   case abort => exact rejects _ _
   case out => exact br
   case again => exact inc
   case load is es => exact multipleLaw d a kit safe stat ok is es
   case require panics e => exact conditionLaw d a kit safe e ok (defends _ _ panics)
   case give es => exact replyLaw d a kit safe es
   case chain _ _ left right => exact left (right ok br inc) br inc
   case branch e _ _ left right => exact conditionLaw d a kit safe e (left ok br inc) (right ok br inc)
   case range i first count b ih => exact unrolled ih i first count ok

def parameters (n : Nat) : Symbols := fun i => if i < n then readIndex i else .literal 0

theorem initialLocals (l : Layout) (d : World) (fit : d.arity ≤ bottom)
    (w : Journal) (e : Env) :
    instantiate (atEntry l w e) (parameters d.arity) = d.locals (Tape.args e.input) := by
   funext i
   unfold instantiate parameters World.locals
   split
   next h => exact readIndexValue l w e i (Nat.lt_of_lt_of_le h fit)
   rfl

def entry (fs : Context) (kit : Path.Rule) (m : Method) :=
   compile fs m.args.length kit m.body
     (finish fs m.args.length kit (m.returns.map Expr.ref)) reject reject
     (parameters m.args.length) (LedgerVM.initial (Packing.table fs))

theorem executed {fs : Context} (valid : Layout.Valid (Packing.table fs))
    (kit : Path.Rule) (m : Method) (bound : m.args.length ≤ bottom) (w : Journal) (e : Env)
    (safe : kit.valid (atEntry (Packing.table fs) w e)) :
    (entry fs kit m).eval (atEntry (Packing.table fs) w e) =
      encode (Packing.table fs) (behavior fs m e.isStatic (Tape.args e.input) (field w e.address)) := by
   let d : World := ⟨fs,m.args.length,e.isStatic⟩
   have h := control d _ kit safe (frameMode (Packing.table fs) w e) m.body
      (replyLaw d _ kit safe (m.returns.map Expr.ref)) (rejects _ _) (rejects _ _)
      (parameters d.arity) (LedgerVM.initial (Packing.table fs)) (field w e.address)
      (fun _ mem => first valid mem w e)
   rw [initialLocals _ d bound] at h
   exact h

/-- The selector is derived from the literal name and parameter types.
Internal and external bodies never come from the submitted selector table. -/
def Method.signature (m : Method) : Bytes :=
    WordVM.Reader.raw m.name ++ [40] ++
       List.intercalate [44] (m.args.map (fun t => WordVM.Reader.raw (WordVM.Reader.word (abiName t)))) ++ [41]

def Method.tag (m : Method) := Two.tag m.signature
def Method.sized (m : Method) := decide (m.args.length ≤ bottom)

def Method.port (fs : Context) (m : Method) : Port :=
   ⟨m.tag,fun xs => xs.length = m.args.length ∧ accepts (values xs) 0 m.args = true,
       behavior fs m⟩

def interact (fs : Context) (m : Method) (e : Env) (s : Store Word) : Behavior :=
   if (e.value = 0 ∨ m.payable = true) ∧ 4+32*m.args.length ≤ e.input.length then
     if accepts (Tape.args e.input) 0 m.args then
        behavior fs m e.isStatic (Tape.args e.input) s
     else .failure []
   else .failure []

def look (fs : Context) (e : Env) (s : Store Word) : List Method → Behavior
   | [] => .failure []
   | m::ms =>
       if e.input.take 4 = m.tag.bytes then interact fs m e s
       else look fs e s ms

def mean (fs : Context) (ms : List Method) (e : Env) (s : Store Word) :=
   if e.input.length < 4 then Behavior.failure [] else look fs e s ms

structure Contract where
    fields : Context
    methods : List Method

def model (p : Contract) : Model :=
   ⟨Packing.table p.fields,p.methods.map (Method.port p.fields),mean p.fields p.methods⟩

theorem footprint (fs : Context) (ds : List Method) :
    Local (Packing.table fs) (mean fs ds) := by
   intro e s key miss
   unfold mean
   split
   · rfl
   induction ds with
   | nil => rfl
   | cons m ds ih =>
      rw [look];split
      · unfold interact
        split
        · split
          · exact outsideLayout _ _ _ _ miss
          rfl
        rfl
      exact ih

def keys (ds : List Method) := ds.map (·.tag.key)

theorem receives (fs : Context) (ds : List Method) {d : Method}
    (index : (keys ds).Nodup) (mem : d ∈ ds)
    (xs : List Word) (good : (d.port fs).use xs) (e : Env) (s : Store Word) :
    mean fs ds (portCall (d.port fs) xs e) s =
       behavior fs d e.isStatic (values xs) s := by
  let ce := portCall (d.port fs) xs e
  obtain ⟨arity,parts⟩ := good
  have len : ce.input.length = 4 + 32*d.args.length := by
    change (wire d.tag xs).length = _
    rw [emitSize,arity]
  have hit : ce.input.take 4 = d.tag.bytes := exactBytes _ _
  rw [mean,ite_eq_right (show ¬ ce.input.length < 4 by omega)]
  change look fs ce s ds = _
  induction ds with
  | nil => contradiction
  | cons first ds ih =>
    rw [look]
    rw [keys,List.map_cons,List.nodup_cons] at index
    rcases List.mem_cons.mp mem with same|later
    · subst first
      have allowed :
         (ce.value = 0 ∨ d.payable = true) ∧ 4+32*d.args.length ≤ ce.input.length :=
           ⟨Or.inl rfl,Nat.le_of_eq len.symm⟩
      have data : Tape.args ce.input = values xs := wordsRead _ _
      rw [ite_eq_left hit,interact,ite_eq_left allowed,data,ite_eq_left parts]
      rfl
    have miss : ce.input.take 4 ≠ first.tag.bytes := by
      intro v
      have h1 := (alignedTag d.tag ce (by omega)).mpr hit
      have h2 := (alignedTag first.tag ce (by omega)).mpr v
      exact index.1 (List.mem_map.mpr ⟨d,later,h1.trans h2.symm⟩)
    rw [ite_eq_right miss]
    exact ih index.2 later

def eligible (p : Contract) :=
    let ms := p.methods
    decide (Layout.Valid (Packing.table p.fields)) && !ms.isEmpty &&
      decide (keys ms).Nodup && ms.all Method.sized

theorem validPorts {p : Contract} (ok : eligible p = true) :
    (model p).Protocol := by
   simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
   obtain ⟨⟨⟨valid,yes⟩,distinct⟩,typed⟩ := ok
   refine ⟨valid,?_,?_,footprint _ _,?_⟩
   · simpa [model] using yes
   · simpa only [keys,model,List.map_map,Function.comp_def,Method.port] using distinct
   intro m inside
   obtain ⟨u,mem,rfl⟩ := List.mem_map.mp inside
   have cap : u.args.length ≤ bottom :=
      of_decide_eq_true (List.all_eq_true.mp typed u mem)
   refine ⟨⟨List.replicate u.args.length 0,List.length_replicate,acceptsZero _ _ _⟩,?_⟩
   intro xs good
   have len : xs.length = u.args.length := good.1
   refine ⟨?_,receives p.fields _ distinct mem xs good⟩
   rw [emitSize,len]
   unfold bottom at cap
   omega

end Flow
end Language
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
namespace Flow
open WordVM Width Packing
open LedgerVM.Source (Proceed use reply)

/-! A complete dispatch tree for statements with abrupt exits.
Call validity is checked before entering a continuation. -/
open FromSource (rejectCall)

def route (kit : Path.Strategy) (fs : Context) (paid : Bool) (m : Method) : Tree :=
  if paid && !m.payable then rejectCall else
    .ask (.binary .lt width (.literal (Series.w (4+32*m.args.length))))
      rejectCall (gates (entry fs (kit.rules m.args) m) 0 m.args)

def routes (kit : Path.Strategy) (fs : Context) (paid : Bool) : List Method → Tree
  | [] => rejectCall
  | m::ms =>
       .ask (.binary .eq (.literal m.tag.key) headKey)
          (route kit fs paid m) (routes kit fs paid ms)

def program (kit : Path.Strategy) (fs : Context) (ms : List Method) : Tree :=
  .ask coin (if ms.any Method.payable then routes kit fs true ms else rejectCall)
      (routes kit fs false ms)

theorem countGuard (l : Layout) (w : Journal) (e : Env)
    (len : e.input.length < 2^256) {n : Nat} (bound : n ≤ bottom) :
    (Signal.binary .lt width (.literal (Series.w (4+32*n)))).eval (atEntry l w e) =
       flagWord (e.input.length < 4+32*n) := by
   change Evm.lt (Series.w e.input.length) (Series.w (4+32*n)) = _
   rw [ltTest,natWord _ len,natWord _ (by unfold bottom at bound;omega)]

theorem routing (kit : Path.Strategy) {fs : Context} (ok : Layout.Valid (Packing.table fs))
    (w : Journal) (e : Env) (bound : e.input.length < 2^256) (d : Method) (good : d.sized = true) :
   (route kit fs (decide (e.value ≠ 0)) d).eval (atEntry (Packing.table fs) w e) =
     encode (Packing.table fs) (interact fs d e (field w e.address)) := by
  have arity : d.args.length ≤ bottom := of_decide_eq_true good
  have permit : ((decide (e.value ≠ 0) && !d.payable) = true) ↔
      ¬(e.value = 0 ∨ d.payable = true) := by simp
  simp only [route,interact,permit]
  split
  next fail => rw [ite_eq_right (fun h => fail h.1)];rfl
  next active =>
    rw [Tree.eval,countGuard _ w e bound arity]
    by_cases short : e.input.length < 4+32*d.args.length
    · rw [flagWord,ite_eq_left short,ite_eq_right (show (1:Word) ≠ 0 by decide),
        ite_eq_right (fun h => Nat.not_le_of_lt short h.2)]
      rfl
    have admittedCall := Classical.not_not.mp active
    rw [flagWord,ite_eq_right short,ite_eq_left rfl,
      ite_eq_left ⟨admittedCall,Nat.le_of_not_lt short⟩,screened _ _ _ _ _ _ (by omega)]
    split
    next ready => exact executed ok _ _ arity w e (kit.justifies _ _ _ _ arity ready)
    rfl

theorem raw (kit : Path.Strategy) {fs : Context} (ok : Layout.Valid (Packing.table fs)) (w : Journal) (e : Env)
    (bound : e.input.length < 2^256) (ds : List Method) (valid : ds.all Method.sized = true) :
    (routes kit fs (decide (e.value ≠ 0)) ds).eval (atEntry (Packing.table fs) w e) =
       encode (Packing.table fs) (mean fs ds e (field w e.address)) := by
   induction ds with
   | nil => simp only [mean,look,ite_self];rfl
   | cons d ds ih =>
      obtain ⟨head,rest⟩ := (Bool.and_eq_true _ _).mp valid
      have sel : (Signal.binary .eq (.literal d.tag.key) headKey).eval (atEntry (Packing.table fs) w e) =
         flagWord (d.tag.key = Gate.selector e.input) := eqTest _ (Gate.selector e.input)
      rw [routes,Tree.eval,sel,routing kit ok _ _ bound _ head,ih rest,mean,mean,look]
      by_cases short : e.input.length < 4
      · have no : interact fs d e (field w e.address) = .failure [] := by
          rw [interact,ite_eq_right (fun h => Nat.not_le_of_lt short (by have := h.2;omega : 4 ≤ e.input.length))]
        rw [ite_eq_left short,ite_eq_left short,no,ite_self]
      simp only [ite_eq_right short,flagWord,alignedTag d.tag e (by omega)]
      by_cases hit : e.input.take 4 = d.tag.bytes
      · rw [ite_eq_left hit,ite_eq_left hit,ite_eq_right (by decide)]
      rw [ite_eq_right hit,ite_eq_right hit,ite_eq_left rfl]

theorem allFree (fs : Context) (e : Env) (s : Store Word)
    (paid : e.value ≠ 0) (ds : List Method) (none : ds.any Method.payable = false) :
    mean fs ds e s = .failure [] := by
  rw [mean]
  split
  · rfl
  induction ds with
  | nil => rfl
  | cons p ds ih =>
     simp only [List.any_cons,Bool.or_eq_false_iff] at none
     simp only [look,interact,paid,none.1,Bool.false_eq_true,or_self,false_and,
       ite_false,ih none.2,ite_self]

theorem programLaw (kit : Path.Strategy) {fs : Context} {ds} (ok : eligible ⟨fs,ds⟩ = true)
    (e : Env) (w : Journal) (bound : e.input.length < 2^256) :
    (program kit fs ds).eval (atEntry (Packing.table fs) w e) = encode (Packing.table fs) (mean fs ds e (field w e.address)) := by
   have well := (validPorts ok).1
   have valid := ((Bool.and_eq_true _ _).mp ok).2
   have whole := raw kit (fs:=fs) well w e bound ds valid
   rw [program,Tree.eval,show coin.eval (atEntry (Packing.table fs) w e) = e.value from rfl]
   split
   next free => simpa only [free,ne_eq,not_true_eq_false,decide_false] using whole
   next paid =>
     rw [decide_eq_true paid] at whole
     cases no : ds.any Method.payable with
     | true => exact whole
     | false => rw [allFree _ _ _ paid ds no];rfl

def language (read : Bytes → Option Contract) : Front Contract := ⟨read,model⟩

def generator (kit : Path.Strategy) (read : Bytes → Option Contract) :
    Circuit (language read) where
  tree p := contractTests (program kit p.fields p.methods)
  admissible := eligible
  proof p ok :=
    ⟨validPorts ok,fun e w bound => (reduced _ _).trans
       (programLaw kit (fs:=p.fields) (ds:=p.methods) ok e w bound)⟩

theorem full (kit : Path.Strategy) (read : Bytes → Option Contract) :
    Guarantee (generator kit read) := every _

theorem preservedRaw (fs : Context) (ds : List Method) (e : Env) {s : Store Word}
    (ok : Clear fs s) : Clear fs ((mean fs ds e s).next s) := by
    rw [mean];split
    · exact ok
    induction ds
    case nil => exact ok
    case cons m ms ih =>
       rw [look];split
       · unfold interact;split
         · split
           · exact paddingRemains _ _ _ ok
           exact ok
         exact ok
       exact ih

end Flow
end Language
end LedgerVM

end
