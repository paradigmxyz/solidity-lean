import VerifiedCompiler.State.Frame

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

/-! Source meaning before elaborating a continuation. The declaration
    assigns each field its own Solidity lvalue. Parameter and local
    assignments never touch a journal. Checked expressions fail before
    attempting an assignment. Static write protection is tested on the
    attempted assignment, not by comparing the two resulting states. -/
namespace Source
open WordVM.Reader (Stmt)

structure Scope where
   fields : Layout
   arity : Nat
   readonly : Bool

def locate (l : Layout) (n i : Nat) : Option Loc :=
   if i < n then none else l[i-n]?

def reply (post : Store Word) : Reply → Behavior
   | .ok ws => .normal post (flatten ws)
   | .error k => .failure (report k)

def use (r : Scalar) (next : Word → Behavior) : Behavior :=
  match r with
  | .ok v => next v
  | .error k => .failure (report k)

abbrev Proceed := Input → Store Word → Behavior

def assign (d : Scope) (i : Nat) (v : Word) (next : Proceed) : Proceed :=
  fun s post =>
  let t := record s i v
  match locate d.fields d.arity i with
  | none => next t post
  | some k =>
    if d.readonly then .violation else next t (put post k v)

def execute (d : Scope) : Stmt → Proceed → Proceed
  | .skip,k => k
  | .store i e,k => fun s p => use (e.eval s) (fun v => assign d i v k s p)
  | .assertThat e,k => fun s p => use (e.eval s) fun v =>
       if v = 0 then .failure (report 1) else k s p
  | .leave es,_ => fun s p => reply p (collect s es)
  | .seq x y,k => execute d x (execute d y k)
  | .cond e x y,k => fun s p => use (e.eval s) fun v =>
       if v = 0 then execute d y k s p else execute d x k s p

def circuit (d : Scope) : Body → Proceed
  | .give es => fun s p => reply p (collect s es)
  | .write i e t => fun s p => use (e.eval s) (fun v => assign d i v (circuit d t) s p)
  | .check e t => fun s p => use (e.eval s) fun v =>
       if v = 0 then .failure (report 1) else circuit d t s p
  | .branch e x y => fun s p => use (e.eval s) fun v =>
       if v = 0 then circuit d y s p else circuit d x s p

theorem lower (d : Scope) (x : Stmt) (rest : Body) :
    circuit d (x.lower rest) = execute d x (circuit d rest) := by
  induction x generalizing rest with
  | seq x y ix iy => rw [Stmt.lower,execute,ix,iy]
  | cond _ x y ix iy => rw [Stmt.lower,execute,circuit,ix,iy]
  | _ => rfl

def Protected (d : Scope) (p : Proceed) :=
    ∀ s w key, key ∉ d.fields → (p s w).next w key = w key

theorem safe (d : Scope) (b : Body) : Protected d (circuit d b) := by
  induction b with
  | give es =>
     intro s w k outside
     simp only [circuit]
     cases collect s es <;> rfl
  | check e t go =>
     intro s w k outside
     simp only [circuit]
     unfold use
     split
     next _ v _ => dsimp only;split <;> first | rfl | exact go _ _ k outside
     rfl
  | branch e x y ix iy =>
     intro s w k outside
     simp only [circuit]
     unfold use
     split
     next _ v _ =>
       dsimp only
       split
       · exact iy _ _ k outside
       · exact ix _ _ k outside
     rfl
  | write i e t go =>
     intro s w k outside
     simp only [circuit]
     unfold use
     split
     next _ v _ =>
       simp only [assign,locate]
       split
       next => exact go _ _ k outside
       next key hit =>
         split
         · rfl
         have inside : key ∈ d.fields := by
           split at hit
           · contradiction
           exact List.mem_of_getElem? hit
         have distinct : k ≠ key := by intro heq;exact outside (heq.symm ▸ inside)
         have h := go (record s i v) (put w key v) k outside
         cases target : circuit d t (record s i v) (put w key v) <;>
           simp only [target,Behavior.next,put,ite_eq_right distinct] at h ⊢; exact h
     rfl

def slots (l : Layout) (n : Nat) (a : Input) (p : Store Word) : Input := fun i =>
  if i < n then a i else (l[i-n]?).map p |>.getD 0

def fall (d : WordVM.Reader.Decl) := WordVM.Reader.finish d.results
def method (l : Layout) (d : WordVM.Reader.Decl) (isStatic : Bool)
    (a : Input) (state : Store Word) : Behavior :=
  let entry := Scope.mk l d.inputs isStatic
  execute entry d.statement (circuit entry (fall d)) (slots l d.inputs a state) state

theorem methodCircuit (l : Layout) (d : WordVM.Reader.Decl) (ro a p) :
    method l d ro a p =
    circuit ⟨l,d.inputs,ro⟩ d.lower.body (slots l d.inputs a p) p := by
  unfold method WordVM.Reader.Decl.lower
  simp only [lower,fall]

def choose (l : Layout) (e : Env) (p : Store Word) :
    List WordVM.Reader.Decl → Behavior
   | [] => .failure []
   | d::ds =>
     if e.input.take 4 = d.tag.bytes then
       if e.value = 0 ∧ 4 + 32*d.inputs ≤ e.input.length then
         method l d e.isStatic (Tape.args e.input) p
       else .failure []
     else choose l e p ds

def interpret (l : Layout) (f : WordVM.Reader.File) (e : Env) (p : Store Word) :=
   if e.input.length < 4 then Behavior.failure [] else choose l e p f.methods

theorem locality (l : Layout) (f : WordVM.Reader.File) : Local l (interpret l f) := by
  intro e p k outside
  unfold interpret
  split
  · rfl
  induction f.methods with
  | nil => rfl
  | cons d ds ih =>
    rw [choose]
    split
    · split
      · rw [methodCircuit];exact safe _ _ _ _ k outside
      rfl
    exact ih

theorem canonical (l : Layout) {f : WordVM.Reader.File} (h : f.lower.keys.Nodup)
    {d : WordVM.Reader.Decl} (m : d ∈ f.methods)
    (e : Env) (xs : List Word) (arity : xs.length = d.inputs) (p : Store Word) :
    interpret l f {e with value:=0,input:=d.encode xs} p =
      method l d e.isStatic (WordVM.values xs) p := by
  let env := {e with value:=0,input:=d.encode xs}
  have hit : env.input.take 4 = d.tag.bytes := d.lower.delivers xs
  have len : env.input.length = 4 + 32*d.inputs := by
    change (wire d.lower.key xs).length = _
    rw [d.lower.payload,arity]
  have unique : (f.methods.map (fun x => x.tag.key)).Nodup := by
     simpa only [WordVM.Reader.File.lower,Program.keys,List.map_map,Function.comp_def,WordVM.Reader.Decl.matchKey] using h
  change interpret l f env p = _
  rw [interpret,ite_eq_right (by omega)]
  clear h
  generalize f.methods = ds at m unique ⊢
  induction ds with
  | nil => simp at m
  | cons x xs' ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    rw [choose]
    rcases List.mem_cons.mp m with eq|later
    · subst x
      have data : Tape.args env.input = WordVM.values xs := by
         funext i
         exact Tape.readOne xs d.tag.bytes i
      rw [ite_eq_left hit,ite_eq_left ⟨rfl,Nat.le_of_eq len.symm⟩,data]
    have other : env.input.take 4 ≠ x.tag.bytes := by
      intro q
      have one := (d.lower.matchPrefix env (by omega)).mpr hit
      have two := (x.lower.matchPrefix env (by omega)).mpr q
      exact unique.1 (List.mem_map.mpr ⟨d,later,one.trans two.symm⟩)
    rw [ite_eq_right other]
    exact ih later unique.2

end Source
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

/-! Source-side path generation. Both poststate and return data are
    part of successful leaves; writes are guarded at their original
    evaluation point, not at the end of the method. -/
namespace Symbolic
open FromSource

def compile (l : Layout) (n : Nat) (s : Symbols) (p : Registers) : Body → Tree
   | .give es =>
      fields s es (fun xs => .halt (onExit l p (.give xs)))
   | .write i e t => expr s e fun v =>
      match Source.locate l n i with
      | none => compile l n (record s i v) p t
      | some key => .ask frozen fault (compile l n (record s i v) (put p key v) t)
   | .check e t =>
      expr s e (fun x => choose x (compile l n s p t) (.halt (.panic (.literal 1))))
   | .branch e y no => expr s e (fun x => choose x (compile l n s p y) (compile l n s p no))

theorem returning (l : Layout) (s : Symbols) (p : Registers)
    (a : Input) (es : List Term) :
   (fields s es (fun xs => .halt (onExit l p (.give xs)))).eval a =
    encode l (Source.reply (view a p) (collect (instantiate a s) es)) := by
  have all (r : Reply) : encode l (Source.reply (view a p) r) =
     results (fun xs => encode l (.normal (view a p) (flatten xs))) r := by
       cases r <;> rfl
  rw [all]
  apply vector
  intro xs
  exact packExit l p (.give xs) a

theorem takeValue (l : Layout) (x : Scalar) (next : Word → Behavior) :
   encode l (Source.use x next) = applyVal (fun w => encode l (next w)) x := by
  cases x <;> rfl

theorem law (l : Layout) (n : Nat) (s : Symbols) (p : Registers) (b : Body)
    (a : Input) (ro : Bool) (stat : frozen.eval a = if ro then 1 else 0)
    (w : Store Word) (matchesAt : ∀ i ∈ l, view a p i = w i) :
    (compile l n s p b).eval a =
      encode l (Source.circuit ⟨l,n,ro⟩ b (instantiate a s) w) := by
  induction b generalizing s p w with
  | give es =>
    simp only [compile,returning,Source.circuit]
    cases collect (instantiate a s) es
    · rfl
    simp only [Source.reply,encode,List.map_inj_left.mpr matchesAt]
  | check e t go =>
     simp only [compile,Source.circuit,takeValue]
     apply right
     intro x
     dsimp only
     rw [branch,go _ _ w matchesAt]
     split <;> rfl
  | branch e y no iy it =>
     simp only [compile,Source.circuit,takeValue]
     apply right
     intro x
     dsimp only
     rw [branch,iy _ _ w matchesAt,it _ _ w matchesAt]
     split <;> rfl
  | write i e t go =>
     simp only [compile,Source.circuit,takeValue]
     apply right
     intro x
     simp only [Source.assign]
     cases loc : Source.locate l n i with
     | none => simp only [go _ _ w matchesAt,insert]
     | some key =>
       have after : ∀ i ∈ l, view a (put p key x) i = put w key (x.eval a) i := by
         rw [saving]
         intro y h
         unfold put
         split
         · rfl
         exact matchesAt y h
       simp only [Tree.eval,stat,go _ _ _ after,insert]
       cases ro <;> rfl

def seed (l : Layout) (n : Nat) : Symbols := fun i =>
   if h : i < n ∧ i < bottom then .arg ⟨i,by unfold bottom at h;omega⟩
   else match l[i-n]? with
     | some key => LedgerVM.initial l key
     | none => .literal 0

theorem seeded {l : Layout} (ok : l.Valid) (n : Nat) (range : n ≤ bottom)
    (w : Journal) (e : Env) :
   instantiate (atEntry l w e) (seed l n) =
     Source.slots l n (Tape.args e.input) (field w e.address) := by
  funext i
  simp only [instantiate,seed,Source.slots]
  by_cases low : i < n
  · have lt := Nat.lt_of_lt_of_le low range
    have absent : ¬window i := fun m => Nat.not_le_of_lt lt m.1
    have good : i < cap := Nat.lt_of_lt_of_le lt (by decide)
    simp only [dite_eq_left (And.intro low lt),ite_eq_left low,Signal.eval,atEntry,input,ite_eq_right absent,
      image,ite_eq_left good]
  have neg : ¬(i < n ∧ i < bottom) := fun h => low h.1
  rw [dite_eq_right neg,ite_eq_right low]
  cases hit : l[i-n]? with
  | none => rfl
  | some key => exact first ok (List.mem_of_getElem? hit) w e

abbrev Decl := WordVM.Reader.Decl
def method (l : Layout) (d : Decl) :=
   compile l d.inputs (seed l d.inputs) (LedgerVM.initial l) d.lower.body

theorem body {l : Layout} (ok : l.Valid) (d : Decl) (fit : d.inputs ≤ bottom) (w e) :
    (method l d).eval (atEntry l w e) =
       encode l (Source.method l d e.isStatic (Tape.args e.input) (field w e.address)) := by
  rw [method,law _ _ _ _ _ _ _ (frameMode l w e) (field w e.address)
       (fun _ mem => first ok mem _ _),seeded ok d.inputs fit,Source.methodCircuit]

def route (l : Layout) (d : Decl) : Tree :=
   .ask (.binary .lt width (.literal (Series.w d.lower.handler.minBytes)))
     rejectCall (method l d)
def table (l : Layout) : List Decl → Tree
 | [] => rejectCall
 | d::ds => .ask (.binary .eq (.literal d.tag.key) headKey) (route l d) (table l ds)
def program (l : Layout) (f : WordVM.Reader.File) := Tree.ask coin rejectCall (table l f.methods)

def fits (f : WordVM.Reader.File) :=
  f.methods.all (fun d => decide (d.inputs ≤ bottom))

theorem costKey (l : Layout) (w : Journal) (e : Env) (d : Decl) :
    (Signal.binary .eq (.literal d.tag.key) headKey).eval (atEntry l w e) =
       flagWord (d.lower.handler.sel = Gate.selector e.input) :=
   eqTest d.lower.handler.sel (Gate.selector e.input)

theorem sizeKey (l : Layout) (w : Journal) (e : Env) (d : Decl) (h : e.input.length < 2^256)
    (ar : d.inputs ≤ bottom) :
    (Signal.binary .lt width (.literal (Series.w d.lower.handler.minBytes))).eval (atEntry l w e) =
       flagWord (e.input.length < 4 + 32*d.inputs) :=
   widthTest d.lower.handler e h (Nat.le_trans ar (show bottom ≤ cap by decide))

theorem routeLaw {l : Layout} (ok : l.Valid) (d : Decl)
    (ar : d.inputs ≤ bottom) (w : Journal) (e : Env) (h : e.input.length < 2^256)
    (free : e.value = 0) :
    (route l d).eval (atEntry l w e) =
      encode l (if e.value = 0 ∧ 4 + 32*d.inputs ≤ e.input.length then
        Source.method l d e.isStatic (Tape.args e.input) (field w e.address) else .failure []) := by
  rw [route,Tree.eval,sizeKey l w e d h ar]
  by_cases small : e.input.length < 4 + 32*d.inputs
  · rw [flagWord,ite_eq_left small,ite_eq_right (by decide),
         ite_eq_right (fun hm => Nat.not_le_of_lt small hm.2)]
    rfl
  rw [flagWord,ite_eq_right small,ite_eq_left rfl,ite_eq_left ⟨free,Nat.le_of_not_lt small⟩,
    body ok d ar]

theorem tableLaw {l : Layout} (ok : l.Valid) (ds : List Decl)
    (ar : ∀ d ∈ ds, d.inputs ≤ bottom) (w : Journal) (e : Env) (h : e.input.length < 2^256)
    (free : e.value = 0) :
    (table l ds).eval (atEntry l w e) = encode l
       (if e.input.length < 4 then .failure [] else Source.choose l e (field w e.address) ds) := by
  induction ds with
  | nil => simp only [table,Source.choose,ite_self];rfl
  | cons d ds ih =>
    rw [table,Tree.eval,costKey,routeLaw ok d (ar d List.mem_cons_self) w e h free,
       ih (fun _ u => ar _ (List.mem_cons_of_mem _ u)),Source.choose]
    by_cases short : e.input.length < 4
    · rw [ite_eq_left short,ite_eq_left short,
           ite_eq_right (show ¬(e.value = 0 ∧ 4 + 32*d.inputs ≤ e.input.length) by omega)]
      exact ite_self _
    have same : d.lower.handler.sel = Gate.selector e.input ↔ e.input.take 4 = d.tag.bytes :=
       d.lower.matchPrefix e (Nat.le_of_not_lt short)
    simp only [ite_eq_right short,flagWord,same]
    by_cases right : e.input.take 4 = d.tag.bytes
    · rw [ite_eq_left right,ite_eq_left right,ite_eq_right (by decide)]
    rw [ite_eq_right right,ite_eq_right right,ite_eq_left rfl]

theorem nonpayable (l : Layout) (p : Store Word) (e : Env)
    (paid : e.value ≠ 0) (ds : List Decl) : Source.choose l e p ds = .failure [] := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [Source.choose,paid,false_and,ite_false,ih,ite_self]

theorem read {l : Layout} (ok : l.Valid) {f} (fit : fits f = true)
    (e : Env) (w : Journal) (bound : e.input.length < 2^256) :
    (program l f).eval (atEntry l w e) =
    encode l (Source.interpret l f e (field w e.address)) := by
  rw [program,Tree.eval,show coin.eval (atEntry l w e) = e.value from rfl,Source.interpret]
  by_cases free : e.value = 0
  · rw [ite_eq_left free]
    exact tableLaw ok _ (fun d m => of_decide_eq_true (List.all_eq_true.mp fit d m)) w e bound free
  rw [ite_eq_right free,nonpayable _ _ _ free,ite_self]
  rfl

end Symbolic
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

/-! Independent byte reader for whole-slot state in an otherwise
    ordinary Solidity source. Persistent and transient storage have
    separate counters. The transient origin is always zero, including
    in a contract with an explicit persistent layout base. -/
namespace Reader
open WordVM.Reader

structure Field where
  name : Text
  key : Loc
  exposed : Bool

structure Contract where
  fields : List Field
  file : WordVM.Reader.File

def Contract.layout (c : Contract) : Layout := c.fields.map (·.key)

def member (n t : Nat) (ts : Tokens) : Option (Field × Tokens) := do
  let ty::rest := ts | none
  guard (typename ty == some .uint)
  let (tr,q) := match eat (word "transient") rest with
    | some tail => (true,tail)
    | none => (false,rest)
  let vis::tail := q | none
  let pub := vis == word "public"
  let named := if pub || vis == word "private" || vis == word "internal" then tail else q
  let (isTrans,more) := match eat (word "transient") named with
    | some ys => (true,ys)
    | none => (false,named)
  guard (!(tr && isTrans))
  let flag := tr || isTrans
  let id::[59]::after := more | none
  guard (identifier id)
  let index := if flag then t else n
  guard (index < 2^256)
  return (⟨id,(flag,Series.w index),pub⟩,after)

def storage : Nat → Nat → Nat → Tokens → Option (List Field × Tokens)
   | 0,_,_,_ => none
   | fuel+1,n,t,ts => do
     let head::_ := ts | none
     if head == word "function" || head == [125] then return ([],ts)
     let (slot,next) ← member n t ts
     let inc := if slot.key.1 then (n,t+1) else (n+1,t)
     let (rest,tail) ← storage fuel inc.1 inc.2 next
     return (slot::rest,tail)

def register (xs : WordVM.Reader.Scope) : List Field → Option WordVM.Reader.Scope
  | [] => some xs
  | x::ys => do register (← declare xs x.name .uint).2 ys

def methodWith (fields : List Field) (ts : Tokens) : Option (Decl × Tokens) := do
  let keyword::name::rest := ts | none
  guard (keyword == word "function" && identifier name)
  let (args,post) ← WordVM.Reader.arguments rest
  let inputs ← register args fields
  let (scope,rets,more) ← sigEnd inputs (← modifiers post)
  let (body,tail) ← parseStatements ⟨scope,true,rets⟩ (← eat [123] more)
  return (⟨name,args.length,rets,body⟩,tail)

def rest (fields : List Field) : Nat → Tokens → Option (List Decl)
  | _,[[125]] => some []
  | 0,_ => none
  | fuel+1,ts => do
     let (d,tail) ← methodWith fields ts
     return d::(← rest fields fuel tail)

def getters (i : Nat) : List Field → List Decl
  | [] => []
  | x::xs =>
    let ds := getters (i+1) xs
    if x.exposed then
      ⟨x.name,0,[⟨[],0,.uint⟩],.leave [.var i]⟩::ds
    else ds

def base (ts : Tokens) : Option (Nat × Tokens) := do
  let some xs := eat (word "layout") ts | return (0,ts)
  let x::rest ← eat (word "at") xs | none
  return (← nat? x,rest)

def declarations (src : Bytes) : Option Contract := do
   let t::name::tail ← version (← lex src) | none
   guard (t == word "contract" && identifier name)
   let (n,more) ← base tail
   let ts ← eat [123] more
   let (fields,body) ← storage (ts.length+1) n 0 ts
   guard (decide (fields.map Field.name).Nodup)
   let methods := getters 0 fields ++ (← rest fields (body.length+1) body)
   return ⟨fields,⟨name,methods⟩⟩

def parseFile (src : Bytes) : Option Contract := do
   let x ← declarations src
   if x.file.methods.isEmpty then none else return x

theorem populated {src x} (p : parseFile src = some x) :
    x.file.methods ≠ [] := by
  obtain ⟨candidate,_,h⟩ := Option.bind_eq_some_iff.mp p
  split at h
  · contradiction
  next ok =>
     cases h
     intro no
     rw [no] at ok
     contradiction

def parsed (src : String) := parseFile (raw (word src))

/-- Scope, layout and declaration checks. No constructor initializer,
    hidden second contract or packed sub-word may pass as a zero word. -/
theorem hasView :
    (parsed "contract A layout at 20 { uint public x; uint transient y; uint private z; }").map
       (fun c => (c.layout, c.file.methods.length)) =
         some ([(false,20),(true,0),(false,21)],1) := by decide +kernel

theorem refusals :
    (parsed "contract A { uint public x = 5; }").isNone ∧
    (parsed "contract A { uint32 public x; }").isNone ∧
    (parsed "contract A { uint public x; } contract B {}").isNone ∧
    (parsed "contract A { uint x; uint public x; }").isNone ∧
    (parsed "contract A { uint x; function f(uint x) external { x = 0; } }").isNone := by
  decide +kernel

end Reader
end LedgerVM

end
