import VerifiedCompiler.Effects.ABI

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace ArrayReader

open WordVM.Reader Language
open Arrays (Op)

/-! Read normalized token sequences. All parameter indices and
    the array's slot come from the file. The grammar allows a
    public getter and arbitrarily many methods in the same program.
    The source meaning is Arrays.meaning, not a bytecode summary. -/
structure Field where
   name : Text
   base : Word
   publicGet : Bool

def decl (n : Nat) (ts : Tokens) : Option (Field × Tokens) := do
   guard (n < 2^256)
   let t::[91]::[93]::v::rest := ts | none
   guard (typename t == some .uint)
   let pub := v == word "public"
   let vis := pub || v == word "internal" || v == word "private"
   let x::[59]::more := if vis then rest else v::rest | none
   guard (identifier x)
   return (⟨x,Series.w n,pub⟩,more)

def size (x : Text) : Tokens := [x,[46],word "length"]
def elem (x : Text) (i : Tokens) : Tokens := x :: [91] :: (i ++ [[93]])
def returned (expr : Tokens) := word "return" :: (expr ++ [[59]])
def lastItem (x : Text) := elem x (size x ++ [[45],[49]])
def pop (x : Text) : Tokens := [x,[46],word "pop",[40],[41],[59]]

def increment (atI ts : Tokens) : Bool :=
    ts == [word "++"] ++ atI ++ [[59]] || ts == atI ++ [word "++",[59]] ||
    ts == atI ++ [word "+=",[49],[59]]

def edits (x : Text) (params : List Text) (ts : Tokens) : Option Op := do
   match params with
   | [] =>
      guard (ts == pop x)
      return .pop
   | [i] =>
      if ts == [x,[46],word "push",[40],i,[41],[59]] then return .push
      let dst := elem x [i]
      if ts == [word "delete"] ++ dst ++ [[59]] ||
         ts == dst ++ [[61],[48],[59]] then return .erase
      if increment dst ts then return .inc true
      let inner ← eat [123] (← eat (word "unchecked") ts)
      let (work,[]) ← Indexed.endBlock 0 inner | none
      guard (increment dst work)
      return .inc false
   | [i,j] =>
      let a := elem x [i]
      let b := elem x [j]
      if ts == a ++ [[61],j,[59]] then return .assign
      if ts == a ++ [[61]] ++ b ++ [[59]] then return .copy
      if ts == [[40]] ++ a ++ [[44]] ++ b ++ [[41],[61],[40]] ++
            b ++ [[44]] ++ a ++ [[41],[59]] then return .swap
      none
   | _ => none

def query (x : Text) (params : List Text) (out : Text) (ts : Tokens) : Option Op := do
   match params with
   | [] =>
      if ts == returned (size x) then return .count
      if ts == returned (lastItem x) then return .tail
      if !out.isEmpty && ts == [out,[61]] ++ lastItem x ++ [[59]] ++ pop x then return .takeLast
      let ty::v::[61]::more := ts | none
      guard (typename ty == some .uint && identifier v && v != x && v != out)
      guard (more == lastItem x ++ [[59]] ++ pop x ++ returned [v])
      return .takeLast
   | [i] =>
      guard (ts == returned (elem x [i]))
      return .get false
   | _ => none

/-- Layout syntax does not reserve an identifier in method position. -/
def header (ts : Tokens) : Option (Text × List Param × Bool × Tokens) := do
   let keyword::name::rest := ts | none
   guard (keyword == word "function" && (identifier name ||
     name == word "at" || name == word "layout" || name == word "transient"))
   let (args,post) ← params rest
   let (paid,next) ← mode post
   return (name,args,paid,next)

def method (p : Field) (ts : Tokens) : Option (OpenABI.Method Op × Tokens) := do
   let (name,args,paid,post) ← header ts
   guard (name != p.name && args.all fun a =>
      a.ty == .uint 31 && identifier a.name && a.name != p.name)
   let (_,rets,more) ← sigEnd (← bindArgs [] args) post
   let (items,rest) ← Indexed.endBlock 0 (← eat [123] more)
   let names := args.map Param.name
   let op ← match rets with
      | [] => edits p.name names items
      | [r] => do
         guard (r.ty == .uint && r.name != p.name)
         query p.name names r.name items
      | _ => none
   return (⟨name,args.map Param.ty,paid,op⟩,rest)

def functions (p : Field) : Nat → Tokens → Option (List (OpenABI.Method Op))
   | _,[[125]] => some []
   | 0,_ => none
   | fuel+1,ts => do
      let (f,next) ← method p ts
      return f :: (← functions p fuel next)

structure Unit where
   field : Field
   entries : List (OpenABI.Method Op)

def declarations (src : Bytes) : Option Unit := do
   let t::name::tail ← version (← lex src) | none
   guard (t == word "contract" && identifier name)
   let (n,more) ← LedgerVM.Reader.base tail
   let (p,post) ← decl n (← eat [123] more)
   let ds ← functions p (post.length+1) post
   let getter : OpenABI.Method Op := ⟨p.name,[.uint 31],false,.get true⟩
   return ⟨p,if p.publicGet then getter :: ds else ds⟩

def parse (src : Bytes) : Option Unit := do
   let p ← declarations src
   guard (OpenABI.eligible p.entries)
   return p

theorem valid {src p} (ps : parse src = some p) : OpenABI.eligible p.entries = true := by
  obtain ⟨p',_,rest⟩ := Option.bind_eq_some_iff.mp ps
  obtain ⟨_,h,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  unfold guard at h
  split at h
  · assumption
  contradiction

def language : OpenABI.Surface Unit Op :=
   ⟨parse,Unit.entries,fun p => Arrays.stage p.field.base,fun _ _ => valid⟩
def front := language.front

theorem every : EffectTree.Guarantee front := EffectTree.every _

theorem allMethods {src p} (ps : parse src = some p) {d} (inside : d ∈ p.entries) :
    (∃ ws, OpenABI.Valid d ws) ∧
    ∀ ws, OpenABI.Valid d ws → ∀ (e : Env) s,
     front.meaning p (OpenABI.invoke d ws e) s =
       Arrays.meaning p.field.base d.body (values ws) e.isStatic s :=
   OpenABI.allPorts language ps inside

end ArrayReader
end LedgerVM

end

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace EffectTree

open Language Language.Packing
open Harvest.Driver (Proposal)

deriving instance DecidableEq for Plan

/-- A proof may split at the source/IR boundary and at the
    bytecode/IR boundary. Both equality constraints must pin the
    same actual objects. Hints are untrusted; the decision procedure
    is sound for arbitrary suggestions, including inconsistent ones. -/
def program {α : Type} (f : Front α) (src : Bytes) : Option Plan := do
   let p ← f.parse src
   return f.lower p

theorem received {α : Type} {f : Front α} {m : Image} {n p q} {hs : List Shape}
    (ok : priceSafe m = true)
    (source : program f m.source = some p)
    (native : extract m n = some q)
    (same : (compare hs p q || compare hs (prune p) (prune q)) = true) :
    Preserves f m := by
   obtain ⟨t,valid,h⟩ := Option.bind_eq_some_iff.mp source
   cases h
   refine transport f valid rfl ?_
   rcases (Bool.or_eq_true _ _).mp same with yes | after
   · exact exactCode ok native yes
   refine transfer ok native ?_
   intro e s bound
   rw [←pruned q e s bound,←pruned (f.lower t) e s bound]
   exact (checked after e s bound).symm

def hintsFor {α : Type} (f : Front α) (src : Bytes) : List Shape :=
   ((f.parse src).map f.hints).getD []

def agreed {α : Type} (f : Front α) (src : Bytes) (p q : Plan) :=
   let hs := hintsFor f src
   compare hs p q || compare hs (prune p) (prune q)

theorem composed {α : Type} {f : Front α} {m : Image} {n p q}
    (ok : priceSafe m = true)
    (source : program f m.source = some p)
    (native : extract m n = some q)
    (same : agreed f m.source p q = true) :
    judge f m n = true := by
   obtain ⟨t,valid,h⟩ := Option.bind_eq_some_iff.mp source
   cases h
   simp only [judge,valid,testImage,ok,native,Bool.true_and]
   simpa only [agreed,hintsFor,valid,Option.map_some,Option.getD_some] using same
structure Collection where
   file : Bytes
   generated : Proposal
   plain : Proposal
   gas : Proposal
   size : Proposal

def Collection.offers (b : Collection) := [b.plain,b.gas,b.size]

variable {α : Type} (f : Front α)

def All (bs : List Collection) :=
    ∀ b ∈ bs, Row f b.file b.generated b.offers 800

theorem startSet {b : Collection} (own : wasCompiled f (b.generated.claim b.file) = true)
    (p : judge f (b.plain.claim b.file) 800 = true)
    (g : judge f (b.gas.claim b.file) 800 = true)
    (s : judge f (b.size.claim b.file) 800 = true) :
    All f [b] := by
  intro row h
  cases List.mem_singleton.mp h
  refine together f own ?_
  intro x present
  simp only [Collection.offers,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl|rfl|rfl
  · exact p
  · exact g
  exact s

theorem chain {a b} (m : All f a) (n : All f b) : All f (a++b) :=
  fun k h => (List.mem_append.mp h).elim (m k) (n k)

theorem originals {b} (h : All f b) : ∀ q ∈ b, Domain f q.file ∧
    ∀ x ∈ q.generated :: q.offers, Preserves f (x.claim q.file) := by
   intro q present
   obtain ⟨localCode,others⟩ := h q present
   refine ⟨localCode.1,?_⟩
   intro x mem
   cases List.mem_cons.mp mem with
   | inl k => cases k; exact localCode.2.2
   | inr k => exact (others _ k).2.1
end EffectTree
end LedgerVM

end
