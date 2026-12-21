import VerifiedCompiler.Product.Types

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
namespace Product
open WordVM Width Packing
open LedgerVM.Source (Proceed use reply)

open WordVM.Reader (Tokens Text word identifier lex version eat nat?)

structure Var where
   name : Text
   content : ShapePlan
   temporary : Bool
   exposed : Bool

/-! Each mark reserves one physical alignment, or one scalar field.
Cuts do not get a symbol or take a position in the flattened ABI. -/
inductive Mark where
   | cut (transient : Bool)
   | bind (entry : Link) (transient : Bool)

def Mark.action : Mark → Step
   | .cut b => .cut b
   | .bind z b => .field ⟨z.symbol,z.ty,b,false⟩

def Mark.entry : Mark → Option Link
   | .bind z _ => some z
   | .cut _ => none

def symbol (i : Nat) : Text := word "zzMember" ++ word (toString i)

def marks (v : Var) : Nat → ShapePlan → List Mark
   | _,[] => []
   | k,.cut :: xs => .cut v.temporary :: marks v k xs
   | k,.leaf trail t :: xs =>
      .bind ⟨v.name,trail,symbol k,t⟩ v.temporary :: marks v (k+1) xs

def paths (plan : List Mark) : Index := plan.filterMap Mark.entry
def instructions (plan : List Mark) := plan.map Mark.action

def names : Nat → List Var → List Mark
   | _,[] => []
   | k,v :: vs =>
      let ls := marks v k v.content
      ls ++ names (k+(paths ls).length) vs

theorem markShape (v : Var) (trail : Trail) (t : ScalarType)
    (k : Nat) (xs : ShapePlan) :
    Item.leaf trail t ∈ xs ↔
      ∃ l ∈ paths (marks v k xs), l.root = v.name ∧ l.path = trail ∧ l.ty = t := by
   induction xs generalizing k with
   | nil => simp [marks,paths]
   | cons e xs ih =>
      cases e with
      | cut => simpa only [marks,paths,Mark.entry,List.filterMap_cons,List.mem_cons,
                 reduceCtorEq,false_or] using ih k
      | leaf q u =>
         rw [List.mem_cons,ih (k+1)]
         simp only [marks,paths,Mark.entry,List.filterMap_cons,List.mem_cons]
         constructor
         · rintro (h|⟨x,mem,rest⟩)
           · cases h
             exact ⟨⟨v.name,trail,symbol k,t⟩,.inl rfl,rfl,rfl,rfl⟩
           exact ⟨x,.inr mem,rest⟩
         rintro ⟨x,h,a,b,c⟩
         rcases h with rfl|inside
         · cases b;cases c;left;rfl
         exact .inr ⟨_,inside,a,b,c⟩

theorem symbolOrder (ms : List Mark) :
    (flat (instructions ms)).map (fun u => (u.name,u.ty)) =
       (paths ms).map (fun z => (z.symbol,z.ty)) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    cases m <;>
      simp only [flat,instructions,paths,List.map_cons,Mark.action,
         List.filterMap_cons,Mark.entry] at *
    · exact ih
    rw [ih]

theorem properRoot {v : Var} {k xs z} (ok : z ∈ paths (marks v k xs)) :
    z.root = v.name ∧ Item.leaf z.path z.ty ∈ xs := by
  induction xs generalizing k with
  | nil => contradiction
  | cons x xs ih =>
    cases x with
    | cut =>
        have r := ih (k:=k) ok
        exact ⟨r.1,List.mem_cons_of_mem _ r.2⟩
    | leaf path t =>
        simp only [paths,marks,List.filterMap_cons,Mark.entry,List.mem_cons] at ok
        rcases ok with rfl|later
        · exact ⟨rfl,List.mem_cons_self⟩
        have r := ih (k:=k+1) later
        exact ⟨r.1,List.mem_cons_of_mem _ r.2⟩

theorem sourced {vars k z} (member : z ∈ paths (names k vars)) :
    ∃ v ∈ vars, z.root = v.name ∧ Item.leaf z.path z.ty ∈ v.content := by
  induction vars generalizing k with
  | nil => cases member
  | cons v vs ih =>
     simp only [names,paths,List.filterMap_append,List.mem_append] at member
     rcases member with own|later
     · exact ⟨v,List.mem_cons_self,properRoot own⟩
     obtain ⟨u,found,r⟩ := ih later
     exact ⟨u,List.mem_cons_of_mem _ found,r⟩

def labels (ds : List Var) := paths (names 0 ds)
def plan (ds : List Var) := instructions (names 0 ds)
def declarations (ds : List Var) := flat (plan ds)

theorem linkTypes (ms : List Mark) :
   (flat (instructions ms)).map Packing.Decl.ty = (paths ms).map Link.ty := by
   have h := congrArg (List.map Prod.snd) (symbolOrder ms)
   simpa only [List.map_map,Function.comp_def] using h

theorem binding {ds : List Var} {p : Cursors} {fs : Fields}
    (proof : arrange (plan ds) p = some fs) :
    Clean fs ∧ fs.map (fun f => f.part.ty) = (labels ds).map Link.ty ∧
      fs.length = (labels ds).length ∧
      (declarations ds).map Packing.Decl.name = (labels ds).map Link.symbol := by
   obtain ⟨_,clean,h⟩ := soundLayout proof
   have a := congrArg (List.map Prod.snd) h
   simp only [List.map_map,Function.comp_def] at a
   have b := a.trans (linkTypes (names 0 ds))
   have len := congrArg List.length b
   simp only [List.length_map] at len
   have c := congrArg (List.map Prod.fst) (symbolOrder (names 0 ds))
   simp only [List.map_map,Function.comp_def] at c
   exact ⟨clean,b,len,c⟩

/-! Named product definitions are scoped to one contract. A
definition can refer only to previous definitions. Each array
dimension repeats its element from the first index upwards, aligning
both ends of the complete array. Oversized terms are rejected, not
truncated. -/
abbrev Definitions := List (Text × ShapePlan)

def definition (d : Definitions) (n : Text) : Option ShapePlan :=
    if let some t := scalar n then some [.leaf [] t] else d.lookup n

def arrays : Nat → ShapePlan → Tokens → Option (ShapePlan × Tokens)
  | 0,_,_ => none
  | fuel+1,ty,[91]::k::[93]::xs => do
       let size ← nat? k
       guard (size > 0 && size*ty.length+2 ≤ 4096)
       arrays fuel (repeatPlan size ty) xs
  | _+1,_,[91]::_ => none
  | _+1,ty,ts => some (ty,ts)

def readType (d : Definitions) : Tokens → Option (ShapePlan × Tokens)
  | [] => none
  | n::ts => do
      let ty ← definition d n
      let tail := if n == word "address" then (eat (word "payable") ts).getD ts else ts
      arrays (tail.length+1) ty tail

def clauses (d : Definitions) : Nat → Tokens → Option (Definitions × Tokens)
  | 0,_ | _+1,[] => none
  | _+1,[125]::ts => some ([],ts)
  | fuel+1,tokens => do
      let (body,name::[59]::xs) ← readType d tokens | none
      guard (identifier name && (scalar name).isNone)
      let (rest,after) ← clauses d fuel xs
      return ((name,body)::rest,after)

def readDefinitions : Nat → Definitions → Tokens → Option (Definitions × Tokens)
  | 0,_,_ | _+1,_,[] => none
  | fuel+1,d,x::ts => do
     if x != word "struct" then return (d,x::ts)
     let name::[123]::rest := ts | none
     guard (identifier name && (definition d name).isNone)
     let (xs,tail) ← clauses d (rest.length+1) rest
     guard (!xs.isEmpty && decide (xs.map Prod.fst).Nodup)
     let members := recordPlan xs
     guard (members.length ≤ 4096)
     readDefinitions fuel ((name,members)::d) tail

theorem nonempty (xs : ShapePlan) (n : Nat) : repeatPlan n xs ≠ [] := by
    intro impossible
    cases impossible

def visibility (ts : Tokens) : Bool × Tokens :=
  match ts with
  | v::rest =>
      if v == word "public" then (true,rest)
      else if v == word "private" || v == word "internal" then (false,rest)
      else (false,ts)
  | _ => (false,ts)

def readVars (defs : Definitions) : Nat → Tokens → Option (List Var × Tokens)
  | 0,_ | _+1,[] => none
  | fuel+1,z::rest => do
     if z == word "function" || z == [125] then return ([],z::rest)
     let (body,tail) ← readType defs (z::rest)
     let temp := eat (word "transient") tail
     let (pub,next) := visibility (temp.getD tail)
     let late := eat (word "transient") next
     let volatile := temp.isSome || late.isSome
     guard (!(temp.isSome && late.isSome))
     if volatile then
       let [.leaf [] _] := body | none
     let name::[59]::r := late.getD next | none
     guard (identifier name && (definition defs name).isNone)
     let (more,ts) ← readVars defs fuel r
     return (⟨name,body,volatile,pub⟩::more,ts)

def recordView (p : Trail) :=
    match p with | [] | [.member _] => true | _ => false

def accessors : Nat → List Var → Option (List Flow.Method)
 | _,[] => some []
 | k,x::xs => do
    let ls := paths (marks x k x.content)
    let others ← accessors (k+ls.length) xs
    if !x.exposed then return others
    guard (!ls.isEmpty && ls.all (fun z => recordView z.path))
    return ⟨x.name,[],false,[],.give ((List.range ls.length).map (fun i => .ref (k+i)))⟩::others

theorem readProjection {ds main ts} (ok : resolve (labels ds) main = some ts)
    {name source y rest} (link : rewriteAt (labels ds) name source = some (y,rest)) :
    ∃ v ∈ ds, ∃ path ty,
       v.name = name ∧ traversal (source.length+1) source = some (path,rest) ∧
       Item.leaf path ty ∈ v.content ∧
       y ∈ (labels ds).map Link.symbol ∧ y ∉ main := by
  obtain ⟨path,x,parse,mem,root,tr,rfl⟩ := resolution link
  obtain ⟨v,h,r,field⟩ := sourced mem
  rw [tr] at field
  exact ⟨v,h,path,x.ty,r.symm.trans root,parse,field,List.mem_map_of_mem mem,
     (freshNames ok).2.2 x mem⟩

end Product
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
namespace Product
open WordVM Width Packing
open LedgerVM.Source (Proceed use reply)

open WordVM.Reader (Tokens Text word identifier lex version eat nat?)

/-! Interpret one literal Solidity contract with nested, nominal
record types, static arrays and physical storage declarations. No
layout, type name, getter or selector is provided by the compiler. -/
structure Unit where
   atSlot : Nat
   defs : Definitions
   data : List Var
   body : Tokens

def analyze (src : Bytes) : Option Unit := do
   let keyword::name::more ← version (← lex src) | none
   guard (keyword == word "contract" && identifier name)
   let (base,body) ← LedgerVM.Reader.base more
   guard (base < 2^256)
   let ts ← eat [123] body
   let (defs,r) ← readDefinitions (ts.length+1) [] ts
   let (vs,rest) ← readVars defs (r.length+1) r
   guard (decide (vs.map Var.name).Nodup && (labels vs).length ≤ capacity)
   return ⟨base,defs,vs,rest⟩

def Unit.resolve? (u : Unit) : Option Flow.Contract := do
   let slots ← arrange (plan u.data) (startAt u.atSlot)
   let methods ← resolve (labels u.data) u.body
   let getters ← accessors 0 u.data
   let user ← Flow.functions (declarations u.data) (methods.length+1) methods
   guard (!(getters ++ user).isEmpty)
   return ⟨slots,getters ++ user⟩

def read (src : Bytes) : Option Flow.Contract :=
    (analyze src).bind Unit.resolve?

theorem parsed {src c} (ok : read src = some c) :
   ∃ u m, analyze src = some u ∧
     arrange (plan u.data) (startAt u.atSlot) = some c.fields ∧
     resolve (labels u.data) u.body = some m ∧
     Clean c.fields ∧
     c.fields.map (fun f => f.part.ty) = (labels u.data).map Link.ty ∧
     c.fields.length = (labels u.data).length ∧
     (declarations u.data).map Packing.Decl.name =
        (labels u.data).map Link.symbol := by
   simp only [read,Unit.resolve?,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def] at ok
   obtain ⟨u,original,fs,placed,m,replaced,_,_,_,_,_,_,same⟩ := ok
   cases same
   exact ⟨u,m,original,placed,replaced,binding placed⟩

def source := Flow.language read
def forChoice (select : Path.Selection) := Flow.generator (Path.strategy select) read
def compiler := forChoice (Path.allWidths false)
theorem compilerCorrect : Guarantee compiler := every _

def sample (s : String) : Option (List (Bool × Nat × Nat × Nat)) := do
  let c ← read (WordVM.Reader.raw (word s))
  return c.fields.map fun f => (f.key.1, f.key.2.toNat, f.part.lo, f.part.count)

def snippet (s : String) := (sample ("contract Box { "++s++" }")).isSome

theorem layoutFor {src c} (ok : read src = some c) :
    Clean c.fields ∧ (Packing.table c.fields).Nodup ∧
    ∀ u, analyze src = some u →
    (labels u.data).length = c.fields.length ∧
    (∀ a ∈ labels u.data, ∃ v ∈ u.data, a.root = v.name ∧
       Item.leaf a.path a.ty ∈ v.content) ∧
    (∀ a ∈ labels u.data, ∀ b ∈ labels u.data,
       a.symbol = b.symbol ↔ a.root = b.root ∧ a.path = b.path) := by
   obtain ⟨u,ms,parse,_,res,safe,_,width,_⟩ := parsed ok
   refine ⟨safe,tableDistinct _,?_⟩
   intro other h
   cases Option.some.inj (parse.symm.trans h)
   exact ⟨width.symm,fun _ mem => sourced mem,fun _ a _ b => unique res a b⟩

def wasCompiled (m : Image) : Bool :=
   match baseline compiler m.source with
   | some out => Sealed.identical out m
   | none => false

def Generated (m : Image) := Domain compiler m.source ∧
    baseline compiler m.source = some m ∧ Preserves source.read m

theorem cameFrom {m : Image} (ok : wasCompiled m = true) : Generated m := by
   unfold wasCompiled at ok
   split at ok
   next b cut =>
     cases Sealed.exactBytes.mp ok
     obtain ⟨dom,_,law⟩ := Language.issued compiler cut
     exact ⟨dom,cut,law⟩
   contradiction

theorem examples :
   sample "contract Box layout at 40 { struct Pair { uint8 x; uint16 y; } uint8 open; Pair public p; Pair q; uint8 z; function set(uint8 a) external { (p.x,q.x) = (a,p.x); } }" =
      some [(false,40,0,8),(false,41,0,8),(false,41,8,16),(false,42,0,8),(false,42,8,16),(false,43,0,8)] ∧
   sample "contract Box { struct Pair { address to; uint96 amount; } Pair[2] pairs; uint8[2][2] d; uint8 transient y; bool public ok; function clear(uint8 a) external { d[0][0] = a; d[1][1] = a; pairs[1].amount++; } }" =
      some [(false,0,0,160),(false,0,160,96),(false,1,0,160),(false,1,160,96),
        (false,2,0,8),(false,2,8,8),(false,3,0,8),(false,3,8,8),(true,0,0,8),(false,4,0,8)] ∧
   snippet "struct P { uint x; } struct R { P p; } R r; function f() public { r.p.x++; }" ∧
   snippet "struct P { uint x; } P a; function f() public { a.y++; }" = false ∧
   snippet "uint8[2] a; function f() public { a[2]++; }" = false ∧
   snippet "uint8[2] a; function f(uint n) public { a[n]++; }" = false ∧
   snippet "uint8[2] a; function f() public { zzMember0++; }" = false ∧
   snippet "uint8[2] transient a; function f() public { a[0]++; }" = false ∧
   snippet "struct P { uint8 a; uint8 a; } P public f;" = false := by
   decide +kernel

end Product
end Language
end LedgerVM

end
