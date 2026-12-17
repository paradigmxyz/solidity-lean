import VerifiedCompiler.Control.Dispatch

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

/-! A constant limit is not an untrusted unrolling hint. The front
end checks a fresh, unmodified induction variable. Prove that the
counted core agrees with testing the actual counter before each
iteration and incrementing it on both normal fallthrough and continue.
A break or return skips the update. -/

def unchanged (i : Nat) : Stmt → Bool
   | .range j _ _ b => decide (i ≠ j) && unchanged i b
   | .chain a b | .branch _ a b => unchanged i a && unchanged i b
   | .load xs _ => decide (some i ∉ xs)
   | _ => true

def At (i : Nat) (x : Word) (k j : Proceed) :=
    ∀ v w, v i = x → k v w = j v w

def Keeps (i : Nat) (b : Run) :=
    ∀ {x next stop resume n s r}, At i x next n → At i x stop s → At i x resume r →
        At i x (b next stop resume) (b n s r)

theorem stay (i : Nat) (x : Word) (k : Proceed) : At i x k k :=
   fun _ _ _ => rfl

theorem storeAt {i j : Nat} (ne : i ≠ j) {x k n} (h : At i x k n)
    (d : World) (v : Word) : At i x (d.store j v k) (d.store j v n) := by
   intro t w hi
   rw [World.store,World.store]
   cases d.entry j
   · exact h _ _ (by rw [record,ite_eq_right (Ne.symm ne),hi])
   next f =>
      dsimp only
      split
      · rfl
      exact h _ _ hi

theorem tupleAt {i : Nat} {xs : Targets} (ne : some i ∉ xs) {x k n} (h : At i x k n)
    (d : World) (vs : List Word) : At i x (assign d xs vs k) (assign d xs vs n) := by
   induction xs generalizing vs k n with
   | nil =>
     cases vs
     · exact h
     exact stay _ _ _
   | cons u us ih =>
     simp only [List.mem_cons,not_or] at ne
     cases vs with
     | nil => cases u <;> exact stay _ _ _
     | cons r rs =>
       cases u
       · exact ih ne.2 h rs
       next j => exact ih ne.2 (storeAt (fun eq => ne.1 (congrArg some eq)) h d r) rs

theorem rangeAt {i j : Nat} {body : Run} (ne : i ≠ j) (stable : Keeps i body)
    (first count : Nat) {x k n} (h : At i x k n) :
    At i x (enumerate body j first count k) (enumerate body j first count n) := by
   induction count generalizing first
   case zero => exact h
   case succ count ih =>
      intro v w same
      exact stable (ih (first+1)) h (ih (first+1)) (record v j (Series.w first)) w
          (by rw [record,ite_eq_right (Ne.symm ne),same])

theorem immutableIndex {i : Nat} {s : Stmt} (ok : unchanged i s = true) (d : World) :
    Keeps i (denote d s) := by
   induction s <;> intro x k b c n y r next stop step
   case nop => exact next
   case out => exact stop
   case again => exact step
   case abort => exact stay _ _ _
   case give => exact stay _ _ _
   case chain p q left right =>
      obtain ⟨l,h⟩ := (Bool.and_eq_true _ _).mp ok
      exact left l (right h next stop step) stop step
   case range j first count body ih =>
      obtain ⟨ne,h⟩ := (Bool.and_eq_true _ _).mp ok
      exact rangeAt (of_decide_eq_true ne) (ih h) first count next
   case load xs es =>
      intro v w eq
      simp only [denote]
      cases Width.columns (d.visible v w) es
      · rfl
      next words => exact tupleAt (of_decide_eq_true ok) next d words v w eq
   case require flag e =>
      intro v w eq
      simp only [denote,next v w eq]
   case branch e p q left right =>
      intro v w eq
      obtain ⟨l,h⟩ := (Bool.and_eq_true _ _).mp ok
      simp only [denote,left l next stop step v w eq,right h next stop step v w eq]

/-- Executable specification of the ordinary loop with a fuel
    sentinel. The sentinel may be chosen arbitrarily in the theorem. -/
def ordinary (body : Run) (slot limit : Nat) (empty : Proceed) : Nat → Proceed → Proceed
  | 0,k => fun v w => if (v slot).toNat < limit then empty v w else k v w
  | fuel+1,k => fun v w =>
     if (v slot).toNat < limit then
       let resume := fun (vs : Input) (s : Store Word) =>
          ordinary body slot limit empty fuel k (record vs slot (vs slot + 1)) s
       body resume k resume v w
     else k v w

/-- Restore lexical scope. An unobservable local counter is forgotten
on both normal termination and a loop break. -/
def Scoped (i : Nat) (next : Proceed) :=
    ∀ v z w, next (record v i z) w = next v w

theorem upToDate {v : Input} {i x} (current : v i = x) : record v i x = v := by
   funext j
   unfold record;split
   next eq => subst j;exact current.symm
   rfl

theorem counted {slot : Nat} {body : Run} (safe : Keeps slot body)
    (first count limit fuel : Nat) (finish : first+count = limit)
    (cap : limit < 2^256) (room : count ≤ fuel)
    (empty : Proceed) {k} (scope : Scoped slot k) (v : Input) (w : Store Word) :
    ordinary body slot limit empty fuel k (record v slot (Series.w first)) w =
       enumerate body slot first count k v w := by
   induction count generalizing first v w fuel
   case zero =>
     have endTest : ¬((record v slot (Series.w first)) slot).toNat < limit := by
        rw [record,ite_eq_left rfl,natWord _ (by omega)];omega
     cases fuel <;> simp only [ordinary,endTest,ite_false,enumerate] <;> exact scope _ _ _
   case succ count ih =>
     cases fuel
     case zero => omega
     case succ fuel =>
       have test : ((record v slot (Series.w first)) slot).toNat < limit := by
          rw [record,ite_eq_left rfl,natWord _ (by omega)];omega
       let next : Proceed := fun vars state =>
           ordinary body slot limit empty fuel k (record vars slot (vars slot + 1)) state
       have go : At slot (Series.w first) next (enumerate body slot (first+1) count k) := by
          intro vars state eq
          unfold next
          rw [eq,(stepExact (counter:=first) (by omega) cap).2]
          exact ih (first+1) fuel (by omega) (by omega) vars state
       simp only [ordinary,test,ite_true,enumerate]
       exact safe go (stay _ _ k) go _ _ (by rw [record,ite_eq_left rfl])

def clearCounter (i : Nat) := commit i (.lit 0)
def countedFor (i lo hi : Nat) (s : Stmt) :=
   Stmt.chain (.range i lo (hi-lo) s) (clearCounter i)

theorem overwrite (v : Input) (i : Nat) (z y : Word) :
    record (record v i z) i y = record v i y := by
   funext j;unfold record;split <;> rfl

theorem exitScope {d : World} {i : Nat} (fresh : d.entry i = none) (k br cont : Proceed) :
    Scoped i (denote d (clearCounter i) k br cont) := by
    intro v z w
    simp only [clearCounter,oneStore,World.denote,Expr.run,use,World.store,fresh,overwrite]

theorem forLoop {d : World} {i : Nat} (fresh : d.entry i = none)
    {s : Stmt} (safe : unchanged i s = true) {lo hi fuel : Nat} (order : lo ≤ hi)
    (endBound : hi < 2^256) (enough : hi-lo ≤ fuel) (k br step empty : Proceed)
    (v : Input) (w : Store Word) :
    denote d (countedFor i lo hi s) k br step v w =
     ordinary (denote d s) i hi empty fuel (denote d (clearCounter i) k br step)
       (record v i (Series.w lo)) w := by
    exact (counted (immutableIndex safe d) lo (hi-lo) hi fuel (by omega)
        endBound enough empty (exitScope fresh k br step) v w).symm

theorem localIndex {d : World} {i : Nat} (fresh : d.arity + d.fields.length ≤ i) :
     d.entry i = none := by
    rw [World.entry,ite_eq_right (by omega)];exact List.getElem?_eq_none (by omega)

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

open WordVM.Reader (Text Tokens eat word lex identifier nat?)

/-! Tuple alignment is positional. Every destination, including an
omitted one, consumes exactly one expression. Initializers are parsed
in the *old* environment; only a declaration extends the next statement. -/

abbrev Left := List (Option Width.Slot)

def destination (fresh : Bool) (s : Locals) (ts : Tokens) :
    Option (Option Width.Slot × Locals × Tokens) := do
   if let some t := ts.head? then
      if t == [44] || t == [41] then return (none,s,ts)
   if fresh then
     let ty::name::tail := ts | none
     let t ← scalar ty
     guard (identifier name)
     let new ← bindOne s ⟨name,t⟩
     return (some ⟨name,s.length,t⟩,new,tail)
   let name::tail := ts | none
   return (some (← named s name),s,tail)

def leftHand (fresh : Bool) : Nat → Locals → Tokens → Option (Left × Locals × Tokens)
   | 0,_,_ => none
   | n+1,s,ts => do
      let (dest,after,rest) ← destination fresh s ts
      if let [41]::r := rest then return ([dest],after,r)
      let (others,last,r) ← leftHand fresh n after (← eat [44] rest)
      return (dest::others,last,r)

def discard : Value → Option Expr
   | .term _ e => some e
   | .literal v len => do
      let target := if v < 0 then ScalarType.sint 31 else .uint 31
      return .lit (← bound target v len)

def checkedTerm (rhs : Value) : Option Width.Slot → Option Expr
   | none => discard rhs
   | some p => fit p.ty rhs

def rightHand (s : Locals) (wrap : Bool) : Left → Tokens → Option (List Expr × Tokens)
   | [],_ => none
   | u::xs,t => do
      let (rhs,tail) ← Width.expression s wrap t
      let e ← checkedTerm rhs u
      if xs.isEmpty then return ([e],← eat [41] tail)
      else
        let (es,r) ← rightHand s wrap xs (← eat [44] tail)
        return (e::es,r)

def tuple (fresh wrap : Bool) (s : Locals) (ts : Tokens) : Option (Stmt × Locals × Tokens) := do
    let (places,after,more) ← leftHand fresh (ts.length+1) s (← eat [40] ts)
    guard (1 < places.length && places.any Option.isSome)
    let [61]::[40]::rest := more | none
    let (es,next) ← rightHand s wrap places rest
    return (.load (places.map fun z => z.map (·.index)) es,after,← eat [59] next)

theorem aligned {s w xs ts es rest}
    (ok : rightHand s w xs ts = some (es,rest)) : es.length = xs.length := by
    induction xs generalizing es ts rest with
    | nil => contradiction
    | cons x xs ih =>
       simp only [rightHand,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ok
       obtain ⟨⟨v,r⟩,_,_,_,last⟩ := ok
       simp only [] at last
       cases xs with
       | nil =>
          simp only [List.isEmpty_nil,ite_true,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at last
          obtain ⟨_,_,rfl,_⟩ := last
          rfl
       | cons y ys =>
          simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,Option.bind_eq_some_iff] at last
          obtain ⟨_,_,⟨vs,suffix⟩,h,eq⟩ := last
          cases eq
          exact congrArg Nat.succ (ih h)

theorem simultaneous (d : World) (i j : Nat) (left right : Expr)
    (k br step : Proceed) (v : Input) (w : Store Word)
    {x y} (first : left.run (d.visible v w) = .ok x)
    (second : right.run (d.visible v w) = .ok y) :
    denote d (.load [some i, some j] [left,right]) k br step v w =
       d.store j y (d.store i x k) v w := by
    simp only [denote,Width.columns,first,second]
    rfl

theorem abortOnDiscarded (d : World) (i : Nat) (left right : Expr)
    (k br step : Proceed) (v : Input) (w : Store Word)
    {x y} (first : left.run (d.visible v w) = .ok x)
    (second : right.run (d.visible v w) = .error y) :
    denote d (.load [some i, none] [left,right]) k br step v w =
       .failure (report y) := by
    simp only [denote,Width.columns,first,second]
    rfl

def readNumber (ts : Tokens) : Option (Nat × Tokens) := do
    let x::more := ts | none
    return (← nat? x,more)

def initVar : Tokens → Option (Nat × Tokens)
   | [59]::ts => some (0,ts)
   | [61]::ts => do
      let (n,more) ← readNumber ts
      return (n,← eat [59] more)
   | _ => none

structure Header where
    name : Text
    s : Locals
    index : Nat
    start : Nat
    stop : Nat
    after : Tokens

def countHeader (s : Locals) (ts : Tokens) : Option Header := do
    let [40]::ty::name::ts := ts | none
    let some (.uint n) := scalar ty | none
    guard (identifier name)
    let next ← bindOne s ⟨name,.uint n⟩
    let (start,tail) ← initVar ts
    let var::op::tail := tail | none
    guard (var == name && (op == [60] || op == [60,61]))
    let (last,tail) ← readNumber tail
    let stop := if op == [60] then last else last+1
    guard (start ≤ stop && stop < modulus n)
    let [59]::x::y::[41]::after := tail | none
    guard ((x == [43,43] && y == name) || (x == name && y == [43,43]))
    return ⟨name,next,s.length,start,stop,after⟩

/-- No unrolling or clipping occurs if the induction variable could
wrap before the last loop test. -/
def permitted (floor : Nat) (h : Header) (s : Stmt) :=
    decide (floor ≤ h.index ∧ h.start ≤ h.stop ∧ h.stop < 2^256) &&
      unchanged h.index s

theorem loopGuard {d : World} {h : Header} {body : Stmt}
   (ok : permitted (d.arity+d.fields.length) h body = true)
   {fuel : Nat} (budget : h.stop-h.start ≤ fuel)
   (k out step overrun : Proceed) (v : Input) (w : Store Word) :
    denote d (countedFor h.index h.start h.stop body) k out step v w =
      ordinary (denote d body) h.index h.stop overrun fuel
        (denote d (clearCounter h.index) k out step)
        (record v h.index (Series.w h.start)) w := by
   simp only [permitted,Bool.and_eq_true,decide_eq_true_eq] at ok
   exact forLoop (localIndex ok.1.1) ok.2 ok.1.2.1 ok.1.2.2 budget _ _ _ _ _ _

def preview (txt : String) : Option (Nat × Nat) := do
   let p ← countHeader [] (← lex (WordVM.Reader.raw (word txt)))
   guard p.after.isEmpty
   return (p.start,p.stop)

theorem counterBounds :
   preview "(uint i; i<15; ++i)" = some (0,15) ∧
   preview "(uint8 j=250; j<=254; j++)" = some (250,255) ∧
   preview "(uint8 j=250; j<=255; j++)" = none ∧
   preview "(uint i; i<28; ++j)" = none ∧
   preview "(uint i; j<28; ++i)" = none ∧
   preview "(uint i; i<28; i--)" = none := by decide +kernel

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

open WordVM.Reader (Text Tokens eat word lex identifier version)

/-! Literal sources are the only input to the parser. A loop is
accepted only if the counter proof applies and no explicit transfer
escapes its enclosing loop. Locals cannot shadow a storage binding. -/

structure Scope where
   floor : Nat
   results : Width.Targets
   loop : Bool := false
   wrap : Bool := false

def builtin (x : Text) :=
    x == word "require" || x == word "revert" || x == word "assert"

def declaration (ctx : Scope) (s : Locals) (ts : Tokens) :=
    match ts with
    | [40]::_ => tuple true ctx.wrap s ts
    | _ => do
        let (.put i v,vs,tail) ← localSlot s ctx.wrap ts | none
        return (commit i v,vs,tail)

def conditional (w : Bool) (s : Locals) (ts : Tokens) : Option (Expr × Tokens) := do
    let (b,t) ← required s w .bit (← eat [40] ts)
    return (b,← eat [41] t)

def countedBody (ctx : Scope) (head : Header) (body : Stmt) : Option Stmt := do
    guard (permitted ctx.floor head body)
    return countedFor head.index head.start head.stop body

theorem admitted {d : World} {ctx : Scope} (layout : ctx.floor = d.arity+d.fields.length)
    {h b c} (ok : countedBody ctx h b = some c) {fuel}
    (budget : h.stop-h.start ≤ fuel)
    (k out step empty : Proceed) (v : Input) (w : Store Word) :
    denote d c k out step v w =
      ordinary (denote d b) h.index h.stop empty fuel
        (denote d (clearCounter h.index) k out step)
        (record v h.index (Series.w h.start)) w := by
   simp only [countedBody,guard,layout,Option.bind_eq_bind,Option.pure_def] at ok
   split at ok
   next good => cases ok; exact loopGuard good budget k out step empty v w
   contradiction

mutual
def block (ctx : Scope) : Nat → Locals → Tokens → Option (Stmt × Tokens)
   | 0,_,_ | _,_,[] => none
   | _+1,_,[125]::ts => some (.nop,ts)
   | n+1,s,ts => do
      if let some (decl,vs,r) := declaration ctx s ts then
        let (more,rest) ← block ctx n vs r
        return (.chain decl more,rest)
      let (first,r) ← statement ctx n s ts
      let (more,rest) ← block ctx n s r
      return (.chain first more,rest)
def statement (ctx : Scope) : Nat → Locals → Tokens → Option (Stmt × Tokens)
   | 0,_,_ | _,_,[] => none
   | n+1,s,[123]::ts => block ctx n s ts
   | _+1,s,[40]::ts => do
      let (st,_,rest) ← tuple false ctx.wrap s ([40]::ts)
      return (st,rest)
   | n+1,s,x::xs => do
      if x == [59] then return (.nop,xs)
      if x == word "break" || x == word "continue" then
         guard ctx.loop
         return (if x == word "break" then .out else .again,← eat [59] xs)
      if x == word "for" then
         let h ← countHeader s xs
         let (body,tail) ← statement {ctx with loop := true} n h.s h.after
         return (← countedBody ctx h body,tail)
      if x == word "unchecked" then
         guard (!ctx.wrap)
         return ← block {ctx with wrap:=true} n s (← eat [123] xs)
      if x == word "return" then
         let (.give es,tail) ← Width.ending s ctx.wrap ctx.results xs | none
         return (.give es,tail)
      if x == word "if" then
         let (guard,tail) ← conditional ctx.wrap s xs
         let (yes,r) ← statement ctx n s tail
         if let some more := eat (word "else") r then
            let (no,t) ← statement ctx n s more
            return (.branch guard yes no,t)
         return (.branch guard yes .nop,r)
      if builtin x then
         guard ((named s x).isNone)
         if x == word "revert" then
           let [40]::[41]::[59]::t := xs | none
           return (.abort,t)
         let (b,r) ← conditional ctx.wrap s xs
         return (.require (x == word "assert") b,← eat [59] r)
      let (.put i v,tail) ← Width.write s ctx.wrap (x::xs) | none
      return (commit i v,tail)
end

def expose (i : Nat) (d : Packing.Decl) : Method := ⟨d.name,[],false,[],.give [.ref i]⟩

def exposures (i : Nat) : List Packing.Decl → List Method
   | [] => []
   | d::ds =>
      let rest := exposures (i+1) ds
      if d.publicGetter then expose i d::rest else rest

def method (fs : List Packing.Decl) (ts : Tokens) : Option (Method × Tokens) := do
    let (name,args,paid,after) ← headSignature ts
    guard (!builtin name)
    let vars ← Width.start [] (args ++ fs.map (fun f => Param.mk f.name f.ty))
    let (rets,tokens) ← if let some s := eat (word "returns") after then params s else some ([],after)
    let inner ← Width.start vars rets
    let ctx : Scope := { floor := args.length + fs.length, results := rets.map Param.ty }
    let (stmt,rest) ← block ctx (tokens.length+1) inner (← eat [123] tokens)
    return (⟨name,args.map Param.ty,paid,(List.range rets.length).map (vars.length + ·),stmt⟩,rest)

def functions (ctx : List Packing.Decl) : Nat → Tokens → Option (List Method)
   | _,[[125]] => some []
   | 0,_ => none
   | budget+1,ts => do
      let (f,rest) ← method ctx ts
      return f::(← functions ctx budget rest)

structure Plan where
    base : Nat
    state : List Packing.Decl
    methods : List Method

def parse (s : Bytes) : Option Plan := do
    let keyword::name::body ← version (← lex s) | none
    guard (keyword == word "contract" && identifier name)
    let (base,r) ← LedgerVM.Reader.base body
    guard (base < 2^256)
    let ts ← eat [123] r
    let (ds,rest) ← Packing.fields (ts.length+1) ts
    guard (decide (ds.map Packing.Decl.name).Nodup)
    let ms := exposures 0 ds ++ (← functions ds (rest.length+1) rest)
    guard (!ms.isEmpty)
    return ⟨base,ds,ms⟩

def read (s : Bytes) : Option Contract := do
   let u ← parse s
   return ⟨← allocate u.state (startAt u.base),u.methods⟩

theorem readWell {s c} (ok : read s = some c) :
    Clean c.fields ∧ (Packing.table c.fields).Nodup ∧
    ∃ unit, parse s = some unit ∧ c.fields.length = unit.state.length ∧
      c.fields.map (fun f => (f.key.1,f.part.ty)) =
      unit.state.map (fun d => (d.temporary,d.ty)) := by
   simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ok
   obtain ⟨u,parsed,fs,placed,same⟩ := ok
   cases same
   obtain ⟨count,good,types⟩ := allocation placed
   exact ⟨good,tableDistinct fs,u,parsed,count,types⟩

def semantics := (language read).read
def checked (select : Path.Selection) := generator (Path.strategy select) read
def basic := checked (Path.allWidths false)

theorem total : Guarantee basic := every _

def reads (s : String) := (read (WordVM.Reader.raw (word s))).isSome

theorem boundaries :
   reads "contract A { uint8 a; uint8 b; function g() public { (a,b)=(b,a); } }" ∧
   reads "contract A { function f(uint n) external pure returns(uint) { (uint m,,uint k)=(n,n*n,n+1); return m+k; } }" ∧
   reads "contract A { function f(uint n) public pure returns(uint z) { for(uint i; i<3; ++i) { if (i==n) break; z+=n; } } }" ∧
   reads "contract A { function f(uint x) external pure returns(uint) { require(x>0); return x; } }" ∧
   reads "contract A { function f(uint x) external pure { if (x==0) revert(); } }" ∧
   reads "contract A { function f() public { break; } }" = false ∧
   reads "contract A { function f() public { continue; } }" = false ∧
   reads "contract A { function f() public { for(uint i; i<3; ++i) { i=0; } } }" = false ∧
   reads "contract A { function f() public { for(uint i; i<3; ++i) { (i,)=(0,1); } } }" = false ∧
   reads "contract A { function f() public { uint x; (x,x)=(0,1,2); } }" = false ∧
   reads "contract A { function require(bool v) public {} function f() public { require(false); } }" = false := by
   decide +kernel

end Flow
end Language
end LedgerVM

end
