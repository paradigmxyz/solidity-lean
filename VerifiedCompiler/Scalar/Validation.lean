import VerifiedCompiler.Scalar.Signs

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language

/-! If the fourth selector byte is nonzero, a match implies four
    bytes were present. The input length check is redundant only there
    and only on a selector with no argument bytes. -/
open FromSource (rejectCall)

def compactRoute (l : Layout) (paid : Bool) (d : Entry) : Tree :=
  if paid && !d.payable then rejectCall else
    let step := gates (Symbolic.method l d.decl) 0 d.types
    if d.decl.inputs == 0 && Select.low d.tag.key != 0 then step
    else .ask (.binary .lt width (.literal (Series.w d.decl.lower.handler.minBytes))) rejectCall step

def compactTable (l : Layout) (paid : Bool) : List Entry → Tree
 | [] => rejectCall
 | d::ds =>
     .ask (.binary .eq (.literal d.tag.key) headKey)
        (compactRoute l paid d) (compactTable l paid ds)

def compactDispatch (l : Layout) (ds : List Entry) : Tree :=
   .ask coin (if ds.any Entry.payable then compactTable l true ds else rejectCall)
     (compactTable l false ds)

theorem shortcut (l : Layout) (paid : Bool) (d : Entry) (w : Journal)
    (e : Env) (bound : e.input.length < 2^256) (hit : d.tag.key = Gate.selector e.input) :
    (compactRoute l paid d).eval (atEntry l w e) = (route l paid d).eval (atEntry l w e) := by
   simp only [compactRoute,route]
   split
   · rfl
   split
   next prune =>
     simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at prune
     have long : ¬ e.input.length < 4+32*d.decl.inputs := by
        simp only [prune.1,Nat.mul_zero,Nat.add_zero]
        intro short
        exact prune.2 (show Select.low d.tag.key = 0 from hit.symm ▸ Select.padded e.input short)
     rw [Tree.eval,Symbolic.sizeKey _ _ _ _ bound (by rw [prune.1];omega),
        flagWord,ite_eq_right long,ite_eq_left rfl]
   rfl

theorem compactWalk (l : Layout) (paid : Bool) (ds : List Entry) (w : Journal)
    (e : Env) (bound : e.input.length < 2^256) :
    (compactTable l paid ds).eval (atEntry l w e) = (table l paid ds).eval (atEntry l w e) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
     have head : (Signal.binary .eq (.literal d.tag.key) headKey).eval (atEntry l w e) =
         flagWord (d.tag.key = Gate.selector e.input) := eqTest _ (Gate.selector e.input)
     rw [compactTable,table,Tree.eval,Tree.eval,head,ih]
     by_cases found : d.tag.key = Gate.selector e.input
     · rw [shortcut _ _ _ _ _ bound found]
     simp only [flagWord,ite_eq_right found,ite_true]

theorem compactLaw (l : Layout) (ds : List Entry) (w : Journal)
    (e : Env) (bound : e.input.length < 2^256) :
    (compactDispatch l ds).eval (atEntry l w e) = (program l ds).eval (atEntry l w e) := by
   simp only [compactDispatch,program,Tree.eval,compactWalk _ _ _ _ _ bound]
   split
   · rfl
   split
   · exact compactWalk _ _ _ _ _ bound
   rfl

/-- Collapse range checks that are tautological for a full 32 bytes,
    and strip double Boolean casts in branch position only. -/
def tighten : Signal → Signal
 | .unary .isZero (.binary .mod x (.literal m)) =>
    if m = 1 then .literal 1 else .unary .isZero (.binary .mod x (.literal m))
 | .unary .isZero (.unary .isZero x) => x
 | t => t

theorem residue (x : Word) : Evm.mod x 1 = 0 := by
   change x % (1:Word) = _
   apply BitVec.eq_of_toNat_eq
   rw [BitVec.toNat_umod]
   exact Nat.mod_one _

theorem zeroTwice (x : Word) : Evm.iszero (Evm.iszero x) = 0 ↔ x = 0 := by
   by_cases eq : x = 0
   · subst x; exact iff_of_true rfl rfl
   rw [zeroTest,zeroTest,flagWord,flagWord,ite_eq_right eq,ite_eq_left rfl]
   exact iff_of_false (by decide) eq

theorem soundTest (a : Input) (t : Signal) :
    (tighten t).eval a = 0 ↔ t.eval a = 0 := by
   unfold tighten
   split
   next x m =>
     split
     next eq =>
       subst m
       change (1:Word) = 0 ↔ Evm.iszero (Evm.mod (x.eval a) 1) = 0
       rw [residue]
       rfl
     rfl
   next x => exact (zeroTwice _).symm
   rfl

def contractTests : Tree → Tree
  | .halt x => .halt x
  | .ask t l r => .ask (tighten t) (contractTests l) (contractTests r)

theorem reduced (a : Input) (t : Tree) :
    (contractTests t).eval a = t.eval a := by
   induction t with
   | halt => rfl
   | ask c l r i j => simp only [contractTests,Tree.eval,i,j,soundTest]

/-- A source-only circuit with no dependence on which native
    proposal the driver might receive. -/
def plan (p : File) := contractTests (compactDispatch p.layout p.entries)

def fast (read : Bytes → Option File) : Circuit (language read) where
  tree := plan
  admissible p := eligible p.layout p.entries
  proof p ok := by
    refine ⟨interface ok,?_⟩
    intro e w size
    simp only [plan,reduced]
    exact (compactLaw _ _ w e size).trans (programLaw ok e w size)

theorem dispatchCorrect (read : Bytes → Option File) : Guarantee (fast read) := every _

structure Rewrite where
   transform : Tree → Tree
   law : ∀ a t, (transform t).eval a = t.eval a

def Rewrite.thenDo (first second : Rewrite) : Rewrite where
   transform t := second.transform (first.transform t)
   law a t := by rw [second.law,first.law]

def identities : Rewrite := ⟨id,fun _ _ => rfl⟩
def shorten : Rewrite := ⟨contractTests,reduced⟩
def canonicalize : Rewrite where
   transform t := spread (simplify t)
   law a t := by rw [distributed,simplify,Marks.preserved,Polish.same]
def applyHints (hs : List Shape) : Rewrite where
   transform t := reducePaths hs t []
   law a t := pathLaw a _ _ (g:=[]) (by intro h m;contradiction)

def preprocess (hs : List Shape) :=
   (canonicalize.thenDo shorten).thenDo (applyHints hs)

theorem transformed {l code n z x b c} (k : Fees c)
    (valid : Layout.Valid l) (proof : scanBytes n l code = some z)
    (room : z.bound.Fits b) (congruent : ∀ a, Tree.eval a x = z.tree.eval a)
    (src : Env → Store Word → Behavior)
    (read : ∀ (e : Env) w, e.input.length < 2^256 →
       x.eval (atEntry l w e) = encode l (src e (field w e.address))) :
    Models l b code c src := by
  intro w e fuel gas has args
  obtain ⟨len,n0,g0⟩ := args
  obtain ⟨r,h,view,saved,cost⟩ := runsBytes k valid proof w e fuel gas
       (Nat.le_trans room.2 n0) (Nat.le_trans room.1 g0)
  refine ⟨settled w r,?_,settles has ⟨?_,saved,cost.grow room⟩⟩
  · rw [Persistent.invoke,has.1,SolarTV.EVM.State.execute,h]
    rfl
  rw [←read _ _ len,congruent]
  exact view

theorem verifiedOutput {α} {f : Front α} (h : Circuit f) {m : Image} {slots n x y}
   (parsed : sourceTree h m.source slots = some x)
   (followed : nativeTree m slots n = some y)
   (same : ∀ a, Tree.eval a x = y.eval a) :
   Preserves f.read m := by
  simp only [sourceTree,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at parsed
  obtain ⟨p,src,_,ready,_,layout,tree⟩ := parsed
  have good : h.admissible p = true := by split at ready <;> first | assumption | contradiction
  have form : (f.semantics p).layout = slots := by split at layout <;> first | assumption | contradiction
  cases tree
  subst slots
  obtain ⟨protocol,correct⟩ := h.proof p good
  have front : f.read m.source = some (f.semantics p) := by rw [Front.read,src];rfl
  simp only [nativeTree,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at followed
  obtain ⟨_,init,z,path,_,cost,ty⟩ := followed
  cases ty
  have opening : priceSafe m = true := by split at init <;> first | assumption | contradiction
  have enough : z.bound.Fits m.reserve := by
     split at cost
     next budget => exact budget
     contradiction
  simp only [priceSafe,Bool.and_eq_true,decide_eq_true_eq] at opening
  exact assembled front protocol opening.1 opening.2 (fun c k =>
     transformed k protocol.1 path enough same _ correct)

theorem joined {α} {f : Front α} (h : Circuit f) (lhs rhs : Rewrite)
    {m : Image} {slots n j x y}
    (parsed : sourceTree h m.source slots = some x)
    (followed : nativeTree m slots n = some y)
    (same : agrees j (lhs.transform x) (rhs.transform y) = true) :
    Preserves f.read m := by
   refine verifiedOutput h parsed followed (fun a => ?_)
   simpa only [lhs.law,rhs.law] using compared same a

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

/-! Split a branch on a proved one-bit domain, even if the optimized
    circuit encoded a mux with multiplication rather than a jump.
    Neither 0 nor 1 is inferred from the parameter declaration alone. -/
def assumeBit (x : Signal) (v : Word) : Tree → Tree
 | .halt .refuse => .halt .refuse
 | .halt (.give xs) => .halt (.give (xs.map (Facts.reduce [(x,v)])))
 | .halt (.panic y) => .halt (.panic (Facts.reduce [(x,v)] y))
 | .ask y l r => .ask (Facts.reduce [(x,v)] y) (assumeBit x v l) (assumeBit x v r)

theorem assumed (a : Input) (x : Signal) (v : Word) (t : Tree)
    (ok : x.eval a = v) : (assumeBit x v t).eval a = t.eval a := by
   have u : Trust a [(x,v)] := by
     intro p mem
     rw [List.mem_singleton] at mem
     subst p
     exact ok
   induction t with
   | halt ex =>
      cases ex <;> simp only [assumeBit,Tree.eval,Harvest.Exit.outcome,List.map_map,
          Function.comp_def,Facts.safe u]
   | ask c l r a b => simp only [assumeBit,Tree.eval,a,b,Facts.safe u]

def bothCases (x : Signal) (yes : Tree) :=
   Tree.ask x (assumeBit x 1 yes) (assumeBit x 0 yes)

theorem bitBranches (a : Input) (x : Signal) (yes : Tree)
    (ok : (x.eval a).toNat < 2) : (bothCases x yes).eval a = yes.eval a := by
   rw [bothCases,Tree.eval]
   split
   next eq => exact assumed _ _ _ _ eq
   next no =>
      have : (x.eval a).toNat ≠ 0 := fun h => no (BitVec.eq_of_toNat_eq h)
      exact assumed _ _ _ _ (BitVec.eq_of_toNat_eq (by change (x.eval a).toNat = 1;omega))

def separate : Signal → Tree → Tree → Tree
  | .binary .lt x (.literal n),yes,no =>
     .ask (.binary .lt x (.literal n)) (if n = 2 then bothCases x yes else yes) no
  | t,yes,no => .ask t yes no

theorem separation (a : Input) (t : Signal) (l r : Tree) :
    (separate t l r).eval a = (Tree.ask t l r).eval a := by
   unfold separate
   split
   next x n =>
     rw [Tree.eval,Tree.eval]
     split
     · rfl
     next nonzero =>
        split
        next eq =>
           subst n
           change Evm.lt (x.eval a) 2 ≠ 0 at nonzero
           rw [ltTest,flagWord] at nonzero
           split at nonzero
           next pos => exact bitBranches _ _ _ pos
           contradiction
        rfl
   rfl

def refineBooleans : Tree → Tree
   | .halt x => .halt x
   | .ask t p q => separate t (refineBooleans p) (refineBooleans q)

def concreteBits : Rewrite where
   transform := refineBooleans
   law a t := by
      induction t <;> simp_all only [refineBooleans,separation,Tree.eval]

def compatible (hints : List Shape) (j : Nat) (src tgt : Tree) :=
   let wire := (preprocess hints).transform tgt
   agrees j src wire || agrees j src (refineBooleans wire)

theorem bothWays {α} {f : Front α} (h : Circuit f) (hints : List Shape)
    {m : Image} {slots n j x y}
    (parsed : sourceTree h m.source slots = some x)
    (followed : nativeTree m slots n = some y)
    (same : compatible hints j x y = true) :
    Preserves f.read m := by
   rcases (Bool.or_eq_true _ _).mp same with normal|bits
   · exact joined h identities (preprocess hints) parsed followed normal
   exact joined h identities ((preprocess hints).thenDo concreteBits) parsed followed bits

def assess (read : Bytes → Option File) (m : Image) (n j : Nat) :=
   match read m.source with
   | none => false
   | some p =>
     eligible p.layout p.entries &&
       match nativeTree m p.layout n with
        | none => false
        | some y => compatible (guesses p) j (plan p) y

theorem correctOffer {read m n j} (ok : assess read m n j = true) :
    Preserves (language read).read m := by
   unfold assess at ok
   split at ok
   · contradiction
   next p parse =>
     obtain ⟨allow,rest⟩ := (Bool.and_eq_true _ _).mp ok
     have front : sourceTree (fast read) m.source p.layout = some (plan p) := by
        simp [sourceTree,fast,language,describe,guard,parse,allow]
     split at rest
     · contradiction
     next y checked => exact bothWays _ _ front checked rest

theorem bridge {read : Bytes → Option File} {m : Image} {slots n j hints a b}
    (parse : sourceTree (fast read) m.source slots = some a)
    (trace : nativeTree m slots n = some b)
    (same : compatible hints j a b = true) :
    Preserves (language read).read m :=
  bothWays (fast read) hints parse trace same

/-- A request has a literal source and an untrusted choice of complete
    init, runtime and bounds. A success is about that image, never about
    an existentially chosen fallback. -/
def verifyProposal (read : Bytes → Option File) (src : Bytes)
    (offer : Harvest.Driver.Proposal) (n j : Nat) :=
   if assess read (offer.claim src) n j then some (offer.claim src)
   else none

theorem sealed {read src offer n j m} (h : verifyProposal read src offer n j = some m) :
   m = offer.claim src ∧ m.source = src ∧ Preserves (language read).read m := by
   unfold verifyProposal at h
   split at h
   next accepted =>
      cases h
      exact ⟨rfl,rfl,correctOffer accepted⟩
   contradiction

open Harvest.Driver (Proposal)
def release (read : Bytes → Option File) (s : Bytes) (n j : Nat) (offers : List Proposal) :=
   match offers.find? (fun b => assess read (b.claim s) n j) with
   | some b => some (b.claim s)
   | none => baseline (fast read) s

def Product (read : Bytes → Option File) : Prop :=
   ∀ s n j offers,
    let deliver := release read s n j offers
    (deliver.isSome ↔ Domain (fast read) s ∨
        ∃ b ∈ offers, assess read (b.claim s) n j = true) ∧
    (∀ m, deliver = some m → m.source = s ∧ Preserves (language read).read m) ∧
    ((∀ b ∈ offers, assess read (b.claim s) n j = false) →
        deliver = baseline (fast read) s) ∧
    (∀ b tail, offers = b::tail → assess read (b.claim s) n j = true →
        deliver = some (b.claim s))

theorem fallbackSafe (read) : Product read := by
   intro s n j offers
   dsimp only
   refine ⟨?_,?_,?_,?_⟩
   · rw [release]
     cases picked : offers.find? (fun b => assess read (b.claim s) n j) with
     | some b =>
       have choose := List.find?_some picked
       exact iff_of_true rfl (Or.inr ⟨b,List.mem_of_find?_eq_some picked,choose⟩)
     | none =>
       constructor
       · intro hit
         obtain ⟨m,good⟩ := Option.isSome_iff_exists.mp hit
         exact Or.inl (issued _ good).1
       rintro (dom|⟨b,mem,yes⟩)
       · exact Option.isSome_iff_exists.mpr (total _ dom)
       have no := List.find?_eq_none.mp picked b mem
       simp [yes] at no
   · intro m supplied
     unfold release at supplied
     split at supplied
     next b hit =>
       cases supplied
       have choose := List.find?_some hit
       exact ⟨rfl,correctOffer (n:=n) (j:=j) choose⟩
     exact (issued _ supplied).2
   · intro miss
     have empty : offers.find? (fun b => assess read (b.claim s) n j) = none := by
       apply List.find?_eq_none.mpr
       intro b mem
       simp only [miss b mem,Bool.false_eq_true,not_false_eq_true]
     rw [release,empty]
   rintro b tail rfl found
   simp [release,List.find?,found]

end Language
end LedgerVM

end
