import VerifiedCompiler.Arithmetic.Validation

set_option Elab.async false

section

namespace LedgerVM
open SolarTV SolarTV.EVM.State EvmRules
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

open Compact WordVM Harvest

namespace Language
namespace Width
open WordVM FromSource

/-! Path-based arithmetic selection. Each instruction family may
    use canonical ABI facts, but only on the successful edge of the
    real ABI checks, including selector, length and value. -/

namespace Path
abbrev Continuation := Signal → Tree
abbrev Lower := TwoOp → Signal → Signal → Continuation → Tree

structure Rule where
   step : Lower
   valid : Input → Prop
   exactStep : ∀ a, valid a → ∀ op u v k j, Rel a k j →
     (step op u v k).eval a = applyVal j (op.run (u.eval a) (v.eval a))

def reference (kit : Kit) : Rule where
   step op x y k := FromSource.checked (kit.step op x y) k
   valid _ := True
   exactStep a _ op u v k j ok := by
     rw [afterCheck _ _ ok,kit.exactStep]

theorem standard (a : Input) (kit : Kit) (t : TwoOp) (x y : Signal) {k j} (ok : Rel a k j) :
   ((reference kit).step t x y k).eval a = applyVal j (t.run (x.eval a) (y.eval a)) :=
    (reference kit).exactStep a trivial t x y k j ok

structure Strategy where
   rules : List ScalarType → Rule
   justifies : ∀ (l : Layout) (w : Journal) (e : Env) (ts : List ScalarType), ts.length ≤ bottom →
     accepts (Tape.args e.input) 0 ts = true → (rules ts).valid (atEntry l w e)

def emitExpr (kit : Rule) (s : Symbols) : Expr → (Signal → Tree) → Tree
   | .ref k,done => done (s k)
   | .lit v,done => done (.literal v)
   | .unary f e,done => emitExpr kit s e fun v => done (compactOne v f)
   | .binary f l r,done => emitExpr kit s l fun x =>
       emitExpr kit s r fun y => kit.step f x y done
   | .test c y n,done => emitExpr kit s c fun x =>
       choose x (emitExpr kit s y done) (emitExpr kit s n done)

theorem emitExprLaw (kit : Rule) (a : Input) (safe : kit.valid a) (s : Symbols) (e : Expr) {k j}
    (ok : Rel a k j) :
    (emitExpr kit s e k).eval a = applyVal j (e.run (instantiate a s)) := by
   induction e generalizing k j with
   | ref => exact ok _
   | lit => exact ok _
   | unary f x ih =>
      rw [emitExpr,Expr.run,mapUse]
      apply ih; intro v
      rw [ok,oneSimple]
   | binary f x y ix iy =>
      rw [emitExpr,Expr.run,lift2,concat]
      apply ix;intro u;dsimp only
      rw [concat]
      apply iy;intro v
      exact kit.exactStep a safe f u v _ _ ok
   | test c y n ic iy ie =>
      rw [emitExpr,Expr.run,concat]
      apply ic; intro v; dsimp only
      rw [branch,iy ok,ie ok];split <;> rfl

def emitVector (kit : Rule) (s : Symbols) : List Expr → (Stack → Tree) → Tree
   | [],k => k []
   | e::es,k => emitExpr kit s e (fun v => emitVector kit s es (fun vs => k (v::vs)))

theorem emitVectorLaw (kit : Rule) (a : Input) (safe : kit.valid a) (s : Symbols) (es : List Expr)
   {k : Stack → Tree} {j : List Word → Observation}
   (ok : ∀ xs, (k xs).eval a = j (xs.map (Signal.eval a))) :
    (emitVector kit s es k).eval a = results j (columns (instantiate a s) es) := by
   induction es generalizing k j with
   | nil => exact ok []
   | cons e es ih =>
      rw [emitVector,columns,cons]
      apply emitExprLaw kit a safe
      intro x; dsimp only
      apply ih;intro xs;exact ok _

def give (kit : Rule) (l : Layout) (es : List Expr) : Handler := fun s p =>
    emitVector kit s es (fun vs => .halt (onExit l p (.give vs)))

theorem output (kit : Rule) (a : Input) (safe : kit.valid a) (l : Layout) (es : List Expr) :
    Respects a l (give kit l es) (fun s w => LedgerVM.Source.reply w (columns s es)) := by
   intro s p w chk
   have all (r : Reply) : encode l (LedgerVM.Source.reply w r) =
      results (fun xs => encode l (.normal (view a p) (flatten xs))) r := by
      cases r <;> simp only [LedgerVM.Source.reply,encode,List.map_inj_left.mpr chk,results]
   rw [give,all]
   apply emitVectorLaw kit a safe
   intro xs; exact packExit l p (.give xs) a
def emitBlock (kit : Rule) (l : Layout) (n : Nat) : Block → Handler → Handler
  | .skip,k => k
  | .give es,_ => give kit l es
  | .seq x y,k => emitBlock kit l n x (emitBlock kit l n y k)
  | .put i e,k => fun s p =>
      emitExpr kit s e fun v =>
      match LedgerVM.Source.locate l n i with
      | none => k (record s i v) p
      | some key => .ask frozen fault (k (record s i v) (put p key v))
  | .check e,k => fun s p =>
      emitExpr kit s e fun b => choose b (k s p) (.halt (.panic (.literal 1)))
  | .branch c t f,k => fun s p =>
      emitExpr kit s c fun b => choose b (emitBlock kit l n t k s p) (emitBlock kit l n f k s p)

theorem emitLaw (kit : Rule) (a : Input) (safe : kit.valid a) (l : Layout) (n : Nat) (ro : Bool)
    (stat : frozen.eval a = if ro then 1 else 0)
    (body : Block) {k j} (ok : Respects a l k j) :
    Respects a l (emitBlock kit l n body k) (body.run ⟨l,n,ro⟩ j) := by
   induction body generalizing k j with
   | skip => exact ok
   | give es => exact output kit a safe l es
   | seq x y ix iy => exact ix (iy ok)
   | check e =>
      intro s p w agree
      rw [emitBlock,Block.run,Symbolic.takeValue]
      apply emitExprLaw kit a safe
      intro v;dsimp only
      rw [branch,ok s p w agree]
      split <;> rfl
   | branch c t f it ie =>
      intro s p w agree
      rw [emitBlock,Block.run,Symbolic.takeValue]
      apply emitExprLaw kit a safe
      intro v;dsimp only
      rw [branch,it ok s p w agree,ie ok s p w agree]
      split <;> rfl
   | put i e =>
      intro s p w agree
      rw [emitBlock,Block.run,Symbolic.takeValue]
      apply emitExprLaw kit a safe
      intro v; simp only [LedgerVM.Source.assign]
      cases loc : LedgerVM.Source.locate l n i with
      | none => simp only [ok _ _ _ agree,insert]
      | some key =>
         have new : ∀ i ∈ l, view a (put p key v) i = put w key (v.eval a) i := by
            rw [saving];intro u h;unfold put;split
            · rfl
            exact agree _ h
         simp only [Tree.eval,stat,ok _ _ _ new,insert]
         cases ro <;> rfl

def entry (kit : Rule) (l : Layout) (p : Method) :=
    emitBlock kit l p.args.length p.body (give kit l (p.returns.map Expr.ref))
        (Symbolic.seed l p.args.length) (LedgerVM.initial l)

theorem executed {l : Layout} (ok : l.Valid) (kit : Rule) (p : Method)
    (fit : p.args.length ≤ bottom) (w : Journal) (e : Env)
    (safe : kit.valid (atEntry l w e)) :
    (entry kit l p).eval (atEntry l w e) =
      encode l (p.action l e.isStatic (Tape.args e.input) (field w e.address)) := by
   rw [entry,emitLaw kit _ safe _ _ _ (frameMode l w e) p.body (output kit _ safe _ _)
         _ _ (field w e.address) (fun _ h => first ok h _ _),Symbolic.seeded ok p.args.length fit]
   rfl

end Path
end Width
end Language
end LedgerVM

end
