import Certify.Translation.CutProof
import Certify.Loop.Leaves

/-!
# Invariant proposals for a measured loop

A solver may choose the conjuncts and the decreasing word. It cannot
choose the entry state, back edges, target, exit behavior, coverage
obligations or predicate that will be published. Regenerate the entire
sequent list from the actual leaves, even for a supplied proposal.

Only the producer runs a tool named on its command line. Reopening a
proof reads the suggestions as data and needs no solver. The query and
solver hashes document discovery. They do not attest to the solver.
-/

namespace Certify.Translation.Advice
open Lean SolidCore.Refinement.Universal Verify.LoopSource.Equiv
open Certify.Loop

structure Tool where
  driver : String
  solver : String

structure Answer where
  query : String
  proposer : String
  solver : String
  engine : String
  invariant : InferJson.InvariantJ
  deriving FromJson, ToJson

structure Suggested where
  selector : Nat
  answer : Answer
  deriving FromJson, ToJson

structure Problem where
  key : Subject.Key
  cut : Cut
  goal : Obl.Goal
  source : Option Cyclic.Induction

/-- Neither inference nor a failed inference changes the computation of
the source tree. The source induction, if needed, is separate. -/
def problem (i : Input) (c : SolidCore.Solidity.TypeCheck.CheckedContract)
    (k : Subject.Key) : Except String Problem := do
  let (name, cut) ← Cyclic.loweredCut i c k
  match Obl.erasedGoal i.path.first cut (.ok c) k.1 k.2 Cyclic.sourceBudget with
  | .ok g => return ⟨k, cut, g, none⟩
  | .error why =>
    let (g, proof) ← (Cyclic.whileGoal i.path.first cut c k Cyclic.sourceBudget).mapError
      fun e => s!"{name}: inference requires an exit tree: {why}; {e}"
    return ⟨k, cut, g, some proof⟩

/-- This is the local query for one selector. It has no source-facts
loop ordinal; identify it by its contents, not an invented index. -/
def Problem.query (p : Problem) : Except String String := do
  let leaves ← Leaves.body none 0 p.key.1 p.key.2 p.cut.nhw p.cut.cases
    p.goal.le p.goal.li p.goal.T (if p.source.isSome then "while" else "erasure")
  return ((toJson leaves).setObjVal! "loop" .null).compress

def Answer.check (a : Answer) (text : String) : Except String Unit := do
  unless a.query == Sha256.hexDigest text.toUTF8 do throw "invariant for a different loop query"
  for id in [a.solver, a.proposer] do
    unless id.length == 64 && id.toList.all (fun c =>
        c.isDigit || ('a' ≤ c && c ≤ 'f')) do throw "invalid inference tool digest"
  unless a.engine == "spacer" || a.engine == "interval" do throw "unknown invariant engine"
  if a.invariant.conjuncts.size > 256 then throw "too many invariant conjuncts"

def Problem.apply (p : Problem) (a : Answer) : Except String Cyclic.Pending := do
  a.check (← p.query)
  let (I, μ) ← a.invariant.toInv
  let g := p.goal
  let some qs := Inv.allSeqs p.key.2 p.cut.cases g.T g.le g.li I μ
    | throw "unsupported loop obligations"
  let uniq := qs.eraseDups
  let plan : Obl.Plan := ⟨g.le, g.li, g.T, I, μ, uniq, qs.map uniq.idxOf, p.key.2, g.b, g.Te⟩
  return ⟨p.key, p.cut, .summary plan p.source⟩

def collect (i : Input) (tool : Tool) : IO (List Suggested) := do
  let (s, c) ← IO.ofExcept (Cyclic.start i)
  let mut answers := #[]
  for k in s.abi do
    unless s.lowering k do
      let text ← IO.ofExcept (do (← problem i c k).query)
      let result ← IO.Process.output { cmd := tool.driver, args := #["infer-loop", tool.solver] } text
      unless result.exitCode == 0 do
        throw (IO.userError s!"inference for selector {k.1}: {result.stderr.trimAscii}")
      let answer : Answer ← IO.ofExcept (do fromJson? (← Schema.parseDocument result.stdout))
      IO.ofExcept (answer.check text)
      answers := answers.push (Suggested.mk k.1 answer)
  if answers.isEmpty then throw (IO.userError "no loop requires inference")
  return answers.toList

def prepare (i : Input) (answers : List Suggested) : Except String Cyclic.Work := do
  let (s, c) ← Cyclic.start i
  let keys := s.abi.filter (!s.lowering ·)
  unless !keys.isEmpty && answers.map (·.selector) == keys.map (·.1) do
    throw "expected one invariant per loop selector in interface order"
  Cyclic.prepareWith s fun k => do
    let some x := answers.find? (·.selector == k.1) | throw "missing invariant"
    (← problem i c k).apply x.answer

/-- A replay may not credit an invariant or measure that does not occur
in its proofs. Bind the actual cut-point declarations, in addition to
the input list. The proof must establish these values are adequate. -/
def expected (root : Name) (w : Cyclic.Work) : List (Name × Expr) :=
  w.pending.flatMap fun j =>
    match j.recipe with
    | .paired _ => []
    | .summary plan _ =>
      let ns := Cyclic.entryName root (w.subject.abi.reverse.idxOf j.key)
      [(ns ++ `I, toExpr plan.I), (ns ++ `μ, toExpr plan.μ)]

def check (witnesses : List (Name × Expr)) (find : Name → Option ConstantInfo) :
    Except String Unit := do
  for (n, x) in witnesses do
    let some (.defnInfo d) := find n | throw s!"missing invariant declaration: {n}"
    unless d.name == n && d.levelParams.isEmpty && d.value.equal x do
      throw s!"mismatched invariant declaration: {n}"

end Certify.Translation.Advice
