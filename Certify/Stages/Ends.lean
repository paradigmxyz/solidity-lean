import Lean
import Certify.Stages.Run

/-! # `certify_stage_ends`: the final EVM IR's fixed fuel on the cut-point route

The cut-point stages relate every end of one program to an agreeing end of the next whatever the
number of loop iterations, which is all the composition needs; the published statement also needs
the final EVM IR to end within a fixed number of blocks on every call (its gas bound is the
assembly checker's at that fuel). That holds when every loop runs a number of iterations the code
fixes (the copy loop of a static array's encoding, say): `loopBound` finds an iteration bound from
the first lowered MIR, `fuelOf` turns it into a block bound of the final EVM IR, and the end proof
checks the bound by symbolic execution of the final EVM IR itself (`certify_stage`). The bound is
untrusted: a wrong one leaves the proof's goal open.

`certify_stage_ends G in N` adds `<last>_ends : (EVM.Program.run o <last> call n).isSome = true`
(solar's tools/certify/certify.py `write_fixed_fuel`, `loop_bound` and `loop_visits`). It refuses,
with the reason as its record, a program with a recursive function (its calls nest as deep as its
arguments say) and a loop whose iterations the code does not fix. -/

namespace Certify.Stages

open Lean Elab Command
open SolarTV.MIR.Lowered

/-- Loops that run longer are refused: the end proof evaluates every iteration of the final EVM IR,
and the stages import it. -/
def visitCap : Nat := 64
def stepCap : Nat := 200000
def wordMask : Nat := 2 ^ 256 - 1

/-- The words the walk knows, by value number. -/
abbrev Known := Std.HashMap Nat Nat

/-- An operand's word when it is known: a constant, or a value the walk evaluated. -/
def operandWord (env : Known) : Operand → Option Nat
  | .const w => some (w.toNat &&& wordMask)
  | .value n => env[n]?

/-- The pure word operations the walk evaluates on known operands, by arity. -/
def pureOp : SolarTV.EVM.Op → List Nat → Option Nat
  | .add, [a, b] => some ((a + b) &&& wordMask)
  | .sub, [a, b] => some ((a + 2 ^ 256 - b) % 2 ^ 256)
  | .mul, [a, b] => some ((a * b) &&& wordMask)
  | .div, [a, b] => some (if b == 0 then 0 else a / b)
  | .mod, [a, b] => some (if b == 0 then 0 else a % b)
  | .lt, [a, b] => some (if a < b then 1 else 0)
  | .gt, [a, b] => some (if a > b then 1 else 0)
  | .eq, [a, b] => some (if a == b then 1 else 0)
  | .and, [a, b] => some (a &&& b)
  | .or, [a, b] => some (a ||| b)
  | .xor, [a, b] => some (a ^^^ b)
  | .shl, [a, b] => some (if a < 256 then (b <<< a) &&& wordMask else 0)
  | .shr, [a, b] => some (if a < 256 then b >>> a else 0)
  | .iszero, [a] => some (if a == 0 then 1 else 0)
  | .not, [a] => some (a ^^^ wordMask)
  | _, _ => none

/-- The values an instruction defines. -/
def instDefs : Inst → List Nat
  | .pure d .. | .ne d .. | .word d .. | .low d .. | .select d .. | .heapFloor d .. | .alloc d .. => [d]
  | .effect (some d) .. => [d]
  | .effect none .. | .assume .. => []
  | .call dst _ _ extras _ => dst.toList ++ extras.filterMap id

/-- One MIR instruction on the known words: a pure word operation on known operands binds its
result, every other definition forgets its destination. -/
def stepInst (env : Known) (inst : Inst) : Known :=
  let forget := (instDefs inst).foldl (fun e d => e.erase d) env
  match inst with
  | .pure d op args =>
    match args.mapM (operandWord env) with
    | some ws => match pureOp op ws with
      | some v => env.insert d v
      | none => forget
    | none => forget
  | .ne d a b =>
    match operandWord env a, operandWord env b with
    | some x, some y => env.insert d (if x != y then 1 else 0)
    | _, _ => forget
  | .word d a =>
    match operandWord env a with
    | some v => env.insert d v
    | none => forget
  | _ => forget

/-- A terminator's successors, in order. -/
def termSucc : Terminator → List Nat
  | .jump t => [t]
  | .branch _ y n => [y, n]
  | .switch _ d cs => d :: cs.map (·.2)
  | _ => []

/-- The control flow graph of a function: each block's successors among its blocks. -/
def funcSucc (f : Function) : Array (List Nat) :=
  f.blocks.toArray.map fun b => (termSucc b.term).filter (· < f.blocks.length)

/-- The depth-first walk of `loopHeads`: colours (0 unseen, 1 open, 2 closed) and back-edge targets. -/
partial def headsDfs (succ : Array (List Nat)) (n : Nat) (st : Array Nat × List Nat) : Array Nat × List Nat :=
  let (color, heads) := st
  let color := color.set! n 1
  let (color, heads) := (succ[n]!).foldl (fun (c, h) m =>
    if c[m]! == 1 then (c, if h.contains m then h else m :: h)
    else if c[m]! == 0 then headsDfs succ m (c, h) else (c, h)) (color, heads)
  (color.set! n 2, heads)

/-- The loop headers of a function: targets of back edges of a depth-first walk from block 0. -/
def loopHeads (succ : Array (List Nat)) : List Nat :=
  if succ.isEmpty then [] else (headsDfs succ 0 (Array.replicate succ.size 0, [])).2

/-- Whether a path of the control flow graph leads from a block of `work` to a block of `targets`. -/
partial def reachesGo (succ : Array (List Nat)) (targets : List Nat) : List Nat → Std.HashSet Nat → Bool
  | [], _ => false
  | n :: work, seen =>
    if targets.contains n then true
    else if seen.contains n then reachesGo succ targets work seen
    else reachesGo succ targets (succ[n]! ++ work) (seen.insert n)

def reaches (succ : Array (List Nat)) (start : Nat) (targets : List Nat) : Bool :=
  reachesGo succ targets [start] {}

/-- The blocks on a cycle of the control flow graph. -/
def cyclicBlocks (succ : Array (List Nat)) : List Nat :=
  (List.range succ.size).filter fun b => (succ[b]!).any fun s => reaches succ s [b]

instance : Inhabited Block := ⟨⟨[], [], .stop⟩⟩

/-- Whether every run from the blocks of `work` ends in a revert: every block reached that has no
successor ends with `.revert` or `.invalid` (a checked operation's panic, a failed require). -/
partial def revertsGo (f : Function) (succ : Array (List Nat)) : List Nat → Std.HashSet Nat → Bool
  | [], _ => true
  | n :: work, seen =>
    if seen.contains n then revertsGo f succ work seen
    else
      let nxt := succ[n]!
      let ok := !nxt.isEmpty || match (f.blocks[n]!).term with
        | .revert .. | .invalid => true
        | _ => false
      if ok then revertsGo f succ (nxt ++ work) (seen.insert n) else false

def revertsOnly (f : Function) (succ : Array (List Nat)) (start : Nat) : Bool :=
  revertsGo f succ [start] {}

/-- The most loop-header visits one run of the function makes, from its entry with unknown
parameters: a walk that evaluates the words its branches read, follows both ways of a branch it
cannot decide outside every cycle, and inside a cycle only when at most one way can come back to a
cycle and every other way ends in a revert, so each iteration that goes on runs as the words the
code fixes say; any other branch inside a cycle it cannot decide is refused. -/
partial def loopVisits (name : String) (f : Function) : Except String Nat := do
  if f.blocks.isEmpty then return 0
  let succ := funcSucc f
  let heads := loopHeads succ
  if heads.isEmpty then return 0
  let cyclic := cyclicBlocks succ
  -- (block, predecessor, known words, visits, path length)
  let mut work : List (Nat × Option Nat × Known × Nat × Nat) := [(0, none, {}, 0, 0)]
  let mut steps := 0
  let mut best := 0
  repeat
    match work with
    | [] => break
    | (b0, pred0, env0, visits0, length0) :: rest =>
      work := rest
      let mut b := b0
      let mut pred := pred0
      let mut env := env0
      let mut visits := visits0
      let mut length := length0
      repeat
        steps := steps + 1
        length := length + 1
        if steps > stepCap || length > stepCap then
          throw s!"@{name}: the loop walk exceeds {stepCap} steps"
        let blk := f.blocks[b]!
        let fresh := blk.phis.map fun (dst, inc) =>
          (dst, match inc.find? (some ·.1 == pred) with
            | some (_, op) => operandWord env op
            | none => none)
        env := fresh.foldl (fun e (d, v) => match v with | some v => e.insert d v | none => e.erase d) env
        if heads.contains b then
          visits := visits + 1
          if visits > visitCap then
            throw s!"@{name}: a loop through bb{b} runs more than {visitCap} iterations, or a number the code does not fix"
        env := blk.insts.foldl stepInst env
        let nxt := succ[b]!
        if nxt.isEmpty then
          best := max best visits
          break
        let mut next : Option Nat := none
        match blk.term with
        | .jump _ => next := some nxt[0]!
        | .branch c y n =>
          if let some v := operandWord env c then next := some (if v != 0 then y else n)
        | _ => pure ()
        if let some t := next then
          pred := some b
          b := t
          continue
        if cyclic.contains b then
          let back := (nxt.filter fun s => reaches succ s cyclic).length
          unless back ≤ 1 && nxt.all (fun s => reaches succ s cyclic || revertsOnly f succ s) do
            throw s!"@{name}: bb{b} branches on a word the code does not fix, inside a loop"
        -- Python's stack: the successors pushed in order, the last popped first.
        work := (nxt.reverse.map fun s => (s, some b, env, visits, length)) ++ work
        break
  return best

/-- The internal call sites of a lowered MIR module (`.call` instructions). -/
def mirCallSites (m : SolarTV.MIR.Lowered.Module) : Nat :=
  m.functions.foldl (fun n f => f.blocks.foldl (fun n b =>
    n + (b.insts.filter fun | .call .. => true | _ => false).length) n) 0

/-- The callees of a function: its calls' and tail calls'. -/
def callees (f : Function) : List Nat :=
  f.blocks.flatMap fun b =>
    b.insts.filterMap (fun | .call _ g .. => some g | _ => none) ++
      (match b.term with | .tailCall g _ => [g] | _ => [])

/-- The functions that can reach themselves through calls. -/
def recursiveFns (m : SolarTV.MIR.Lowered.Module) : List Nat := Id.run do
  let edges := m.functions.toArray.map callees
  let mut out := []
  for f in [0:edges.size] do
    let mut seen : Std.HashSet Nat := {}
    let mut work := edges[f]!
    let mut fuel := edges.size * edges.size + 1
    while fuel > 0 do
      fuel := fuel - 1
      match work with
      | [] => break
      | g :: rest =>
        work := rest
        if seen.contains g || g ≥ edges.size then continue
        seen := seen.insert g
        work := edges[g]! ++ work
    if seen.contains f then out := out ++ [f]
  return out

/-- A bound on the loop iterations of one run of the first lowered MIR: the most header visits of
each function, summed, times one more than the internal call sites (a callee's loops run again on
every call). -/
def loopBound (m : SolarTV.MIR.Lowered.Module) : Except String Nat := do
  let mut total := 0
  for (f, k) in m.functions.zipIdx do
    total := total + (← loopVisits s!"fn{k}" f)
  return total * (1 + mirCallSites m)

/-- The final EVM IR's fixed fuel: `fuelOf` of its blocks and call sites at the loop bound of the
first lowered MIR, with that bound; or the reason there is none, as a refusal. -/
def fixedFuel (gen : Name) : CommandElabM (Stage × Nat × Nat) := do
  let ps ← programStages gen
  let some (some first) := ps[0]? | refuse { kind := "input", message := "the first lowered MIR is not in the environment" }
  let some (some last) := ps.back? | refuse { kind := "input", message := "the final EVM IR is not in the environment" }
  let m ← evalIn SolarTV.MIR.Lowered.Module first.defn
  unless (recursiveFns m).isEmpty do
    refuse { kind := "unsupported", message := "no fixed fuel for the final EVM IR: a recursive function: its calls nest as deep as its arguments say" }
  let K ← match loopBound m with
    | .ok k => pure k
    | .error e => refuse { kind := "unsupported", message := s!"no fixed fuel for the final EVM IR: {e}" }
  return (last, K, fuelOf last.blocks last.calls K)

syntax (name := certifyStageEnds) "certify_stage_ends " ident " in " ident (ppSpace certify_opt)* : command

@[command_elab certifyStageEnds] def elabStageEnds : CommandElab := fun stx => do
  let `(certify_stage_ends $gen in $ns $opts*) := stx | throwUnsupportedSyntax
  let o := parseOpts opts
  let gen := gen.getId
  let ps ← programStages gen
  let (last, _, n) ← fixedFuel gen
  let anyCalls := ps.any fun s => match s with | some s => s.calls > 0 | none => false
  let hb ← budgetUnder (o.heartbeats.getD (2000000 * (if anyCalls then 4 else 1)))
  let hbT : NumLit := Syntax.mkNumLit (toString hb)
  let name := last.short.appendAfter "_ends"
  let oo := i `o
  let call := i `call
  let cmd ← `(command|set_option maxHeartbeats $hbT:num in
    theorem $(i name) ($oo : SolarTV.Machine.Oracle) ($call : SolarTV.Call) :
        ($(runFn last) $oo $(i last.defn) $call $(num n)).isSome = true := by
      certify_stage)
  inNamespace ns.getId (stageOpens gen) #[cmd]
  checkAxioms (ns.getId ++ name)

end Certify.Stages
