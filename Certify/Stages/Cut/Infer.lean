import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import SolarTV.EVMIR.Program
import SolarTV.MIR.Program
import Certify.Schema.Document

/-! # Cut points of the stages of programs that loop: the inference

A stage whose programs loop cannot be proved by running both to their ends at a fixed fuel: a run
equation at a fuel the loop outlasts holds of programs that differ past it. Such a stage is proved
through cut points (`SolarTV.CutPoint`): configurations of both programs that cut every cycle,
and relations between them, from which the loop-free segments end alike (`sym_seg`). This file
computes the cut points and relations of one stage from the evaluated programs of its two sides
and what the exporter wrote beside them (solar's `solar-tv/milestone/cutpoints.py`, ported):

- EVM IR to EVM IR (`evmCuts`): a pass keeps its blocks' compiler labels (the stage document's
  `label`), so the cut points are blocks of the same label in both programs, chosen so that every
  cycle of either passes one, blocks on cycles of both first; the relation at a pair is that the
  stacks are the same words, at the height both programs have there, and the state is the same.
  Under internal calls (a dynamic jump) the blocks are cut by call string (`evmCallCuts`), on the
  configurations `evmStates` reaches over stacks of labels and other words.
- Lowered MIR to lowered MIR (`mirMirRels`): the loop headers, the same in both; at each pair of
  predecessors the same state, every value live into the header and the phis' inputs the same
  words, the facts the code checks from the header (`headerFacts`), and under internal calls one
  relation per call string, with the returns each module pushes (`frameRel`).
- Lowered MIR to the scheduled EVM IR (`mirEvmRels`): the MIR header entered from a predecessor and
  the scheduled block where its code starts, with the stack the scheduler recorded there (the
  `schedule` document), any words below free, and the same state.

Nothing here is trusted: a wrong cut set makes a segment run out of fuel and a wrong relation
makes a segment's ends differ, and either fails the kernel-checked proof. What the inference
cannot relate it refuses, naming the pass (a `String` reason), as cutpoints.py does. Join points
and segment bounds (cutpoints.py's `--joins`) and the scope of excluded selectors are not ported. -/

namespace Certify.Stages.Cut

open Lean
open SolarTV
open SolarTV.EVM.Program (Instr Program)
open SolarTV.MIR.Lowered (Inst Terminator Operand)

/-- A refusal: the reason names the pass and why (cutpoints.py's `Unsupported`). -/
abbrev CutM := Except String

def unsupported {α : Type} (msg : String) : CutM α := throw msg

/-! ## Python's orderings

The choices the inference makes (which cut point covers a cycle, the order of configurations)
follow cutpoints.py's iteration orders exactly, so that the relations are the ones its modules
state: sorted sets, depth-first walks in successor order, and configurations sorted by their stack
written as Python writes a tuple. -/

def sortNat (xs : List Nat) : List Nat := (xs.toArray.qsort (· < ·)).toList

def sortNub (xs : List Nat) : List Nat := sortNat xs.eraseDups

/-- An abstract stack word: a label (the block index a `pushLabel` pushed) or any other word. -/
abbrev AWord := Option Nat

/-- A tuple of abstract words as Python's `str` writes it: `()`, `(3,)`, `(None, 5)`. -/
def pyTuple (xs : List (Option Nat)) : String :=
  let item : Option Nat → String := fun | none => "None" | some n => toString n
  match xs with
  | [] => "()"
  | [x] => s!"({item x},)"
  | _ => "(" ++ ", ".intercalate (xs.map item) ++ ")"

/-! ## Graph walks -/

/-- A cycle of the graph (nodes `0 .. succ.size - 1`) without the nodes in `removed`, as a list of
nodes from a back edge's target (a loop header), or none: cutpoints.py's `cyclic_component`, a
depth-first walk from each node in order, children in successor order, written iteratively. -/
def cyclicComponent (succ : Array (List Nat)) (removed : Std.HashSet Nat) : Option (List Nat) := Id.run do
  let n := succ.size
  -- 0 unseen, 1 open, 2 closed
  let mut color := Array.replicate n 0
  for root in [0:n] do
    if removed.contains root || color[root]! != 0 then continue
    -- The recursion stack: each open node and the successors it has left to try.
    let mut path : Array Nat := #[root]
    let mut todo : Array (List Nat) := #[succ[root]!]
    color := color.set! root 1
    while !path.isEmpty do
      let top := todo.size - 1
      match todo[top]! with
      | [] =>
        color := color.set! path.back! 2
        path := path.pop
        todo := todo.pop
      | m :: rest =>
        todo := todo.set! top rest
        if removed.contains m || m ≥ n then continue
        if color[m]! == 1 then
          let i := (path.idxOf? m).getD 0
          return some (path.extract i path.size).toList
        if color[m]! == 0 then
          color := color.set! m 1
          path := path.push m
          todo := todo.push succ[m]!
  return none

/-- The nodes that lie on some cycle. -/
def onCycle (succ : Array (List Nat)) : Std.HashSet Nat := Id.run do
  let mut out : Std.HashSet Nat := {}
  for node in [0:succ.size] do
    let mut seen : Std.HashSet Nat := {}
    let mut work := succ[node]!
    let mut found := false
    while !found do
      match work with
      | [] => break
      | m :: rest =>
        work := rest
        if m == node then found := true
        else if !seen.contains m && m < succ.size then
          seen := seen.insert m
          work := succ[m]! ++ work
    if found then out := out.insert node
  return out

/-! ## EVM IR: stack effects and the control flow graph -/

/-- How an instruction leaves its block. -/
inductive Flow where
  | next | jump | jumpi | dyn | dyni | table | stop
  deriving BEq, Inhabited

/-- Whether the flow ends the block. -/
def Flow.ends : Flow → Bool
  | .jump | .dyn | .table | .stop => true
  | _ => false

/-- Words popped and pushed, how it leaves the block and its static targets. -/
structure Eff where
  pop : Nat
  push : Nat
  flow : Flow := .next
  targets : List Nat := []

/-- The words a stack operation pops and pushes. -/
def stackEff : EVM.Op → Nat × Nat
  | .push _ | .dup _ | .calldatasize | .returndatasize => (0, 1)
  | .swap _ | .exchange _ _ => (0, 0)
  | .iszero | .not | .clz => (1, 1)
  | .addmod | .mulmod => (3, 1)
  | .pop => (1, 0)
  | _ => (2, 1)

/-- Whether an effect leaves a word. -/
def effectResult : Machine.Effect → Bool
  | .mstore | .mstore8 | .sstore | .tstore | .calldatacopy | .mcopy | .returndatacopy | .codecopy
  | .log _ => false
  | _ => true

/-- One instruction's stack effect (cutpoints.py's `effect`). -/
def effect : Instr → Eff
  | .op (.stack op) => let (a, b) := stackEff op; { pop := a, push := b }
  | .op .load => { pop := 1, push := 1 }
  | .op .store | .op .storeByte => { pop := 2, push := 0 }
  | .op .size => { pop := 0, push := 1 }
  | .op .copy => { pop := 3, push := 0 }
  | .op .hash => { pop := 2, push := 1 }
  | .effect e arity => { pop := arity, push := if effectResult e then 1 else 0 }
  | .jump t => { pop := 0, push := 0, flow := .jump, targets := [t] }
  | .jumpi t => { pop := 1, push := 0, flow := .jumpi, targets := [t] }
  | .pushLabel _ => { pop := 0, push := 1 }
  | .jumpDyn => { pop := 1, push := 0, flow := .dyn }
  | .jumpiDyn => { pop := 2, push := 0, flow := .dyni }
  | .jumpTable ts => { pop := 1, push := 0, flow := .table, targets := ts }
  | .stop | .ret | .revert | .invalid => { pop := 0, push := 0, flow := .stop }

/-- An EVM IR program's blocks, each with its compiler label. -/
structure Evm where
  blocks : Array (List Instr)
  ids : Array Nat
  deriving Inhabited

def Evm.size (p : Evm) : Nat := p.blocks.size

/-- Pushes a target the height walk has not seen, recording its entry height or a conflict. -/
def enterAt (t h : Nat) (st : Std.HashMap Nat Nat × Std.HashSet Nat × Std.HashSet Nat × Array Nat) :
    Std.HashMap Nat Nat × Std.HashSet Nat × Std.HashSet Nat × Array Nat :=
  let (heights, conflict, exits, work) := st
  let (heights, conflict) := match heights[t]? with
    | some h' => (heights, if h' != h then conflict.insert t else conflict)
    | none => (heights.insert t h, conflict)
  if exits.contains t then (heights, conflict, exits, work)
  else (heights, conflict, exits.insert t, work.push t)

/-- The successors of each block (sorted, below the block count; a dynamic jump's are every pushed
label), the static stack height at each block's entry (none for a block entered at several
heights), and whether the program jumps dynamically (cutpoints.py's `evm_cfg`). -/
def evmCfg (pass : String) (p : Evm) : CutM (Array (List Nat) × Std.HashMap Nat Nat × Bool) := do
  let n := p.size
  let labels := sortNub (p.blocks.toList.flatMap fun b => b.filterMap fun | .pushLabel t => some t | _ => none)
  let succ := p.blocks.mapIdx fun idx instrs => Id.run do
    let mut out : List Nat := []
    let mut ended := false
    for ins in instrs do
      let e := effect ins
      out := out ++ e.targets
      if e.flow == .dyn || e.flow == .dyni then out := out ++ labels
      if e.flow.ends then
        ended := true
        break
    unless ended do out := out ++ [idx + 1]
    return sortNub (out.filter (· < n))
  -- Heights, forward from block 0; a dynamic jump's successors get no height from it.
  let mut st : Std.HashMap Nat Nat × Std.HashSet Nat × Std.HashSet Nat × Array Nat :=
    (({} : Std.HashMap Nat Nat).insert 0 0, {}, {}, #[0])
  let mut dynamic := false
  let mut fuel := (n + 2) * (n + 2) + 16
  while !st.2.2.2.isEmpty do
    if fuel == 0 then unsupported s!"{pass}: the height walk does not settle"
    fuel := fuel - 1
    let idx := st.2.2.2.back!
    st := (st.1, st.2.1, st.2.2.1, st.2.2.2.pop)
    let some instrs := p.blocks[idx]? | continue
    let mut h := st.1.getD idx 0
    let mut ended := false
    for ins in instrs do
      let e := effect ins
      if h < e.pop then unsupported s!"block bb{p.ids[idx]!} underflows its static stack"
      h := h - e.pop
      for t in e.targets do st := enterAt t h st
      if e.flow == .dyn || e.flow == .dyni then dynamic := true
      if e.flow.ends then
        ended := true
        break
      h := h + e.push
    if !ended && idx + 1 < n then st := enterAt (idx + 1) h st
  let heights := st.2.1.fold (init := st.1) fun hs t => hs.erase t
  return (succ, heights, dynamic)

/-- Whether the program has a cycle (cutpoints.py's `loops`). -/
def evmLoops (pass : String) (p : Evm) : CutM Bool := do
  let (succ, _, _) ← evmCfg pass p
  return (cyclicComponent succ {}).isSome

/-- An abstract configuration: a block index and its stack, top first, each word a label or not. -/
abbrev AState := Nat × List AWord

/-- The configurations a program reaches, abstractly, and the edges between them (cutpoints.py's
`evm_states`): a return is a dynamic jump to the label on top, so a callee's blocks are reached
once per call string; a dynamic jump to any other word, or a call string that keeps growing
(recursion), is refused. -/
def evmStates (pass : String) (p : Evm) (limit : Nat := 50000) : CutM (Std.HashMap AState (List AState)) := do
  let start : AState := (0, [])
  let mut edges : Std.HashMap AState (List AState) := ({} : Std.HashMap AState (List AState)).insert start []
  let mut work : Array AState := #[start]
  while !work.isEmpty do
    let state := work.back!
    work := work.pop
    let (idx, stack0) := state
    let some instrs := p.blocks[idx]? | continue
    let mut stack := stack0.toArray
    let mut out : List AState := []
    let mut ended := false
    let under : String := s!"{pass}: block bb{p.ids[idx]!} underflows its stack"
    for ins in instrs do
      match ins with
      | .op (.stack (.dup i)) =>
        if stack.size < i.val + 1 then unsupported under
        stack := #[stack[i.val]!] ++ stack
      | .op (.stack (.swap i)) =>
        let j := i.val + 1
        if stack.size < i.val + 2 then unsupported under
        let top := stack[0]!
        stack := (stack.set! 0 stack[j]!).set! j top
      | .op (.stack (.exchange a b)) =>
        if stack.size < max a.val b.val + 1 then unsupported under
        let x := stack[a.val]!
        stack := (stack.set! a.val stack[b.val]!).set! b.val x
      | .pushLabel t => stack := #[some t] ++ stack
      | ins =>
        let e := effect ins
        if stack.size < e.pop then unsupported under
        let mut targets := e.targets
        if e.flow == .dyn || e.flow == .dyni then
          match stack[0]! with
          | some t => targets := [t]
          | none => unsupported s!"{pass}: block bb{p.ids[idx]!} jumps to a word no label pushed"
        stack := stack.extract e.pop stack.size
        out := out ++ targets.map fun t => (t, stack.toList)
        if e.flow.ends then
          ended := true
          break
        stack := Array.replicate e.push none ++ stack
    unless ended do out := out ++ [(idx + 1, stack.toList)]
    out := out.filter (·.1 < p.size)
    edges := edges.insert state out
    for s in out do
      unless edges.contains s do
        if edges.size ≥ limit || s.2.length > 1024 then
          unsupported s!"{pass}: more than {limit} call strings (a recursive call?)"
        edges := edges.insert s []
        work := work.push s
  return edges

/-- The configurations in cutpoints.py's order (block, height, the stack as Python writes it),
their successor indices, and each one's block label. -/
def stateGraph (p : Evm) (edges : Std.HashMap AState (List AState)) :
    Array AState × Array (List Nat) × Array Nat :=
  let lt (a b : AState) : Bool :=
    a.1 < b.1 || (a.1 == b.1 && (a.2.length < b.2.length ||
      (a.2.length == b.2.length && pyTuple a.2 < pyTuple b.2)))
  let nodes := (edges.toArray.map (·.1)).qsort lt
  let ix : Std.HashMap AState Nat := nodes.foldl (init := {}) fun (m : Std.HashMap AState Nat) s => m.insert s m.size
  let succ := nodes.map fun s => sortNub ((edges.getD s []).filterMap (ix[·]?))
  (nodes, succ, nodes.map fun s => p.ids[s.1]!)

/-! ## Relations -/

/-- A term of a relation: a word of a configuration or of a condition. -/
inductive W where
  /-- A variable (`w0`, `j1`). -/
  | var (x : String)
  /-- A block's index as the word a `pushLabel` pushes (`BitVec.ofNat 256 n`). -/
  | label (n : Nat)
  /-- A MIR value's word in an environment (`env 3`, `env' 3`, `c0 5`). -/
  | env (e : String) (v : Nat)
  /-- A constant word (`(n : EvmRules.Word)`). -/
  | lit (n : Nat)
  /-- The storage word at a constant slot (`s.storage (c : EvmRules.Word)`). -/
  | storage (c : Nat)
  /-- The memory word at a constant offset (`s.memory.load c`). -/
  | mload (c : Nat)
  /-- A word reloaded by the schedule from calldata at a fixed offset. -/
  | calldata (c : Nat)
  deriving BEq, Inhabited, Repr

/-- The type of a relation's variable. -/
inductive Ty where
  | word | state | env
  deriving BEq, Inhabited, Repr

/-- A call site: the calling function, its block and the ordinal of the call in the block. -/
abbrev Site := Nat × Nat × Nat

/-- A configuration of a relation; its state is the variable `s`. -/
inductive Cfg where
  /-- The first configuration of an EVM IR program: `(0, [], State.initial call)`. -/
  | evmInit
  /-- The first configuration of a lowered MIR module. -/
  | mirInit
  /-- `(idx, [words], s)`. -/
  | evm (idx : Nat) (stack : List W)
  /-- `([frames], MIR.Lowered.Pos.enter f p h, env, s)`: each frame a call site and the variable
  of the caller's environment. -/
  | mir (frames : List (Site × String)) (f p h : Nat) (env : String)
  deriving Inhabited, Repr

/-- A relation at a pair of cut points: its variables on both sides, the two configurations and
the conditions, each an equation of two words. -/
structure Rel where
  srcVars : List (String × Ty)
  tgtVars : List (String × Ty) := []
  src : Cfg
  tgt : Cfg
  conds : List (W × W) := []
  deriving Inhabited, Repr

/-- The plan of a stage's cut-point proof: the cut tests' blocks (an EVM IR block index as
`(0, index)`, a MIR header as `(function, block)`), the relations at pairs of cut points and the
fuels of the segments. -/
structure Plan where
  testsA : List (Nat × Nat)
  testsB : List (Nat × Nat)
  rels : List Rel
  fuelA : Nat
  fuelB : Nat
  deriving Inhabited

/-! ## EVM IR to EVM IR -/

/-- The labels each program keeps once. -/
def commonIds (a b : Array Nat) : Std.HashSet Nat :=
  a.foldl (init := {}) fun s i => if a.count i == 1 && b.count i == 1 then s.insert i else s

/-- The cut labels: every cycle of either graph (nodes labelled by `aIds`/`bIds`) passes one, a
label both programs keep once, those on cycles of both first, then every label no cycle needs
dropped (the covering loop of cutpoints.py's `evm_cuts` and `evm_call_cuts`). -/
def chooseCuts (pass : String) (aSucc : Array (List Nat)) (aIds : Array Nat) (bSucc : Array (List Nat))
    (bIds : Array Nat) (common : Std.HashSet Nat) : CutM (List Nat) := do
  let onB := (onCycle bSucc).toList.map (bIds[·]!)
  let both : Std.HashSet Nat :=
    (onCycle aSucc).fold (init := {}) fun s n => if onB.contains aIds[n]! then s.insert aIds[n]! else s
  let uncovered (chosen : List Nat) : Option (List Nat × Array Nat) := Id.run do
    for (succ, ids) in [(aSucc, aIds), (bSucc, bIds)] do
      let removed : Std.HashSet Nat := (List.range ids.size).foldl (init := {}) fun s ix =>
        if chosen.contains ids[ix]! then s.insert ix else s
      if let some c := cyclicComponent succ removed then return some (c, ids)
    return none
  let mut chosen : List Nat := []
  let mut fuel := aIds.size + bIds.size + 2
  repeat
    let some (cycle, ids) := uncovered chosen | break
    if fuel == 0 then unsupported s!"{pass}: the cut points do not settle"
    fuel := fuel - 1
    let cands := (cycle.map (ids[·]!)).filter common.contains
    if cands.isEmpty then
      unsupported s!"{pass}: a loop through {", ".intercalate (cycle.map fun n => s!"bb{ids[n]!}")} has no block both programs keep"
    -- Python's stable sort on `i not in both`: those on cycles of both first.
    let first := (cands.filter both.contains) ++ (cands.filter (!both.contains ·))
    unless chosen.contains first.head! do chosen := chosen ++ [first.head!]
  for ident in sortNat chosen do
    if (uncovered (chosen.filter (· != ident))).isNone then
      chosen := chosen.filter (· != ident)
  return sortNat chosen

/-- The words `w0 .. w{h-1}` of a stack of height `h`. -/
def wordsOf (h : Nat) : List (String × Ty) := (List.range h).map fun k => (s!"w{k}", .word)

/-- Cut points of two EVM IR programs with internal calls, by call string (cutpoints.py's
`evm_call_cuts`, without join points): one relation per stack shape a cut block is entered with,
which must be the same in both programs. -/
def evmCallCuts (pass : String) (a b : Evm) : CutM Plan := do
  let ea ← evmStates pass a
  let eb ← evmStates pass b
  let (aNodes, aSucc, aNodeIds) := stateGraph a ea
  let (bNodes, bSucc, bNodeIds) := stateGraph b eb
  let chosen ← chooseCuts pass aSucc aNodeIds bSucc bNodeIds (commonIds a.ids b.ids)
  -- Each side's stack shapes at a block: the stack with each label written as its block's label.
  let shapesOf (p : Evm) (nodes : Array AState) (at_ : Nat) : List (List (Option Nat) × List AWord) :=
    nodes.foldl (init := []) fun acc (idx, stack) =>
      if idx != at_ then acc
      else
        let key := stack.map fun w => w.map (p.ids[·]!)
        (acc.filter (·.1 != key)) ++ [(key, stack)]
  let term (stack : List AWord) : List W :=
    stack.zipIdx.map fun (w, k) => match w with
      | none => .var s!"w{k}"
      | some l => .label l
  let strs (ks : List (List (Option Nat))) : List String := ((ks.map pyTuple).toArray.qsort (· < ·)).toList
  let mut tA := #[]
  let mut tB := #[]
  let mut rels := #[]
  for ident in chosen do
    let ia := a.ids.idxOf ident
    let ib := b.ids.idxOf ident
    tA := tA.push (0, ia)
    tB := tB.push (0, ib)
    let sa := shapesOf a aNodes ia
    let sb := shapesOf b bNodes ib
    let ka := sa.map (·.1)
    let kb := sb.map (·.1)
    unless ka.all kb.contains && kb.all ka.contains do
      unsupported s!"{pass}: bb{ident} is entered with stacks {strs ka} before and {strs kb} after"
    for key in (ka.toArray.qsort (fun x y => pyTuple x < pyTuple y)).toList do
      let some (_, stA) := sa.find? (·.1 == key) | continue
      let some (_, stB) := sb.find? (·.1 == key) | continue
      let ws := (stA.zipIdx.filter (·.1.isNone)).map fun (_, k) => (s!"w{k}", Ty.word)
      rels := rels.push { srcVars := ws ++ [("s", .state)], src := .evm ia (term stA), tgt := .evm ib (term stB) }
  return { testsA := tA.toList, testsB := tB.toList, rels := rels.toList,
           fuelA := aNodes.size + 1, fuelB := bNodes.size + 1 }

/-- Cut points of two EVM IR programs (cutpoints.py's `evm_cuts` and `evm_evm_rels`). -/
def evmCuts (pass : String) (a b : Evm) : CutM Plan := do
  let (aSucc, aH, aDyn) ← evmCfg pass a
  let (bSucc, bH, bDyn) ← evmCfg pass b
  let chosen ← chooseCuts pass aSucc a.ids bSucc b.ids (commonIds a.ids b.ids)
  if aDyn || bDyn then return ← evmCallCuts pass a b
  let mut tA := #[]
  let mut tB := #[]
  let mut rels := #[]
  for ident in chosen do
    let ia := a.ids.idxOf ident
    let ib := b.ids.idxOf ident
    let (some ha, some hb) := (aH[ia]?, bH[ib]?)
      | unsupported s!"{pass}: bb{ident} has no static stack height"
    if ha != hb then
      unsupported s!"{pass}: bb{ident} is entered with {ha} words before and {hb} after: the pass moved the header's words"
    tA := tA.push (0, ia)
    tB := tB.push (0, ib)
    let ws := wordsOf ha
    let st := ws.map fun (w, _) => W.var w
    rels := rels.push { srcVars := ws ++ [("s", .state)], src := .evm ia st, tgt := .evm ib st }
  return { testsA := tA.toList, testsB := tB.toList, rels := rels.toList, fuelA := a.size + 1, fuelB := b.size + 1 }

/-! ## Lowered MIR -/

abbrev Mir := SolarTV.MIR.Lowered.Module
abbrev Fn := SolarTV.MIR.Lowered.Function

instance : Inhabited SolarTV.MIR.Lowered.Block := ⟨⟨[], [], .stop⟩⟩
instance : Inhabited SolarTV.MIR.Lowered.Function := ⟨{ blocks := [] }⟩

/-- The values an operand reads. -/
def opUses : Operand → List Nat
  | .value v => [v]
  | .const _ => []

/-- The values an instruction reads (cutpoints.py's `mir_uses`). -/
def instUses : Inst → List Nat
  | .pure _ _ args | .effect _ _ args | .assume _ _ args => args.flatMap opUses
  | .call _ _ args .. => args.flatMap opUses
  | .ne _ a b => opUses a ++ opUses b
  | .word _ a | .low _ _ a => opUses a
  | .select _ c y n => opUses c ++ opUses y ++ opUses n
  | .heapFloor .. | .alloc .. => []

/-- The values a terminator reads. -/
def termUses : Terminator → List Nat
  | .branch c .. => opUses c
  | .ret a b | .revert a b => opUses a ++ opUses b
  | .switch k _ cs => opUses k ++ cs.flatMap (opUses ·.1)
  | .tailCall _ args | .leave args => args.flatMap opUses
  | _ => []

/-- The values an instruction defines (cutpoints.py's `mir_defs`). -/
def instDefs : Inst → List Nat
  | .pure d .. | .ne d .. | .word d .. | .low d .. | .select d .. | .heapFloor d .. | .alloc d .. => [d]
  | .effect (some d) .. => [d]
  | .effect none .. | .assume .. => []
  | .call dst _ _ extras _ => dst.toList ++ extras.filterMap id

/-- A terminator's successors, in order (cutpoints.py's `mir_succ`). -/
def termSucc : Terminator → List Nat
  | .jump t => [t]
  | .branch _ y n => [y, n]
  | .switch _ d cs => d :: cs.map (·.2)
  | _ => []

def blockAt (f : Fn) (b : Nat) : SolarTV.MIR.Lowered.Block := f.blocks[b]!

def hasBlock (f : Fn) (b : Nat) : Bool := b < f.blocks.length

/-- Each block's successors among the function's blocks. -/
def fnSucc (f : Fn) : Array (List Nat) :=
  f.blocks.toArray.map fun b => (termSucc b.term).filter (hasBlock f)

/-- The phi destinations of a block, sorted. -/
def phiDsts (f : Fn) (b : Nat) : List Nat := sortNat ((blockAt f b).phis.map (·.1))

/-- The values each edge's phis read. -/
def edgeUses (f : Fn) (p s : Nat) : List Nat :=
  if hasBlock f s then
    ((blockAt f s).phis.flatMap fun (_, inc) => inc.filterMap fun (q, op) =>
      if q == p then (match op with | .value v => some v | _ => none) else none).eraseDups
  else []

/-- Values live on entry to each block, before its phis bind (cutpoints.py's `mir_liveness`). -/
def liveness (f : Fn) : Array (List Nat) := Id.run do
  let n := f.blocks.length
  let mut upward := Array.replicate n ([] : List Nat)
  let mut defs := Array.replicate n ([] : List Nat)
  for b in [0:n] do
    let blk := blockAt f b
    let mut seen := blk.phis.map (·.1)
    let mut up : List Nat := []
    for ins in blk.insts do
      up := up ++ (instUses ins).filter (!seen.contains ·)
      seen := seen ++ instDefs ins
    up := up ++ (termUses blk.term).filter (!seen.contains ·)
    upward := upward.set! b up.eraseDups
    defs := defs.set! b seen.eraseDups
  let mut live := Array.replicate n ([] : List Nat)
  let mut changed := true
  let mut fuel := (n + 1) * (n + 1) * 64 + 64
  while changed && fuel > 0 do
    fuel := fuel - 1
    changed := false
    for b in [0:n] do
      let mut out : List Nat := []
      for s in termSucc (blockAt f b).term do
        if hasBlock f s then out := out ++ live[s]! ++ edgeUses f b s
      let new := (upward[b]! ++ out.filter (!(defs[b]!).contains ·)).eraseDups
      let old := live[b]!
      unless new.all old.contains && old.all new.contains do
        live := live.set! b new
        changed := true
  return live

/-- The loop headers of a function (targets of back edges of a depth-first walk from block 0),
sorted, and each header's predecessors, sorted (cutpoints.py's `mir_headers`). -/
def mirHeaders (f : Fn) : List Nat × (Nat → List Nat) := Id.run do
  let succ := fnSucc f
  let n := succ.size
  let mut heads : List Nat := []
  if n > 0 then
    let mut color := Array.replicate n 0
    let mut path : Array Nat := #[0]
    let mut todo : Array (List Nat) := #[succ[0]!]
    color := color.set! 0 1
    while !path.isEmpty do
      let top := todo.size - 1
      match todo[top]! with
      | [] =>
        color := color.set! path.back! 2
        path := path.pop
        todo := todo.pop
      | m :: rest =>
        todo := todo.set! top rest
        if color[m]! == 1 then
          unless heads.contains m do heads := heads ++ [m]
        else if color[m]! == 0 then
          color := color.set! m 1
          path := path.push m
          todo := todo.push succ[m]!
  let preds (h : Nat) : List Nat := (List.range n).filter fun b => (succ[b]!).contains h
  return (sortNat heads, preds)

/-- Whether a lowered MIR module has a loop header. -/
def mirLoops (m : Mir) : Bool := m.functions.any fun f => !(mirHeaders f).1.isEmpty

/-- A MIR cut point: function, header, and its predecessors in each module. -/
abbrev MirCut := Nat × Nat × List Nat × List Nat

/-- Cut points of two MIR modules (cutpoints.py's `mir_cuts`): the headers, the same in both. -/
def mirCuts (pass : String) (names : Nat → String) (a b : Mir) : CutM (List MirCut) := do
  unless a.functions.length == b.functions.length do
    unsupported s!"{pass}: the modules have different functions"
  let mut cuts := #[]
  for ((fa, fb), f) in (a.functions.zip b.functions).zipIdx do
    let (ha, pa) := mirHeaders fa
    let (hb, pb) := mirHeaders fb
    unless ha == hb do
      unsupported s!"{pass}: @{names f} has loop headers {ha} before and {hb} after"
    for h in ha do
      let da := phiDsts fa h
      let db := phiDsts fb h
      unless da == db do
        unsupported s!"{pass}: @{names f} bb{h} binds phis {da} before and {db} after"
      cuts := cuts.push (f, h, pa h, pb h)
  return cuts.toList

/-- The internal calls of a function: (block, ordinal in the block, callee, index). -/
def mirCalls (f : Fn) : List (Nat × Nat × Nat × Nat) := Id.run do
  let mut out := #[]
  for (blk, b) in f.blocks.zipIdx do
    let mut k := 0
    for (ins, i) in blk.insts.zipIdx do
      if let .call _ callee .. := ins then
        out := out.push (b, k, callee, i)
        k := k + 1
  return out.toList

/-- A call string: the call sites, innermost first. -/
abbrev Ctx := List Site

/-- Call strings in Python's order of tuples of triples. -/
def sortCtxs (cs : List Ctx) : List Ctx :=
  let rec lt : Ctx → Ctx → Bool
    | [], [] => false
    | [], _ :: _ => true
    | _ :: _, [] => false
    | (x1, y1, z1) :: r1, (x2, y2, z2) :: r2 =>
      if x1 != x2 then x1 < x2 else if y1 != y2 then y1 < y2 else if z1 != z2 then z1 < z2 else lt r1 r2
  (cs.toArray.qsort lt).toList

/-- The call strings each function runs under (cutpoints.py's `mir_contexts`): a tail call keeps
the caller's; a string longer than the module has functions is a recursion, refused. -/
def mirContexts (pass : String) (names : Nat → String) (m : Mir) : CutM (Std.HashMap Nat (List Ctx)) := do
  let n := m.functions.length
  let mut ctx : Std.HashMap Nat (List Ctx) := ({} : Std.HashMap Nat (List Ctx)).insert m.entry [[]]
  let mut work : Array (Nat × Ctx) := #[(m.entry, [])]
  while !work.isEmpty do
    let (f, c) := work.back!
    work := work.pop
    if f ≥ n then continue
    let fn := m.functions[f]!
    let mut nexts := (mirCalls fn).map fun (b, k, callee, _) => (callee, (f, b, k) :: c)
    for blk in fn.blocks do
      if let .tailCall g _ := blk.term then nexts := nexts ++ [(g, c)]
    for (g, d) in nexts do
      if d.length > n then unsupported s!"{pass}: a recursive call into @{names g}"
      let seen := ctx.getD g []
      unless seen.contains d do
        ctx := ctx.insert g (seen ++ [d])
        work := work.push (g, d)
  return ctx

/-- The blocks `(function, block)` a call reaches: those of the functions it runs, from each
function's entry block (cutpoints.py's `scoped_blocks`, every call in scope). -/
def scopedBlocks (m : Mir) (ctxs : Std.HashMap Nat (List Ctx)) : List (Nat × Nat) := Id.run do
  let mut out : List (Nat × Nat) := []
  for (f, _) in ctxs.toList do
    let some fn := m.functions[f]? | continue
    if fn.blocks.isEmpty then continue
    let mut seen : List Nat := [0]
    let mut work : List Nat := [0]
    let mut fuel := fn.blocks.length * fn.blocks.length + 4
    while !work.isEmpty && fuel > 0 do
      fuel := fuel - 1
      let b := work.head!
      work := work.tail
      for t in termSucc (blockAt fn b).term do
        if hasBlock fn t && !seen.contains t then
          seen := seen ++ [t]
          work := t :: work
    out := out ++ seen.map (f, ·)
  return out

/-- The index in its block of the `k`-th call of block `b`. -/
def callIndex (f : Fn) (b k : Nat) : Option Nat :=
  ((blockAt f b).insts.zipIdx.filter fun (ins, _) => match ins with | .call .. => true | _ => false)[k]?.map (·.2)

/-- The caller's values the code after a call reads, but for those the call binds (cutpoints.py's
`live_after_call`). -/
def liveAfterCall (f : Fn) (s : Site) : List Nat := Id.run do
  let (_, b, k) := s
  let live := liveness f
  let blk := blockAt f b
  let i := (callIndex f b k).getD 0
  let mut out : List Nat := []
  for t in termSucc blk.term do
    if hasBlock f t then out := out ++ live[t]! ++ edgeUses f b t
  out := out ++ termUses blk.term
  for ins in (blk.insts.drop (i + 1)).reverse do
    out := out.filter (!(instDefs ins).contains ·)
    out := out ++ instUses ins
  if let some ins := blk.insts[i]? then out := out.filter (!(instDefs ins).contains ·)
  return sortNub out

/-- The operand phi `dst` of block `h` reads from `pred`. -/
def phiInput (pass : String) (names : Nat → String) (fi : Nat) (f : Fn) (h pred dst : Nat) : CutM Operand := do
  for (d, inc) in (blockAt f h).phis do
    if d == dst then
      for (p, op) in inc do
        if p == pred then return op
  unsupported s!"{pass}: @{names fi} bb{h}: phi {dst} has no input from bb{pred}"

/-- An operand's word in `env`: a value's word or a constant (cutpoints.py's `env_word`). -/
def envWord (op : Operand) (env : String) : W :=
  match op with
  | .value v => .env env v
  | .const c => .lit c.toNat

/-- The stacks of returns of a call string in both modules, the caller environments' variables and
the conditions that relate them (cutpoints.py's `frame_rel`). -/
def frameRel (a b : Mir) (ctx : Ctx) :
    List (Site × String) × List (Site × String) × List (String × Ty) × List (String × Ty) × List (W × W) := Id.run do
  let mut src := #[]
  let mut tgt := #[]
  let mut sv := #[]
  let mut tv := #[]
  let mut conds := #[]
  for (site, n) in ctx.zipIdx do
    let c := s!"c{n}"
    let c' := s!"c{n}'"
    src := src.push (site, c)
    tgt := tgt.push (site, c')
    sv := sv.push (c, Ty.env)
    tv := tv.push (c', Ty.env)
    let f := site.1
    let live := sortNub (liveAfterCall a.functions[f]! site ++ liveAfterCall b.functions[f]! site)
    conds := conds ++ (live.map fun v => (W.env c' v, W.env c v)).toArray
  return (src.toList, tgt.toList, sv.toList, tv.toList, conds.toList)

/-- The facts the code checks from header `h`, entered from `pred`, before it writes memory or
storage, as equations of the configuration at the cut point (cutpoints.py's `header_facts`):
candidates the compiler's own facts give, checked by every segment, never trusted. -/
def headerFacts (f : Fn) (h pred : Nat) (live : List Nat) (env : String) : List (W × W) := Id.run do
  let word (terms : List (Nat × W)) : Operand → Option W
    | .value v => match terms.find? (·.1 == v) with
      | some (_, t) => some t
      | none => if live.contains v then some (.env env v) else none
    | .const c => some (.lit c.toNat)
  -- A phi's input from pred is a word of the configuration entering from pred.
  let mut terms : List (Nat × W) := []
  for (d, inc) in (blockAt f h).phis do
    match inc.find? (·.1 == pred) with
    | some (_, op) => terms := terms ++ [(d, envWord op env)]
    | none => pure ()
  let isLit : W → Bool := fun | .lit _ => true | _ => false
  let isState : W → Bool := fun | .storage _ | .mload _ => true | _ => false
  -- A depth-first scan of up to three blocks, stopping at a block with phis other than h.
  let mut facts : List (W × W) := []
  let mut stack : List (Nat × List (Nat × W) × Nat) := [(h, terms, 0)]
  let mut fuel := 4096
  while !stack.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let (b, terms0, depth) := stack.head!
    stack := stack.tail
    if depth > 2 || (b != h && !(blockAt f b).phis.isEmpty) then continue
    let mut cur := terms0
    let mut stopped := false
    for ins in (blockAt f b).insts do
      match ins with
      | .effect (some d) .sload [.const c] =>
        cur := (cur.filter (·.1 != d)) ++ [(d, .storage c.toNat)]
      | .effect (some d) .mload [.const c] =>
        cur := (cur.filter (·.1 != d)) ++ [(d, .mload c.toNat)]
      | .assume false .eq [x, y] =>
        if let (some x, some y) := (word cur x, word cur y) then
          if x != y then
            -- The load or the value on the left, which simp rewrites; never a constant.
            let (x, y) := if isLit x || (isState y && !isState x) then (y, x) else (x, y)
            if !isLit x && !facts.contains (x, y) then facts := facts ++ [(x, y)]
      | .effect none .sstore _ | .effect none .mstore _ | .effect none .mstore8 _
      | .effect none .tstore _ | .call .. =>
        stopped := true
        break
      | ins => cur := cur.filter fun (d, _) => !(instDefs ins).contains d
    if stopped then continue
    -- Python recurses on the successors in order: the first is scanned first.
    let nxt := (termSucc (blockAt f b).term).filter fun t => hasBlock f t && t != h
    stack := (nxt.map fun t => (t, cur, depth + 1)) ++ stack
  return facts

/-- Relations between two MIR modules at their headers (cutpoints.py's `mir_mir_rels`). -/
def mirMirRels (pass : String) (names : Nat → String) (a b : Mir) (cuts : List MirCut)
    (ctxA ctxB : Std.HashMap Nat (List Ctx)) : CutM Plan := do
  let mut tests := #[]
  let mut rels := #[]
  for (f, h, predsA, predsB) in cuts do
    let fa := a.functions[f]!
    let fb := b.functions[f]!
    tests := tests.push (f, h)
    let liveA := liveness fa
    let liveB := liveness fb
    let dsts := phiDsts fa h
    let live := sortNub ((liveA[h]! ++ liveB[h]!).filter (!dsts.contains ·))
    for pa in predsA do
      for pb in predsB do
        let mut conds : List (W × W) := live.map fun v => (W.env "env'" v, W.env "env" v)
        let mut feasible := true
        for d in dsts do
          let ia ← phiInput pass names f fa h pa d
          let ib ← phiInput pass names f fb h pb d
          match ia, ib with
          | .const x, .const y =>
            -- Two constants: the pair of edges binds the phi alike, or never runs together.
            if x.toNat != y.toNat then feasible := false
          | _, _ => conds := conds ++ [(envWord ib "env'", envWord ia "env")]
        if !feasible then continue
        conds := conds ++ headerFacts fa h pa liveA[h]! "env" ++ headerFacts fb h pb liveB[h]! "env'"
        let ca := ctxA.getD f [[]]
        let cb := ctxB.getD f [[]]
        unless ca.all cb.contains && cb.all ca.contains do
          unsupported s!"{pass}: @{names f} is called from {ca.length} call strings before and {cb.length} after"
        for ctx in sortCtxs ca do
          let (sa, sb, sv, tv, fconds) := frameRel a b ctx
          rels := rels.push {
            srcVars := [("env", .env)] ++ sv ++ [("s", .state)]
            tgtVars := [("env'", .env)] ++ tv
            src := .mir sa f pa h "env"
            tgt := .mir sb f pb h "env'"
            conds := conds ++ fconds }
  return { testsA := tests.toList, testsB := tests.toList, rels := rels.toList, fuelA := 0, fuelB := 0 }

/-! ## The schedule map -/

/-- A stack slot of the schedule map: junk, the return address, or a value's word. -/
inductive Slot where
  | junk | ret | v (n : Nat)
  deriving BEq, Inhabited, Repr

/-- A slot as the schema writes it (`manifest::Slot`): `"junk"`, `"ret"` or `{"value": n}`. -/
def Slot.ofJson (w : String) : Json → Except String Slot
  | .str "junk" => pure .junk
  | .str "ret" => pure .ret
  | j@(.obj kvs) => match kvs.toArray with
    | #[("value", n)] => (Slot.v <$> fromJson? n).mapError (s!"{w}.value: " ++ ·)
    | _ => throw s!"{w}: unknown slot {j.compress}"
  | j => throw s!"{w}: unknown slot {j.compress}"

structure SBlock where
  block : Nat
  /-- The scheduled block where the MIR block's code starts, and the instruction there; `none` when
  it was not emitted. -/
  start : Option (Nat × Nat)
  layout : List Slot
  deriving Inhabited

structure SCall where
  block : Nat
  ret : Option Nat
  below : List Slot
  deriving Inhabited

structure SFn where
  function : Nat
  rebuilt : Bool
  unsupported : Option String
  blocks : List SBlock
  calls : List SCall
  deriving Inhabited

/-- The exporter's schedule map (the `schedule` document): where stack scheduling put each MIR
block (its first EVM IR block and entry stack) and each internal call's return and the words it
keeps below the call's arguments. -/
structure Schedule where
  contract : String
  functions : List SFn
  deriving Inhabited

/-! The `schedule` body as the schema writes it (`manifest::Schedule`), field for field, read by
derived decoders after its whole shape is checked against its form (`Schema.Form.schedule`). -/

/-- `manifest::ScheduledBlock`. -/
structure SBlockJ where
  block : Nat
  start : Option (Nat × Nat)
  layout : List Json
  floating : Bool
  continues : Option Nat
  deriving FromJson

/-- `manifest::ScheduledCall`. -/
structure SCallJ where
  block : Nat
  «return» : Option Nat
  below : List Json
  deriving FromJson

/-- `manifest::ScheduledFunction`. -/
structure SFnJ where
  function : Nat
  entry : Option Nat
  returns : Bool
  rebuilt : Bool
  unsupported : Option String
  blocks : List SBlockJ
  calls : List SCallJ
  deriving FromJson

/-- `manifest::Schedule`. -/
structure ScheduleJ where
  contract : String
  functions : List SFnJ
  deriving FromJson

/-- Reads the schedule map, the `schedule` document's body (the schema's `Schedule`), strictly as
the schema's readers do: its whole shape checked against its form, then decoded once. -/
def Schedule.ofJson (j : Json) : Except String Schedule := do
  Schema.checkForm "schedule" Schema.Form.schedule j
  let d : ScheduleJ ← (fromJson? j).mapError ("schedule: " ++ ·)
  let functions ← d.functions.mapM fun f => do
    let blocks ← f.blocks.mapM fun b => do
      return ({ block := b.block, start := b.start,
                layout := ← b.layout.mapM (Slot.ofJson "schedule.blocks.layout") } : SBlock)
    let calls ← f.calls.mapM fun c => do
      return ({ block := c.block, ret := c.«return»,
                below := ← c.below.mapM (Slot.ofJson "schedule.calls.below") } : SCall)
    return ({ function := f.function, rebuilt := f.rebuilt, unsupported := f.unsupported, blocks, calls } : SFn)
  return { contract := d.contract, functions }

/-! ## Lowered MIR to the scheduled EVM IR -/

/-- The scheduler's record of a call site: the index of the block its return address names, and the
caller's words below the call's arguments (cutpoints.py's `call_record`). -/
def callRecord (pass : String) (names : Nat → String) (sched : Evm) (fmap : Nat → Option SFn) (s : Site) :
    CutM (Nat × List Slot) := do
  let (f, b, k) := s
  let calls := (((fmap f).map (·.calls)).getD []).filter (·.block == b)
  let none_ : String := s!"{pass}: the schedule map records no return of the call in @{names f} bb{b}"
  let some c := calls[k]? | unsupported none_
  let some r := c.ret | unsupported none_
  unless sched.ids.contains r do unsupported none_
  return (sched.ids.idxOf r, c.below)

/-- A live MIR value can be missing from the stack because the schedule
recomputes it from immutable calldata. Propose its defining equation only
when it is not already represented in the layout. Every entry and back
edge must prove the equation; no dominance or SSA fact is trusted. -/
def rematerialized (fn : Fn) (header : Nat) (layout : List Slot) : List (W × W) :=
  let live := (liveness fn)[header]?.getD []
  fn.blocks.flatMap fun block => block.insts.filterMap fun ins =>
    match ins with
    | .effect (some d) .calldataload [.const offset] =>
      if live.contains d && !layout.contains (.v d) then
        some (.env "env" d, .calldata offset.toNat)
      else none
    | _ => none

/-- Relations between the last MIR module and the scheduled EVM IR at its loop headers
(cutpoints.py's `mir_evm_rels`). -/
def mirEvmRels (pass : String) (names : Nat → String) (m : Mir) (sched : Evm) (schedule : Schedule)
    (cuts : List MirCut) (ctxs : Std.HashMap Nat (List Ctx)) : CutM Plan := do
  let (_, heights, dynamic) ← evmCfg pass sched
  let states ← if dynamic then (evmStates pass sched).map (·.toList.map (·.1)) else pure []
  let fmap (f : Nat) : Option SFn := schedule.functions.find? (·.function == f)
  let mut tA := #[]
  let mut tB := #[]
  let mut rels := #[]
  for (f, h, preds, _) in cuts do
    let some fm := fmap f | unsupported s!"{pass}: no schedule map of function {f} the relation can use"
    if fm.unsupported.any (!·.isEmpty) || fm.rebuilt then
      unsupported s!"{pass}: no schedule map of function {f} the relation can use"
    let notStart : String := s!"{pass}: MIR header bb{h} of function {f} does not start a scheduled block"
    let some bm := fm.blocks.find? (·.block == h) | unsupported notStart
    let some (startBlock, startAt) := bm.start | unsupported notStart
    if startAt != 0 || !sched.ids.contains startBlock then unsupported notStart
    let e := sched.ids.idxOf startBlock
    let layout := bm.layout
    let conds := rematerialized m.functions[f]! h layout
    let fctx := ctxs.getD f [[]]
    let plain := fctx == [[]]
    let height : Option Nat := if plain then heights[e]? else some layout.length
    let mut hlist : List (Option Nat) := [height]
    if height.isNone && dynamic && plain then
      -- Under dynamic jumps the block is related at each height a configuration enters it at.
      let hs := sortNub (states.filterMap fun (i, st) => if i == e then some st.length else none)
      hlist := if hs.isEmpty then [none] else hs.map some
    if hlist.any (fun x => match x with | none => true | some x => x < layout.length) then
      unsupported s!"{pass}: scheduled block bb{startBlock} has no static height that holds its layout"
    let contexts := sortCtxs fctx
    if layout.contains .ret && contexts.contains [] then
      unsupported s!"{pass}: a return address at the loop header of {f}"
    tA := tA.push (f, h)
    tB := tB.push (0, e)
    let dsts := phiDsts m.functions[f]! h
    for ctx in contexts do
      for pa in preds do
        for hgt in hlist do
          let height := hgt.getD 0
          let mut labels := #[]
          let mut belows := #[]
          for site in ctx do
            let (label, below) ← callRecord pass names sched fmap site
            labels := labels.push label
            belows := belows.push below
          let frames := ctx.zipIdx.map fun (site, n) => (site, s!"c{n}")
          let fvars := (List.range ctx.length).map fun n => (s!"c{n}", Ty.env)
          if !ctx.isEmpty && !layout.contains .ret then
            unsupported s!"{pass}: no return address at the loop header of {f}"
          let mut junk : Array String := #[]
          let mut words : Array W := #[]
          for loc in layout.reverse do
            match loc with
            | .junk =>
              junk := junk.push s!"j{junk.size}"
              words := words.push (.var s!"j{junk.size - 1}")
            | .ret => words := words.push (.label labels[0]!)
            | .v v =>
              if dsts.contains v then
                words := words.push (envWord (← phiInput pass names f m.functions[f]! h pa v) "env")
              else words := words.push (.env "env" v)
          -- Each caller's words below the call's arguments: its values as at the call, its own
          -- return address the next call's label.
          let mut shape : Array (Option Nat) :=
            layout.reverse.toArray.map fun loc => if loc == .ret then some labels[0]! else none
          for (below, n) in belows.toList.zipIdx do
            for loc in below.reverse do
              match loc with
              | .junk =>
                junk := junk.push s!"j{junk.size}"
                words := words.push (.var s!"j{junk.size - 1}")
                shape := shape.push none
              | .ret =>
                unless n + 1 < labels.size do
                  unsupported s!"{pass}: a return address below the outermost caller of {f}"
                words := words.push (.label labels[n + 1]!)
                shape := shape.push (some labels[n + 1]!)
              | .v v =>
                words := words.push (.env s!"c{n}" v)
                shape := shape.push none
          let mut below := height - layout.length
          if !ctx.isEmpty then
            let fits := states.filter fun (i, st) =>
              i == e && st.length ≥ shape.size &&
                (st.zip shape.toList).all (fun (w, x) => x.isNone || w == x) &&
                (st.drop shape.size).all Option.isNone
            unless fits.length == 1 do
              unsupported s!"{pass}: scheduled block bb{startBlock} is entered under a call string with {fits.length} stack shapes"
            below := fits[0]!.2.length - shape.size
          for _ in [0:below] do
            junk := junk.push s!"j{junk.size}"
            words := words.push (.var s!"j{junk.size - 1}")
          rels := rels.push {
            srcVars := [("env", .env)] ++ fvars ++ [("s", .state)]
            tgtVars := junk.toList.map (·, Ty.word)
            src := .mir frames f pa h "env"
            tgt := .evm e words.toList, conds }
  -- Every scheduled loop passes a header's block.
  let testsB := tB.toList.map (·.2)
  if !testsB.isEmpty then
    if dynamic then
      let edges ← evmStates pass sched
      let (nodes, succ, _) := stateGraph sched edges
      let removed : Std.HashSet Nat := (List.range nodes.size).foldl (init := {}) fun s n =>
        if testsB.contains nodes[n]!.1 then s.insert n else s
      if let some cyc := cyclicComponent succ removed then
        unsupported s!"{pass}: a scheduled loop through {", ".intercalate (cyc.map fun n => s!"bb{sched.ids[nodes[n]!.1]!}")} passes no MIR header's block"
    else
      let (succ, _, _) ← evmCfg pass sched
      if let some cyc := cyclicComponent succ (testsB.foldl (init := {}) fun s t => s.insert t) then
        unsupported s!"{pass}: a scheduled loop through {", ".intercalate (cyc.map fun n => s!"bb{sched.ids[n]!}")} passes no MIR header's block"
  return { testsA := tA.toList, testsB := tB.toList, rels := rels.toList, fuelA := 0, fuelB := 0 }

/-! ## A stage -/

/-- One side of a stage: a lowered MIR module with its functions' names, or an EVM IR program with
its blocks' labels. -/
inductive Prog where
  | mir (m : Mir) (names : List String)
  | evm (p : Evm)
  deriving Inhabited

/-- A segment may enter a callee's blocks once per call site. -/
def mirFuel (m : Mir) : Nat :=
  let calls := (m.functions.map fun f => (mirCalls f).length).sum
  (m.functions.map (·.blocks.length)).sum * (calls + 1) + calls + 1

/-- Whether a function of the module can reach itself through calls. -/
def recursive (m : Mir) : Bool := Id.run do
  let edges := m.functions.toArray.map fun f => f.blocks.flatMap fun b =>
    b.insts.filterMap (fun | .call _ g .. => some g | _ => none) ++ (match b.term with | .tailCall g _ => [g] | _ => [])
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
    if seen.contains f then return true
  return false

/-- Whether a stage's program has a cycle: a MIR loop header or an EVM IR cycle (cutpoints.py's
`loops`, certify.py's `loops_somewhere`). -/
def Prog.loops (pass : String) : Prog → CutM Bool
  | .mir m _ => pure (mirLoops m)
  | .evm p => evmLoops pass p

/-- A lowered MIR stage's program as the route decision reads it. -/
def Prog.ofMir (m : Mir) : Prog := .mir m []

/-- An EVM IR stage's program as the route decision reads it: its blocks, numbered in order. -/
def Prog.ofEvm (p : SolarTV.EVM.Program.Program) : Prog :=
  .evm { blocks := p.blocks.toArray, ids := (List.range p.blocks.length).toArray }

/-- Whether an export is on the cut-point route: some stage's program has a cycle (`Prog.loops`),
the stages given in the stage manifest's order, each with its pass, the bytecode left out. The
one decision of the route: the stage parts take it on the stages they evaluate
(`Certify.Stages.Cut.cutRoute`) and the module plan on the stage documents
(`Certify.Modules.readInputs`), so the plan lays out the stage proofs the parts give. A program
whose cycles cannot be read (a block that underflows its static stack) is refused, naming its pass. -/
def cutRouteOf (stages : List (String × Prog)) : CutM Bool :=
  stages.anyM fun (pass, p) => p.loops pass

/-- The plan of the cut-point proof of the stage from `a` to `b` (cutpoints.py's `stage_body`). -/
def plan (pass : String) (a b : Prog) (schedule : Option Schedule) : CutM Plan := do
  match a, b with
  | .mir ma na, .mir mb _ =>
    let names (f : Nat) : String := na.getD f s!"fn{f}"
    let ctxA ← mirContexts pass names ma
    let ctxB ← mirContexts pass names mb
    let liveA := scopedBlocks ma ctxA
    let liveB := scopedBlocks mb ctxB
    let cuts := (← mirCuts pass names ma mb).filter fun (f, h, _) => liveA.contains (f, h) && liveB.contains (f, h)
    let p ← mirMirRels pass names ma mb cuts ctxA ctxB
    return { p with fuelA := mirFuel ma, fuelB := mirFuel mb }
  | .mir ma na, .evm sched =>
    let names (f : Nat) : String := na.getD f s!"fn{f}"
    let ctxs ← mirContexts pass names ma
    let live := scopedBlocks ma ctxs
    let cuts := (← mirCuts pass names ma ma).filter fun (f, h, _) => live.contains (f, h)
    let schedule ← match schedule with
      | some s => pure s
      | none =>
        if cuts.isEmpty then pure { contract := "", functions := [] }
        else unsupported s!"{pass}: no schedule map from the exporter (the request names no schedule document)"
    let p ← mirEvmRels pass names ma sched schedule cuts ctxs
    let (_, _, dynamic) ← evmCfg pass sched
    let nStates ← if dynamic then (evmStates pass sched).map (·.size) else pure sched.size
    let fuelB := nStates + 1
    return { p with fuelA := mirFuel ma, fuelB }
  | .evm pa, .evm pb => evmCuts pass pa pb
  | .evm _, .mir .. => unsupported s!"{pass}: an EVM IR stage before a lowered MIR one"

end Certify.Stages.Cut
