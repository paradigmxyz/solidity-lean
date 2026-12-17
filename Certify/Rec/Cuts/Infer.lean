import Lean.Data.Json
import Lean.Data.Json.FromToJson.Extra
import Certify.Loop.Record
import SolarTV.MIR.Program
import SolarTV.EVMIR.Program

/-!
# Cut points at recursive call sites: the inference

The stage proofs of a module with one self-recursive function `F` cut at `F`'s entry and at the
points where `F` resumes after each recursive call, and relate the two sides' call stacks with a
frame relation (one constructor per call site of `F`). This file computes what those proofs are
built from, from the evaluated programs of the stages and the exporter's schedule map:

- the call graph of the first lowered MIR module and its recursive functions (`recursiveFns`);
- `F`, its recursive call sites and its outer call sites (`shape`), refusing what is outside this
  slice: mutual recursion, a recursive tail call, a loop anywhere in the module, a function `F`
  calls other than itself, an outer caller that is itself called, several results, and a recursive
  function without parameters;
- in each EVM IR program: `F`'s entry block, the return block of each call site and the words the
  schedule keeps below each frame (`EvmView`), from the schedule map and the exporter's block
  numbers;
- the measure: the parameter of `F` that every recursive call site keeps below its arguments.

Nothing here is trusted: the relations built from it are kernel-checked by the segment proofs.
-/

namespace Certify.Rec.Cuts

open Lean
open SolarTV.MIR.Lowered (Inst Terminator Operand)

/-- A lowered MIR module. -/
abbrev MirModule := SolarTV.MIR.Lowered.Module

instance : Inhabited SolarTV.MIR.Lowered.Function := ⟨{ blocks := [] }⟩
instance : Inhabited SolarTV.MIR.Lowered.Block := ⟨{ phis := [], insts := [], term := .stop }⟩

/-- A module outside this slice's shape, or inputs that do not fit it. -/
structure Refusal where
  reason : String
  deriving Inhabited, Repr

/-- The refusal as the compact JSON record of the certify commands. -/
def Refusal.toJson (r : Refusal) : Json := Certify.Loop.StepRefusal.json "rec_cuts" r.reason

abbrev InferM := Except Refusal

def unsupported {α : Type} (reason : String) : InferM α := throw ⟨reason⟩

/-- A call site: the calling function, the block and the ordinal of the call in the block. -/
abbrev Site := Nat × Nat × Nat

/-- An internal call of a function: its block, ordinal in the block, callee, index in the block,
the value its result binds, the further results' values and whether it publishes them. -/
structure CallAt where
  block : Nat
  ord : Nat
  callee : Nat
  index : Nat
  dst : Option Nat
  extras : List (Option Nat)
  published : Bool

/-- The internal calls of a function, by block then position. -/
def mirCalls (fn : SolarTV.MIR.Lowered.Function) : List CallAt := Id.run do
  let mut out := #[]
  let mut bi := 0
  for blk in fn.blocks do
    let mut k := 0
    let mut i := 0
    for ins in blk.insts do
      match ins with
      | .call dst callee _ extras publish =>
        out := out.push { block := bi, ord := k, callee, index := i, dst, extras,
                          published := publish.isSome }
        k := k + 1
      | _ => pure ()
      i := i + 1
    bi := bi + 1
  return out.toList

/-- The callee of a tail call. -/
def tailCallee? : Terminator → Option Nat
  | .tailCall f _ => some f
  | _ => none

/-- Edges `f → g` of internal calls and tail calls, per function in order. -/
def callGraph (m : MirModule) : Array (List Nat) :=
  m.functions.toArray.map fun fn =>
    let calls := (mirCalls fn).map (·.callee)
    let tails := fn.blocks.filterMap (tailCallee? ·.term)
    (calls ++ tails).eraseDups

/-- The functions that can reach themselves through calls, in order. -/
def recursiveFns (m : MirModule) : List Nat := Id.run do
  let edges := callGraph m
  let mut out := #[]
  for f in [0:edges.size] do
    let mut seen : Array Nat := #[]
    let mut work := edges[f]!
    -- Each function enters `seen` once, so the walk ends within this many steps.
    for _ in [0:(edges.size + 1) * (edges.foldl (· + ·.length) 0 + 1) + 1] do
      match work with
      | [] => break
      | g :: rest =>
        work := rest
        if seen.contains g || g ≥ edges.size then continue
        seen := seen.push g
        work := edges[g]! ++ work
    if seen.contains f then out := out.push f
  return out.toList

/-- The blocks a terminator may go to. -/
def succs : Terminator → List Nat
  | .jump t => [t]
  | .branch _ y n => [y, n]
  | .switch _ d cases => d :: cases.map (·.2)
  | _ => []

/-- Whether a depth-first walk from block 0 finds a back edge: a loop header. -/
def hasLoop (fn : SolarTV.MIR.Lowered.Function) : Bool := Id.run do
  let n := fn.blocks.length
  if n == 0 then return false
  let succ : Array (List Nat) :=
    fn.blocks.toArray.map fun b => (succs b.term).filter (· < n)
  -- color: 0 unseen, 1 on the walk, 2 done; an explicit stack of (block, successors left).
  let mut color := (Array.replicate n 0).set! 0 1
  let mut stack : List (Nat × List Nat) := [(0, succ[0]!)]
  let mut heads := false
  for _ in [0:(n + 1) * (n + 1) + succ.foldl (· + ·.length) 0 + 1] do
    match stack with
    | [] => break
    | (b, []) :: rest =>
      color := color.set! b 2
      stack := rest
    | (b, m :: ms) :: rest =>
      stack := (b, ms) :: rest
      if color[m]! == 1 then heads := true
      else if color[m]! == 0 then
        color := color.set! m 1
        stack := (m, succ[m]!) :: stack
  return heads

/-- The `k`-th call of block `b` of a function. -/
def callSite? (fn : SolarTV.MIR.Lowered.Function) (b k : Nat) : Option CallAt :=
  (mirCalls fn).find? fun c => c.block == b && c.ord == k

/-- What `shape` finds: `F`, its recursive call sites and its outer call sites. -/
structure Shape where
  F : Nat
  sites : List Site
  outer : List Site
  deriving BEq, Repr, Inhabited

/-- `F`, its recursive call sites `(F, block, ordinal)` and its outer call sites, or a refusal.
`names` are the exporter's function names (the module's values do not hold them). -/
def shape (passName : String) (m : MirModule) (names : List String) : InferM Shape := do
  let name (f : Nat) : String := names[f]?.getD s!"f{f}"
  let funcs := m.functions.toArray
  let rec_ := recursiveFns m
  unless rec_.length == 1 do
    unsupported s!"{passName}: mutual recursion ({", ".intercalate (rec_.map fun f => "@" ++ name f)})"
  let F := rec_.head!
  let fn := funcs[F]!
  if fn.blocks.any (fun b => tailCallee? b.term == some F) then
    unsupported s!"{passName}: a recursive tail call in @{name F}"
  for g in [0:funcs.size] do
    if !funcs[g]!.blocks.isEmpty && hasLoop funcs[g]! then
      unsupported s!"{passName}: a loop in @{name g} beside recursion"
  if (mirCalls fn).any (·.callee != F) then
    unsupported s!"{passName}: @{name F} calls other functions than itself"
  let sites : List Site := (mirCalls fn).filterMap fun c =>
    if c.callee == F then some (F, c.block, c.ord) else none
  let mut outer : Array Site := #[]
  for f in [0:funcs.size] do
    if f == F then continue
    for c in mirCalls funcs[f]! do
      if c.callee == F then outer := outer.push (f, c.block, c.ord)
  let called := funcs.toList.flatMap fun g => (mirCalls g).map (·.callee)
  for (f, _, _) in outer do
    if called.contains f then
      unsupported s!"{passName}: the caller @{name f} of a recursive function is itself called"
  for (f, b, k) in sites ++ outer.toList do
    let some c := callSite? funcs[f]! b k | unsupported s!"{passName}: no call {k} in bb{b}"
    unless c.extras.isEmpty do unsupported s!"{passName}: a recursive call with several results"
    if c.published then unsupported s!"{passName}: a recursive call that publishes its results"
  if fn.params.isEmpty then
    unsupported s!"{passName}: a recursive function without parameters"
  return { F, sites, outer := outer.toList }

/-- The value a call site's result binds, if any. -/
def dstOf (m : MirModule) (s : Site) : Option Nat :=
  let (f, b, k) := s
  (m.functions[f]?.bind fun fn => callSite? fn b k).bind (·.dst)


/-! ## Liveness of values after a call (for lowered MIR on both sides) -/

def opVals : List Operand → List Nat
  | [] => []
  | .value n :: rest => n :: opVals rest
  | .const _ :: rest => opVals rest

/-- The values an instruction reads. -/
def instUses : Inst → List Nat
  | .pure _ _ args => opVals args
  | .effect _ _ args => opVals args
  | .ne _ a b => opVals [a, b]
  | .assume _ _ args => opVals args
  | .word _ a => opVals [a]
  | .call _ _ args _ _ => opVals args
  | .low _ _ a => opVals [a]
  | .select _ c y n => opVals [c, y, n]
  | .heapFloor _ _ => []
  | .alloc _ _ => []

/-- The values an instruction binds. -/
def instDefs : Inst → List Nat
  | .pure d _ _ | .ne d _ _ | .word d _ | .low d _ _ | .select d _ _ _ | .heapFloor d _ | .alloc d _ => [d]
  | .effect d _ _ => d.toList
  | .call d _ _ extras _ => d.toList ++ extras.filterMap id
  | .assume .. => []

/-- The values a terminator reads. -/
def termUses : Terminator → List Nat
  | .branch c _ _ => opVals [c]
  | .ret o s | .revert o s => opVals [o, s]
  | .switch k _ cases => opVals (k :: cases.map (·.1))
  | .tailCall _ args => opVals args
  | .leave vs => opVals vs
  | _ => []

/-- Values live on entry to each block (before its phis bind), to a fixed point. -/
def liveness (fn : SolarTV.MIR.Lowered.Function) : Array (List Nat) := Id.run do
  let blocks := fn.blocks.toArray
  let n := blocks.size
  let mut upward := Array.replicate n ([] : List Nat)
  let mut defs := Array.replicate n ([] : List Nat)
  for i in [0:n] do
    let blk := blocks[i]!
    let mut seen := blk.phis.map (·.1)
    let mut up : List Nat := []
    for ins in blk.insts do
      up := up ++ (instUses ins).filter (!seen.contains ·)
      seen := seen ++ instDefs ins
    up := up ++ (termUses blk.term).filter (!seen.contains ·)
    upward := upward.set! i up.eraseDups
    defs := defs.set! i seen
  let mut live := Array.replicate n ([] : List Nat)
  -- Each round only grows the sets, which are bounded by the values the function names.
  for _ in [0:n * (blocks.foldl (fun a b => a + b.insts.length + b.phis.length + 2) 0) + 2] do
    let mut changed := false
    for i in [0:n] do
      let mut out : List Nat := []
      for s in succs blocks[i]!.term do
        if s < n then out := out ++ live[s]! ++ edgeVals blocks s i
      let new := (upward[i]! ++ out.filter (!defs[i]!.contains ·)).eraseDups
      if new.length != live[i]!.length || new.any (!live[i]!.contains ·) then
        live := live.set! i new
        changed := true
    if !changed then break
  return live
where
  /-- The values the phis of block `s` read from predecessor `p`. -/
  edgeVals (blocks : Array SolarTV.MIR.Lowered.Block) (s p : Nat) : List Nat :=
    blocks[s]!.phis.flatMap fun (_, inc) => opVals (inc.filterMap fun (q, op) => if q == p then some op else none)

/-- The caller's values the code after a call reads, but for those the call binds. -/
def liveAfterCall (fn : SolarTV.MIR.Lowered.Function) (s : Site) : List Nat := Id.run do
  let (_, b, k) := s
  let some c := callSite? fn b k | return []
  let blocks := fn.blocks.toArray
  let live := liveness fn
  let blk := blocks[b]!
  let mut out : List Nat := []
  for t in succs blk.term do
    if t < blocks.size then out := out ++ live[t]! ++ liveness.edgeVals blocks t b
  out := out ++ termUses blk.term
  for ins in (blk.insts.drop (c.index + 1)).reverse do
    out := out.filter (!(instDefs ins).contains ·)
    out := out ++ instUses ins
  match blk.insts[c.index]? with
  | some ins => out := out.filter (!(instDefs ins).contains ·)
  | none => pure ()
  return out.eraseDups

/-- Sorted, without duplicates. -/
def sortNub (l : List Nat) : List Nat := (l.eraseDups.toArray.qsort (· < ·)).toList

/-! ## The schedule map (Schedule.json) -/

structure SchedBlock where
  block : Nat
  start : Option (List Nat) := none
  layout : List String := []
  deriving FromJson, ToJson, Inhabited

structure SchedCall where
  block : Option Nat := none
  «return» : Nat
  below : List String := []
  deriving FromJson, ToJson, Inhabited

structure SchedFn where
  function : Nat
  rebuilt : Bool := false
  unsupported : Option String := none
  blocks : List SchedBlock := []
  calls : List SchedCall := []
  deriving FromJson, ToJson, Inhabited

/-- The exporter's schedule map: per function, where its blocks start in the EVM IR, their entry
stack layouts, and per internal call its return block and the words below its arguments. -/
structure Schedule where
  functions : List SchedFn
  deriving FromJson, ToJson, Inhabited

/-- A stack symbol of the schedule: the return label, or a value's word. -/
inductive Sym where
  | ret
  | v (n : Nat)
  deriving BEq, Repr, Inhabited

/-- `ret` or `vN`, else none. -/
def Sym.parse? (x : String) : Option Sym :=
  if x == "ret" then some .ret
  else if x.startsWith "v" then
    let d := (x.drop 1).toString
    if !d.isEmpty && d.all Char.isDigit then some (.v d.toNat!) else none
  else none

def Sym.word? : Sym → Option Nat
  | .ret => none
  | .v n => some n

/-- `F`'s entry, the return blocks of its call sites and the words below each frame in one EVM IR
program (top of the stack first), by positions in the program. -/
structure EvmView where
  entry : Nat
  entryLayout : List Sym
  ret : List (Site × Nat)
  below : List (Site × List Sym)
  deriving Inhabited

def EvmView.retOf (v : EvmView) (s : Site) : Nat := ((v.ret.find? (·.1 == s)).map (·.2)).getD 0
def EvmView.belowOf (v : EvmView) (s : Site) : List Sym :=
  ((v.below.find? (·.1 == s)).map (·.2)).getD []

/-- The view of one EVM IR program whose blocks carry the exporter's block numbers `ids`. -/
def EvmView.make (passName : String) (ids : List Nat) (schedule : Schedule) (sh : Shape) :
    InferM EvmView := do
  let pos (ident : Nat) (what : String) : InferM Nat := do
    unless ids.count ident == 1 do
      unsupported s!"{passName}: {what} bb{ident} is not one block of the program"
    return ids.idxOf ident
  let fmap (f : Nat) := schedule.functions.find? (·.function == f)
  let some fm := fmap sh.F | unsupported s!"{passName}: no schedule map of the recursive function"
  if fm.unsupported.any (!·.isEmpty) || fm.rebuilt then
    unsupported s!"{passName}: no schedule map of the recursive function"
  let some b0 := fm.blocks.find? (·.block == 0)
    | unsupported s!"{passName}: the recursive function's entry starts no scheduled block"
  let some st := b0.start
    | unsupported s!"{passName}: the recursive function's entry starts no scheduled block"
  unless st.length ≥ 2 && st[1]! == 0 do
    unsupported s!"{passName}: the recursive function's entry starts no scheduled block"
  let entry ← pos st[0]! "the recursive function's entry"
  let entryRaw := b0.layout.reverse
  let mut ret := #[]
  let mut belowRaw : Array (Site × List String) := #[]
  for s in sh.sites ++ sh.outer do
    let (f, b, k) := s
    let calls := (((fmap f).map (·.calls)).getD []).filter (·.block == some b)
    unless k < calls.length do
      unsupported s!"{passName}: the schedule map records no return of a call in bb{b}"
    ret := ret.push (s, ← pos calls[k]!.return "the return block")
    belowRaw := belowRaw.push (s, calls[k]!.below.reverse)
  for x in entryRaw do
    if (Sym.parse? x).isNone then unsupported s!"{passName}: the entry layout holds {x}"
  if entryRaw.count "ret" != 1 then
    unsupported s!"{passName}: the entry layout holds no return address"
  for s in sh.sites do
    let bl := ((belowRaw.find? (·.1 == s)).map (·.2)).getD []
    if bl.count "ret" != 1 then
      unsupported s!"{passName}: a recursive call keeps no return address below it"
  for s in sh.outer do
    let bl := ((belowRaw.find? (·.1 == s)).map (·.2)).getD []
    if bl.contains "ret" then
      unsupported s!"{passName}: an outer caller keeps a return address"
  for (_, bl) in belowRaw do
    for x in bl do
      if (Sym.parse? x).isNone then unsupported s!"{passName}: a call keeps {x} below its arguments"
  return { entry, entryLayout := entryRaw.filterMap Sym.parse?, ret := ret.toList,
           below := belowRaw.toList.map fun (s, bl) => (s, bl.filterMap Sym.parse?) }

/-- The words of stack symbols, sorted and without duplicates. -/
def wordVars (bls : List (List Sym)) : List Nat :=
  ((bls.flatten.filterMap Sym.word?).eraseDups.toArray.qsort (· < ·)).toList

/-- The stack below a frame of the recursive function, plus the measure's words for the frames it
may still push, stays under this bound: 40 words below the EVM's 1024. -/
def BOUND : Nat := 1024 - 40

/-- The measure (the parameter of `F` every recursive call site keeps below its arguments, in
every view) and `w`, the most words a recursive frame keeps. -/
def measure (passName : String) (views : List EvmView) (sh : Shape) :
    InferM (Option Nat × Nat) := do
  let mut mp : Option Nat := none
  if let v0 :: _ := views then
    for cand in v0.entryLayout.filterMap Sym.word? do
      if views.all (fun v => sh.sites.all fun s => (v.belowOf s).contains (.v cand)) then
        mp := some cand
        break
    if mp.isNone then
      unsupported s!"{passName}: no parameter of the recursive function is kept below every recursive call (no measure)"
  let w := (views.flatMap fun v => sh.sites.map fun s => (v.belowOf s).length).foldl max 0
  return (mp, w)

/-! ## Inputs that the stage values do not hold -/

/-- What the exporter knows beyond the stage values: the functions' names, each pass's name by
the stage definition it writes, each EVM IR program's block numbers, and the schedule map. -/
structure Input where
  names : List String
  passes : List (String × String)
  ids : List (String × List Nat)
  schedule : Option Schedule := none
  deriving Inhabited

/-- The input file as it is written: the passes and block numbers as objects keyed by the stage
definition. -/
structure InputJ where
  names : List String
  passes : Std.TreeMap String String compare
  ids : Option (Std.TreeMap String (List Nat) compare) := none
  schedule : Option Schedule := none
  deriving FromJson

instance : FromJson Input where
  fromJson? j := do
    let i : InputJ ← fromJson? j
    return { names := i.names, passes := i.passes.toList, ids := (i.ids.map (·.toList)).getD [],
             schedule := i.schedule }

def Input.passOf (i : Input) (d : String) : String := ((i.passes.find? (·.1 == d)).map (·.2)).getD d
def Input.idsOf? (i : Input) (d : String) : Option (List Nat) := (i.ids.find? (·.1 == d)).map (·.2)

end Certify.Rec.Cuts
