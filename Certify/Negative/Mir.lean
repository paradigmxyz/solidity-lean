import Std.Data.HashSet
import Certify.Negative.Diff
import Certify.Negative.Evm

/-! # The cases of a lowered MIR pass: what it wrote

A pass's cases edit only code the pass wrote: the lines of its output that the line matching of
its input and output (`Diff.lean`) does not pair with input lines. The lines are those of the
stage module as the exporter lays it out (`lean_stages.rs`: a function's comment and header, each
block's comment, phi list, instructions and terminator), each a key that is equal exactly when two
lines of text are; the cases then read and change the values the lines hold. They pick what
`negative.sh` picked: the first branch the pass wrote taken the other way, else ...; the first
cast or select; the first phi it added in live code (blocks only a lowered fact's failure edge
reaches never run); the first pure operation it added. -/

namespace Certify.Negative

open Lean Meta Elab Term

/-- Where a line's value is. -/
inductive Loc where
  | none
  | phis (f b : Nat)
  | inst (f b i : Nat)
  | term (f b : Nat)
  deriving BEq, Inhabited

/-- A line of a stage module, up to what makes two lines of text equal. -/
inductive LKey where
  | fixed (k : Nat)
  | marker (stage : Nat)
  | doc (pass : String) (first : Bool)
  | defLine (stage : Nat)
  | entry (e : Expr)
  | fnComment (f : Nat) (unreachable : Bool)
  | params (e : Expr)
  | blocksOpen
  | bb (b : Nat)
  | phis (e : Expr)
  | noInsts
  | inst (e : Expr) (first last : Bool)
  /-- `suffix`: 0 `⟩,`, 1 `⟩] },`, 2 `⟩] }] }`, 3 `⟩],` (the entry heap follows). -/
  | term (e : Expr) (suffix : Nat)
  | heap (e : Expr) (lastFn : Bool)
  | emptyFn (lastFn : Bool)
  | blank
  deriving BEq, Hashable, Inhabited

structure Line where
  key : LKey
  loc : Loc := .none
  fn : Option (Nat × Bool) := none
  bb : Option Nat := none
  deriving Inhabited

/-- The line's key with what `strip().lstrip("[⟨").rstrip(",]⟩")` removes removed. -/
def LKey.strip : LKey → LKey
  | .inst e _ _ => .inst e false false
  | .phis e => if (listElems? e).any (·.isEmpty) then .blank else .phis e
  | .noInsts => .blank
  | .term e s => .term e (if s == 3 then 0 else s)
  | k => k

/-- Lines the pass may have written (they start with spaces and are no comment). -/
def LKey.writable : LKey → Bool
  | .entry _ | .fixed 3 | .params _ | .blocksOpen | .phis _ | .noInsts | .inst .. | .term .. | .heap .. | .emptyFn _ => true
  | _ => false

def isSome (e : Expr) : Bool := head? e == some "some"

/-- The lines of a stage module holding `m`. -/
def linesOf (m : Mir) (stage : Nat) (pass : String) : Array Line := Id.run do
  let mut ls : Array Line := #[]
  ls := ls ++ #[{ key := .marker stage }, { key := .fixed 0 }, { key := .blank }, { key := .fixed 1 }, { key := .blank },
    { key := .fixed 2 }, { key := .blank }, { key := .doc pass (stage == 0) }, { key := .defLine stage },
    { key := .entry m.entry }, { key := .fixed 3 }]
  let n := m.fns.size
  let mut ctx : Option (Nat × Bool) := none
  let mut bbc : Option Nat := none
  for f in [0:n] do
    let fn := m.fns[f]!
    let lastFn := f + 1 == n
    if fn.blocks.isEmpty then
      ctx := some (f, true)
      bbc := none
      ls := ls.push { key := .fnComment f true, fn := ctx, bb := bbc }
      ls := ls.push { key := .emptyFn lastFn, fn := ctx, bb := bbc }
      continue
    ctx := some (f, false)
    bbc := none
    ls := ls.push { key := .fnComment f false, fn := ctx, bb := bbc }
    ls := ls.push { key := .params fn.params, fn := ctx, bb := bbc }
    ls := ls.push { key := .blocksOpen, fn := ctx, bb := bbc }
    let heap := isSome fn.entryHeap
    for b in [0:fn.blocks.size] do
      let blk := fn.blocks[b]!
      bbc := some b
      ls := ls.push { key := .bb b, fn := ctx, bb := bbc }
      ls := ls.push { key := .phis blk.phis, loc := .phis f b, fn := ctx, bb := bbc }
      if blk.insts.isEmpty then
        ls := ls.push { key := .noInsts, fn := ctx, bb := bbc }
      for i in [0:blk.insts.size] do
        ls := ls.push { key := .inst blk.insts[i]! (i == 0) (i + 1 == blk.insts.size), loc := .inst f b i, fn := ctx, bb := bbc }
      let lastB := b + 1 == fn.blocks.size
      let suffix := if !lastB then 0 else if heap then 3 else if lastFn then 2 else 1
      ls := ls.push { key := .term blk.term suffix, loc := .term f b, fn := ctx, bb := bbc }
      if lastB && heap then
        ls := ls.push { key := .heap fn.entryHeap lastFn, fn := ctx, bb := bbc }
  ls := ls.push { key := .blank, fn := ctx, bb := bbc }
  ls := ls.push { key := .fixed 4, fn := ctx, bb := bbc }
  return ls

def Mir.at (m : Mir) : Loc → Option Expr
  | .phis f b => some m.fns[f]!.blocks[b]!.phis
  | .inst f b i => some m.fns[f]!.blocks[b]!.insts[i]!
  | .term f b => some m.fns[f]!.blocks[b]!.term
  | .none => none

def Mir.set (m : Mir) (loc : Loc) (e : Expr) : Mir :=
  match loc with
  | .phis f b => m.modifyBlock f b fun blk => { blk with phis := e }
  | .inst f b i => m.modifyBlock f b fun blk => { blk with insts := blk.insts.set! i e }
  | .term f b => m.modifyBlock f b fun blk => { blk with term := e }
  | .none => m

/-- The first subterm (pre-order, arguments left to right) that `p` reads. -/
partial def firstMatch? (p : Expr → Option α) (e : Expr) : Option α :=
  match p e with
  | some a => some a
  | none => e.consumeMData.getAppArgs.findSome? (firstMatch? p)

def constVal? (e : Expr) : Option Nat :=
  if isCtor e "Operand" "const" then (args e)[0]?.bind natLit? else none

/-- What the input and output of a pass are, matched. -/
structure PassCtx where
  inp : Mir
  out : Mir
  before : Array Line
  after : Array Line
  wrote : Array Nat
  replaced : Std.HashMap Nat (Array Nat)
  inputPhis : Std.HashSet Expr

def PassCtx.of (inp out : Mir) (si so : Nat) (pi po : String) : PassCtx := Id.run do
  let before := linesOf inp si pi
  let after := linesOf out so po
  let mut ids : Std.HashMap LKey Nat := {}
  let mut a := #[]
  let mut b := #[]
  for l in before do
    let k := ids.getD l.key ids.size
    ids := ids.insert l.key k
    a := a.push k
  for l in after do
    let k := ids.getD l.key ids.size
    ids := ids.insert l.key k
    b := b.push k
  let ops := Diff.opcodes a b
  let mut wrote := #[]
  let mut replaced : Std.HashMap Nat (Array Nat) := {}
  for op in ops do
    if op.tag == .replace || op.tag == .insert then
      for j in [op.j1:op.j2] do
        if after[j]!.key.writable then wrote := wrote.push j
    if op.tag == .replace then
      for j in [op.j1:op.j2] do
        replaced := replaced.insert j ((List.range (op.i2 - op.i1)).toArray.map (· + op.i1))
  let mut inputPhis : Std.HashSet Expr := {}
  for f in inp.fns do
    for blk in f.blocks do
      for ph in (listElems? blk.phis).getD #[] do inputPhis := inputPhis.insert ph
  return { inp, out, before, after, wrote, replaced, inputPhis }

/-- A rule: on line `j`, the edited module and what changed, if the line has its code. -/
abbrev Rule := PassCtx → Nat → TermElabM (Option (Mir × String))

def ruleBranch : Rule := fun c j => do
  let l := c.after[j]!
  let some t := c.out.at l.loc | return none
  unless isCtor t "Terminator" "branch" do return none
  let as := args t
  if natLit? as[1]! == natLit? as[2]! then return none
  return some (c.out.set l.loc (setArg (setArg t 1 as[2]!) 2 as[1]!), "a branch it wrote taken the other way")

def ruleFolded : Rule := fun c j => do
  let l := c.after[j]!
  let some t := c.out.at l.loc | return none
  unless isCtor t "Terminator" "jump" do return none
  let some target := (args t)[0]!.consumeMData |> natLit? | return none
  for i in c.replaced.getD j #[] do
    let some bt := c.inp.at c.before[i]!.loc | continue
    if isCtor bt "Terminator" "branch" then
      let (some yes, some no) := (natLit? (args bt)[1]!, natLit? (args bt)[2]!) | continue
      if yes != no && (target == yes || target == no) then
        let other := if target == yes then no else yes
        return some (c.out.set l.loc (setArg t 0 (mkNatLit other)), s!"a folded branch's jump {target} sent to {other}")
  return none

def ruleRead : Rule := fun c j => do
  let l := c.after[j]!
  let some e := c.out.at l.loc | return none
  unless isCtor e "Inst" "effect" && head? (args e)[1]! == some "calldataload" do return none
  let al := (args e)[2]!
  let some xs := listElems? al | return none
  let some ty := listType? al | return none
  unless xs.size == 1 do return none
  let some n := constVal? xs[0]! | return none
  return some (c.out.set l.loc (setArg e 2 (mkListOf ty #[← constO (n + 32)])), s!"a calldata read at {n} moved to {n + 32}")

def ruleConst : Rule := fun c j => do
  let l := c.after[j]!
  let some e := c.out.at l.loc | return none
  let some n := firstMatch? constVal? e | return none
  let r ← constO (n + 1)
  let some e' := replaceFirst (fun x => if isCtor x "Operand" "const" then some r else none) e | return none
  return some (c.out.set l.loc e', s!"a constant {n} as {n + 1}")

def ruleCast : Rule := fun c j => do
  let l := c.after[j]!
  let some e := c.out.at l.loc | return none
  unless isCtor e "Inst" "word" do return none
  let v := if constVal? (args e)[1]! == some 1 then 0 else 1
  return some (c.out.set l.loc (setArg e 1 (← constO v)), s!"a cast as the constant {v}")

def ruleSelect : Rule := fun c j => do
  let l := c.after[j]!
  let some e := c.out.at l.loc | return none
  unless isCtor e "Inst" "select" do return none
  let as := args e
  if as[2]! == as[3]! then return none
  return some (c.out.set l.loc (setArg (setArg e 2 as[3]!) 3 as[2]!), "a select's arms swapped")

/-- A phi with two inputs, value or constant, that the input does not have, its inputs swapped. -/
def phiSwap? (c : PassCtx) (ph : Expr) : Option Expr := do
  let as := args ph
  guard (as.size == 4)
  let armsE := as[3]!
  let arms ← listElems? armsE
  let ty ← listType? armsE
  guard (arms.size == 2)
  let a0 := args arms[0]!
  let a1 := args arms[1]!
  guard (a0.size == 4 && a1.size == 4)
  guard ((head? a0[3]! == some "value" || head? a0[3]! == some "const") && (head? a1[3]! == some "value" || head? a1[3]! == some "const"))
  guard (!c.inputPhis.contains ph && a0[3]! != a1[3]!)
  let arms' := #[setArg arms[0]! 3 a1[3]!, setArg arms[1]! 3 a0[3]!]
  return setArg ph 3 (mkListOf ty arms')

def rulePhi : Rule := fun c j => do
  let l := c.after[j]!
  let .phis .. := l.loc | return none
  let some e := c.out.at l.loc | return none
  let some phs := listElems? e | return none
  let some ty := listType? e | return none
  for k in [0:phs.size] do
    if let some ph' := phiSwap? c phs[k]! then
      return some (c.out.set l.loc (mkListOf ty (phs.set! k ph')), "a phi it added with its inputs swapped")
  return none

def hasPhi (c : PassCtx) (lines : Array Nat) : Bool :=
  lines.any fun j =>
    match c.after[j]!.loc, c.out.at c.after[j]!.loc with
    | .phis .., some e => ((listElems? e).getD #[]).any fun ph => (phiSwap? c ph).isSome
    | _, _ => false

def swapOps : List String := ["lt", "gt", "slt", "sgt", "sub", "div", "sdiv", "mod", "smod", "shl", "shr", "sar"]

def ruleSwap : Rule := fun c j => do
  let l := c.after[j]!
  let some e := c.out.at l.loc | return none
  unless isCtor e "Inst" "pure" do return none
  let op := (args e)[1]!
  unless op.consumeMData.isConst && swapOps.contains ((head? op).getD "") do return none
  let al := (args e)[2]!
  let some xs := listElems? al | return none
  let some ty := listType? al | return none
  unless xs.size == 2 && xs[0]! != xs[1]! do return none
  return some (c.out.set l.loc (setArg e 2 (mkListOf ty #[xs[1]!, xs[0]!])), "a test or subtraction it added with its operands swapped")

def otherOp (s : String) : Option String :=
  [("xor", "and"), ("and", "or"), ("or", "xor"), ("add", "sub"), ("sub", "add"), ("mul", "add"),
   ("lt", "gt"), ("gt", "lt"), ("slt", "sgt"), ("sgt", "slt"), ("shl", "shr"), ("shr", "shl")].lookup s

def ruleOp : Rule := fun c j => do
  let l := c.after[j]!
  let some e := c.out.at l.loc | return none
  unless isCtor e "Inst" "pure" do return none
  let op := (args e)[1]!
  unless op.consumeMData.isConst do return none
  let some o := otherOp ((head? op).getD "") | return none
  return some (c.out.set l.loc (setArg e 1 (renameHead op o)), s!"a pure {(head? op).getD ""} it added as {o}")

/-- Lines of blocks that only the failure edges of lowered facts reach. -/
def deadLines (c : PassCtx) : Std.HashSet Nat := Id.run do
  let mut ranges : Array ((Nat × Nat) × Nat × Nat) := #[]
  for j in [0:c.after.size] do
    let l := c.after[j]!
    match l.key with
    | .bb b => if let some (f, _) := l.fn then ranges := ranges.push ((f, b), j, j)
    | .fnComment .. => pure ()
    | _ =>
      if l.bb.isSome && !ranges.isEmpty then
        let (k, j1, _) := ranges.back!
        ranges := ranges.pop.push (k, j1, j)
  let find (k : Nat × Nat) := ranges.find? (·.1 == k)
  let mut edges : Std.HashMap (Nat × Nat) (Array Nat) := {}
  for ((f, b), j1, j2) in ranges do
    let mut facts : Array Nat := #[]
    for j in [j1:j2 + 1] do
      let assumed := (c.replaced.getD j #[]).any fun i =>
        match c.inp.at c.before[i]!.loc with
        | some e => isCtor e "Inst" "assume"
        | none => false
      if assumed then
        if let some e := c.out.at c.after[j]!.loc then
          if isCtor e "Inst" "pure" || isCtor e "Inst" "ne" then
            if let some d := natLit? (args e)[0]! then facts := facts.push d
    let mut ts : Array Nat := #[]
    for j in [j1:j2 + 1] do
      match c.after[j]!.loc with
      | .term .. =>
        let t := (c.out.at c.after[j]!.loc).get!
        let as := args t
        if isCtor t "Terminator" "jump" then ts := ts ++ (as[0]?.bind natLit?).toArray
        else if isCtor t "Terminator" "branch" then
          let cond := as[0]!
          let onFact := head? cond == some "value" && ((args cond)[0]?.bind natLit?).any facts.contains
          if onFact then ts := ts ++ (natLit? as[2]!).toArray
          else ts := ts ++ (natLit? as[1]!).toArray ++ (natLit? as[2]!).toArray
        else if isCtor t "Terminator" "switch" then
          ts := ts ++ (natLit? as[1]!).toArray
          for cs in (listElems? as[2]!).getD #[] do
            ts := ts ++ ((args cs)[3]?.bind natLit?).toArray
      | _ => pure ()
    edges := edges.insert (f, b) ts
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut todo : Array (Nat × Nat) := ranges.filterMap fun (k, _, _) => if k.2 == 0 then some k else none
  let mut fuel := ranges.size * ranges.size + ranges.size + 1
  while !todo.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let k := todo.back!
    todo := todo.pop
    if seen.contains k || (find k).isNone then continue
    seen := seen.insert k
    todo := todo ++ (edges.getD k #[]).map (k.1, ·)
  let mut dead : Std.HashSet Nat := {}
  for (k, j1, j2) in ranges do
    if !seen.contains k then
      for j in [j1:j2 + 1] do dead := dead.insert j
  return dead

/-- The case of kind `wrote`, `cast`, `phi` or `op` of a pass. -/
def passCase (c : PassCtx) (kind : String) : TermElabM (Except String (Mir × String)) := do
  let keyed (l : Line) := (l.fn, l.bb, l.key.strip)
  let moved : Std.HashSet (Option (Nat × Bool) × Option Nat × LKey) :=
    c.before.foldl (init := {}) fun s l => s.insert (keyed l)
  let fresh := c.wrote.filter fun j => !moved.contains (keyed c.after[j]!)
  let (lines, rules) : Array Nat × List Rule := match kind with
    | "wrote" => (c.wrote, [ruleBranch, ruleFolded, ruleRead, ruleConst])
    | "cast" => (c.wrote, [ruleCast, ruleSelect])
    | "phi" =>
      let dead := deadLines c
      let live := fresh.filter (!dead.contains ·)
      (live, if hasPhi c fresh && !hasPhi c live then [rulePhi, ruleSwap] else [rulePhi])
    | _ => (fresh, [ruleOp])
  for rule in rules do
    for j in lines do
      if let some r ← rule c j then
        return .ok (r.1, s!"line {j + 1}: {r.2}")
  return .error "no such code in the lines the pass wrote"

end Certify.Negative
