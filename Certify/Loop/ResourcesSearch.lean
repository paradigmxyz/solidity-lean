import Certify.Stages.Instr

/-!
# The block-fact search of a counted loop's fixed-fuel proof

The symbolic search that decides what certify_loop_resources states: from the final EVM IR (each
instruction classified by Certify.Stages.Tag), the call's facts (selector, argument count, no
value) and the loop's numbers (header, B, X, E), it runs every path of the entry, of an iteration
and of the exit block by block over symbolic words, and returns

* the block facts: a block entered with a stack of variables and literals under one hypothesis per
  branch it takes, ending at a successor with a stack of words, or halting;
* the three proof paths of Measured.loops_of (iteration, exit, entry), each a tree of block
  facts, case splits on branch words, returns to the header and halting blocks;
* the loop's shape (a guard and a measure of header stacks) and how the measure is bounded on
  entry (a call argument, an initial storage word or a literal).

The shapes are tried in order (down, dec, up, then rotated at every header word); the first
whose every path closes is the result, and when none does every shape's reason is given. Refusals
carry the reasons of the generator this replaces (solar's tools/certify/loop_resources.py) word
for word.

Nothing here is trusted: the command states each fact and path, sym_exec proves every fact and
the kernel checks every path, so a wrong search is a refusal or a failed declaration, never a weaker
statement.
-/

namespace Certify.Loop.Search

open Certify.Stages

def WORD : Nat := 2 ^ 256

/-! ## Symbolic words -/

/-- A symbolic word: a literal, a stack variable, an operation, a calldata word, a storage word
of a named state, the call's value or its calldata size. -/
inductive SW where
  | lit (n : Nat)
  | var (x : String)
  | op (f : String) (args : List SW)
  | cdw (a : SW)
  | sload (st : String) (key : SW)
  | cv
  | cds
  deriving BEq, Repr, Inhabited

def lit (n : Nat) : SW := .lit (n % WORD)

def binOps : List String :=
  ["add", "sub", "mul", "div", "lt", "gt", "eq", "and", "or", "xor", "shl", "shr", "byte"]

def unOps : List String := ["iszero", "not"]

def SW.isAtom : SW → Bool
  | .lit _ | .var _ => true
  | _ => false

/-- The generator's rendering of a literal: hexadecimal from 2 ^ 16, else decimal. -/
def litText (n : Nat) : String :=
  if n ≥ 2 ^ 16 then "0x" ++ (Nat.toDigits 16 n).asString else toString n

/-- The Lean text of a word (the generator's render), used in refusal reasons. -/
partial def SW.render : SW → String
  | .lit n => litText n
  | .var x => x
  | .op f args =>
    let as := args.map fun a => if a.isAtom then a.render else "(" ++ a.render ++ ")"
    "EvmRules.Evm." ++ f ++ " " ++ " ".intercalate as
  | .cdw a => "calldataWord call " ++ (if a.isAtom then a.render else "(" ++ a.render ++ ")")
  | .sload st a => st ++ ".storage " ++ (if a.isAtom then a.render else "(" ++ a.render ++ ")")
  | .cv => "BitVec.ofNat 256 call.callvalue"
  | .cds => "BitVec.ofNat 256 call.calldata.size"

/-- The call's facts: its value, calldata size and selector, when known. -/
structure Facts where
  cv : Option Nat := none
  cds : Option Nat := none
  sel : Option Nat := none
  deriving Inhabited

def isSelWord (e : SW) : Bool :=
  match e with
  | .op "shr" [.lit 224, .cdw (.lit 0)] => true
  | _ => false

def binVal (name : String) (a b : Nat) : Option Nat :=
  match name with
  | "add" => some ((a + b) % WORD)
  | "sub" => some ((a + WORD - b) % WORD)
  | "mul" => some ((a * b) % WORD)
  | "div" => some (if b == 0 then 0 else a / b)
  | "lt" => some (if a < b then 1 else 0)
  | "gt" => some (if a > b then 1 else 0)
  | "eq" => some (if a == b then 1 else 0)
  | "and" => some (a &&& b)
  | "or" => some (a ||| b)
  | "xor" => some (a ^^^ b)
  | "shl" => some (if a < 256 then (b <<< a) % WORD else 0)
  | "shr" => some (if a < 256 then b >>> a else 0)
  | "iszero" => some (if a == 0 then 1 else 0)
  | "not" => some (WORD - 1 - a)
  | _ => none

/-- The value of a word under the call's facts, or none. -/
partial def evaluate (e : SW) (f : Facts) : Option Nat :=
  match e with
  | .lit n => some n
  | .cv => f.cv
  | .cds => f.cds
  | .op name args =>
    if isSelWord e then f.sel else do
    let vs ← args.mapM (evaluate · f)
    binVal name (vs.headD 0) (vs.getD 1 0)
  | _ => none

/-- The names of the call's facts a word's evaluation reads (hcv, hsz, hsel). -/
partial def factsOf (e : SW) : List String :=
  match e with
  | .cv => ["hcv"]
  | .cds => ["hsz"]
  | .op _ args => if isSelWord e then ["hsel"] else args.foldl (fun acc a => acc ++ factsOf a) []
  | _ => []

/-! ## Instructions as the generator names them -/

def pyStr (s : String) : String := "'" ++ s ++ "'"

/-- An instruction as the generator's tuple prints it, for refusal reasons. -/
def tagText : Tag → String
  | .push v => s!"('push', {v})"
  | .dup i => s!"('dup', {i})"
  | .swap i => s!"('swap', {i})"
  | .stack n => s!"('stack', {pyStr n})"
  | .store => "('store',)"
  | .load => "('load',)"
  | .mem n => s!"('mem', {pyStr n})"
  | .log t a => s!"('log', {t}, {a})"
  | .env n a => s!"('env', {pyStr n}, {a})"
  | .effect n a => s!"('effect', {pyStr n}, {a})"
  | .jump t => s!"('jump', {t})"
  | .jumpi t => s!"('jumpi', {t})"
  | .pushLabel t => s!"('pushLabel', {t})"
  | .jumpDyn => "('jumpDyn',)"
  | .jumpiDyn => "('jumpiDyn',)"
  | .stop => "('stop',)"
  | .ret => "('ret',)"
  | .revert => "('revert',)"
  | .staticcall => "('other', '.effect (.call .staticcall) 6')"
  | .other => "('other', '?')"

/-! ## One path through a block -/

/-- A branch of a path: its word, whether it is taken (none: undecided), whether the call's
facts decided it. -/
abbrev Jumpi := SW × Option Bool × Bool

/-- How a block's path ends. -/
inductive End where
  | goto (b : Nat) (st : List SW)
  | halt
  deriving BEq, Repr, Inhabited

abbrev M := Except String

def stTake (st : List SW) (i : Nat) : M SW :=
  match st[i]? with
  | some e => pure e
  | none => throw s!"internal: stack index {i} out of range"

def pop1 (st : List SW) : M (SW × List SW) :=
  match st with
  | x :: r => pure (x, r)
  | [] => throw "internal: pop from an empty stack"

/-- run_path: the block on one path; choices says, for each undecided branch in order, whether
it is taken. A storage read sees the block's own earlier writes at literal slots; a read the
writes could alias is refused. -/
def runPath (instrs : Array Tag) (stack : List SW) (state : String) (facts : Facts)
    (choices : List Bool) : M (List Jumpi × Option End) := do
  let mut st := stack
  let mut js : Array Jumpi := #[]
  let mut ci := 0
  let mut stored : List (Nat × SW) := []
  let mut computed := false
  for ins in instrs do
    match ins with
    | .push v => st := lit v :: st
    | .dup i => st := (← stTake st i) :: st
    | .swap i =>
      let j := i + 1
      let a ← stTake st 0
      let b ← stTake st j
      st := (st.set 0 b).set j a
    | .stack name =>
      if name == "pop" then st := (← pop1 st).2
      else if name == "calldatasize" then st := .cds :: st
      else if binOps.contains name then
        let (a, r) ← pop1 st
        let (b, r) ← pop1 r
        st := .op name [a, b] :: r
      else if unOps.contains name then
        let (a, r) ← pop1 st
        st := .op name [a] :: r
      else throw s!"stack operation {name}"
    | .effect "callvalue" _ => st := .cv :: st
    | .effect "calldataload" _ =>
      let (a, r) ← pop1 st
      st := .cdw a :: r
    | .effect "sload" _ =>
      let (key, r) ← pop1 st
      match key with
      | .lit k =>
        match stored.lookup k with
        | some v => st := v :: r
        | none =>
          if computed then
            throw "a storage read after a write in the same block, at a slot the write may alias"
          st := .sload state key :: r
      | _ =>
        if computed || !stored.isEmpty then
          throw "a storage read after a write in the same block, at a slot the write may alias"
        st := .sload state key :: r
    | .effect "sstore" _ =>
      let (key, r) ← pop1 st
      let (value, r) ← pop1 r
      st := r
      match key with
      | .lit k => stored := (k, value) :: stored.filter (·.1 != k)
      | _ =>
        stored := []
        computed := true
    | .store =>
      let (_, r) ← pop1 st
      let (_, r) ← pop1 r
      st := r
    | .jump t => return (js.toList, some (.goto t st))
    | .jumpi t =>
      let (c, r) ← pop1 st
      st := r
      let mut taken := false
      match evaluate c facts with
      | some v =>
        js := js.push (c, some (v != 0), true)
        taken := v != 0
      | none =>
        match choices[ci]? with
        | none => return ((js.push (c, none, false)).toList, none)
        | some t =>
          ci := ci + 1
          js := js.push (c, some t, false)
          taken := t
      if taken then return (js.toList, some (.goto t st))
    | .stop | .ret | .revert => return (js.toList, some .halt)
    | i => throw s!"instruction {tagText i}"
  throw "a block falls through"

/-- One outcome of a block: the free choices, the branches and the end. -/
structure Outcome where
  choices : List Bool
  js : List Jumpi
  stop : End
  deriving Inhabited

/-- outcomes: every path through a block, choices enumerated breadth first. -/
partial def outcomes (instrs : Array Tag) (stack : List SW) (state : String) (facts : Facts) :
    M (List Outcome) :=
  go [[]] #[]
where
  go (todo : List (List Bool)) (out : Array Outcome) : M (List Outcome) := do
    match todo with
    | [] => return out.toList
    | ch :: rest =>
      let (js, e) ← runPath instrs stack state facts ch
      match e with
      | none => go (rest ++ [ch ++ [true], ch ++ [false]]) out
      | some e => go rest (out.push { choices := ch, js, stop := e })

/-- The stack with every word that is not a literal replaced by a variable v<i>, and the map
back. -/
def abstract (stack : List SW) : List SW × List SW := Id.run do
  let mut out : Array SW := #[]
  let mut args : Array SW := #[]
  for e in stack do
    match e with
    | .lit _ => out := out.push e
    | _ =>
      out := out.push (.var s!"v{args.size}")
      args := args.push e
  return (out.toList, args.toList)

/-- The proposition a branch's word is cased on (lhs, relation lt or eq, rhs). -/
structure Base where
  lhs : SW
  rel : String
  rhs : SW
  deriving BEq, Repr, Inhabited

/-- base: the proposition and whether the jump is taken when it holds. -/
def base (c : SW) : Base × Bool :=
  match c with
  | .op "lt" [a, b] => ({ lhs := a, rel := "lt", rhs := b }, true)
  | .op "gt" [a, b] => ({ lhs := b, rel := "lt", rhs := a }, true)
  | .op "eq" [a, b] => ({ lhs := a, rel := "eq", rhs := b }, true)
  | .op "iszero" [a] => ({ lhs := a, rel := "eq", rhs := .lit 0 }, true)
  | _ => ({ lhs := c, rel := "eq", rhs := .lit 0 }, false)

/-- A hypothesis: the base proposition, maybe negated. -/
structure Hyp where
  base : Base
  neg : Bool
  deriving BEq, Repr, Inhabited

def hyp (c : SW) (taken : Bool) : Hyp :=
  let (q, pos) := base c
  { base := q, neg := taken != pos }

/-- Whether a decision proves the word w nonzero: a jump on w taken, or on w = 0 not taken. -/
def nonzeroBy (c : SW) (taken : Option Bool) (w : SW) : Bool :=
  (c == w && taken == some true) || (c == .op "iszero" [w] && taken == some false)

/-! ## Block facts and proof paths -/

/-- A block fact: block block entered with entry (variables v0 .. v(nvars-1) and literals)
under hyps, ending at stop; storeReads when it reads storage after writing it. -/
structure Fact where
  name : String
  block : Nat
  nvars : Nat
  entry : List SW
  hyps : List Hyp
  stop : End
  storeReads : Bool
  deriving Repr, Inhabited

/-- Whether a block reads storage after writing it. -/
def readsAfterWrite (instrs : Array Tag) : Bool := Id.run do
  let mut wrote := false
  for i in instrs do
    match i with
    | .effect "sstore" _ => wrote := true
    | .effect "sload" _ => if wrote then return true
    | _ => pure ()
  return false

/-- The proof of a fact's hypothesis at a use: a local name, or simp only [facts]; decide. -/
inductive HP where
  | name (x : String)
  | decided (facts : List String)
  deriving Repr, Inhabited

/-- A fact applied to its hypotheses' proofs. -/
structure App where
  fact : String
  proofs : List HP
  deriving Repr, Inhabited

/-- What closes a path at the header besides the guard. -/
inductive HeadMeas where
  /-- An iteration's lower measure: the lemma, whether its nonzero proof is ne_of_pos hk,
  whether it takes a (by decide) argument. -/
  | step (lem : String) (pos : Bool) (byDecide : Bool)
  /-- The entry's bound, by its index in the entry's bounds. -/
  | bound (i : Nat)
  deriving Repr, Inhabited

/-- A proof path of Measured.loops_of. -/
inductive Node where
  /-- nxt app fun bind => k. -/
  | next (app : App) (bind : String) (k : Node)
  /-- by_cases h : q, the case where q holds first. -/
  | cases (h : String) (q : Base) (yes no : Node)
  /-- A block that halts. -/
  | halt (app : App)
  /-- nxt app fun _ => (the header, with the guard's proof, none for trivial, and the measure's). -/
  | header (app : App) (guard : Option String) (meas : HeadMeas)
  deriving Repr, Inhabited

/-! ## Shapes -/

/-- A guard and a measure of header stacks: kind down, up, rotated or dec; first the header's
first decision when the shape cases on it; taken whether its jump is taken when the loop iterates;
form dec's test (word or pos). -/
structure Shape where
  kind : String
  k : Nat
  j : Option Nat := none
  first : Option SW := none
  taken : Bool := true
  form : String := ""
  deriving Repr, Inhabited

def Shape.text (s : Shape) : String :=
  s!"{s.kind}(k={s.k}, j={match s.j with | some j => toString j | none => "None"})"

def varIdx (x : String) : Nat := (x.toList.drop 1).asString.toNat!

def decTest (c : SW) : Option (Nat × Bool × String) :=
  match c with
  | .var x => some (varIdx x, true, "word")
  | .op "iszero" [.var x] => some (varIdx x, false, "word")
  | .op "gt" [.var x, .lit 0] => some (varIdx x, true, "pos")
  | .op "lt" [.lit 0, .var x] => some (varIdx x, true, "pos")
  | _ => none

/-- shapes_of: the shapes to try, in order, from the header's paths at symbolic words. -/
def shapesOf (houts : List Outcome) (n : Nat) : List Shape := Id.run do
  let mut out : Array Shape := #[]
  let mut firsts : List SW := []
  for o in houts do
    match o.js with
    | (c, _, false) :: _ => if !firsts.contains c then firsts := firsts ++ [c]
    | _ => pure ()
  let c0 : Option SW := match houts with
    | o :: _ => o.js.head?.map fun (c, _, _) => c
    | [] => none
  if let some c0 := c0 then
    if firsts.length == 1 then
      if let .var x := c0 then out := out.push { kind := "down", k := varIdx x, first := some c0 }
      if let some (k, taken, form) := decTest c0 then
        out := out.push { kind := "dec", k, first := some c0, taken, form }
      let cmp := match c0 with
        | .op "lt" [a, b] => some (a, b)
        | .op "gt" [a, b] => some (b, a)
        | _ => none
      if let some (.var a, .var b) := cmp then
        out := out.push { kind := "up", k := varIdx a, j := some (varIdx b), first := some c0 }
  for k in List.range n do out := out.push { kind := "rotated", k }
  return out.toList

def wv (i : Nat) : SW := .var s!"w{i}"

/-- The guard at a header stack, from the path's decisions (none: trivial). -/
def Shape.guardProof (s : Shape) (nst : List SW) (hyps : List (SW × Option Bool × String)) :
    M (Option String) := do
  if s.kind != "rotated" then return none
  for (c, t, name) in hyps do
    if nonzeroBy c t (nst.getD s.k default) then return some name
  throw "a rotated loop reaches its header without testing its counter word nonzero"

/-- The lower measure at the header stack an iteration returns with. -/
def Shape.stepProof (s : Shape) (nst : List SW) (n : Nat) : M HeadMeas := do
  if nst.length != n then
    throw "an iteration returns to the header with another stack depth"
  let w := wv s.k
  let e := nst.getD s.k default
  if s.kind == "up" then
    let j := s.j.getD 0
    if nst.getD j default != wv j then throw "an iteration changes the loop's limit word"
    if e == .op "add" [.lit 1, w] then return .step "Measured.upM_step" false false
    if e == .op "add" [w, .lit 1] then return .step "Measured.upM_step'" false false
  else if s.kind == "dec" then
    let pos := s.form == "pos"
    if e == .op "sub" [w, .lit 1] then return .step "MeasuredDec.sub_one_lt" pos false
    if e == .op "add" [w, .lit (WORD - 1)] then return .step "MeasuredDec.add_ones_lt" pos true
    if e == .op "add" [.lit (WORD - 1), w] then return .step "MeasuredDec.add_ones_lt'" pos true
    throw "an iteration returns to the header without stepping the counter down by one"
  else
    if e == .op "add" [.lit 1, w] then return .step "Counted.meas_add_one" false false
    if e == .op "add" [w, .lit 1] then return .step "Counted.meas_add_one'" false false
  throw "an iteration returns to the header without stepping the counter by one"

/-! ## Entry bounds -/

/-- How the measure of the entry's header stack is bounded. -/
inductive Bound where
  | arg (m : Nat)
  | slot (n : Nat)
  | const (m : Nat)
  deriving BEq, Repr, Inhabited

def Bound.kind : Bound → String
  | .arg _ => "arg" | .slot _ => "slot" | .const _ => "const"

def Bound.val : Bound → Nat
  | .arg m | .slot m | .const m => m

/-- The entry's initial state, as the facts name it. -/
def initial : String := "(State.initial call)"

def limitOf (e : SW) (nargs : Nat) : Option Bound :=
  match e with
  | .cdw (.lit off) =>
    if off ≥ 4 && (off - 4) % 32 == 0 && (off - 4) / 32 < nargs then some (.arg ((off - 4) / 32))
    else none
  | .sload st (.lit n) => if st == initial then some (.slot n) else none
  | _ => none

def measVal (w : Nat) : Nat := (WORD - w) % WORD

def entryBound (s : Shape) (nst : List SW) (nargs : Nat) : M Bound := do
  if s.kind == "up" then
    let j := s.j.getD 0
    let ek := nst.getD s.k default
    let ej := nst.getD j default
    if let (some vi, some vn) := (evaluate ek {}, evaluate ej {}) then
      return .const (if vi < vn then vn - vi else 0)
    match limitOf ej nargs with
    | some l => return l
    | none => throw s!"the loop's limit enters the header as {ej.render}, not a call argument, an initial storage word or a literal"
  let e := nst.getD s.k default
  if s.kind == "dec" then
    if let some v := evaluate e {} then return .const v
    match limitOf e nargs with
    | some l => return l
    | none => throw s!"the loop's counter word enters the header as {e.render}, not a call argument, an initial storage word or a literal"
  if let some v := evaluate e {} then return .const (measVal v)
  if let .op "sub" [.lit 0, x] := e then
    if let some l := limitOf x nargs then return l
  throw s!"the loop's counter word enters the header as {e.render}, not 0 - a call argument, an initial storage word or a literal"

/-! ## The proof trees -/

/-- The search's state: the facts so far (shared by the three trees), the cache of facts by
block, abstract stack, decisions and end kind, the fresh-name counter (per tree) and the entry's
bounds. -/
structure St where
  facts : Array Fact := #[]
  cache : List ((Nat × List SW × List (SW × Bool) × Bool) × String) := []
  n : Nat := 0
  bounds : Array (Bound × List SW) := #[]

abbrev TM := StateT St M

/-- Which tree is walked. -/
inductive Part where
  | iter | exit | entry
  deriving BEq, Inhabited

structure Ctx where
  blocks : Array (Array Tag)
  header : Nat
  facts : Facts
  factNames : List String
  part : Part
  shape : Shape
  n : Nat
  B : Nat
  X : Nat
  E : Nat
  nargs : Nat

def blockOf (cx : Ctx) (b : Nat) : TM (Array Tag) :=
  match cx.blocks[b]? with
  | some x => pure x
  | none => throw s!"internal: no block {b}"

def fresh (p : String) : TM String := do
  modify fun s => { s with n := s.n + 1 }
  return s!"{p}{(← get).n}"

/-- block_lemma: the fact for block b entered with stack on the path choices, by name. -/
def blockLemma (cx : Ctx) (b : Nat) (stack : List SW) (choices : List Bool) (goto : Bool) :
    TM String := do
  let instrs ← blockOf cx b
  let (absSt, args) := abstract stack
  -- the abstracted block's choices: the concrete path's decision for every branch
  let (cjs, _) ← runPath instrs stack "s" cx.facts choices
  let ch := cjs.map fun (_, t, _) => t.getD false
  let (js, e) ← runPath instrs absSt "s" {} ch
  let some e := e | throw "internal: an abstracted block path does not end"
  let jsB := js.map fun (c, t, _) => (c, t.getD false)
  let key := (b, absSt, jsB, goto)
  if let some nm := (← get).cache.lookup key then return nm
  let name := s!"b{b}_{(← get).facts.size}"
  let hyps := jsB.map fun (c, t) => hyp c t
  let stop := if goto then e else End.halt
  let f : Fact := {
    name := name, block := b, nvars := args.length, entry := absSt,
    hyps := hyps, stop := stop, storeReads := readsAfterWrite instrs }
  modify fun s => { s with facts := s.facts.push f, cache := s.cache ++ [(key, name)] }
  return name

/-- Whether a word reads a storage word of state st. -/
partial def SW.mentions (st : String) : SW → Bool
  | .sload s k => s == st || k.mentions st
  | .op _ args => args.any (·.mentions st)
  | .cdw a => a.mentions st
  | _ => false

/-- Whether a path's case splits read state st (the generator binds the state then). -/
partial def Node.mentions (st : String) : Node → Bool
  | .next _ _ k => k.mentions st
  | .cases _ q a b => q.lhs.mentions st || q.rhs.mentions st || a.mentions st || b.mentions st
  | _ => false

/-- The checks of a path's leaf at a halting block. -/
def leafEnd (cx : Ctx) (depth : Nat) : TM Unit := do
  match cx.part with
  | .iter => if depth > cx.B then throw "an iteration takes more than B blocks"
  | .exit => if depth + 1 > cx.X then throw s!"the exit takes more than X = {cx.X} blocks"
  | .entry => if depth > cx.E then throw "an entry path takes more than E blocks"

/-- The leaf of a path at the header (depth counted with the header). -/
def leafHeader (cx : Ctx) (depth : Nat) (nst : List SW) (hyps : List (SW × Option Bool × String)) :
    TM (Option String × HeadMeas) := do
  match cx.part with
  | .iter =>
    if depth > cx.B then throw "an iteration takes more than B blocks"
    let mp ← cx.shape.stepProof nst cx.n
    return (← cx.shape.guardProof nst hyps, mp)
  | .exit => throw "the loop's exit returns to its header"
  | .entry =>
    if depth > cx.E then throw "an entry path takes more than E blocks"
    if nst.length != cx.n then throw "the header is entered with stacks of different depths"
    let i := (← get).bounds.size
    let bd ← entryBound cx.shape nst cx.nargs
    modify fun s => { s with bounds := s.bounds.push (bd, nst) }
    return (← cx.shape.guardProof nst hyps, .bound i)

mutual

/-- walk: every path of block b entered with stack. -/
partial def walk (cx : Ctx) (b : Nat) (stack : List SW) (state : String) (depth : Nat)
    (forced : Option (SW × String × Bool)) (acc : List (SW × Option Bool × String)) : TM Node := do
  let outs ← outcomes (← blockOf cx b) stack state cx.facts
  split cx b stack state depth forced outs [] [] acc

/-- split: the paths of outs under the decisions pre, named by names. -/
partial def split (cx : Ctx) (b : Nat) (stack : List SW) (state : String) (depth : Nat)
    (forced : Option (SW × String × Bool)) (outs : List Outcome) (pre : List Bool)
    (names : List (Nat × String)) (acc : List (SW × Option Bool × String)) : TM Node := do
  let here := outs.filter fun o => o.choices.take pre.length == pre
  if let some o := here.find? (·.choices.length == pre.length) then
    return ← leafLines cx b stack depth o names acc
  let some o := here.head? | throw "internal: no path under a decision"
  let free := (o.js.filter fun (_, _, d) => !d).map (·.1)
  let some c := free[pre.length]? | throw "internal: no free decision"
  let (q, pos) := base c
  if let some (fc, fname, ftaken) := forced then
    if c == fc then
      return ← split cx b stack state depth none outs (pre ++ [ftaken])
        (names ++ [(pre.length, fname)]) acc
  let h ← fresh "hc"
  let yes ← split cx b stack state depth forced outs (pre ++ [pos]) (names ++ [(pre.length, h)]) acc
  let no ← split cx b stack state depth forced outs (pre ++ [!pos]) (names ++ [(pre.length, h)]) acc
  return .cases h q yes no

/-- leaf_lines: the fact of one outcome and the rest of its path. -/
partial def leafLines (cx : Ctx) (b : Nat) (stack : List SW) (depth : Nat) (o : Outcome)
    (names : List (Nat × String)) (acc : List (SW × Option Bool × String)) : TM Node := do
  let goto := match o.stop with | .goto .. => true | .halt => false
  let name ← blockLemma cx b stack o.choices goto
  let mut proofs : Array HP := #[]
  let mut fi := 0
  let mut hyps := acc
  for (c, t, d) in o.js do
    if d then
      proofs := proofs.push (.decided (cx.factNames.filter (factsOf c).contains))
    else
      let some nm := names.lookup fi | throw "internal: an unnamed decision"
      proofs := proofs.push (.name nm)
      hyps := hyps ++ [(c, t, nm)]
      fi := fi + 1
  let app : App := { fact := name, proofs := proofs.toList }
  match o.stop with
  | .halt =>
    leafEnd cx depth
    return .halt app
  | .goto nb nst =>
    if nb == cx.header then
      let (g, m) ← leafHeader cx (depth + 1) nst hyps
      return .header app g m
    -- Every leaf below the next block is at its depth or deeper, and the bound checks grow with
    -- the depth, so a path that no leaf's check can pass stops here, before the descent: a cycle
    -- that does not reach the header refuses at the bound rather than running on.
    leafEnd cx (depth + 1)
    let s2 ← fresh "s"
    let sub ← walk cx nb nst s2 (depth + 1) none hyps
    return .next app (if sub.mentions s2 then s2 else "_") sub

end

/-! ## The search -/

/-- The loop's numbers the search reads. -/
structure Numbers where
  header : Nat
  B : Nat
  X : Nat
  E : Nat
  deriving Repr, Inhabited

/-- One shape's paths and facts. -/
structure Result where
  shape : Shape
  depth : Nat
  facts : Array Fact
  iter : Node
  exit : Option Node
  entry : Node
  bounds : Array (Bound × List SW)
  limit : Bound
  deriving Inhabited

/-- One shape's trees and the limit checks after them (emit's part before the certificate). -/
def tryShape (blocks : Array (Array Tag)) (num : Numbers) (facts : Facts) (nargs n : Nat)
    (shape : Shape) : M Result := do
  let ws := (List.range n).map wv
  let mk (part : Part) (f : Facts) (fn : List String) : Ctx :=
    { blocks, header := num.header, facts := f, factNames := fn, part, shape, n,
      B := num.B, X := num.X, E := num.E, nargs }
  let forcedIter := shape.first.map fun c => (c, "hk", shape.taken)
  let (iter, st) ← (walk (mk .iter {} []) num.header ws "s" 0 forcedIter []).run {}
  let (exit, st) ← if shape.kind == "rotated" then pure (none, st) else do
    let forcedExit := shape.first.map fun c => (c, "hk", !shape.taken)
    let (t, st) ← (walk (mk .exit {} []) num.header ws "s" 0 forcedExit []).run { st with n := 0 }
    pure (some t, st)
  let (entry, st) ← (walk (mk .entry facts ["hcv", "hsz", "hsel"]) 0 [] initial 0 none []).run
    { st with n := 0, bounds := #[] }
  let bounds := st.bounds
  let mut kinds : List String := []
  for (bd, _) in bounds do
    if !kinds.contains bd.kind then kinds := kinds ++ [bd.kind]
  let kindsS := (kinds.toArray.qsort (· < ·)).toList
  unless kinds.length == 1 do
    throw s!"the loop's limit is not of one kind on every entry path: [{", ".intercalate (kindsS.map pyStr)}]"
  let lkind := kinds.headD ""
  let limit ← if lkind == "const" then
      pure (Bound.const (bounds.foldl (fun m (bd, _) => max m bd.val) 0))
    else do
      let mut found : List Nat := []
      for (bd, _) in bounds do
        if !found.contains bd.val then found := found ++ [bd.val]
      unless found.length == 1 do
        let fs := (found.toArray.qsort (· < ·)).toList
        throw s!"the loop's limit is not one {lkind} on every entry path: [{", ".intercalate (fs.map toString)}]"
      pure (if lkind == "arg" then Bound.arg (found.headD 0) else Bound.slot (found.headD 0))
  return { shape, depth := n, facts := st.facts, iter, exit, entry, bounds, limit }

/-- generate's scan: the header is entered with stacks of one depth on every entry path, each
within E blocks. Returns the depth. -/
partial def headerDepth (blocks : Array (Array Tag)) (num : Numbers) (facts : Facts) : M Nat := do
  let arrivals ← scan 0 [] 0 #[]
  match arrivals.toList.map (·.length) with
  | [] => throw "the header is entered with stacks of different depths"
  | l :: rest =>
    unless rest.all (· == l) do throw "the header is entered with stacks of different depths"
    return l
where
  scan (b : Nat) (st : List SW) (depth : Nat) (arr : Array (List SW)) : M (Array (List SW)) := do
    if depth > num.E then throw s!"an entry path is longer than E = {num.E} blocks"
    let some instrs := blocks[b]? | throw s!"internal: no block {b}"
    let mut arr := arr
    for o in ← outcomes instrs st s!"s{depth}" facts do
      match o.stop with
      | .halt => pure ()
      | .goto nb nst =>
        if nb == num.header then arr := arr.push nst
        else arr ← scan nb nst (depth + 1) arr
    return arr

/-- generate: the facts and paths of the first shape that closes. check is what emit checks
after the trees (the certificate's block cost, the gas): it runs for every shape, so a failing
check is every shape's reason, as in the generator. -/
def search (blocks : Array (Array Tag)) (num : Numbers) (sel nargs : Nat)
    (check : Result → M Unit) : M Result := do
  if num.X < 1 then throw "the exit takes no block"
  let facts : Facts := { cv := some 0, cds := some (4 + 32 * nargs), sel := some sel }
  let n ← headerDepth blocks num facts
  let some hb := blocks[num.header]? | throw s!"internal: no block {num.header}"
  let houts ← outcomes hb ((List.range n).map wv) "s" {}
  let mut reasons : Array String := #[]
  for shape in shapesOf houts n do
    match tryShape blocks num facts nargs n shape >>= fun r => check r *> pure r with
    | .ok r => return r
    | .error e => reasons := reasons.push s!"{shape.text}: {e}"
  throw ("no loop shape closes: " ++ "; ".intercalate reasons.toList)

end Certify.Loop.Search
