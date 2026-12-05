import Certify.Stages.Instr

/-! # The loop checker's certificate, inferred

`infer` computes, from the final EVM IR and the runtime bytecode, what
`SolidCore.Refinement.Solar.AssembleLoop.checkL` needs beside them: each labelled block's offset
(matched against the bytecode, which also decides which final branches the assembler turned
around), each block's lowest and highest entry stack height and the types of its entry words (a
flow analysis from block 0 that mirrors the checker's step), each block's budget (the items one
run of it executes), the memory bound, the blocks pushed labels name and whether the program
reads CALLER or hashes or reads the block and transaction. `inferKnown` adds the constants each
block is entered with, for `AssembleLoop.checkK`, and `inferRoute` picks between them as the
published statement's proof does.

This is the inference the driver ran in Python (solar's tools/certify/asm_cert.py), ported
function by function so that its certificates are the same values. It is untrusted and runs in
the interpreter: the generated declaration states its result as data and the kernel's evaluation
of the checker re-derives every claim, so a wrong inference only fails the proof. A refusal is a
structured `Failure`. -/

namespace Certify.Stages

/-- Why an inference refuses: a short kind, the block it stopped at when there is one, and the
reason in words. -/
structure Failure where
  kind : String
  block : Option Nat := none
  message : String
  deriving Repr, BEq, Inhabited

/-- What a checker knows of a word: data (`some false`), a return label (`some true`), unknown. -/
abbrev Ty := Option Bool

/-- The memory bound of a certificate for memory at offsets the checker does not know: every
memory a run below `2 ^ 256` gas pays for is at most `2 ^ 140` bytes. -/
def dynTop : Nat := 2 ^ 140

def wordMod : Nat := 2 ^ 256

/-- The two-word stack operations of the checker's fragment, and the one-word ones. -/
def needOf (name : String) : Option (Nat × Int) :=
  if ["add", "mul", "sub", "div", "sdiv", "mod", "smod", "signextend", "exp", "lt", "gt", "slt",
      "sgt", "eq", "and", "or", "xor", "byte", "shl", "shr", "sar"].contains name then some (2, -1)
  else if name == "iszero" || name == "not" then some (1, 0)
  else if name == "calldatasize" then some (0, 1)
  else none

/-- The environment reads the checker executes (`Assemble.envRead`). -/
def envReads : List String := ["origin", "gasprice", "coinbase", "timestamp", "number", "gaslimit",
  "chainid"]

/-- The effects of the checker's fragment. -/
def fragmentEffects : List String := ["callvalue", "calldatasize", "caller", "address",
  "calldataload", "sload", "sstore", "keccak256"]

/-! ## Decoding and layout -/

/-- One decoded instruction of the code: its offset, opcode and immediate. -/
structure Op where
  pc : Nat
  op : Nat
  imm : Nat
  deriving Repr, Inhabited

/-- The code's instructions, linearly from offset 0. -/
def decode (code : Array Nat) : Array Op := Id.run do
  let mut out := #[]
  let mut pc := 0
  let mut fuel := code.size + 1
  while pc < code.size && fuel > 0 do
    fuel := fuel - 1
    let op := code[pc]!
    let width := if 0x60 ≤ op && op ≤ 0x7F then op - 0x5F else 0
    let imm := (List.range width).foldl (fun acc j =>
      if pc + 1 + j < code.size then acc * 256 + code[pc + 1 + j]! else acc) 0
    out := out.push { pc, op, imm }
    pc := pc + 1 + width
  return out

/-- The items of an instruction (`Assemble.lowerInstr`). -/
def lowerLen : Tag → Nat
  | .jump _ | .jumpi _ => 2
  | _ => 1

/-- The label an instruction's items push. -/
def pushed : Tag → Option Nat
  | .jump t | .jumpi t | .pushLabel t => some t
  | _ => none

/-- The layout matched against the code: the turned blocks, each block's offset and the labelled
blocks. -/
structure Layout where
  turned : List Nat
  offsets : Array Nat
  labelled : List Nat
  deriving Repr, Inhabited

def Layout.isLabelled (l : Layout) (b : Nat) : Bool := l.labelled.contains b

def Layout.isTurned (l : Layout) (b : Nat) : Bool := l.turned.contains b

/-- The block's final transfer when it is `jumpi (b + 1); jump e`: `e`. -/
def finalBranch (blocks : Array (Array Tag)) (b : Nat) : Option Nat :=
  let is := blocks[b]!
  if is.size ≥ 2 then
    match is[is.size - 1]!, is[is.size - 2]! with
    | .jump e, .jumpi t => if t == b + 1 then some e else none
    | _, _ => none
  else none

/-- Whether instruction `k` of block `b` is a final transfer the layout drops (a jump to the next
block, or a stop at the end of the code). -/
def dropped (blocks : Array (Array Tag)) (b k : Nat) : Bool :=
  let is := blocks[b]!
  k + 1 == is.size && (match is[k]! with
    | .jump t => t == b + 1
    | .stop => b + 1 == blocks.size
    | _ => false)

def layout (blocks : Array (Array Tag)) (code : Array Nat) : Except Failure Layout := do
  let n := blocks.size
  let candidates := (List.range n).filter fun b => (finalBranch blocks b).isSome
  let mut fixed : List Nat := []
  for b in [0:n] do
    let is := blocks[b]!
    for k in [0:is.size] do
      if dropped blocks b k then continue
      if candidates.contains b && k + 2 == is.size then continue
      if let some t := pushed is[k]! then
        unless fixed.contains t do fixed := fixed ++ [t]
  let ops := decode code
  let mut pos := 0
  let mut turned : List Nat := []
  let mut offsets := Array.replicate n 0
  let mut labelled := fixed
  let short : Failure := { kind := "layout", message := "the bytecode ends before the final EVM IR's items" }
  for b in [0:n] do
    if labelled.contains b then
      if pos ≥ ops.size || ops[pos]!.op != 0x5B then
        throw { kind := "layout", block := some b, message := s!"block {b}'s label is not at a JUMPDEST" }
      offsets := offsets.set! b ops[pos]!.pc
      if pos + 1 > ops.size then throw short
      pos := pos + 1
    let is := blocks[b]!
    for k in [0:is.size] do
      if candidates.contains b && k + 2 == is.size then
        if pos < ops.size && ops[pos]!.op == 0x15 then
          turned := turned ++ [b]
          if pos + 3 > ops.size then throw short
          pos := pos + 3
        else
          unless labelled.contains (b + 1) do labelled := labelled ++ [b + 1]
          if pos + 2 > ops.size then throw short
          pos := pos + 2
          if pos + 2 > ops.size then throw short
          pos := pos + 2
        break
      if dropped blocks b k then break
      let c := lowerLen is[k]!
      if pos + c > ops.size then throw short
      pos := pos + c
  return { turned, offsets, labelled }

/-! ## One block's run -/

/-- An edge of a block's run: the block it enters, the height, the entry types and the constants
known on top. -/
structure Edge where
  target : Nat
  height : Int
  types : List Ty
  known : List (Option Nat)
  deriving Repr, BEq, Inhabited

/-- What one run of a block gives: its edges, its items, the memory it reaches and whether it
stopped at memory it cannot bound. -/
structure BlockRun where
  edges : Array Edge
  items : Int
  top : Nat
  bailed : Bool := false
  deriving Repr, Inhabited

def tyAt (ty : List Ty) (j : Nat) : Ty := ty.getD j none

def kat (kn : List (Option Nat)) (j : Nat) : Option Nat := kn.getD j none

/-- The types after `SWAP i`. -/
def tySwap (ty : List Ty) (i : Nat) : List Ty :=
  (List.range (max ty.length (i + 2))).map fun j =>
    if j == 0 then tyAt ty (i + 1) else if j == i + 1 then tyAt ty 0 else tyAt ty j

/-- `AssembleLoop.kSwap`: what `SWAP i` leaves known. -/
def kSwap (kn : List (Option Nat)) (i : Nat) : List (Option Nat) :=
  kat kn (i + 1) :: (List.range (max (kn.length - 1) (i + 1))).map fun j =>
    if j == i then kat kn 0 else kat kn (j + 1)

/-- `AssembleLoop.kOp`: the word a stack operation leaves known on top (ADD of two known words). -/
def kOp (name : String) (kn : List (Option Nat)) : Option Nat :=
  match name, kat kn 0, kat kn 1 with
  | "add", some a, some b => some ((a + b) % wordMod)
  | _, _, _ => none

def two (kn : List (Option Nat)) : Bool := (kat kn 0).isSome && (kat kn 1).isSome

def reach (kn : List (Option Nat)) (top : Nat) : Nat :=
  match kat kn 0, kat kn 1 with
  | some a, some b => if b != 0 then max top (a + b) else top
  | _, _ => top

/-- The run of block `b` from height `h0` and entry types `ty0`: with `kmode` it mirrors
`AssembleLoop.checkK` (constants known across blocks, entered with `kn0`), with `dyn`
`AssembleCut.checkC` (memory at any offset, GAS and CALLDATACOPY). `bailed`: the run met memory
whose offset or size it does not know. -/
def runBlock (blocks : Array (Array Tag)) (lay : Layout) (rets : List Nat) (b : Nat) (h0 : Int)
    (ty0 : List Ty) (dyn kmode : Bool := false) (kn0 : List (Option Nat) := []) : BlockRun := Id.run do
  let n := blocks.size
  let is := blocks[b]!
  let mut edges : Array Edge := #[]
  let mut items : Int := 0
  let mut top : Nat := 0
  let mut bailed := false
  let mut h := h0
  let mut ty := ty0
  let mut known := if kmode then kn0 else []
  for k in [0:is.size] do
    let i := is[k]!
    let last := k + 1 == is.size
    if lay.isTurned b && k + 2 == is.size then
      let e := match is[is.size - 1]! with | .jump t => t | _ => 0
      edges := (edges.push ⟨e, h - 1, ty.drop 1, known.drop 1⟩).push ⟨b + 1, h - 1, ty.drop 1, known.drop 1⟩
      return { edges, items := items + 3, top, bailed }
    if last then
      match i with
      | .jump t =>
        if t == b + 1 then
          edges := edges.push ⟨b + 1, h, ty, known⟩
          return { edges, items, top, bailed }
      | .stop =>
        if b + 1 == n then return { edges, items, top, bailed }
      | _ => pure ()
    match i with
    | .jump t =>
      edges := edges.push ⟨t, h, ty, known⟩
      return { edges, items := items + 2, top, bailed }
    | .jumpi t =>
      edges := edges.push ⟨t, h - 1, ty.drop 1, known.drop 1⟩
      items := items + 2
      h := h - 1
      known := if kmode then known.drop 1 else []
      ty := ty.drop 1
      continue
    | _ => pure ()
    items := items + 1
    match i with
    | .push v =>
      h := h + 1; known := some v :: known; ty := some false :: ty
    | .dup j =>
      known := kat known j :: known; h := h + 1; ty := tyAt ty j :: ty
    | .swap j =>
      known := if kmode then kSwap known j else []; ty := tySwap ty j
    | .stack "pop" =>
      h := h - 1; known := []; ty := ty.drop 1
    | .stack name =>
      match needOf name with
      | none => return { edges, items, top, bailed }
      | some (k, d) =>
        h := max (h + d) 0
        known := (if kmode then kOp name known else none) :: known.drop k
        ty := some false :: ty.drop k
    | .store =>
      if dyn then
        top := dynTop; h := h - 2; known := []; ty := ty.drop 2
      else match kat known 0 with
        | none => return { edges, items, top, bailed := true }
        | some a =>
          top := max top (a + 32); h := h - 2; known := known.drop 2; ty := ty.drop 2
    | .load =>
      if dyn then
        top := dynTop; known := []; ty := some false :: ty.drop 1
      else match kat known 0 with
        | none => return { edges, items, top, bailed := true }
        | some a =>
          top := max top (a + 32)
          known := if kmode then none :: known.drop 1 else []
          ty := some false :: ty.drop 1
    | .effect "gas" 0 =>
      if dyn then
        h := h + 1; known := []; ty := some false :: ty
      else return { edges, items, top, bailed }
    | .effect "calldatacopy" 3 =>
      if dyn then
        top := dynTop; h := h - 3; known := []; ty := ty.drop 3
      else return { edges, items, top, bailed }
    | .effect "caller" _ =>
      h := h + 1; known := none :: known; ty := some false :: ty
    | .effect "callvalue" _ | .effect "calldatasize" _ | .effect "address" _ =>
      h := h + 1; known := []; ty := some false :: ty
    | .env name a =>
      if envReads.contains name && a == 0 then
        h := h + 1; known := []; ty := some false :: ty
      else return { edges, items, top, bailed }
    | .effect "calldataload" _ =>
      known := none :: known.drop 1; ty := some false :: ty.drop 1
    | .effect "sload" _ =>
      known := []; ty := some false :: ty.drop 1
    | .effect "sstore" _ =>
      h := h - 2; known := []; ty := ty.drop 2
    | .effect "keccak256" _ =>
      if dyn then top := dynTop
      else
        if !two known then bailed := true
        top := reach known top
      h := h - 1; known := []; ty := some false :: ty.drop 2
    | .log t _ =>
      if dyn then top := dynTop
      else
        if !two known then bailed := true
        top := reach known top
      h := h - ((t + 2 : Nat) : Int); known := []; ty := ty.drop (t + 2)
    | .pushLabel _ =>
      h := h + 1; known := []; ty := some true :: ty
    | .jumpDyn =>
      for t in rets do edges := edges.push ⟨t, h - 1, ty.drop 1, known.drop 1⟩
      return { edges, items, top, bailed }
    | .jumpiDyn =>
      for t in rets do edges := edges.push ⟨t, h - 2, ty.drop 2, known.drop 2⟩
      h := h - 2; known := []; ty := ty.drop 2
    | .ret | .revert =>
      let bailed2 := bailed || (!dyn && !two known)
      return { edges, items := items - 1, top := if dyn then top else reach known top, bailed := bailed2 }
    | .stop => return { edges, items := items - 1, top, bailed }
    | _ => return { edges, items, top, bailed }
    h := max h 0
  edges := edges.push ⟨b + 1, h, ty, known⟩
  return { edges, items, top, bailed }

/-! ## The flow analysis -/

/-- The certificate's fields and the highest entry heights as data: what `Assemble.Cert`, the
`maxs` list and `checkK`'s constants hold. `top = none` is the memory bound for any offset
(`2 ^ 140`). -/
structure CertData where
  offsets : List Nat
  needs : List Nat
  top : Option Nat
  turned : List Nat
  costs : List Nat
  types : List (List Ty)
  rets : List Nat
  env : Bool
  reads : Bool
  maxs : List Nat
  knowns : Option (List (List (Option Nat))) := none
  deriving Repr, BEq, Inhabited

/-- One block's entry in the analysis: lowest height, highest height, entry types and, for
`checkK`, the constants known on entry. -/
structure Entry where
  need : Int
  high : Int
  types : List Ty
  known : List (Option Nat) := []
  deriving Repr, BEq, Inhabited

def meet (a b : List Ty) : List Ty := List.zipWith (fun x y => if x == y then x else none) a b

/-- The constants two edges into a block both know: their common words, up to the shorter, with
no unknown word at the end. -/
def kmeet (a b : List (Option Nat)) : List (Option Nat) :=
  (List.zipWith (fun x y => if x == y then x else none) a b).reverse.dropWhile (·.isNone) |>.reverse

/-- The labels the program pushes, in the order it first pushes them. -/
def retsOf (blocks : Array (Array Tag)) : List Nat := Id.run do
  let mut rets : List Nat := []
  for bl in blocks do
    for i in bl do
      if let .pushLabel t := i then
        unless rets.contains t do rets := rets ++ [t]
  return rets

def envOf (blocks : Array (Array Tag)) : Bool :=
  blocks.any fun bl => bl.any fun i => i == .effect "caller" 0 || i == .effect "keccak256" 2 ||
    (match i with | .effect "caller" _ | .effect "keccak256" _ => true | _ => false)

def readsOf (blocks : Array (Array Tag)) : Bool :=
  blocks.any fun bl => bl.any fun i => match i with | .env .. => true | _ => false

def toNat? (b : Nat) (x : Int) : Except Failure Nat :=
  if x < 0 then throw { kind := "negative", block := some b, message := s!"block {b}'s inferred height {x} is negative" }
  else pure x.toNat

/-- The cycle along which the heights gain, read back from the blocks that last raised them. -/
def gainingCycle (raised : Array (Option Nat)) (rising : Array Nat) (n : Nat) : List Nat := Id.run do
  let mut b : Option Nat := rising.back?
  for _ in [0:n] do
    match b with
    | some x => match raised[x]! with
      | some y => b := some y
      | none => break
    | none => break
  let mut cycle : List Nat := []
  for _ in [0:n + 1] do
    match b with
    | some x =>
      if cycle.contains x then
        let idx := cycle.idxOf x
        return (cycle.take (idx + 1)).reverse
      cycle := x :: cycle
      b := raised[x]!
    | none => break
  return cycle

/-- The analysis' rounds: from block 0's empty entry, every edge lowers its target's need, raises
its highest height and meets its types (and, with `kmode`, its constants), until nothing changes. -/
def flow (blocks : Array (Array Tag)) (lay : Layout) (rets : List Nat) (dyn kmode : Bool) :
    Except Failure (Array Entry) := do
  let n := blocks.size
  let mut entry : Array (Option Entry) := Array.replicate n none
  if n > 0 then entry := entry.set! 0 (some ⟨0, 0, [], []⟩)
  let mut raised : Array (Option Nat) := Array.replicate n none
  let mut settled := false
  let mut rising : Array Nat := #[]
  for _ in [0:4 * n + 8] do
    let mut changed := false
    rising := #[]
    for b in [0:n] do
      let some cur := entry[b]! | continue
      if cur.need < 0 then
        throw { kind := "negative", block := some b, message := s!"block {b} is entered at a negative height" }
      let r := runBlock blocks lay rets b cur.need (cur.types.take cur.need.toNat) dyn kmode cur.known
      for e in r.edges do
        let t := e.target
        if t ≥ n then continue
        let fresh : Entry := ⟨e.height, cur.high + e.height - cur.need, e.types,
          if kmode then kmeet e.known e.known else []⟩
        let old := entry[t]!
        let new : Entry := match old with
          | some o => ⟨min o.need fresh.need, max o.high fresh.high, meet o.types fresh.types,
              if kmode then (if t == 0 then [] else kmeet o.known fresh.known) else []⟩
          | none => if kmode && t == 0 then { fresh with known := [] } else fresh
        if old.isNone || new.high > (old.map (·.high)).getD 0 then
          raised := raised.set! t (some b)
          rising := rising.push t
        if some new != old then
          entry := entry.set! t (some new)
          changed := true
    if !changed then
      settled := true
      break
  unless settled do
    let cycle := gainingCycle raised rising n
    let dynBlocks := cycle.filter fun c => (blocks[c]!.back? == some .jumpDyn)
    let path := String.intercalate " -> " ((cycle ++ cycle.take 1).map (s!"bb{·}"))
    let why := if dynBlocks.isEmpty then "" else
      s!"; {String.intercalate ", " (dynBlocks.map (s!"bb{·}"))} returns by a dynamic jump, which the checker sends to every return label, so a return re-enters an earlier call's return site higher"
    throw { kind := "unbounded", message := s!"the stack heights of the final EVM IR have no bound the assembly checker accepts: the cycle {path} gains stack words on every round{why}" }
  return entry.map (·.getD ⟨0, 0, [], []⟩)

/-- The certificate from the settled entries: the needs, the padded types, the budgets, the memory
bound and the highest heights. Returns whether a block's run met memory it cannot bound. -/
def finish (blocks : Array (Array Tag)) (lay : Layout) (rets : List Nat) (dyn kmode : Bool)
    (entry : Array Entry) : Except Failure (CertData × Bool) := do
  let n := blocks.size
  let mut needs : List Nat := []
  let mut types : List (List Ty) := []
  let mut maxs : List Nat := []
  for b in [0:n] do
    let e := entry[b]!
    let need ← toNat? b e.need
    needs := needs ++ [need]
    types := types ++ [((e.types.take need) ++ List.replicate need none).take need]
    maxs := maxs ++ [← toNat? b e.high]
  let mut costs : List Nat := []
  let mut top := 0
  let mut bail := false
  for b in [0:n] do
    let r := runBlock blocks lay rets b needs[b]! types[b]! dyn kmode (entry[b]!.known)
    costs := costs ++ [← toNat? b ((if lay.isLabelled b then 1 else 0) + r.items)]
    top := max top r.top
    bail := bail || r.bailed
  let topR := if top == dynTop then none else some ((top + 31) / 32 * 32)
  return ({ offsets := lay.offsets.toList, needs, top := topR, turned := lay.turned, costs, types, rets, env := envOf blocks, reads := readsOf blocks, maxs, knowns := if kmode then some (entry.toList.map (·.known)) else none }, bail)

/-- The certificate of `AssembleLoop.checkL` (with `dyn`, of `AssembleCut.checkC`) for the
program `p` and the runtime code, and whether a block's run met memory `checkL` cannot bound. -/
def inferWith (p : SolarTV.EVM.Program.Program) (code : Array Nat) (dyn kmode : Bool := false) :
    Except Failure (CertData × Bool) := do
  let blocks := tags p
  let lay ← layout blocks code
  let rets := retsOf blocks
  let entry ← flow blocks lay rets dyn kmode
  finish blocks lay rets dyn kmode entry

def infer (p : SolarTV.EVM.Program.Program) (code : Array Nat) (dyn := false) : Except Failure CertData :=
  (·.1) <$> inferWith p code dyn

/-- `infer` for `AssembleLoop.checkK`: the same fields and the constants each block is entered
with. -/
def inferKnown (p : SolarTV.EVM.Program.Program) (code : Array Nat) : Except Failure CertData :=
  (·.1) <$> inferWith p code false true

/-- Whether the checker for constant offsets (`checkL`) bounds every memory access. -/
def staticOk (p : SolarTV.EVM.Program.Program) (code : Array Nat) : Except Failure Bool :=
  (fun r => !r.2) <$> inferWith p code

/-- Which loop checker certifies the final EVM IR, and its certificate: `checkL` when it bounds
every memory access, else `checkK` when constants known across blocks bound them all, else
`checkL`'s certificate, whose check then fails. -/
def inferRoute (p : SolarTV.EVM.Program.Program) (code : Array Nat) : Except Failure (String × CertData) := do
  let (c, bail) ← inferWith p code
  if !bail then return ("L", c)
  let (k, bailK) ← inferWith p code false true
  if !bailK then return ("K", k)
  return ("L", c)

/-- The first instruction outside the fragment the assembly checker executes; with `dyn`, outside
that of `AssembleCut.checkC` (GAS and CALLDATACOPY besides). -/
def outside (p : SolarTV.EVM.Program.Program) (dyn := false) : Option (Nat × Tag) := Id.run do
  let blocks := tags p
  for b in [0:blocks.size] do
    for i in blocks[b]! do
      let ok := match i with
        | .push _ | .store | .load | .jump _ | .jumpi _ | .pushLabel _ | .jumpDyn | .jumpiDyn
        | .stop | .ret | .revert => true
        | .dup j | .swap j => j < 16
        | .stack name => name == "pop" || (needOf name).isSome
        | .effect name a => fragmentEffects.contains name ||
            (dyn && ((name == "gas" && a == 0) || (name == "calldatacopy" && a == 3)))
        | .log t _ => t ≤ 4
        | .env name a => envReads.contains name && a == 0
        | _ => false
      if !ok then return some (b, i)
  return none

end Certify.Stages
