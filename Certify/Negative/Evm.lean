import Lean
import Certify.Negative.Data
import Certify.Negative.Class

/-! # The mutants of an exported run

Each edit takes a stage's program (or the bytecode) as a value and gives the mutant's: the
program is read as its term (`Data.lean`), never from text, and `certify negatives` evaluates the
changed term back to the program its edited document holds; the instruction a case changes is the one the earlier
shell tests (`tools/certify/negative.sh`, `negative_any.sh`) picked from the text, found on the
values: the first add, the key pushed for the first `sstore`, the jump to the `Panic(0x11)`
block, and so on. A case whose code the run does not have is a skip. -/

namespace Certify.Negative

open Lean Meta Elab Term

/-- What a case expects of the module it checks. -/
inductive Expect where
  /-- A control: it checks. -/
  | pass
  /-- It fails, with an error of this class. -/
  | fail (c : Class)
  /-- It fails, with no error of this class (an unrelated edit: the class's own control). -/
  | failWithout (c : Class)
  deriving Inhabited, BEq, Repr

instance : ToJson Expect where
  toJson
    | .pass => "pass"
    | .fail c => Json.mkObj [("fail", toJson c)]
    | .failWithout c => Json.mkObj [("fail_without", toJson c)]

/-! ## Building blocks -/

/-- Every identifier of `stx` without macro scopes: the quotations below name SolarTV's
constructors, which this module does not import, so they resolve where they are elaborated. -/
partial def unhyg : Syntax → Syntax
  | .ident info raw n pre => .ident info raw n.eraseMacroScopes pre
  | .node info k args => .node info k (args.map unhyg)
  | s => s

def elabAs (stx : Term) (ty : Name) : TermElabM Expr := do
  let e ← withoutErrToSorry <| elabTermEnsuringType (unhyg stx) (mkConst ty)
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

def evmInstr : Name := `SolarTV.EVM.Program.Instr
def mirOperand : Name := `SolarTV.MIR.Lowered.Operand

def stackI (op : String) : Expr :=
  mkApp (mkConst `SolarTV.EVM.Program.Instr.op)
    (mkApp (mkConst `SolarTV.EVM.Memory.Op.stack) (mkConst (Name.str `SolarTV.EVM.Op op)))

def pushI (n : Nat) : TermElabM Expr := do
  elabAs (← `(SolarTV.EVM.Program.Instr.op (SolarTV.EVM.Memory.Op.stack (SolarTV.EVM.Op.push $(quote n))))) evmInstr

def swapI (n : Nat) : TermElabM Expr := do
  elabAs (← `(SolarTV.EVM.Program.Instr.op (SolarTV.EVM.Memory.Op.stack (SolarTV.EVM.Op.swap $(quote n))))) evmInstr

def constO (n : Nat) : TermElabM Expr := do
  elabAs (← `(SolarTV.MIR.Lowered.Operand.const $(quote n))) mirOperand

def isStack (i : Instr) (op : String) : Bool :=
  match i with | .stack o _ => o == op | _ => false
def pushVal? (i : Instr) : Option Nat :=
  match i with | .stack "push" n => n | _ => none
def isEffect (i : Instr) (k : String) (arity : Option Nat := none) : Bool :=
  match i with | .effect k' _ a => k' == k && (arity.all (· == a)) | _ => false
def isJumpi (i : Instr) : Bool := match i with | .jumpi _ => true | _ => false

/-! ## EVM IR cases: a program's instructions in text order -/

/-- A program's instructions in text order, with block boundaries. -/
structure Flat where
  p : Evm
  sites : Array (Nat × Nat)
  ins : Array Instr

def Flat.of (p : Evm) : Flat :=
  let sites := p.sites
  { p, sites, ins := sites.map fun (b, i) => p.instr b i }

namespace Flat
variable (f : Flat)
def size := f.sites.size
def blk (k : Nat) := f.sites[k]!.1
/-- `k` is not the first instruction of its block (its line starts with spaces, not `[`). -/
def notFirst (k : Nat) := f.sites[k]!.2 != 0
/-- `k` is not the last of its block (its line ends with `,`). -/
def notLast (k : Nat) := k + 1 < f.size && f.blk (k + 1) == f.blk k
/-- `k`, ..., `k + n - 1` are in one block. -/
def run (k n : Nat) := k + n ≤ f.size && (List.range n).all fun d => f.blk (k + d) == f.blk k
def i (k : Nat) := f.ins[k]!
def first? (pred : Nat → Bool) : Option Nat := (List.range f.size).find? pred
def last? (pred : Nat → Bool) : Option Nat := (List.range f.size).reverse.find? pred
def splice (k del : Nat) (ins : Array Expr) : Evm := let (b, j) := f.sites[k]!; f.p.splice b j del ins
end Flat

/-- An EVM case's result: the new program and what changed, or why it is absent. -/
abbrev EvmEdit := TermElabM (Except String (Evm × String))

def absent (why : String) : EvmEdit := pure (.error why)

def evmAddSub (p : Evm) : EvmEdit := do
  let f := Flat.of p
  match f.first? (fun k => isStack (f.i k) "add") with
  | some k => return .ok (f.splice k 1 #[stackI "sub"], s!"instruction {k}: add as sub")
  | none => absent "no add"

def evmMulAdd (p : Evm) : EvmEdit := do
  let f := Flat.of p
  match f.first? (fun k => isStack (f.i k) "mul") with
  | some k => return .ok (f.splice k 1 #[stackI "add"], s!"instruction {k}: mul as add")
  | none => absent "no mul"

def evmSstoreKey (p : Evm) : EvmEdit := do
  let f := Flat.of p
  match f.first? (fun k => (pushVal? (f.i k)).isSome && f.run k 2 && isEffect (f.i (k + 1)) "sstore" (some 2)) with
  | some k =>
    let n := (pushVal? (f.i k)).get!
    return .ok (f.splice k 1 #[← pushI (n + 1)], s!"sstore key {n} as {n + 1}")
  | none => absent "no pushed sstore key"

def evmNoCallvalueCheck (p : Evm) : EvmEdit := do
  let f := Flat.of p
  match f.first? (fun k => isEffect (f.i k) "callvalue" (some 0) && f.run k 2 && isJumpi (f.i (k + 1)) && f.notLast (k + 1)) with
  | some k => return .ok (f.splice (k + 1) 1 #[stackI "pop"], "the call value check's jump as a pop")
  | none => absent "no call value check"

def evmNoOverflowCheck (p : Evm) : EvmEdit := do
  let f := Flat.of p
  let panic? := (List.range p.blocks.size).find? fun b =>
    let is := p.blocks[b]!.map Instr.of
    is.any (pushVal? · == some 17) && is.any (pushVal? · == some 0x4e487b71)
  match panic? with
  | none => absent "no Panic(0x11) block"
  | some panic =>
    match f.first? (fun k => f.i k == .jumpi panic && f.notLast k) with
    | some k => return .ok (f.splice k 1 #[stackI "pop"], s!"the jump to the Panic(0x11) block {panic} as a pop")
    | none => absent "no jump to the Panic(0x11) block"

def isLog (i : Instr) : Bool := match i with | .effect "log" _ _ => true | _ => false

def evmNoLog (p : Evm) : EvmEdit := do
  let f := Flat.of p
  match f.first? (fun k => isLog (f.i k) && f.notLast k) with
  | some k =>
    let n := match f.i k with | .effect _ _ a => a | _ => 0
    return .ok (f.splice k 1 (Array.replicate n (stackI "pop")), s!"the first log as {n} pops")
  | none => absent "no log"

def evmNoKeccak (p : Evm) : EvmEdit := do
  let f := Flat.of p
  match f.first? (fun k => isEffect (f.i k) "keccak256" (some 2) && f.notLast k) with
  | some k => return .ok (f.splice k 1 #[stackI "add"], "the first keccak256 as an add")
  | none => absent "no keccak256"

def big (n : Nat) : Bool := n ≥ 2 ^ 252

def evmLogTopic (p : Evm) : EvmEdit := do
  let f := Flat.of p
  match f.first? (fun k => isLog (f.i k) && f.notLast k) with
  | none => absent "no log"
  | some l =>
    match f.last? (fun k => k < l && (pushVal? (f.i k)).any big) with
    | none => absent "no 32-byte push before the first log"
    | some k =>
      let n := (pushVal? (f.i k)).get!
      return .ok (f.splice k 1 #[← pushI ((n + 1) % 2 ^ 256)], s!"log topic {n} plus one")

def evmLogOffset (p : Evm) : EvmEdit := do
  let f := Flat.of p
  match f.first? (fun k => (pushVal? (f.i k)).isSome && f.run k 2 && isLog (f.i (k + 1)) && f.notLast (k + 1)) with
  | some k =>
    let n := (pushVal? (f.i k)).get!
    return .ok (f.splice k 1 #[← pushI (n + 32)], s!"log data offset {n} as {n + 32}")
  | none => absent "no log offset push"

def firstKeccak (f : Flat) : Option Nat :=
  f.first? (fun k => isEffect (f.i k) "keccak256" (some 2) && f.notLast k)

def evmMappingKey (p : Evm) : EvmEdit := do
  let f := Flat.of p
  match firstKeccak f with
  | none => absent "no keccak256"
  | some kk =>
    match f.last? (fun k => k + 1 < kk && f.notFirst k && pushVal? (f.i k) == some 0 && f.run k 2 &&
        f.i (k + 1) == .mem "store" && f.notLast (k + 1)) with
    | none => absent "no key stored at 0 before the first keccak256"
    | some k =>
      return .ok (f.splice k 0 #[← pushI 1, stackI "add"], "the mapping key stored at 0 plus one")

def evmMappingSlot (p : Evm) : EvmEdit := do
  let f := Flat.of p
  match firstKeccak f with
  | none => absent "no keccak256"
  | some kk =>
    match f.last? (fun k => k + 2 < kk && (pushVal? (f.i k)).isSome && f.run k 3 &&
        pushVal? (f.i (k + 1)) == some 32 && f.i (k + 2) == .mem "store" && f.notLast (k + 2)) with
    | none => absent "no slot stored at 32 before the first keccak256"
    | some k =>
      let n := (pushVal? (f.i k)).get!
      return .ok (f.splice k 1 #[← pushI (n + 1)], s!"mapping slot {n} as {n + 1}")

/-- Text lines of a program: `none` for a block's comment line, else the instruction. -/
def lines (f : Flat) : Array (Option Nat) := Id.run do
  let mut out := #[]
  for k in [0:f.size] do
    if f.sites[k]!.2 == 0 then out := out.push none
    out := out.push (some k)
  return out

def evmNestedMappingKey (p : Evm) : EvmEdit := do
  let f := Flat.of p
  let ls := lines f
  let lineOf := fun k => (ls.findIdx? (· == some k)).getD 0
  let seq (k : Nat) : Bool := f.notFirst k && f.run k 7 && pushVal? (f.i k) == some 0 &&
    f.i (k + 1) == .mem "store" && pushVal? (f.i (k + 2)) == some 32 && f.i (k + 3) == .mem "store" &&
    pushVal? (f.i (k + 4)) == some 64 && pushVal? (f.i (k + 5)) == some 0 &&
    isEffect (f.i (k + 6)) "keccak256" (some 2) && f.notLast (k + 6)
  let hit? := (List.range f.size).findSome? fun k1 =>
    if isEffect (f.i k1) "keccak256" (some 2) && f.notLast k1 then
      (List.range 5).findSome? fun g =>
        match ls[lineOf k1 + 1 + g]? with
        | some (some k) => if seq k then some k else none
        | _ => none
    else none
  match hit? with
  | none => absent "no nested mapping read"
  | some k => return .ok (f.splice k 0 #[← pushI 1, stackI "add"], "the inner key of the first nested mapping read plus one")

def evmLogSwapTopics (p : Evm) : EvmEdit := do
  let f := Flat.of p
  match f.first? (fun k => f.notFirst k && f.run k 4 && (pushVal? (f.i k)).any big &&
      (pushVal? (f.i (k + 1))).isSome && (pushVal? (f.i (k + 2))).isSome &&
      (match f.i (k + 3) with | .effect "log" (some t) _ => t == "3" || t == "4" | _ => false) &&
      f.notLast (k + 3)) with
  | none => absent "no log of three or more topics"
  | some k => return .ok (f.splice k 0 #[← swapI 0], "the two topics under the first log's signature swapped")

def evmNoStorageCheck (p : Evm) : EvmEdit := do
  let f := Flat.of p
  let empty := (List.range p.blocks.size).filter fun b =>
    match (p.blocks[b]!.map Instr.of).toList with
    | [a, b', .revert] => pushVal? a == some 0 && (pushVal? b' == some 0 || b' == .stack "dup" (some 0))
    | _ => false
  let hit? := (List.range f.size).findSome? fun k =>
    if isEffect (f.i k) "sload" (some 1) && f.notLast k then
      [2, 1, 0].findSome? fun c =>
        let ok := f.run k (c + 2) && (List.range c).all (fun d => match f.i (k + 1 + d) with
            | .stack _ _ => f.notLast (k + 1 + d) | _ => false) &&
          (match f.i (k + 1 + c) with | .jumpi t => empty.contains t | _ => false) && f.notLast (k + 1 + c)
        if ok then some (k + 1 + c) else none
    else none
  match hit? with
  | none => absent "no check of a word read from storage"
  | some j => return .ok (f.splice j 1 #[stackI "pop"], "the jump on a stored word to a bare revert as a pop")

def evmNoAllOnes (p : Evm) : EvmEdit := do
  let f := Flat.of p
  match f.first? (fun k => f.run k 3 && isStack (f.i k) "not" && isStack (f.i (k + 1)) "iszero" &&
      isJumpi (f.i (k + 2)) && f.notLast (k + 2)) with
  | none => absent "no all-ones test"
  | some k => return .ok (f.splice (k + 2) 1 #[stackI "pop"], "the jump after the all-ones test as a pop")

def masks : List Nat := (List.range 31).map fun j => 2 ^ (8 * (j + 1)) - 1

def evmNoNarrowCheck (p : Evm) : EvmEdit := do
  let f := Flat.of p
  match f.first? (fun k => f.run k 3 && (pushVal? (f.i k)).any (masks.contains ·) &&
      (match f.i (k + 1) with | .stack "dup" _ => true | _ => false) && isStack (f.i (k + 2)) "gt" &&
      f.notLast (k + 2)) with
  | none => absent "no narrow range test"
  | some k => return .ok (f.splice k 3 #[← pushI 0], "the first narrow range test as push 0")

def evmCallKind (p : Evm) : EvmEdit := do
  let f := Flat.of p
  match f.first? (fun k => match f.i k with | .effect "call" _ _ => true | _ => false) with
  | none => absent "no external call"
  | some k =>
    let kind := match f.i k with | .effect _ (some s) _ => s | _ => ""
    let other? := if kind == "staticcall" then some "delegatecall" else if kind == "delegatecall" then some "staticcall" else none
    match other? with
    | none => absent s!"the first call is a {kind}"
    | some other =>
      let e := f.p.get f.sites[k]!.1 f.sites[k]!.2
      let ef := (args e)[0]!
      let e' := setArg e 0 (setArg ef 0 (renameHead (args ef)[0]! other))
      return .ok (f.splice k 1 #[e'], s!"the first {kind} as a {other}")

def evmNoCallCheck (p : Evm) : EvmEdit := do
  let f := Flat.of p
  match f.first? (fun k => f.run k 3 && (match f.i k with | .effect "call" _ _ => f.notLast k | _ => false) &&
      isStack (f.i (k + 1)) "iszero" && isJumpi (f.i (k + 2)) && f.notLast (k + 2)) with
  | none => absent "no checked external call"
  | some k => return .ok (f.splice (k + 2) 1 #[stackI "pop"], "the jump on the first call's failure as a pop")

def evmJumpTable (p : Evm) : EvmEdit := do
  let f := Flat.of p
  match f.first? (fun k => match f.i k with | .jumpTable ts => ts.size ≥ 2 | _ => false) with
  | none => absent "no jump table"
  | some k =>
    let ts := match f.i k with | .jumpTable ts => ts | _ => #[]
    if ts[0]! == ts[1]! then absent "the first jump table's first two entries are equal" else
    let e := f.p.get f.sites[k]!.1 f.sites[k]!.2
    let l := (args e)[0]!
    let xs := (listElems? l).get!
    let xs := (xs.set! 0 xs[1]!).set! 1 xs[0]!
    return .ok (f.splice k 1 #[setArg e 0 (mkListOf (listType? l).get! xs)], s!"jump table entries {ts[0]!}, {ts[1]!} swapped")

/-- The blocks of the final EVM IR on a cycle (`cutpoints.on_cycle` of `evm_cfg`'s successors). -/
def onCycle (p : Evm) : Array Nat := Id.run do
  let n := p.blocks.size
  let labels := p.blocks.foldl (init := #[]) fun acc b =>
    b.foldl (init := acc) fun acc e => match Instr.of e with | .pushLabel t => if acc.contains t then acc else acc.push t | _ => acc
  let mut succ : Array (Array Nat) := #[]
  for idx in [0:n] do
    let mut out : Array Nat := #[]
    let mut ended := false
    for e in p.blocks[idx]! do
      match Instr.of e with
      | .jump t => out := out.push t; ended := true; break
      | .jumpi t => out := out.push t
      | .jumpTable ts => out := out ++ ts; ended := true; break
      | .jumpDyn => out := out ++ labels; ended := true; break
      | .jumpiDyn => out := out ++ labels
      | .stop | .ret | .revert | .invalid => ended := true; break
      | _ => pure ()
    if !ended then out := out.push (idx + 1)
    succ := succ.push (out.filter (· < n))
  let mut res := #[]
  for node in [0:n] do
    let mut seen : Array Nat := #[]
    let mut work := succ[node]!
    let mut fuel := n * n + n + 1
    while !work.isEmpty && fuel > 0 do
      fuel := fuel - 1
      let m := work.back!
      work := work.pop
      if m == node then res := res.push node; break
      if !seen.contains m then
        seen := seen.push m
        work := work ++ succ[m]!
  return res

def evmLoop (p : Evm) (exit : Bool) : EvmEdit := do
  let loop := onCycle p
  if loop.isEmpty then absent "no loop" else
  for b in loop do
    let is := p.blocks[b]!.map Instr.of
    if exit then
      if let some i := is.findIdx? isJumpi then
        return .ok (p.splice b i 0 #[stackI "iszero"], s!"block {b}: its first conditional jump's test inverted")
    else
      if let some i := is.findIdx? (isStack · "add") then
        return .ok (p.splice b i 1 #[stackI "sub"], s!"block {b}: its first add as sub")
  absent "no such instruction in a loop block"

/-! ## Bytecode cases -/

/-- The offsets of the linear decoding's instructions. -/
def opOffsets (code : Array Nat) : Array Nat := Id.run do
  let mut ops := #[]
  let mut pc := 0
  let mut fuel := code.size + 1
  while pc < code.size && fuel > 0 do
    fuel := fuel - 1
    ops := ops.push pc
    let c := code[pc]!
    pc := pc + 1 + (if 0x60 ≤ c && c ≤ 0x7f then c - 0x5f else 0)
  return ops

def hex2 (n : Nat) : String :=
  let d := fun (k : Nat) => "0123456789abcdef".toList[k]!
  String.ofList [d (n / 16 % 16), d (n % 16)]

/-- The bytecode case's new bytes and hex, or why it is absent. -/
def bytecodeEdit (kind : String) (code : Array Nat) (hex : String) : Except String (Array Nat × String × String) := do
  let ops := opOffsets code
  let setHex (off v : Nat) := (hex.take (2 * off)).toString ++ hex2 v ++ (hex.drop (2 * off + 2)).toString
  match kind with
  | "opcode" =>
    let off? := [0x01, 0x10, 0x14].findSome? fun want => ops.find? (code[·]! == want)
    let some off := off? | .error "no ADD, LT or EQ"
    let old := code[off]!
    let new := if old == 0x01 then 0x03 else if old == 0x10 then 0x11 else 0x03
    return (code.set! off new, setHex off new, s!"bytecode offset {off}: {hex2 old} as {hex2 new}")
  | "lt" =>
    unless ops.any (code[·]! == 0x01) do .error "no ADD"
    let some off := ops.find? (code[·]! == 0x10) | .error "no LT"
    return (code.set! off 0x11, setHex off 0x11, s!"bytecode offset {off}: LT as GT")
  | "jump-table" =>
    let pairs := (List.range (ops.size - 1)).map fun i => (ops[i]!, ops[i + 1]!)
    let some (a, _) := pairs.find? (fun (a, b) => 0x61 ≤ code[a]! && code[a]! ≤ 0x7f &&
        code[b]? == some 0x90 && code[b + 1]? == some 0x1a && code[b + 2]? == some 0x56 && code[a + 1]! != code[a + 2]!)
      | .error "no packed jump table"
    let code' := (code.set! (a + 1) code[a + 2]!).set! (a + 2) code[a + 1]!
    let hex' := String.join (code'.toList.map hex2) ++ (hex.drop (2 * code.size)).toString
    return (code', hex', s!"packed table at offset {a}: its first two entries swapped")
  | k => .error s!"unknown bytecode case {k}"

end Certify.Negative
