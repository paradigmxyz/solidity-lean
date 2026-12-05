import Lean
import Certify.Schema.Document
import Verify.Gas.FixedFuel.Gas

/-!
# The `loop_fuel` document (schema 2.4)

The driver's untrusted resource numbers of one counted loop (the schema crate's `LoopFuel`,
`FuelOutcome`, `FuelNumbers` and `Limit`), read exactly: integers of any size as canonical decimal
strings, the header and the selector as numbers, its whole shape checked against the schema's
form, then decoded once by derived decoders. `LoopFuel.verdict`
re-checks the numbers with `Verify.Gas.FixedFuel.verdictOf` (the gate is unchanged) and returns
the bound, or the reason fixed_fuel.py records for the loop.

The iteration bound `M` that `verdictOf` takes is the literal `iterations` when the limit is a
literal. Otherwise a bounded document is bounded at `max_iterations` (the calls whose limit is at
most that many iterations), and an out-of-gas document gives `M` by its fuel,
`fuel = entry + M * body + exit` (fixed_fuel.py's `F = E + M * B + X`).
-/

namespace Certify.Loop

open Lean Certify.Schema

/-- A natural number of the interchange: a canonical decimal string. -/
def natOfBig (what : String) (b : BigInt) : Except String Nat :=
  if b.val < 0 then .error s!"{what}: {b.val} is negative" else .ok b.val.toNat

/-- How a loop's limit is read (the schema's `Limit`). -/
inductive FuelLimit where
  /-- A literal. -/
  | literal (n : Nat)
  /-- The calldata word of the parameter with this index. -/
  | arg (i : Nat)
  /-- The storage word at this slot. -/
  | slot (k : Nat)
  deriving Repr, Inhabited, DecidableEq

/-- The limit's word in fixed_fuel.py's reasons: `literal` or `word`. -/
def FuelLimit.word : FuelLimit → String
  | .literal _ => "literal"
  | _ => "word"

/-- The numbers of a loop's resource bound (the schema's `FuelNumbers`). -/
structure FuelNumbers where
  /-- The loop's header block. -/
  header : Nat
  /-- The items one iteration executes (fixed_fuel's `B`). -/
  body : Nat
  /-- The items from the header to the end (`X`). -/
  exit : Nat
  /-- The items before the loop (`E`). -/
  entry : Nat
  /-- The block fuel of the whole run (`F`). -/
  fuel : Nat
  /-- The iteration limit, if it is a literal. -/
  iterations : Option Nat
  /-- Where the limit is read. -/
  limit : FuelLimit
  /-- The highest cost of one item (`bmax`). -/
  maxItemCost : Nat
  /-- The memory expansion cost bound. -/
  memory : Nat
  /-- The gas one iteration costs at most. -/
  perIterationGas : Nat
  /-- The gas outside the iterations at most. -/
  exitGas : Nat
  /-- The bound, when the limit is a literal. -/
  gas : Option Nat
  /-- The largest iteration count below 2^64 gas, or -1 when none fits. -/
  maxIterations : Int
  deriving Repr, Inhabited

/-- What a loop's resource bound decides (the schema's `FuelOutcome`). -/
inductive FuelOutcome where
  /-- The loop's runs fit below 2^64 gas. -/
  | bounded (numbers : FuelNumbers)
  /-- They do not. -/
  | outOfGas (numbers : FuelNumbers) (why : String)
  /-- The loop is outside what the bound covers. -/
  | unsupported (why : String)
  deriving Repr, Inhabited

/-- Untrusted resource numbers of one counted loop (the body of a `loop_fuel` document). -/
structure LoopFuel where
  /-- The function (`Contract.f`). -/
  function : String
  /-- Its selector, when the bound is restricted to it. -/
  selector : Option Nat
  /-- The final EVM IR stage document. -/
  finalEvmIr : String
  /-- What the bound decides, with its numbers. -/
  outcome : FuelOutcome
  deriving Repr, Inhabited

/-! The body as the schema writes it, field for field (`Schema.Form.loopFuel` checks its whole
shape first: every field, and no other), read by derived decoders. -/

/-- `cert::Limit`: an externally tagged value, one of its fields set. -/
structure LimitJ where
  literal : Option BigInt := none
  arg : Option Nat := none
  slot : Option BigInt := none
  deriving FromJson

/-- `cert::FuelNumbers`. -/
structure FuelNumbersJ where
  header : Nat
  body : BigInt
  exit : BigInt
  entry : BigInt
  fuel : BigInt
  iterations : Option BigInt
  limit : LimitJ
  max_item_cost : BigInt
  memory : BigInt
  per_iteration_gas : BigInt
  exit_gas : BigInt
  gas : Option BigInt
  max_iterations : BigInt
  deriving FromJson

/-- `cert::FuelOutcome`'s `outOfGas` arm. -/
structure OutOfGasJ where
  numbers : FuelNumbersJ
  why : String
  deriving FromJson

/-- `cert::FuelOutcome`'s `unsupported` arm. -/
structure UnsupportedJ where
  why : String
  deriving FromJson

/-- `cert::FuelOutcome`: an externally tagged value, one of its fields set. -/
structure FuelOutcomeJ where
  bounded : Option FuelNumbersJ := none
  outOfGas : Option OutOfGasJ := none
  unsupported : Option UnsupportedJ := none
  deriving FromJson

/-- `cert::LoopFuel`. -/
structure LoopFuelJ where
  «function» : String
  selector : Option Nat
  final_evm_ir : String
  outcome : FuelOutcomeJ
  deriving FromJson

def FuelLimit.ofWire : LimitJ → Except String FuelLimit
  | { literal := some n, arg := none, slot := none } => return .literal (← natOfBig "limit.literal" n)
  | { literal := none, arg := some i, slot := none } => return .arg i
  | { literal := none, arg := none, slot := some k } => return .slot (← natOfBig "limit.slot" k)
  | _ => .error "limit: expected one of literal, arg or slot"

def FuelNumbers.ofWire (n : FuelNumbersJ) : Except String FuelNumbers := do
  let nat (k : String) (b : BigInt) := natOfBig s!"numbers.{k}" b
  return { header := n.header, body := ← nat "body" n.body, exit := ← nat "exit" n.exit,
           entry := ← nat "entry" n.entry, fuel := ← nat "fuel" n.fuel,
           iterations := ← n.iterations.mapM (nat "iterations"), limit := ← FuelLimit.ofWire n.limit,
           maxItemCost := ← nat "max_item_cost" n.max_item_cost, memory := ← nat "memory" n.memory,
           perIterationGas := ← nat "per_iteration_gas" n.per_iteration_gas,
           exitGas := ← nat "exit_gas" n.exit_gas, gas := ← n.gas.mapM (nat "gas"),
           maxIterations := n.max_iterations.val }

def FuelOutcome.ofWire : FuelOutcomeJ → Except String FuelOutcome
  | { bounded := some n, outOfGas := none, unsupported := none } => return .bounded (← FuelNumbers.ofWire n)
  | { bounded := none, outOfGas := some o, unsupported := none } =>
    return .outOfGas (← FuelNumbers.ofWire o.numbers) o.why
  | { bounded := none, outOfGas := none, unsupported := some u } => return .unsupported u.why
  | _ => .error "outcome: expected one of bounded, outOfGas or unsupported"

instance : FromJson LoopFuel where
  fromJson? j := do
    let f : LoopFuelJ ← fromJson? j
    return { function := f.function, selector := f.selector, finalEvmIr := f.final_evm_ir,
             outcome := ← FuelOutcome.ofWire f.outcome }

/-- A `loop_fuel` document's body, after checking its whole shape (`Schema.Form.loopFuel`). -/
def LoopFuel.ofBody (body : Json) : Except String LoopFuel := do
  checkForm "loop_fuel" Form.loopFuel body
  fromJson? body

/-- The body of a `loop_fuel` envelope, after checking its schema, kind and version (exactly the
reader's). -/
def LoopFuel.ofDocument (j : Json) : Except String LoopFuel := do
  LoopFuel.ofBody (← openEnvelope "loop_fuel" j)

/-- `M` from the fuel: the `M` with `fuel = entry + M * body + exit`. -/
def FuelNumbers.itersOfFuel (n : FuelNumbers) : Except String Nat :=
  if n.body == 0 || n.fuel < n.entry + n.exit || (n.fuel - n.entry - n.exit) % n.body != 0 then
    .error s!"input: the fuel {n.fuel} is not entry {n.entry} + M * body {n.body} + exit {n.exit} for any M"
  else .ok ((n.fuel - n.entry - n.exit) / n.body)

/-- The document's own bound, when it states one, must be `verdictOf`'s. -/
def FuelNumbers.gasAgrees (n : FuelNumbers) (G : Nat) : Except String Unit :=
  match n.gas with
  | some g => if g == G then .ok () else .error s!"input: the document's gas {g} differs from verdictOf's {G}"
  | none => .ok ()

/-- **The verdict**: `Verify.Gas.FixedFuel.verdictOf` on the document's numbers. `.ok G` when the
loop is bounded at `G`; else `.error reason` with the reason fixed_fuel.py records
(`resource: out of gas: …`, `loop: …`), or `input: …` when the document's verdict or bound is not
`verdictOf`'s. -/
def LoopFuel.verdict (f : LoopFuel) : Except String Nat :=
  match f.outcome with
  | .unsupported why => .error s!"loop: {why}"
  | .bounded n => do
    let M ← match n.iterations with
      | some k => pure k
      | none =>
        if n.maxIterations < 0 then
          .error s!"input: a bounded document's max_iterations is {n.maxIterations}"
        else pure n.maxIterations.toNat
    match Verify.Gas.FixedFuel.verdictOf (some M) n.perIterationGas n.exitGas with
    | .bounded G => do n.gasAgrees G; return G
    | .outOfGas G =>
      .error s!"input: the document is bounded, but verdictOf at {M} iterations is out of gas {G}"
    | .unsupported => .error "loop: no fixed-fuel bound"
  | .outOfGas n _ => do
    let M ← match n.iterations with
      | some k => pure k
      | none => n.itersOfFuel
    match Verify.Gas.FixedFuel.verdictOf (some M) n.perIterationGas n.exitGas with
    | .outOfGas G => do
      n.gasAgrees G
      .error s!"resource: out of gas: the fixed bound {G} is at least 2^64 ({M} iterations, {n.limit.word} limit, of at most {n.body} blocks)"
    | .bounded G =>
      .error s!"input: the document is out of gas, but verdictOf at {M} iterations is bounded {G}"
    | .unsupported => .error "loop: no fixed-fuel bound"

end Certify.Loop
