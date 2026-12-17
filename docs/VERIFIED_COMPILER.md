# Verified compiler for source profiles

There are three different questions here.

* **Will the reference compiler produce an implementation for my source?**
  For a chosen profile and every source in its domain, yes. This is a
  theorem about a compiler function in Lean. The domain includes static
  representation, stack and code-size checks. It does not require a
  successful search for an optimized implementation.
* **Does this particular byte pair implement that source?** Supply both
  creation and runtime bytes. Success proves the claim for those exact
  bytes, including the stated resource bounds. Failure is inconclusive.
* **Is every output of the Rust compiler correct?** This library does not
  prove that. In particular, a proof about the reference compiler is not a
  proof about another compiler's output unless the bytes agree.

The [translation driver](../scripts/translation/README.md) checks a separate
claim with ordered compiler stages. For the release theorem and its proof
policy see [the certification target](CERTIFICATION_TARGET.md). Nothing here
modifies that target, changes its source semantics, qualifies an artifact for
release, or turns a blocked contract into a release success.

## Try it

Use the pinned toolchain and dependency revisions in a trusted checkout.
From the repository root, with Python 3.11 or later:

```sh
export LEAN_NUM_THREADS=2
lake -R build -KleanMemory=6150 VerifiedCompiler

src=examples/verified/Scale.sol
out=$(mktemp -d)
pin=$(python3 -I scripts/verified-compiler.py emit word "$src" "$out/scale")
python3 -I scripts/verified-compiler.py replay word "$src" "$out/scale" --pin "$pin"
```

An output directory must not already exist. On success it contains
`manifest.json` and `Result.lean`. The only standard output of the driver
is the SHA-256 of the canonical manifest. Keep it independently of the
directory. A recipient must independently choose the source and profile
as well as authenticate the pin. Replay reconstructs a new Lean input
from those data; it does not import or execute the submitted module.

To check a specific build, supply its creation and runtime objects as
lowercase hex without a `0x` prefix. Leave all metadata in place. With
`jq` and `solar` on PATH, this produces and checks one optimized build
using the options from [this compiler revision](https://github.com/paradigmxyz/solar/commit/ae1e2218656e165a5016475a0fd0a1376e7c523d).

```sh
src=examples/verified/Scale.sol
out=$(mktemp -d)
jq -Rs '{
  language: "Solidity",
  sources: {"Probe.sol": {content: .}},
  settings: {
    evmVersion: "osaka",
    optimizer: {enabled: true, runs: 200},
    outputSelection: {"*": {"*": ["evm.bytecode.object",
                                  "evm.deployedBytecode.object",
                                  "evm.methodIdentifiers", "abi"]}}
  }
}' < "$src" | solar -j1 -Zvalidate-ir=true --standard-json > "$out/build.json"
jq -er '.contracts["Probe.sol"].Scale.evm.bytecode.object' "$out/build.json" > "$out/init.hex"
jq -er '.contracts["Probe.sol"].Scale.evm.deployedBytecode.object' "$out/build.json" > "$out/run.hex"

pin=$(python3 -I scripts/verified-compiler.py check word "$src" "$out/build" \
  --creation "$out/init.hex" --runtime "$out/run.hex" --gas 1000000 --steps 8000)
python3 -I scripts/verified-compiler.py replay word "$src" "$out/build" --pin "$pin"
```

The two numbers are proposed per-call resource bounds, not observations
from one execution. The checker must establish them. The creation budget
is computed from the image. This command submits a singleton candidate
list. It never reports success for different bytes, even if the reference
compiler can compile the source. The checker does not prove who produced
the bytes. Bind compiler versions, flags and build inputs separately if
provenance matters.

The integration checks (`python3 -I tests/verified/test_driver.py`) also
replace creation, runtime, gas and step fields separately and recompute
both the proof text and the manifest digest. In addition to checking that
the driver refuses each submission, the tests prove in Lean that all four
exact output checks evaluate to false.

## What the kernel checks

The [compiler interface](../VerifiedCompiler/Compiler.lean) pairs each
source domain with a denotation and an executable pipeline.
`VerifiedCompiler.correct` states, for all nine profiles, literal source
bytes, natural-number search bounds and lists of untrusted proposals:

1. The input is in the domain if and only if compilation yields an image.
2. Every returned image has those source bytes and meets that profile's
   preservation predicate.
3. The exact output check succeeds if and only if the requested
   source, creation code, runtime and bounds satisfy `Claim` for this run.

The first two parts do not depend on the optimizer returning anything.
An unsuccessful candidate search can use the proved emitter. The third
part checks the actual selected output, **not** whether an arbitrary
semantically equivalent EVM implementation exists. Compiler totality on
the domain does not imply completeness of the validator, nor that every
kernel reduction will fit a particular machine's resource limits.

`emit` invokes the emitter without offers. `check` uses fixed search
budgets of 800 and 200; these are not gas limits. The driver's first
calculation is untrusted. For either mode it generates a small theorem
with the full literal data and closes its computational premise using
`decide +kernel`. The generator encodes each byte string as a length and
a little-endian integer, so leading and trailing zeroes are unambiguous.
The [framing lemma](../VerifiedCompiler/EVM/ABI.lean) establishes the
round trip. The proof checks the entire output rather than just a hash.

A single kernel reduction can end up evaluating source expressions again
for each symbolic path. For a supplied build the [guide generator](../VerifiedCompiler/Guide.lean)
can suggest intermediate trees as data. The manifest stores these optional
hints as prefix tokens. The driver decodes only fixed constructors, operators
and bounded integers. The [staged proofs](../VerifiedCompiler/Compiler.lean)
check the suggested values against the actual computations, then use them
to establish the same `Claim`. Index partitions still have to cover every
region. No equality is assumed, and replay neither runs the guide generator
nor executes text from the manifest.

## Scope

A profile is an explicit restricted source language, not the full Solidity
frontend. The syntax and its meaning are the definitions in Lean. There
is no assertion that this parser accepts exactly the same text as solc,
or that these definitions coincide with SolidCore or every Solidity
version. Compiler metadata and ASTs are not used to read the source here.
A pragma is syntax, not a request to switch the model. Start from a
well-formed source and use the profile that describes the intended semantics.

| Profile | Example source | Representative feature | Reader or source model |
| --- | --- | --- | --- |
| `word` | [Scale](../examples/verified/Scale.sol) | Word operations and control flow | [Source](../VerifiedCompiler/Source/Unit.lean) |
| `scalar` | [Credit](../examples/verified/Credit.sol) | State, getters and scalar assignments | [Scalar](../VerifiedCompiler/Scalar/Reader.lean) |
| `arithmetic` | [Increment](../examples/verified/Increment.sol) | Fixed-width signed and unsigned expressions | [Arithmetic](../VerifiedCompiler/Arithmetic/Parse.lean) |
| `packed` | [Totals](../examples/verified/Totals.sol) | Fields sharing storage words | [Layout](../VerifiedCompiler/Layout/Read.lean) |
| `product` | [Readings](../examples/verified/Readings.sol) | Structs and statically selected aggregate fields | [Product](../VerifiedCompiler/Product/Reader.lean) |
| `indexed` | [Buffer](../examples/verified/Buffer.sol) | Fixed arrays with runtime indices | [Index](../VerifiedCompiler/Product/Index.lean) |
| `keyed` | [Stock](../examples/verified/Stock.sol) | Word-valued mapping indexed by a parameter | [Key](../VerifiedCompiler/Mappings/Parse.lean) |
| `nested` | [Holdings](../examples/verified/Holdings.sol) | Nested word-valued mappings | [Path](../VerifiedCompiler/Mappings/Source.lean) |
| `vector` | [Queue](../examples/verified/Queue.sol) | Dynamic word-array methods | [Array](../VerifiedCompiler/Effects/Parse.lean) |

These descriptions are examples, not a compositional grammar: a source
using two features in the table need not belong to either profile. In
particular do not infer general recursion, linking, arbitrary constructors,
inline assembly, external calls or a complete Solidity implementation.
For vectors, the abstract history theorem additionally checks separation
of the length and data slots. The [input partition](../VerifiedCompiler/Validation/Regions.lean)
for fixed arrays includes the full out-of-range case. A cutoff limits
search, not the universally quantified inputs.

The target is the [SolarTV byte interpreter](../tv/SolarTV/EVMIR/State/Interpreter.lean).
Read the exact hypotheses in the word [preservation](../VerifiedCompiler/Validation/Preservation.lean),
state [model](../VerifiedCompiler/State/Compiler.lean), mapping
[model](../VerifiedCompiler/Mappings/Compiler.lean) and vector
[history](../VerifiedCompiler/Effects/History.lean) definitions. These
are creation and call semantics with explicit configuration, deployment,
input-size and work/gas premises. They are not equality of gas usage, a
whole-transaction validity theorem or a proof of the interpreter against
a live chain. [A concrete tariff](../VerifiedCompiler/Mappings/Memory.lean)
witnesses the target configuration assumptions.

Use a trusted, isolated Lean installation and dependency tree. The driver
is not a hermetic toolchain provisioner. The kernel, imported definitions
and libraries, the I/O that identifies the literal inputs, and the
interpretation of the source and EVM models are part of the trust boundary.
The [library root](../VerifiedCompiler.lean) pins the axiom reports; the
driver also checks the resulting theorem's report.
