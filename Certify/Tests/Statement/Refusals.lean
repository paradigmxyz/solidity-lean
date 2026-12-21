import Certify.Statement.Command
import Certify.Statement.Linearization

/-!
# Refusals of the statement commands

Each input final.py refused (a statement input with a tactic or a colon, an allowed status true of
everything without a declared vacuity, a proof module that is the statement's, a constructor
argument of no ABI width, …) is refused by `certify_statement` before any declaration is made, with
the refusal as a JSON record. The modules these configs name do not exist: a refusal comes first.
The kernel's side (stale bytes, wrong gas bound, vacuous proofs, hostile proof modules) is
`Certify.Tests.Statement.FinalNeg`, run on a built run.
-/

-- bad-hex
/-- error: {"message":"--hex is not the lowercase hex of the bytecode","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"0G","shape":{"kind":"compiled","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"t.Shape","proof":"p","env":[]}}"#

-- odd-hex
/-- error: {"message":"--hex is not the lowercase hex of the bytecode","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"abc","shape":{"kind":"compiled","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"t.Shape","proof":"p","env":[]}}"#

-- bad-name
/-- error: {"message":"--name is not a Lean name","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"1x","contract":"C","hex":"00","shape":{"kind":"compiled","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"t.Shape","proof":"p","env":[]}}"#

-- bad-kind
/-- error: {"message":"shape.json: kind must be certified, functional, compiled or open_functional","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"strongest","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"t.Shape","proof":"p","env":[]}}"#

-- sorry-in-valid
/-- error: {"message":"shape.json: valid must be a term without tactics or commands, not \"fun _ => sorry\"","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"compiled","contract":"X.contract","fuel":"1","valid":"fun _ => sorry","gas":"fun _ => 1","spec_modules":[],"proof_module":"t.Shape","proof":"p","env":[]}}"#

-- tactic-in-proof
/-- error: {"message":"shape.json: proof must be a term without tactics or commands, not \"by decide\"","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"compiled","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"t.Shape","proof":"by decide","env":[]}}"#

-- colon-in-gas
/-- error: {"message":"shape.json: gas must be a term without tactics or commands, not \"(fun _ => 1 : Nat → Nat)\"","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"compiled","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"(fun _ => 1 : Nat → Nat)","spec_modules":[],"proof_module":"t.Shape","proof":"p","env":[]}}"#

-- proof-module-is-statement
/-- error: {"message":"shape.json: the proof module cannot be the statement or the final module","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"compiled","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"t.Statement","proof":"p","env":[]}}"#

-- proof-module-in-spec-modules
/-- error: {"message":"shape.json: the proof module cannot define the statement's inputs","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"compiled","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":["t.Shape"],"proof_module":"t.Shape","proof":"p","env":[]}}"#

-- statement-not-expected
/-- error: {"message":"shape.json: statement must be expected when present","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"compiled","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"t.Shape","proof":"p","env":[],"statement":"other"}}"#

-- spec-on-compiled
/-- error: {"message":"shape.json: kind compiled states no specification (no post)","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"compiled","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"t.Shape","proof":"p","env":[],"post":"fun call obs => obs.success = true"}}"#

-- trivial-allowed
/-- error: {"message":"shape.json: allowed is trivially true (\"fun _ _ => True\"): it must reject something, or vacuity must say why it does not","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"certified","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"t.Shape","proof":"p","env":[],"allowed":"fun _ _ => True","post":"fun call obs => obs.success = true","nonvacuous":"nv"}}"#

-- no-nonvacuity
/-- error: {"message":"shape.json: kind certified needs nonvacuous (a proof that the specification and the allowed statuses reject something) or vacuity (why that is not shown)","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"certified","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"t.Shape","proof":"p","env":[],"allowed":"fun _ obs => obs.success = true","post":"fun call obs => obs.success = true"}}"#

-- spec-export-and-post
/-- error: {"message":"shape.json: spec_export and post exclude each other","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"certified","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"t.Shape","proof":"p","env":[],"allowed_export":true,"spec_export":{"ctx":"c","step":"s"},"post":"fun _ _ => False","nonvacuous":"nv"}}"#

-- ctor-width
/-- error: {"message":"shape.json: a ctor_args bound must be 2 ^ W, W 1 (a bool) or a multiple of 8 from 8 to 256","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"compiled","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"t.Shape","proof":"p","env":[],"ctor_args":[{"var":"A0","lt":"2 ^ 7"}]}}"#

-- ctor-width-bool: a bool's bound 2 ^ 1 passes entry 0's check, so the refusal is entry 1's name
/-- error: {"message":"shape.json: ctor_args entry 1 must name A1","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"compiled","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"t.Shape","proof":"p","env":[],"ctor_args":[{"var":"A0","lt":"2 ^ 1"},{"var":"B","lt":"2 ^ 8"}]}}"#

-- ctor-width-zero
/-- error: {"message":"shape.json: a ctor_args bound must be 2 ^ W, W 1 (a bool) or a multiple of 8 from 8 to 256","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"compiled","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"t.Shape","proof":"p","env":[],"ctor_args":[{"var":"A0","lt":"2 ^ 0"}]}}"#

-- ctor-width-over
/-- error: {"message":"shape.json: a ctor_args bound must be 2 ^ W, W 1 (a bool) or a multiple of 8 from 8 to 256","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"compiled","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"t.Shape","proof":"p","env":[],"ctor_args":[{"var":"A0","lt":"2 ^ 257"}]}}"#

-- ctor-var
/-- error: {"message":"shape.json: ctor_args entry 0 must name A0","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"compiled","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"t.Shape","proof":"p","env":[],"ctor_args":[{"var":"B","lt":"2 ^ 8"}]}}"#

-- env-not-list
/-- error: {"message":"the run's config does not read: Certify.Statement.Config.shape: Certify.Statement.Shape.env: expected JSON array, got '\"x\"'","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"compiled","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"t.Shape","proof":"p","env":"x"}}"#

-- ib-clash
/-- error: {"message":"shape.json: iteration_bound.var must be a capitalised identifier","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"compiled","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"t.Shape","proof":"p","env":[],"iteration_bound":{"var":"code","max":3}}}"#

-- any-caller-fixed-route
/-- error: {"message":"shape.json: any_caller is for generic.caller any; the fixed route claims one caller","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"certified","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"t.Shape","proof":"p","env":[],"allowed_export":true,"spec_export":{"ctx":"c","step":"s"},"nonvacuous":"nv","statement":"expected","source_unit":"u","source_contract":"C","storage":"st","entries":[{"signature":"f()","fn":"f","sel":1,"arity":0}],"any_caller":{"module":"t.AnyCaller","proof":"p","gas":"g"}}}"#

-- sw-nonzero
/-- error: {"message":"shape.json: succeeds_witness: only the zero call is supported","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"certified","contract":"X.contract","fuel":"1","valid":"fun _ => True","gas":"fun _ => 1","spec_modules":[],"proof_module":"t.Shape","proof":"p","env":[],"allowed_export":true,"spec_export":{"ctx":"c","step":"s"},"nonvacuous":"nv","statement":"expected","storage":"st","succeeds_witness":{"function":"f","sel":1,"arity":1,"args":[5],"storage":[]}}}"#

-- loop-no-source
/-- error: {"message":"statement expected needs --source, this run's source file","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"certified","spec_modules":[],"proof_module":"t.Shape","statement":"expected","parts":[{"function":"f"}]}}"#

-- parts-unported
/-- error: {"message":"shape.json: parts without statement expected: not stated by this command yet","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_statement r#"{"name":"t","contract":"C","hex":"00","shape":{"kind":"compiled","spec_modules":[],"proof_module":"t.Shape","parts":[{"function":"f"}]}}"#

-- linearization: an order solc reports that C3 does not give is refused
/-- error: {"message":"linearization: the C3 order C, B, A is not the order solc reports (C, A, B): refused rather than flattened by either","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_linearization r#"{"name":"t","contract":"C","ast":{"nodeType":"SourceUnit","nodes":[{"nodeType":"ContractDefinition","id":1,"name":"A","baseContracts":[],"linearizedBaseContracts":[1]},{"nodeType":"ContractDefinition","id":2,"name":"B","baseContracts":[{"baseName":{"referencedDeclaration":1}}],"linearizedBaseContracts":[2,1]},{"nodeType":"ContractDefinition","id":3,"name":"C","baseContracts":[{"baseName":{"referencedDeclaration":1}},{"baseName":{"referencedDeclaration":2}}],"linearizedBaseContracts":[3,1,2]}]}}"#

-- linearization: no bases, no theorem
/-- info: linearization: none: A has no bases -/
#guard_msgs in
certify_linearization r#"{"name":"t","contract":"A","ast":{"nodeType":"SourceUnit","nodes":[{"nodeType":"ContractDefinition","id":1,"name":"A","baseContracts":[],"linearizedBaseContracts":[1]},{"nodeType":"ContractDefinition","id":2,"name":"B","baseContracts":[{"baseName":{"referencedDeclaration":1}}],"linearizedBaseContracts":[2,1]},{"nodeType":"ContractDefinition","id":3,"name":"C","baseContracts":[{"baseName":{"referencedDeclaration":1}},{"baseName":{"referencedDeclaration":2}}],"linearizedBaseContracts":[3,2,1]}]}}"#

-- linearization: a cycle
/-- error: {"message":"linearization: the inheritance graph has a cycle","ok":false,"refused":"statement"} -/
#guard_msgs in
certify_linearization r#"{"name":"t","contract":"B","ast":{"nodes":[{"nodeType":"ContractDefinition","id":1,"name":"A","baseContracts":[{"baseName":{"referencedDeclaration":2}}]},{"nodeType":"ContractDefinition","id":2,"name":"B","baseContracts":[{"baseName":{"referencedDeclaration":1}}]}]}}"#
