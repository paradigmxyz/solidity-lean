import Verify.AllValue.CounterDeployed
import Verify.ShapeCleanHigh
import Certify.Audit.Premises

/-! # A storage invariant over the real library

The premise audit (Certify/Audit/Premises.lean) on a statement built from the library's own
declarations: Counter's certified shape over valid calls from clean storage (\`cleanValid\`), the
claim that clean storage is invariant for that shape's semantics, program and valid calls, and the
lifecycle statement of that program and code that deploys the claim's initial storage. The audit
credits every assumed \`CleanHigh\`, and the lifecycle conjunct is the library's real proof of
Counter's creation (\`Verify.AllValue.CounterDeployed.created\`), not a stand-in. Counter has no
field narrower than its slot, so its lone slots are \`[]\`. -/

namespace Verify.ShapeCleanHighLibrary

open SolidCore.Refinement.Shapes SolidCore.Verify.Generic Verify.AllValue.CounterDeployed
open Contracts.VerifyCounter.Source Verify.LoopSource.Equiv.CounterCtx Verify.LoopSource.Equiv.CounterCtor

/-- The calls from the storage Counter's creation with the word 5 leaves. -/
def R : SolarTV.Call → Prop := fun call => call.storage = [(1, 5)]

/-- Those calls, from clean storage. -/
def V : SolarTV.Call → Prop := cleanValid R []

/-- The statement: the shape, the invariant beside it and the deployment, in every context. -/
def S : Prop :=
  ∃ c, contract? = .ok c ∧ ∀ ctx : Context, ctx.Ok →
    TranslationAt ((src 5).semAt ctx) c ctx code V (fun _ => 0) ∧
    StorageInvariant ((src 5).semAt ctx) c V (CleanHigh []) [(1, 5)] ∧
    Verify.Lifecycle.Statement fuel c counterInit code [5] [(1, 5)]

-- The audit accepts it, crediting the invariant.
#eval show Lean.Meta.MetaM Unit from do
  let some (.defnInfo d) := (← Lean.getEnv).find? ``S | throwError "no S"
  let (fs, err?) ← Certify.Audit.Premises.audit d.value #[]
  if let some e := err? then throwError e
  unless fs.any (·.witness? == some Certify.Audit.Premises.invariantClaim) do
    throwError "no invariant premise was credited"

/-- The lifecycle conjunct is the library's proof of Counter's creation with the word 5. -/
example : ∃ c, contract? = .ok c ∧ Verify.Lifecycle.Statement fuel c counterInit code [5] [(1, 5)] := by
  obtain ⟨c, hc⟩ := Contracts.VerifyCounter.Source.contract_ok
  exact ⟨c, hc, (created hc (by norm_num)).2⟩

end Verify.ShapeCleanHighLibrary
