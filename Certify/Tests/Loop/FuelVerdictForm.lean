import Certify.Loop.FuelVerdict
import Certify.Loop.Resources

/-! Which inputs the fixed-fuel verdict reads as fixed_fuel's legacy obligation: only one of the
legacy record's form, without a document envelope's `schema`, `version` or `body` and with no `kind`
but the legacy record's. An input with any of those, malformed or with valid legacy numbers beside
it, is a document and is refused by the document reader. -/

namespace Certify.Tests.Loop.FuelVerdictForm

open Lean Certify.Loop Certify.Loop.Resources

/-- A malformed envelope (a numeric schema, a version no reader has, an empty body) around valid
legacy numbers. -/
def hybrid : String := r#"{"schema":0,"version":"9.9","kind":"loop_fuel","body":{},"header":1,"B":1,"X":1,"E":1,"M":1,"G":2,"bmax":1,"per_iteration_gas":1,"exit_gas":1,"verdict":"bounded","loop":{"limit":"word"}}"#

/-- The legacy numbers alone. -/
def legacy : String := r#"{"header":1,"B":1,"X":1,"E":1,"M":1,"G":2,"bmax":1,"per_iteration_gas":1,"exit_gas":1,"verdict":"bounded","loop":{"limit":"word"}}"#

/-- A legacy record as fixed_fuel.py writes it, with its own `kind` and extra fields. -/
def real : String := r#"{"kind":"fixed-fuel","final_evm_ir":"Evm3","F":3,"memory":0,"lean":"x","header":1,"B":1,"X":1,"E":1,"M":1,"G":2,"bmax":1,"per_iteration_gas":1,"exit_gas":1,"verdict":"bounded","loop":{"limit":"word"}}"#

def refused (s : String) : Bool := (verdictLine s).startsWith "{\"ok\":false"

#guard verdictLine legacy == "{\"G\":2,\"ok\":true,\"verdict\":\"bounded\"}"
#guard verdictLine real == "{\"G\":2,\"ok\":true,\"verdict\":\"bounded\"}"
#guard refused hybrid
#guard refused (hybrid.replace "\"schema\":0" "\"schema\":null")
#guard refused (hybrid.replace "\"schema\":0" "\"schema\":\"wrong\"")
#guard refused (legacy.replace "{\"header\"" "{\"body\":null,\"header\"")
#guard refused (legacy.replace "{\"header\"" "{\"version\":\"2.4\",\"header\"")
#guard refused (legacy.replace "{\"header\"" "{\"kind\":\"loop_fuel\",\"header\"")
#guard refused "{}"

#guard !isLegacyForm (Json.parse hybrid |>.toOption.getD .null)
#guard isLegacyForm (Json.parse real |>.toOption.getD .null)

-- The command form reads the legacy record only.
#guard (Resources.verdictOfJson (Json.parse legacy |>.toOption.getD .null)) matches .ok 2
#guard (Resources.verdictOfJson (Json.parse hybrid |>.toOption.getD .null)) matches .error _

end Certify.Tests.Loop.FuelVerdictForm
