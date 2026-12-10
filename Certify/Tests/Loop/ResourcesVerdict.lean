import Certify.Loop.Resources
import Certify.Loop.ResourcesTest

/-!
# Refusal parity of the fixed-fuel verdict

fixed_fuel's obligations of the recorded runs it rejects (word_limit, LoopRuntime, and the four
Counter entries, which share one obligation), as the driver recorded them: `verdictOf` on their
numbers is out of gas, and the command refuses with fixed_fuel.py's reason, numbers included.
-/

-- word_limit
#certify_refuses "resource" "resource: out of gas: the fixed bound 148422299984391899293933288584136160286321466344418074985776731181343049572471246606 is at least 2^64 (115792089237316195423570985008687907853269984665640564039457584007913129639935 iterations, word limit, of at most 2 blocks)" in
certify_fixed_fuel_verdict "{\"B\":2,\"E\":1,\"G\":148422299984391899293933288584136160286321466344418074985776731181343049572471246606,\"X\":3,\"bmax\":29,\"exit_gas\":2563606,\"header\":5,\"per_iteration_gas\":1281800,\"verdict\":\"out-of-gas\",\"loop\":{\"limit\":\"word\"},\"M\":115792089237316195423570985008687907853269984665640564039457584007913129639935}"

-- LoopRuntime
#certify_refuses "resource" "resource: out of gas: the fixed bound 112596227574366268429880425822448121596519733088868884471968554689294727261875225012 is at least 2^64 (115792089237316195423570985008687907853269984665640564039457584007913129639935 iterations, word limit, of at most 2 blocks)" in
certify_fixed_fuel_verdict "{\"B\":2,\"E\":2,\"G\":112596227574366268429880425822448121596519733088868884471968554689294727261875225012,\"X\":3,\"bmax\":22,\"exit_gas\":2431012,\"header\":8,\"per_iteration_gas\":972400,\"verdict\":\"out-of-gas\",\"loop\":{\"limit\":\"word\"},\"M\":115792089237316195423570985008687907853269984665640564039457584007913129639935}"

-- Counter
#certify_refuses "resource" "resource: out of gas: the fixed bound 163776331017260026807098801196288176867665066311082013777408806820792330562727600012 is at least 2^64 (115792089237316195423570985008687907853269984665640564039457584007913129639935 iterations, word limit, of at most 2 blocks)" in
certify_fixed_fuel_verdict "{\"B\":2,\"E\":2,\"G\":163776331017260026807098801196288176867665066311082013777408806820792330562727600012,\"X\":3,\"bmax\":32,\"exit_gas\":3536012,\"header\":8,\"per_iteration_gas\":1414400,\"verdict\":\"out-of-gas\",\"loop\":{\"limit\":\"word\"},\"M\":115792089237316195423570985008687907853269984665640564039457584007913129639935}"

-- control: at Kmax (16051813499571) horn's ok_transfer numbers are bounded
certify_fixed_fuel_verdict "{\"B\":2,\"E\":1,\"X\":2,\"header\":2,\"M\":16051813499571,\"G\":18446744073708717003,\"bmax\":26,\"per_iteration_gas\":1149200,\"exit_gas\":1723803,\"verdict\":\"bounded\",\"loop\":{\"limit\":\"arg\"}}"

-- one more iteration is out of gas
#certify_refuses "resource" "resource: out of gas: the fixed bound" in
certify_fixed_fuel_verdict "{\"B\":2,\"E\":1,\"X\":2,\"header\":2,\"M\":16051813499572,\"G\":18446744073709866203,\"bmax\":26,\"per_iteration_gas\":1149200,\"exit_gas\":1723803,\"verdict\":\"out-of-gas\",\"loop\":{\"limit\":\"arg\"}}"
