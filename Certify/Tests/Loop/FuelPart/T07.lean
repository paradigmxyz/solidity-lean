import Certify.Loop.Part.Resources

-- The part's report goes under the build directory, not beside the request in the source tree.
set_option certify.reportDir ".lake/build/certify-tests/reports"

/-! t07_certify_examples_fixed_fuel_word_limit: the recorded resource obligation as a loop_fuel document; the part refuses with
fixed_fuel's reason, as the recorded run did, and class gas_bound in its report. -/

/-- error: {"ok":false,"reason":"resource: out of gas: the fixed bound 148422299984391899293933288584136160286321466344418074985776731181343049572471246606 is at least 2^64 (115792089237316195423570985008687907853269984665640564039457584007913129639935 iterations, word limit, of at most 2 blocks)","step":"resource"} -/
#guard_msgs in
#certify loop_fuel "Certify/Tests/Loop/FuelPart/T07/request.json"
