import Certify.Rec.Final

/-! Tests of `Certify.Rec.Final.decreases`: the measure the front end reads from a function's
documentation, on the cases the original regular expression `@custom:decreases\s+(\S[^\n]*)` was
run on (expected values from it). -/

open Certify.Rec.Final

#guard decreases "@custom:decreases n" == some "n"
#guard decreases "@custom:decreases   n - 1  \nmore" == some "n - 1"
#guard decreases "@custom:decreases\n  n" == some "n"
#guard decreases "@custom:decreasesn" == none
#guard decreases "@custom:decreases   " == none
#guard decreases "x @custom:decreases\t a+b\t" == some "a+b"
#guard decreases "@custom:decreases  \n@custom:decreases m" == some "@custom:decreases m"
#guard decreases "" == none
#guard decreases "@notice no measure" == none
#guard decreases "@custom:decreases n\n@custom:decreases m" == some "n"
