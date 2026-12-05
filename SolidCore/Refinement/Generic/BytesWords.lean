/-!
# Word facts the spec tactics read for bytesN parameters

A `bytesN` parameter (`0 < N < 32`) is checked by the generic stage's guard `bnGuard N`, which
masks the argument word with the low-mask literal `2 ^ (8 * (32 - N)) - 1`
(`Generic.eval_and_lowMask`). The spec tactics (`tree_meets_fixed`, `tree_succeeds_try`, ...) see the
evaluated guard as `x &&& <literal>`, an atom to `omega`; `mask_N` states it as `x % 2 ^ (8 * (32 - N))`,
with the literal written out so that `simp` matches it. A comparison of such a parameter is a bool
result word `if c then 1 else 0`: `ite01_mod`, `ite01_le` and `ite01_eq_zero` read it as `c`.
tools/certify/spec_connect.py passes them to the tactics of a function whose erased tree masks a
`bytesN` parameter.
-/

namespace SolidCore.Refinement.Generic.BytesWords

/-- The low-mask literal of a `bytes1` guard. -/
theorem mask_1 (x : Nat) : x &&& 452312848583266388373324160190187140051835877600158453279131187530910662655 = x % 2 ^ 248 :=
  Nat.and_two_pow_sub_one_eq_mod x 248

/-- The low-mask literal of a `bytes2` guard. -/
theorem mask_2 (x : Nat) : x &&& 1766847064778384329583297500742918515827483896875618958121606201292619775 = x % 2 ^ 240 :=
  Nat.and_two_pow_sub_one_eq_mod x 240

/-- The low-mask literal of a `bytes3` guard. -/
theorem mask_3 (x : Nat) : x &&& 6901746346790563787434755862277025452451108972170386555162524223799295 = x % 2 ^ 232 :=
  Nat.and_two_pow_sub_one_eq_mod x 232

/-- The low-mask literal of a `bytes4` guard. -/
theorem mask_4 (x : Nat) : x &&& 26959946667150639794667015087019630673637144422540572481103610249215 = x % 2 ^ 224 :=
  Nat.and_two_pow_sub_one_eq_mod x 224

/-- The low-mask literal of a `bytes5` guard. -/
theorem mask_5 (x : Nat) : x &&& 105312291668557186697918027683670432318895095400549111254310977535 = x % 2 ^ 216 :=
  Nat.and_two_pow_sub_one_eq_mod x 216

/-- The low-mask literal of a `bytes6` guard. -/
theorem mask_6 (x : Nat) : x &&& 411376139330301510538742295639337626245683966408394965837152255 = x % 2 ^ 208 :=
  Nat.and_two_pow_sub_one_eq_mod x 208

/-- The low-mask literal of a `bytes7` guard. -/
theorem mask_7 (x : Nat) : x &&& 1606938044258990275541962092341162602522202993782792835301375 = x % 2 ^ 200 :=
  Nat.and_two_pow_sub_one_eq_mod x 200

/-- The low-mask literal of a `bytes8` guard. -/
theorem mask_8 (x : Nat) : x &&& 6277101735386680763835789423207666416102355444464034512895 = x % 2 ^ 192 :=
  Nat.and_two_pow_sub_one_eq_mod x 192

/-- The low-mask literal of a `bytes9` guard. -/
theorem mask_9 (x : Nat) : x &&& 24519928653854221733733552434404946937899825954937634815 = x % 2 ^ 184 :=
  Nat.and_two_pow_sub_one_eq_mod x 184

/-- The low-mask literal of a `bytes10` guard. -/
theorem mask_10 (x : Nat) : x &&& 95780971304118053647396689196894323976171195136475135 = x % 2 ^ 176 :=
  Nat.and_two_pow_sub_one_eq_mod x 176

/-- The low-mask literal of a `bytes11` guard. -/
theorem mask_11 (x : Nat) : x &&& 374144419156711147060143317175368453031918731001855 = x % 2 ^ 168 :=
  Nat.and_two_pow_sub_one_eq_mod x 168

/-- The low-mask literal of a `bytes12` guard. -/
theorem mask_12 (x : Nat) : x &&& 1461501637330902918203684832716283019655932542975 = x % 2 ^ 160 :=
  Nat.and_two_pow_sub_one_eq_mod x 160

/-- The low-mask literal of a `bytes13` guard. -/
theorem mask_13 (x : Nat) : x &&& 5708990770823839524233143877797980545530986495 = x % 2 ^ 152 :=
  Nat.and_two_pow_sub_one_eq_mod x 152

/-- The low-mask literal of a `bytes14` guard. -/
theorem mask_14 (x : Nat) : x &&& 22300745198530623141535718272648361505980415 = x % 2 ^ 144 :=
  Nat.and_two_pow_sub_one_eq_mod x 144

/-- The low-mask literal of a `bytes15` guard. -/
theorem mask_15 (x : Nat) : x &&& 87112285931760246646623899502532662132735 = x % 2 ^ 136 :=
  Nat.and_two_pow_sub_one_eq_mod x 136

/-- The low-mask literal of a `bytes16` guard. -/
theorem mask_16 (x : Nat) : x &&& 340282366920938463463374607431768211455 = x % 2 ^ 128 :=
  Nat.and_two_pow_sub_one_eq_mod x 128

/-- The low-mask literal of a `bytes17` guard. -/
theorem mask_17 (x : Nat) : x &&& 1329227995784915872903807060280344575 = x % 2 ^ 120 :=
  Nat.and_two_pow_sub_one_eq_mod x 120

/-- The low-mask literal of a `bytes18` guard. -/
theorem mask_18 (x : Nat) : x &&& 5192296858534827628530496329220095 = x % 2 ^ 112 :=
  Nat.and_two_pow_sub_one_eq_mod x 112

/-- The low-mask literal of a `bytes19` guard. -/
theorem mask_19 (x : Nat) : x &&& 20282409603651670423947251286015 = x % 2 ^ 104 :=
  Nat.and_two_pow_sub_one_eq_mod x 104

/-- The low-mask literal of a `bytes20` guard. -/
theorem mask_20 (x : Nat) : x &&& 79228162514264337593543950335 = x % 2 ^ 96 :=
  Nat.and_two_pow_sub_one_eq_mod x 96

/-- The low-mask literal of a `bytes21` guard. -/
theorem mask_21 (x : Nat) : x &&& 309485009821345068724781055 = x % 2 ^ 88 :=
  Nat.and_two_pow_sub_one_eq_mod x 88

/-- The low-mask literal of a `bytes22` guard. -/
theorem mask_22 (x : Nat) : x &&& 1208925819614629174706175 = x % 2 ^ 80 :=
  Nat.and_two_pow_sub_one_eq_mod x 80

/-- The low-mask literal of a `bytes23` guard. -/
theorem mask_23 (x : Nat) : x &&& 4722366482869645213695 = x % 2 ^ 72 :=
  Nat.and_two_pow_sub_one_eq_mod x 72

/-- The low-mask literal of a `bytes24` guard. -/
theorem mask_24 (x : Nat) : x &&& 18446744073709551615 = x % 2 ^ 64 :=
  Nat.and_two_pow_sub_one_eq_mod x 64

/-- The low-mask literal of a `bytes25` guard. -/
theorem mask_25 (x : Nat) : x &&& 72057594037927935 = x % 2 ^ 56 :=
  Nat.and_two_pow_sub_one_eq_mod x 56

/-- The low-mask literal of a `bytes26` guard. -/
theorem mask_26 (x : Nat) : x &&& 281474976710655 = x % 2 ^ 48 :=
  Nat.and_two_pow_sub_one_eq_mod x 48

/-- The low-mask literal of a `bytes27` guard. -/
theorem mask_27 (x : Nat) : x &&& 1099511627775 = x % 2 ^ 40 :=
  Nat.and_two_pow_sub_one_eq_mod x 40

/-- The low-mask literal of a `bytes28` guard. -/
theorem mask_28 (x : Nat) : x &&& 4294967295 = x % 2 ^ 32 :=
  Nat.and_two_pow_sub_one_eq_mod x 32

/-- The low-mask literal of a `bytes29` guard. -/
theorem mask_29 (x : Nat) : x &&& 16777215 = x % 2 ^ 24 :=
  Nat.and_two_pow_sub_one_eq_mod x 24

/-- The low-mask literal of a `bytes30` guard. -/
theorem mask_30 (x : Nat) : x &&& 65535 = x % 2 ^ 16 :=
  Nat.and_two_pow_sub_one_eq_mod x 16

/-- The low-mask literal of a `bytes31` guard. -/
theorem mask_31 (x : Nat) : x &&& 255 = x % 2 ^ 8 :=
  Nat.and_two_pow_sub_one_eq_mod x 8

/-- A bool result word stays below `2 ^ 256`. -/
theorem ite01_mod (c : Prop) [Decidable c] :
    (if c then 1 else 0 : Nat) % 115792089237316195423570985008687907853269984665640564039457584007913129639936 =
      if c then 1 else 0 := by
  split <;> rfl

/-- A bool result word decodes as a bool. -/
theorem ite01_le (c : Prop) [Decidable c] : ((if c then 1 else 0 : Nat) ≤ 1) = True := by
  split <;> simp

/-- A bool result word is zero exactly when its condition fails. -/
theorem ite01_eq_zero (c : Prop) [Decidable c] : ((if c then 1 else 0 : Nat) = 0) = ¬c := by
  split <;> simp_all

end SolidCore.Refinement.Generic.BytesWords
