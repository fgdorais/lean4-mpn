/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Default
public import MPN.Reuse

/-!
# The Lean side of the C API

The functions that `CApi/c/lmpn.c` gives GMP's `mpz_*` and `mpq_*` names, each exported under a
C name `lmpn_z_*` or `lmpn_q_*`. Arguments marked `@&` are borrowed, every other argument and
every result is owned.

They are the operations of `MPN.Int`, `MPN.Nat` and `MPN.Rat`, proved correct against `Int`, `Nat`
and `Rat`, and tested against GMP (`CApi/c/test.c`).
-/

set_option compiler.exportBorrowAnnotation true

namespace MPN.CApi

open MPN W64

/-! ## Construction and conversion -/

@[export lmpn_z_zero] public def zero (_ : Unit) : MPN.Int := 0

@[export lmpn_z_of_i64] public def ofI64 (i : Int64) : MPN.Int := MPN.Int.ofInt i.toInt

@[export lmpn_z_of_u64] public def ofU64 (n : UInt64) : MPN.Int := .nonneg (.small n)

/-- The integer `±n` of the limbs `a`, least significant first, negative when `neg ≠ 0`. -/
@[export lmpn_z_of_limbs] public def ofLimbs (a : ScalarArray.UInt64Array) (neg : UInt8) : MPN.Int :=
  GInt.Internal.ofSign (neg != 0) (GNat.ofLimbs (Limbs64.norm a) (Limbs64.isTrim_norm a))

/-- The limbs of `|x|`, least significant first, trimmed but with one limb at least. -/
@[export lmpn_z_limbs] public def limbs (x : @& MPN.Int) : ScalarArray.UInt64Array := x.natAbs.limbs

/-- The number of limbs of `|x|`, `0` for `0`, like `mpz_size`. -/
@[export lmpn_z_size] public def size (x : @& MPN.Int) : USize :=
  match x.natAbs with
  | .small w => if w = 0 then 0 else 1
  | .large a _ => a.usize

/-- The low limb of `|x|`, like `mpz_get_ui`. -/
@[export lmpn_z_low] public def low (x : @& MPN.Int) : UInt64 := Limbs64.lo x.natAbs

/-- `⌊log₂ |x|⌋ + 1`, the number of bits of `|x|`, `0` for `0`. -/
@[export lmpn_z_bits] public def bits (x : @& MPN.Int) : UInt64 :=
  if x.isZero then 0 else (x.natAbs.log2 + 1).toUInt64

/-- The decimal digits, with `-` in front of a negative integer. -/
@[export lmpn_z_get_str] public def getStr (x : @& MPN.Int) : String := x.repr

/-- The natural number of a string of decimal digits, which the caller has checked. -/
@[export lmpn_z_of_digits] public def ofDigits (s : @& String) (neg : UInt8) : MPN.Int :=
  match MPN.Nat.ofString? s with
  | some n => GInt.Internal.ofSign (neg != 0) n
  | none => 0

/-! ## Arithmetic -/

@[export lmpn_z_add] public def add (a b : @& MPN.Int) : MPN.Int := a + b
@[export lmpn_z_sub] public def sub (a b : @& MPN.Int) : MPN.Int := a - b
@[export lmpn_z_mul] public def mul (a b : @& MPN.Int) : MPN.Int := a * b
@[export lmpn_z_add_u] public def addU (a : @& MPN.Int) (n : UInt64) : MPN.Int := a.addW n
@[export lmpn_z_sub_u] public def subU (a : @& MPN.Int) (n : UInt64) : MPN.Int := a.subW n
@[export lmpn_z_mul_u] public def mulU (a : @& MPN.Int) (n : UInt64) : MPN.Int := a.mulW n
@[export lmpn_z_sqr] public def sqr (a : @& MPN.Int) : MPN.Int := a.sqr
@[export lmpn_z_neg] public def neg (a : @& MPN.Int) : MPN.Int := -a
@[export lmpn_z_abs] public def abs (a : @& MPN.Int) : MPN.Int := a.abs
@[export lmpn_z_pow] public def pow (a : @& MPN.Int) (n : UInt64) : MPN.Int := a ^ n.toNat

/-! ## Over the memory of the old value

The same operations with one more owned argument first, the old value of the result variable,
whose limbs the result reuses when the variable held the only reference (`MPN.Reuse`). The C side
never passes an operand as that argument.
-/

@[export lmpn_z_add_in] public def addIn (d : MPN.Int) (a b : @& MPN.Int) : MPN.Int :=
  GInt.addIn d a b
@[export lmpn_z_sub_in] public def subIn (d : MPN.Int) (a b : @& MPN.Int) : MPN.Int :=
  GInt.subIn d a b
@[export lmpn_z_mul_in] public def mulIn (d : MPN.Int) (a b : @& MPN.Int) : MPN.Int :=
  GInt.mulIn d a b
@[export lmpn_z_add_u_in] public def addUIn (d : MPN.Int) (a : @& MPN.Int) (n : UInt64) :
    MPN.Int := GInt.addWIn d a n
@[export lmpn_z_sub_u_in] public def subUIn (d : MPN.Int) (a : @& MPN.Int) (n : UInt64) :
    MPN.Int := GInt.subWIn d a n
@[export lmpn_z_mul_u_in] public def mulUIn (d : MPN.Int) (a : @& MPN.Int) (n : UInt64) :
    MPN.Int := GInt.mulWIn d a n

/-! ## Division

`T`, `F` and `C` round the quotient toward zero, `-∞` and `+∞`, like GMP's `tdiv`, `fdiv` and
`cdiv`; `E` is Euclid's, with a remainder in `[0, |b|)`, like `mpz_mod`. Every division by `0`
gives `0` and leaves the dividend as the remainder, where GMP traps.
-/

@[export lmpn_z_tdiv_q] public def tdivQ (a b : @& MPN.Int) : MPN.Int := a.tdiv b
@[export lmpn_z_tdiv_r] public def tdivR (a b : @& MPN.Int) : MPN.Int := a.tmod b
@[export lmpn_z_fdiv_q] public def fdivQ (a b : @& MPN.Int) : MPN.Int := a.fdiv b
@[export lmpn_z_fdiv_r] public def fdivR (a b : @& MPN.Int) : MPN.Int := a.fmod b
@[export lmpn_z_cdiv_q] public def cdivQ (a b : @& MPN.Int) : MPN.Int := a.cdiv b
@[export lmpn_z_cdiv_r] public def cdivR (a b : @& MPN.Int) : MPN.Int := a.cmod b
@[export lmpn_z_ediv_r] public def edivR (a b : @& MPN.Int) : MPN.Int := a.emod b

/-- `(q, r)` of `T`, `F` and `C` by one division (`GInt.tdivMod`, `fdivMod`, `cdivMod`). -/
@[export lmpn_z_tdiv_qr] public def tdivQR (a b : @& MPN.Int) : MPN.Int × MPN.Int := a.tdivMod b
@[export lmpn_z_fdiv_qr] public def fdivQR (a b : @& MPN.Int) : MPN.Int × MPN.Int := a.fdivMod b
@[export lmpn_z_cdiv_qr] public def cdivQR (a b : @& MPN.Int) : MPN.Int × MPN.Int := a.cdivMod b

/-- `a / b` for `b ∣ a`, like `mpz_divexact`: through the magnitudes. -/
@[export lmpn_z_divexact] public def divExact (a b : @& MPN.Int) : MPN.Int := a.tdiv b

/-! ## Shifts: `a * 2ⁿ`, and `a / 2ⁿ` rounded down, toward zero and up -/

@[export lmpn_z_mul_2exp] public def mul2exp (a : @& MPN.Int) (n : UInt64) : MPN.Int :=
  a <<< n.toNat

@[export lmpn_z_fdiv_q_2exp] public def fdivQ2exp (a : @& MPN.Int) (n : UInt64) : MPN.Int :=
  a >>> n.toNat

@[export lmpn_z_tdiv_q_2exp] public def tdivQ2exp (a : @& MPN.Int) (n : UInt64) : MPN.Int :=
  GInt.Internal.ofSign a.isNeg (a.natAbs >>> n.toNat)

@[export lmpn_z_cdiv_q_2exp] public def cdivQ2exp (a : @& MPN.Int) (n : UInt64) : MPN.Int :=
  -((-a) >>> n.toNat)

/-! ## Roots, gcd and comparisons -/

@[export lmpn_z_sqrt] public def sqrt (a : @& MPN.Int) : MPN.Int := .nonneg (MPN.Nat.sqrt a.natAbs)

/--
`(s, a - sᵏ)` for the `k`-th root `s` of `a` rounded toward zero, like `mpz_rootrem`, for odd `k`
or `a ≥ 0` (`MPN.Int.rootRem`); `(a, 0)` for `k = 0`.
-/
@[export lmpn_z_rootrem] public def rootRem (a : @& MPN.Int) (k : UInt64) : MPN.Int × MPN.Int :=
  MPN.Int.rootRem a k.toNat

/--
The `k`-th root of `a` rounded toward zero and whether it is exact, like `mpz_root`, for odd `k`
or `a ≥ 0` (`MPN.Int.rootExact`); `(a, true)` for `k = 0`.
-/
@[export lmpn_z_root] public def rootExact (a : @& MPN.Int) (k : UInt64) : MPN.Int × Bool :=
  MPN.Int.rootExact a k.toNat

/-- `1` if `a = bᵏ` for an integer `b` and `k ≥ 2`, else `0` (`MPN.Int.isPerfectPower`). -/
@[export lmpn_z_perfect_power_p] public def perfectPower (a : @& MPN.Int) : UInt8 :=
  if MPN.Int.isPerfectPower a then 1 else 0
@[export lmpn_z_gcd] public def gcd (a b : @& MPN.Int) : MPN.Int := .nonneg (a.gcd b)
@[export lmpn_z_lcm] public def lcm (a b : @& MPN.Int) : MPN.Int := .nonneg (a.lcm b)

/-- `-1`, `0` or `1` as `a < b`, `a = b`, `a > b`. -/
@[export lmpn_z_cmp] public def cmp (a b : @& MPN.Int) : Int32 :=
  if a.blt b then -1 else if b.blt a then 1 else 0

/-- `-1`, `0` or `1` as `|a| < |b|`, `|a| = |b|`, `|a| > |b|`. -/
@[export lmpn_z_cmpabs] public def cmpAbs (a b : @& MPN.Int) : Int32 :=
  if a.natAbs.blt b.natAbs then -1 else if b.natAbs.blt a.natAbs then 1 else 0

@[export lmpn_z_sgn] public def sgn (a : @& MPN.Int) : Int32 :=
  if a.isNeg then -1 else if a.isZero then 0 else 1

/-! ## Bits, in two's complement, like GMP's -/

@[export lmpn_z_com] public def com (a : @& MPN.Int) : MPN.Int := a.not

@[export lmpn_z_and] public def land (a b : @& MPN.Int) : MPN.Int := a.land b

@[export lmpn_z_ior] public def lor (a b : @& MPN.Int) : MPN.Int := a.lor b

@[export lmpn_z_xor] public def lxor (a b : @& MPN.Int) : MPN.Int := a.xor b

/-- Bit `n` of `a`, in two's complement. -/
@[export lmpn_z_tstbit] public def testBit (a : @& MPN.Int) (n : UInt64) : UInt8 :=
  if a.testBit n.toNat then 1 else 0

/-- The first bit from `n` of `a` that is one, in two's complement, like `mpz_scan1`, or
`2⁶⁴ - 1` when there is none (`GInt.scan1`, proved). -/
@[export lmpn_z_scan1] public def scan1 (a : @& MPN.Int) (n : UInt64) : UInt64 :=
  match a.scan1 n.toNat with
  | some r => r.toUInt64
  | none => ~~~0

/-- The first bit from `n` of `a` that is zero, in two's complement, like `mpz_scan0`, or
`2⁶⁴ - 1` when there is none (`GInt.scan0`, proved). -/
@[export lmpn_z_scan0] public def scan0 (a : @& MPN.Int) (n : UInt64) : UInt64 :=
  match a.scan0 n.toNat with
  | some r => r.toUInt64
  | none => ~~~0

/-! ## Modular arithmetic -/

/--
`(g, s, t)` with `g = gcd(a, b)` and `s a + t b = g`, normalized like `mpz_gcdext`
(`GInt.gcdExt`, proved).
-/
@[export lmpn_z_gcdext] public def gcdExt (a b : @& MPN.Int) : MPN.Int × MPN.Int × MPN.Int :=
  let r := a.gcdExt b
  (.nonneg r.1, r.2.1, r.2.2)

/--
The inverse of `a` modulo `|m|` in `[0, |m|)`, like `mpz_invert`, or none when there is none:
when `gcd(a, m) ≠ 1`, and for `m = 0`, where GMP's behaviour is undefined.
-/
@[export lmpn_z_invert] public def invert (a m : @& MPN.Int) : Option MPN.Int :=
  let m := m.abs
  if m.isZero then none else
  let r := a.gcdExt m
  if GNat.isOne r.1 then some (r.2.1.emod m) else none

/--
`b ^ e mod |m|` in `[0, |m|)`, like `mpz_powm` (`GInt.powMod`, proved), with the inverse of `b`
for `e < 0`, or none when `m = 0` or `b` has no inverse.
-/
@[export lmpn_z_powm] public def powMod (b e m : @& MPN.Int) : Option MPN.Int :=
  let m := m.abs
  if m.isZero then none else
  let base := if e.isNeg then invert b m else some (b.emod m)
  base.map fun b => .nonneg (b.powMod e.natAbs.toNat m.natAbs)

/-- The Kronecker symbol `(a/b)`, like `mpz_kronecker`, `mpz_jacobi` and `mpz_legendre`
(`GInt.kronecker`, proved to compute `Prime.kronecker`). -/
@[export lmpn_z_kronecker] public def kronecker (a b : @& MPN.Int) : Int32 :=
  (a.kronecker b).toInt32

/-! ## Combinatorics (`MPN.Comb`, proved against the plain definitions on `Nat`) -/

/-- `n!`, like `mpz_fac_ui`. -/
@[export lmpn_z_fac] public def fac (n : UInt64) : MPN.Int := .nonneg (GNat.factorial n.toNat)

/-- The `m`-multifactorial `n (n - m) (n - 2m) ⋯`, like `mpz_mfac_uiui` and `mpz_2fac_ui`. -/
@[export lmpn_z_mfac] public def mfac (n m : UInt64) : MPN.Int := .nonneg (GNat.mfac n.toNat m.toNat)

/-- The product of the primes up to `n`, like `mpz_primorial_ui`. -/
@[export lmpn_z_primorial] public def primorial (n : UInt64) : MPN.Int :=
  .nonneg (GNat.primorial n.toNat)

/-- `x choose k`, for negative `x` too, like `mpz_bin_ui`. -/
@[export lmpn_z_bin] public def bin (x : @& MPN.Int) (k : UInt64) : MPN.Int := x.choose k.toNat

/-- `n choose k`, like `mpz_bin_uiui`. -/
@[export lmpn_z_bin_uu] public def binUU (n k : UInt64) : MPN.Int :=
  .nonneg (GNat.choose n.toNat k.toNat)

/-- `(Fₙ, Fₙ₋₁)`, with `F₋₁ = 1`, like `mpz_fib2_ui`. -/
@[export lmpn_z_fib2] public def fib2 (n : UInt64) : MPN.Int × MPN.Int :=
  let p : MPN.Nat × MPN.Nat := GNat.fibPair n.toNat
  (.nonneg p.1, .nonneg p.2)

/-- `(Lₙ, Lₙ₋₁)`, with `L₋₁ = -1`, like `mpz_lucnum2_ui`. -/
@[export lmpn_z_luc2] public def luc2 (n : UInt64) : MPN.Int × MPN.Int :=
  if n = 0 then (2, -1) else
  let p : MPN.Nat × MPN.Nat := GNat.lucasPair n.toNat
  (.nonneg p.1, .nonneg p.2)

/-- `(y, k)` with `x = y fᵏ` and `f ∤ y`, like `mpz_remove`; `(x, 0)` for `|f| ≤ 1`
(`GInt.remove`). -/
@[export lmpn_z_remove] public def remove (x f : @& MPN.Int) : MPN.Int × UInt64 :=
  let r := x.remove f
  (r.1, r.2.toUInt64)

/-! ## Primes -/

/-- `mpz_probab_prime_p` on `|a|`: `2` prime, `1` probably prime, `0` composite
(`GNat.probabPrime`, proved to compute GMP's tests). -/
@[export lmpn_z_probab_prime_p] public def probabPrime (a : @& MPN.Int) (reps : UInt32) : UInt8 :=
  (GNat.probabPrime a.natAbs reps.toNat).toUInt8

/-- `mpz_nextprime`: the first probable prime above `a`, `2` for `a < 2`. -/
@[export lmpn_z_nextprime] public def nextPrime (a : @& MPN.Int) : MPN.Int :=
  .nonneg (GNat.nextPrime (if a.isNeg then 0 else a.natAbs))

/-- `mpz_prevprime`: the last probable prime below `a`, or none below `3`. -/
@[export lmpn_z_prevprime] public def prevPrime (a : @& MPN.Int) : Option MPN.Int :=
  if a.isNeg then none else (GNat.prevPrime a.natAbs).map fun p => .nonneg p.1

/-! ## Rational numbers

An `mpq_t` keeps its numerator and denominator as two `mpz_t`, as in GMP, and the `MPN.Rat`
they make, while both are the objects it was made with. An operation reads that `MPN.Rat`, or
makes one from the numerator and denominator by `ratOf` when they changed, and its result gives
the new numerator and denominator.
-/

/-- `n / d` in lowest terms, `0` for `d = 0`. -/
@[export lmpn_q_of] public def ratOf (n d : @& MPN.Int) : MPN.Rat :=
  GRat.div (GRat.ofGInt n) (GRat.ofGInt d)

/-- The numerator, the same object as the field of `q`. -/
@[export lmpn_q_num] public def ratNum (q : @& MPN.Rat) : MPN.Int := q.num

/-- The denominator, positive. -/
@[export lmpn_q_den] public def ratDen (q : @& MPN.Rat) : MPN.Int := .nonneg q.den

@[export lmpn_q_add] public def ratAdd (x y : @& MPN.Rat) : MPN.Rat := x + y
@[export lmpn_q_sub] public def ratSub (x y : @& MPN.Rat) : MPN.Rat := x - y
@[export lmpn_q_mul] public def ratMul (x y : @& MPN.Rat) : MPN.Rat := x * y
/-- `x / y`, `0` for `y = 0`. -/
@[export lmpn_q_div] public def ratDiv (x y : @& MPN.Rat) : MPN.Rat := x / y
@[export lmpn_q_neg] public def ratNeg (x : @& MPN.Rat) : MPN.Rat := -x
@[export lmpn_q_abs] public def ratAbs (x : @& MPN.Rat) : MPN.Rat := x.abs
/-- `1 / x`, `0` for `x = 0`. -/
@[export lmpn_q_inv] public def ratInv (x : @& MPN.Rat) : MPN.Rat := x⁻¹

@[export lmpn_q_mul_2exp] public def ratMul2exp (x : @& MPN.Rat) (n : UInt64) : MPN.Rat :=
  x * GRat.ofGInt (GInt.shiftLeft 1 n.toNat)

@[export lmpn_q_div_2exp] public def ratDiv2exp (x : @& MPN.Rat) (n : UInt64) : MPN.Rat :=
  x / GRat.ofGInt (GInt.shiftLeft 1 n.toNat)

/-- `-1`, `0` or `1` as `x < y`, `x = y` or `x > y`, as a 32-bit two's complement word. -/
@[export lmpn_q_cmp] public def ratCmp (x y : @& MPN.Rat) : UInt32 :=
  if x.blt y then 0xFFFFFFFF else if y.blt x then 1 else 0

@[export lmpn_q_equal] public def ratEqual (x y : @& MPN.Rat) : UInt8 := if x = y then 1 else 0

end MPN.CApi
