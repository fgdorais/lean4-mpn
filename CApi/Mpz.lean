/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Default

/-!
# The Lean side of the C API

The functions that `CApi/c/mpnz.c` gives GMP's `mpz_*` names, each exported under a C name
`lmpn_z_*`. Arguments marked `@&` are borrowed, every other argument and every result is owned.

Most of them are the operations of `MPN.Int` and `MPN.Nat`, proved correct against `Int` and
`Nat`. The others are glue, tested against GMP (`CApi/c/test.c`) but not proved: the
two's-complement bitwise operations, `testBit`, `powMod` and `invert`.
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
@[export lmpn_z_sqr] public def sqr (a : @& MPN.Int) : MPN.Int := a.sqr
@[export lmpn_z_neg] public def neg (a : @& MPN.Int) : MPN.Int := -a
@[export lmpn_z_abs] public def abs (a : @& MPN.Int) : MPN.Int := a.abs
@[export lmpn_z_pow] public def pow (a : @& MPN.Int) (n : UInt64) : MPN.Int := a ^ n.toNat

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

/-- `~n`, that is `-n - 1`. -/
@[inline] private def notN (n : MPN.Nat) : MPN.Int := -(GInt.nonneg n) - 1

@[export lmpn_z_com] public def com (a : @& MPN.Int) : MPN.Int := -a - 1

/-
For a negative `x = -m`, `x = ~(m - 1)`; then `a & ~b = a - (a & b)`, `~a & ~b = ~(a | b)`,
`a | ~b = ~(b - (a & b))`, `~a | ~b = ~(a & b)`, `a ^ ~b = ~(a ^ b)` and `~a ^ ~b = a ^ b`.
-/

@[export lmpn_z_and] public def land (a b : @& MPN.Int) : MPN.Int :=
  match a, b with
  | .nonneg x, .nonneg y => .nonneg (x.land y)
  | .nonneg x, .negative y _ => .nonneg (x - x.land (y - 1))
  | .negative x _, .nonneg y => .nonneg (y - y.land (x - 1))
  | .negative x _, .negative y _ => notN ((x - 1).lor (y - 1))

@[export lmpn_z_ior] public def lor (a b : @& MPN.Int) : MPN.Int :=
  match a, b with
  | .nonneg x, .nonneg y => .nonneg (x.lor y)
  | .nonneg x, .negative y _ => notN ((y - 1) - (y - 1).land x)
  | .negative x _, .nonneg y => notN ((x - 1) - (x - 1).land y)
  | .negative x _, .negative y _ => notN ((x - 1).land (y - 1))

@[export lmpn_z_xor] public def lxor (a b : @& MPN.Int) : MPN.Int :=
  match a, b with
  | .nonneg x, .nonneg y => .nonneg (x.xor y)
  | .nonneg x, .negative y _ => notN (x.xor (y - 1))
  | .negative x _, .nonneg y => notN ((x - 1).xor y)
  | .negative x _, .negative y _ => .nonneg ((x - 1).xor (y - 1))

/-- Bit `n` of `a`, in two's complement. -/
@[export lmpn_z_tstbit] public def testBit (a : @& MPN.Int) (n : UInt64) : UInt8 :=
  let bit (m : MPN.Nat) : Bool := !((m >>> n.toNat).land 1).isZero
  match a with
  | .nonneg m => if bit m then 1 else 0
  | .negative m _ => if bit (m - 1) then 0 else 1

/-! ## Modular arithmetic -/

/-- `b ^ e mod m` for `m ≠ 0`, by squaring and multiplying from the top bit of `e` down. -/
public def powModN (b e m : MPN.Nat) : MPN.Nat := Id.run do
  let b := b % m
  if GNat.isZero e then return 1 % m
  let es := e.limbs
  let top := e.log2
  let mut r : MPN.Nat := b
  for i' in [0:top] do
    let i := top - 1 - i'
    r := GNat.sqr r % m
    if (es[i / 64]! >>> (i % 64).toUInt64) &&& 1 != 0 then
      r := r * b % m
  return r

/--
`(g, s)` with `g = gcd(a, m)` and `s * a ≡ g (mod m)`, by Euclid's extended algorithm on the
nonnegative `a` and `m`.
-/
public def gcdExt (a m : MPN.Int) : MPN.Int × MPN.Int := Id.run do
  let mut r₀ := a
  let mut r₁ := m
  let mut s₀ : MPN.Int := 1
  let mut s₁ : MPN.Int := 0
  -- `r₁` decreases strictly, so this is a bound that is never reached.
  for _ in [0:64 * (m.natAbs.limbs.size + 1) + 2] do
    if r₁.isZero then break
    let q := r₀.fdiv r₁
    (r₀, r₁) := (r₁, r₀ - q * r₁)
    (s₀, s₁) := (s₁, s₀ - q * s₁)
  return (r₀, s₀)

/--
The inverse of `a` modulo `|m|` in `[0, |m|)`, like `mpz_invert`, or none when there is none:
when `gcd(a, m) ≠ 1`, and for `m = 0`, where GMP's behaviour is undefined.
-/
@[export lmpn_z_invert] public def invert (a m : @& MPN.Int) : Option MPN.Int :=
  let m := m.abs
  if m.isZero then none else
  let (g, s) := gcdExt (a.emod m) m
  if g == 1 then some (s.emod m) else none

/--
`b ^ e mod |m|` in `[0, |m|)`, like `mpz_powm`, with the inverse of `b` for `e < 0`, or none when
`m = 0` or `b` has no inverse.
-/
@[export lmpn_z_powm] public def powMod (b e m : @& MPN.Int) : Option MPN.Int :=
  let m := m.abs
  if m.isZero then none else
  let base := if e.isNeg then invert b m else some (b.emod m)
  base.map fun b => .nonneg (powModN b.natAbs e.natAbs m.natAbs)

end MPN.CApi
