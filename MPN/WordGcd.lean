/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# The greatest common divisor on words

Euclid's algorithm on `UInt64` (`wordGcd`), and the runs of Euclid's steps on the leading words of
two numbers that Lehmer's algorithm takes (`lehmerRun`), with their cofactors. Both libraries
apply the cofactors to their numbers in their own way and check them there, so nothing is proved
about `lehmerRun`.
-/

namespace MPN

/-- Euclid's algorithm on words. -/
public def wordGcd (a b : UInt64) : UInt64 :=
  if _h : b = 0 then a else wordGcd b (a % b)
termination_by b.toNat
decreasing_by
  have : b.toNat ≠ 0 := fun h' => _h (UInt64.toNat_inj.1 (by simpa using h'))
  rw [UInt64.toNat_mod]
  exact Nat.mod_lt _ (by lia)

public theorem toNat_wordGcd (a b : UInt64) :
    (wordGcd a b).toNat = Nat.gcd a.toNat b.toNat := by
  induction a, b using wordGcd.induct with
  | case1 a => rw [wordGcd]; simp
  | case2 a b h ih =>
    rw [wordGcd, dite_eq_right h, ih, UInt64.toNat_mod, Nat.gcd_comm a.toNat b.toNat,
      Nat.gcd_rec b.toNat a.toNat, Nat.gcd_comm]

/-- The cofactors of a run of Lehmer's steps, as one object with unboxed fields. -/
public structure Cofactors where
  A : Int64
  B : Int64
  C : Int64
  D : Int64

/--
The loop of `lehmerRun`: Euclid's algorithm on the leading words `x ≥ y` of two numbers, with the
magnitudes `a`, `b`, `c`, `d` of the cofactors `A`, `B`, `C`, `D` of the steps so far, whose signs
alternate (`odd` steps so far). Stops when the remainder falls below `2³¹`, half the bits of the
words, which keeps the cofactors below `2³¹`, or when Jebelean's condition fails, which makes the
quotients those of the full numbers. A quotient of `1`, the most common, costs a comparison
rather than a division.
-/
def lehmerLoop (x y a b c d : UInt64) (odd : Bool) : Nat → Cofactors
  | 0 => cofactorsOf a b c d odd
  | f + 1 =>
    if y < 0x80000000 then cofactorsOf a b c d odd
    else
      let q := if x < y + y then 1 else x / y
      let r := x - q * y
      -- The signs alternate, so the new cofactors and their differences are sums of magnitudes.
      let c' := a + q * c
      let d' := b + q * d
      -- Jebelean's condition: the quotient is that of the full numbers when the remainder and
      -- the difference of the remainders exceed the cofactors and their differences.
      if r < c' ∨ r < d' ∨ y - r < c' + c ∨ y - r < d' + d ∨ 0x80000000 ≤ c' ∨
          0x80000000 ≤ d' then
        cofactorsOf a b c d odd
      else lehmerLoop y r c d c' d' (!odd) f
where
  /-- The cofactors from their magnitudes: `A` and `D` have the sign of `(-1)ᵏ` after `k` steps. -/
  cofactorsOf (a b c d : UInt64) (odd : Bool) : Cofactors :=
    if odd then ⟨-a.toInt64, b.toInt64, c.toInt64, -d.toInt64⟩
    else ⟨a.toInt64, -b.toInt64, -c.toInt64, d.toInt64⟩

/--
A run of Euclid's steps on the leading words `0 ≤ y ≤ x < 2⁶²` of two numbers, with its cofactors,
like GMP's `hgcd2` on one word (`lehmerLoop`). It computes in `UInt64` on the magnitudes of the
cofactors. Nothing is proved about it: the caller checks the cofactors it returns, and takes a step
of Euclid's algorithm when they do not apply.
-/
public def lehmerRun (x y : Int64) : Cofactors :=
  lehmerLoop x.toUInt64 y.toUInt64 1 0 0 1 false 100

/-- Two words, as one object with unboxed fields. -/
public structure LeadWords where
  x : Int64
  y : Int64

end MPN
