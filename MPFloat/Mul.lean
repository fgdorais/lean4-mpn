/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPFloat.Basic

/-!
# Negation and multiplication

The special values follow IEEE 754, as MPFR documents them: NaN in gives NaN, `0 × ∞` is NaN, and
the sign of a product, infinite or zero included, is the exclusive or of the signs.

`mulExact` is the exact product, with no rounding: `fma` adds it to its third operand. `mul` rounds
the product of the significands once (`round`).
-/

namespace MPN

namespace GFloat

open FloatSpec

variable {A : Type} [C : NatLimbs A]

/-! ### Exact values -/

/-- Whether a float is finite. -/
@[expose] public def Finite (x : GFloat A) : Prop := x.isFinite = true

public theorem signed_neg (neg : Bool) (q : Rat) : signed neg (-q) = -signed neg q := by
  cases neg <;> simp [signed]

public theorem signed_xor (a b : Bool) (q r : Rat) :
    signed (a ^^ b) (q * r) = signed a q * signed b r := by
  cases a <;> cases b <;> simp [signed, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

/-- The cut of `signed neg q` seen from the sign `neg` is the cut of `q`. -/
public theorem signedCut_ofRat_signed (neg : Bool) (q r : Rat) :
    (signedCut neg (Cut.ofRat (signed neg q))).cmp r = cmpRat r q := by
  cases neg
  · rfl
  · simp only [signedCut, signed, ↓reduceIte, Cut.cmp_neg, Cut.cmp_ofRat]
    cases h : cmpRat r q
    · rw [cmpRat_eq_lt] at h; rw [(cmpRat_eq_gt).2 (Rat.neg_lt_neg h)]; rfl
    · rw [cmpRat_eq_eq] at h; rw [(cmpRat_eq_eq).2 (by rw [h])]; rfl
    · rw [cmpRat_eq_gt] at h; rw [(cmpRat_eq_lt).2 (Rat.neg_lt_neg h)]; rfl

public theorem cmpRat_self (q : Rat) : cmpRat q q = .eq := cmpRat_eq_eq.2 rfl

/-- `round` of an exact value. -/
public theorem round_exact {p : Nat} (hp : 0 < p) (mode : RoundMode) (neg : Bool) (M : GNat A)
    (E : Int) :
    RoundsTo mode p (Cut.ofRat (signed neg (M.toNat * pow2 E))) (round p mode neg M E false).1.toRat
      ∧ (round p mode neg M E false).2 =
        (Cut.ofRat (signed neg (M.toNat * pow2 E))).cmp (round p mode neg M E false).1.toRat :=
  round_spec hp mode _ neg M E false (by rw [signedCut_ofRat_signed, cmpRat_self]; rfl)
    (fun h => nomatch h) (fun h => nomatch h)

/-- An exact zero result of either sign rounds correctly. -/
public theorem zero_spec (mode : RoundMode) (p : Nat) (neg : Bool) :
    RoundsTo mode p (Cut.ofRat 0) (zero neg : GFloat A).toRat ∧
      Ordering.eq = (Cut.ofRat 0).cmp (zero neg : GFloat A).toRat := by
  simp only [toRat, RoundsTo, Cut.cmp_ofRat, cmpRat_self]
  exact ⟨trivial, trivial⟩

/-! ### Negation -/

/-- `-x`, exact. -/
@[expose] public def neg : GFloat A → GFloat A
  | nan => nan
  | inf s => inf (!s)
  | zero s => zero (!s)
  | num s m e => num (!s) m e

@[simp] public theorem toRat_neg (x : GFloat A) : x.neg.toRat = -x.toRat := by
  cases x <;> simp [neg, toRat, signed]
  rename_i s _ _
  cases s <;> simp [Rat.neg_neg]

/-- `|x|`, exact. -/
@[expose] public def abs : GFloat A → GFloat A
  | nan => nan
  | inf _ => inf false
  | zero _ => zero false
  | num _ m e => num false m e

/-! ### Multiplication -/

/-- The exact product, a `num` of the product of the significands. -/
@[expose, specialize] public def mulExact : GFloat A → GFloat A → GFloat A
  | nan, _ => nan
  | _, nan => nan
  | inf a, inf b => inf (a ^^ b)
  | inf _, zero _ => nan
  | zero _, inf _ => nan
  | inf a, num b n _ => if n.isZero then nan else inf (a ^^ b)
  | num a m _, inf b => if m.isZero then nan else inf (a ^^ b)
  | zero a, zero b => zero (a ^^ b)
  | zero a, num b _ _ => zero (a ^^ b)
  | num a _ _, zero b => zero (a ^^ b)
  | num a m e, num b n f => num (a ^^ b) (m * n) (e + f)

/-- The product, rounded to `p` bits in the mode `mode`, and its ternary value. -/
@[expose, specialize] public def mul (p : Nat) (mode : RoundMode) :
    GFloat A → GFloat A → GFloat A × Ordering
  | num a m e, num b n f => round p mode (a ^^ b) (m * n) (e + f) false
  | x, y => (mulExact x y, .eq)

public theorem toNat_mul_pow2 (m n : GNat A) (e f : Int) :
    ((m * n).toNat : Rat) * pow2 (e + f) = (m.toNat * pow2 e) * (n.toNat * pow2 f) := by
  rw [GNat.toNat_hMul, Rat.natCast_mul, pow2_add]
  simp only [Rat.mul_assoc]
  congr 1
  rw [← Rat.mul_assoc, Rat.mul_comm (n.toNat : Rat) (pow2 e), Rat.mul_assoc]

public theorem toRat_mulExact {x y : GFloat A} (hx : x.Finite) (hy : y.Finite) :
    (mulExact x y).toRat = x.toRat * y.toRat := by
  cases x <;> cases y <;> (try simp [Finite, isFinite] at hx hy) <;>
    simp only [mulExact, toRat, Rat.zero_mul, Rat.mul_zero]
  rename_i a m e b n f
  rw [toNat_mul_pow2, signed_xor]

public theorem mulExact_finite {x y : GFloat A} (hx : x.Finite) (hy : y.Finite) :
    (mulExact x y).Finite := by
  cases x <;> cases y <;> simp_all [Finite, isFinite, mulExact]

/--
`mul` is correctly rounded: for finite `x` and `y`, its result is the rounding of `x y` to `p`
bits in the mode `mode`, and its ternary value is the comparison of the result with `x y`.
-/
public theorem mul_spec {p : Nat} (hp : 0 < p) (mode : RoundMode) {x y : GFloat A}
    (hx : x.Finite) (hy : y.Finite) :
    RoundsTo mode p (Cut.ofRat (x.toRat * y.toRat)) (mul p mode x y).1.toRat ∧
      (mul p mode x y).2 = (Cut.ofRat (x.toRat * y.toRat)).cmp (mul p mode x y).1.toRat := by
  cases x <;> cases y <;> simp_all [Finite, isFinite]
  case num.num a m e b n f =>
    have : (num a m e : GFloat A).toRat * (num b n f : GFloat A).toRat =
        signed (a ^^ b) ((m * n).toNat * pow2 (e + f)) := by
      rw [← toRat_mulExact (by rfl) (by rfl)]; rfl
    rw [this]
    exact round_exact (A := A) hp mode _ _ _
  all_goals
    simp only [mul, mulExact, toRat, Rat.zero_mul, Rat.mul_zero]
    exact zero_spec (A := A) mode p false

end GFloat

end MPN
