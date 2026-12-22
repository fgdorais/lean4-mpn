/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Integer

/-!
# Rational numbers

`GRat A` is a rational number as a numerator `GInt A` and a positive denominator `GNat A` with no
common factor, like GMP's `mpq` and Lean's `Rat`: `toRat` and `ofRat` are inverse bijections between
`GRat A` and `Rat`, and equality and hashing work on the representation.

The operations are those of `Rat`, which are GMP's: a product divides each numerator by its common
factor with the other denominator before multiplying (`mpq_mul`), and a sum divides the
denominators by their greatest common divisor and the numerator by its common factor with it
(`mpq_add`, after Knuth's Algorithm 4.5.1), so that the greatest common divisors are of the
factors rather than of their products. Each is proved correct against `Rat`.
-/

namespace MPN

/-- A rational number: a numerator and a positive denominator with no common factor. -/
public structure GRat (A : Type) [NatLimbs A] where
  /-- The numerator. -/
  num : GInt A
  /-- The denominator. -/
  den : GNat A
  den_nz : den.toNat ≠ 0
  reduced : num.toInt.natAbs.Coprime den.toNat

namespace GRat

variable {A : Type} [C : NatLimbs A]

/-- The rational number that a `GRat` denotes. -/
@[expose] public def toRat (x : GRat A) : Rat := ⟨x.num.toInt, x.den.toNat, x.den_nz, x.reduced⟩

@[simp] public theorem num_toRat (x : GRat A) : x.toRat.num = x.num.toInt := rfl
@[simp] public theorem den_toRat (x : GRat A) : x.toRat.den = x.den.toNat := rfl

/-- `toRat` is injective, since each rational number has one representation. -/
public theorem toRat_inj {x y : GRat A} : x.toRat = y.toRat ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have hn : x.num = y.num := GInt.toInt_inj.1 (by rw [← num_toRat, h, num_toRat])
  have hd : x.den = y.den := GNat.toNat_inj.1 (by rw [← den_toRat, h, den_toRat])
  cases x; cases y
  simp only at hn hd
  subst hn hd
  rfl

/--
The `GRat` of a numerator and a denominator that are those of some rational number, which proves
that they have no common factor.
-/
@[inline, expose] public def Internal.mkOf (num : GInt A) (den : GNat A)
    (h : ∃ q : Rat, num.toInt = q.num ∧ den.toNat = q.den) : GRat A where
  num
  den
  den_nz := by obtain ⟨q, _, hd⟩ := h; rw [hd]; exact q.den_nz
  reduced := by obtain ⟨q, hn, hd⟩ := h; rw [hn, hd]; exact q.reduced

open Internal

public theorem Internal.toRat_mkOf {num : GInt A} {den : GNat A} {h} {q : Rat}
    (hn : num.toInt = q.num) (hd : den.toNat = q.den) : (mkOf num den h).toRat = q :=
  Rat.ext hn hd

/-! ## Conversions -/

/-- The `GRat` of a rational number. -/
@[expose, specialize] public def ofRat (q : Rat) : GRat A :=
  mkOf (GInt.ofInt q.num) (GNat.ofNat q.den) ⟨q, by simp, by simp⟩

@[simp] public theorem toRat_ofRat (q : Rat) : (ofRat q : GRat A).toRat = q :=
  toRat_mkOf (by simp) (by simp)

@[simp] public theorem ofRat_toRat (x : GRat A) : ofRat x.toRat = x :=
  toRat_inj.1 (toRat_ofRat _)

/-- The `GRat` of an integer. -/
@[expose, specialize] public def ofGInt (x : GInt A) : GRat A :=
  mkOf x (.small 1) ⟨x.toInt, by simp, rfl⟩

@[simp] public theorem toRat_ofGInt (x : GInt A) : (ofGInt x).toRat = x.toInt :=
  toRat_mkOf (by simp) rfl

/-- The `GRat` of an integer. -/
@[expose, specialize] public def ofInt (i : Int) : GRat A := ofGInt (GInt.ofInt i)

@[simp] public theorem toRat_ofInt (i : Int) : (ofInt i : GRat A).toRat = i := by
  simp [ofInt]

/-- The `GRat` of a natural number. -/
@[expose, specialize] public def ofNat (n : Nat) : GRat A := ofGInt (GInt.ofNat n)

@[simp] public theorem toRat_ofNat (n : Nat) : (ofNat n : GRat A).toRat = n := by
  simp only [ofNat, toRat_ofGInt, GInt.toInt_ofNat]
  rfl

/-- Whether the rational number is an integer: whether its denominator is `1`. -/
@[expose, specialize] public def isInt (x : GRat A) : Bool := GNat.isOne x.den

public theorem isInt_eq (x : GRat A) : x.isInt = x.toRat.isInt := by
  rw [isInt, Rat.isInt, Bool.eq_iff_iff, GNat.isOne_iff, den_toRat, beq_iff_eq]

/-! ## Arithmetic -/

/-- `-x`. -/
@[expose, specialize] public def neg (x : GRat A) : GRat A :=
  mkOf (GInt.neg x.num) x.den ⟨-x.toRat, by simp, rfl⟩

@[simp] public theorem toRat_neg (x : GRat A) : (neg x).toRat = -x.toRat :=
  toRat_mkOf (by simp) rfl

/-- The numerator and denominator of `x * y`, by `Rat.mul`'s algorithm. -/
@[inline, expose] public def Internal.mulCore [GcdLimbs A] (x y : GRat A) : GInt A × GNat A :=
  let g1 := GNat.gcd x.num.natAbs y.den
  let g2 := GNat.gcd y.num.natAbs x.den
  (GInt.mul (GInt.divExactN x.num g1) (GInt.divExactN y.num g2),
    GInt.divN x.den g2 * GInt.divN y.den g1)

public theorem Internal.mulCore_spec [GcdLimbs A] (x y : GRat A) :
    (mulCore x y).1.toInt = (x.toRat * y.toRat).num ∧
      (mulCore x y).2.toNat = (x.toRat * y.toRat).den := by
  show _ = (Rat.mul _ _).num ∧ _ = (Rat.mul _ _).den
  unfold Rat.mul
  simp only [mulCore, GInt.toInt_mul, GInt.toInt_divExactN, GNat.toNat_gcd, GInt.toNat_natAbs,
    GNat.toNat_hMul, GInt.toNat_divN, num_toRat, den_toRat, Int.divExact_eq_tdiv,
    Nat.divExact_eq_div, and_self]

/-- `x * y`. -/
@[expose, specialize] public def mul [GcdLimbs A] (x y : GRat A) : GRat A :=
  mkOf (mulCore x y).1 (mulCore x y).2 ⟨x.toRat * y.toRat, mulCore_spec x y⟩

@[simp] public theorem toRat_mul [GcdLimbs A] (x y : GRat A) :
    (mul x y).toRat = x.toRat * y.toRat :=
  toRat_mkOf (mulCore_spec x y).1 (mulCore_spec x y).2

section Gcd

variable [GcdLimbs A]

/-- The numerator and denominator of `x + y`, by `Rat.add`'s algorithm. -/
@[inline, expose] public def Internal.addCore (x y : GRat A) : GInt A × GNat A :=
  let g := GNat.gcd x.den y.den
  bif GNat.isOne g then (GInt.mulN x.num y.den + GInt.mulN y.num x.den, x.den * y.den)
  else
    let xd := x.den / g
    let den := xd * y.den
    let num := GInt.mulN x.num (y.den / g) + GInt.mulN y.num xd
    let g1 := GNat.gcd num.natAbs g
    bif GNat.isOne g1 then (num, den) else (GInt.divExactN num g1, den / g1)

public theorem Internal.addCore_spec (x y : GRat A) :
    (addCore x y).1.toInt = (x.toRat + y.toRat).num ∧
      (addCore x y).2.toNat = (x.toRat + y.toRat).den := by
  show _ = (Rat.add _ _).num ∧ _ = (Rat.add _ _).den
  unfold Rat.add
  dsimp only
  split
  · rename_i hg
    have : GNat.isOne (GNat.gcd x.den y.den) = true := (GNat.isOne_iff _).2 (by simpa using hg)
    simp [addCore, this]
  · rename_i hg
    have : GNat.isOne (GNat.gcd x.den y.den) = false := by
      rw [← Bool.not_eq_true, GNat.isOne_iff]; simpa using hg
    unfold Rat.maybeNormalize
    split
    · rename_i hg1
      have : GNat.isOne (GNat.gcd (GInt.mulN x.num (y.den / GNat.gcd x.den y.den) +
          GInt.mulN y.num (x.den / GNat.gcd x.den y.den)).natAbs (GNat.gcd x.den y.den)) =
            true := (GNat.isOne_iff _).2 (by simpa using hg1)
      simp [addCore, *]
    · rename_i hg1
      have : GNat.isOne (GNat.gcd (GInt.mulN x.num (y.den / GNat.gcd x.den y.den) +
          GInt.mulN y.num (x.den / GNat.gcd x.den y.den)).natAbs (GNat.gcd x.den y.den)) =
            false := by
        rw [← Bool.not_eq_true, GNat.isOne_iff]; simpa using hg1
      simp [addCore, *, Nat.divExact_eq_div]
      exact Int.tdiv_eq_ediv_of_dvd (Rat.normalize.dvd_num rfl)

/-- `x + y`. -/
@[expose, specialize] public def add (x y : GRat A) : GRat A :=
  mkOf (addCore x y).1 (addCore x y).2 ⟨x.toRat + y.toRat, addCore_spec x y⟩

@[simp] public theorem toRat_add (x y : GRat A) : (add x y).toRat = x.toRat + y.toRat :=
  toRat_mkOf (addCore_spec x y).1 (addCore_spec x y).2

/-- The numerator and denominator of `x - y`, by `Rat.sub`'s algorithm. -/
@[inline, expose] public def Internal.subCore (x y : GRat A) : GInt A × GNat A :=
  let g := GNat.gcd x.den y.den
  bif GNat.isOne g then (GInt.mulN x.num y.den - GInt.mulN y.num x.den, x.den * y.den)
  else
    let xd := x.den / g
    let den := xd * y.den
    let num := GInt.mulN x.num (y.den / g) - GInt.mulN y.num xd
    let g1 := GNat.gcd num.natAbs g
    bif GNat.isOne g1 then (num, den) else (GInt.divExactN num g1, den / g1)

public theorem Internal.subCore_spec (x y : GRat A) :
    (subCore x y).1.toInt = (x.toRat - y.toRat).num ∧
      (subCore x y).2.toNat = (x.toRat - y.toRat).den := by
  show _ = (Rat.sub _ _).num ∧ _ = (Rat.sub _ _).den
  unfold Rat.sub
  dsimp only
  split
  · rename_i hg
    have : GNat.isOne (GNat.gcd x.den y.den) = true := (GNat.isOne_iff _).2 (by simpa using hg)
    simp [subCore, this]
  · rename_i hg
    have : GNat.isOne (GNat.gcd x.den y.den) = false := by
      rw [← Bool.not_eq_true, GNat.isOne_iff]; simpa using hg
    unfold Rat.maybeNormalize
    split
    · rename_i hg1
      have : GNat.isOne (GNat.gcd (GInt.mulN x.num (y.den / GNat.gcd x.den y.den) -
          GInt.mulN y.num (x.den / GNat.gcd x.den y.den)).natAbs (GNat.gcd x.den y.den)) =
            true := (GNat.isOne_iff _).2 (by simpa using hg1)
      simp [subCore, *]
    · rename_i hg1
      have : GNat.isOne (GNat.gcd (GInt.mulN x.num (y.den / GNat.gcd x.den y.den) -
          GInt.mulN y.num (x.den / GNat.gcd x.den y.den)).natAbs (GNat.gcd x.den y.den)) =
            false := by
        rw [← Bool.not_eq_true, GNat.isOne_iff]; simpa using hg1
      simp [subCore, *, Nat.divExact_eq_div]
      exact Int.tdiv_eq_ediv_of_dvd (Rat.normalize.dvd_num rfl)

/-- `x - y`. -/
@[expose, specialize] public def sub (x y : GRat A) : GRat A :=
  mkOf (subCore x y).1 (subCore x y).2 ⟨x.toRat - y.toRat, subCore_spec x y⟩

@[simp] public theorem toRat_sub (x y : GRat A) : (sub x y).toRat = x.toRat - y.toRat :=
  toRat_mkOf (subCore_spec x y).1 (subCore_spec x y).2

end Gcd

/-- `x⁻¹`, and `0⁻¹ = 0`, like `Rat.inv`. -/
@[expose, specialize] public def inv (x : GRat A) : GRat A :=
  match h : x.num with
  | .nonneg n =>
    if hz : GNat.isZero n then x
    else
      have hx : x.num.toInt = n.toNat := by rw [h]; rfl
      have hz : n.toNat ≠ 0 := fun e => hz ((GNat.isZero_iff n).2 e)
      mkOf (.nonneg x.den) n ⟨x.toRat⁻¹, by simp [hx, Int.sign_natCast_of_ne_zero hz],
        by simp [hx, hz]⟩
  | .negative n hn =>
    have hx : x.num.toInt = -(n.toNat : Int) := by rw [h]; rfl
    have : Int.sign (-(n.toNat : Int)) = -1 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn; rw [hk]; rfl
    mkOf (.negative x.den x.den_nz) n ⟨x.toRat⁻¹, by simp [hx, this], by simp [hx, hn]⟩

@[simp] public theorem toRat_inv (x : GRat A) : (inv x).toRat = x.toRat⁻¹ := by
  rcases x with ⟨num, den, hd, hr⟩
  cases num with
  | nonneg n =>
    cases hz : GNat.isZero n with
    | true =>
      have h0 : n.toNat = 0 := (GNat.isZero_iff n).1 hz
      have h1 : den.toNat = 1 := by
        simpa [h0, Nat.coprime_zero_left] using hr
      apply Rat.ext <;> simp [inv, hz, toRat, h0, h1]
    | false =>
      have h0 : n.toNat ≠ 0 := fun e => by rw [(GNat.isZero_iff n).2 e] at hz; contradiction
      apply Rat.ext <;> simp [inv, hz, toRat, h0, Int.sign_natCast_of_ne_zero h0, mkOf]
  | negative n hn =>
    have : Int.sign (-(n.toNat : Int)) = -1 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn; rw [hk]; rfl
    apply Rat.ext <;> simp [inv, toRat, hn, this, mkOf]

section Gcd

variable [GcdLimbs A]

/-- `x / y = x * y⁻¹`, and `x / 0 = 0`, like `Rat.div`. -/
@[expose, specialize] public def div (x y : GRat A) : GRat A := mul x (inv y)

@[simp] public theorem toRat_div (x y : GRat A) : (div x y).toRat = x.toRat / y.toRat := by
  rw [div, toRat_mul, toRat_inv, Rat.div_def]

end Gcd

/-- `xⁿ`. -/
@[expose, specialize] public def pow (x : GRat A) (n : Nat) : GRat A :=
  mkOf (GInt.pow x.num n) (GNat.pow x.den n) ⟨x.toRat ^ n, by simp, by simp⟩

@[simp] public theorem toRat_pow (x : GRat A) (n : Nat) : (pow x n).toRat = x.toRat ^ n :=
  toRat_mkOf (by simp) (by simp)

/-- `xⁱ` for an integer `i`, like `Rat.zpow`: `x⁻ⁿ = (xⁿ)⁻¹`. -/
@[expose, specialize] public def zpow (x : GRat A) : Int → GRat A
  | .ofNat n => pow x n
  | .negSucc n => inv (pow x (n + 1))

@[simp] public theorem toRat_zpow (x : GRat A) (i : Int) : (zpow x i).toRat = x.toRat ^ i := by
  cases i <;> simp [zpow] <;> rfl

/-- `|x|`. -/
@[expose, specialize] public def abs (x : GRat A) : GRat A := bif x.num.isNeg then neg x else x

@[simp] public theorem toRat_abs (x : GRat A) : (abs x).toRat = x.toRat.abs := by
  rw [abs, Rat.abs]
  cases h : x.num.isNeg
  · have : 0 ≤ x.toRat := by
      rw [← Rat.num_nonneg, num_toRat]
      have : ¬ x.num.toInt < 0 := fun e => by rw [← GInt.isNeg_iff, h] at e; contradiction
      lia
    simp [this]
  · have : ¬ 0 ≤ x.toRat := by
      rw [← Rat.num_nonneg, num_toRat]
      have := (GInt.isNeg_iff x.num).1 h
      lia
    simp [this]

/-! ## Rounding -/

/-- `⌊x⌋`, the largest integer at most `x`, like `Rat.floor`. -/
@[expose, specialize] public def floor (x : GRat A) : GInt A :=
  bif GNat.isOne x.den then x.num else GInt.ediv x.num (.nonneg x.den)

@[simp] public theorem toInt_floor (x : GRat A) : (floor x).toInt = x.toRat.floor := by
  rw [Rat.floor_def, floor]
  cases h : GNat.isOne x.den
  · simp
  · simp [(GNat.isOne_iff _).1 h]

/-- `⌈x⌉`, the smallest integer at least `x`, like `Rat.ceil`. -/
@[expose, specialize] public def ceil (x : GRat A) : GInt A :=
  bif GNat.isOne x.den then x.num else GInt.ediv x.num (.nonneg x.den) + 1

@[simp] public theorem toInt_ceil (x : GRat A) : (ceil x).toInt = x.toRat.ceil := by
  unfold ceil Rat.ceil
  cases h : GNat.isOne x.den
  · have : ¬ x.den.toNat = 1 := fun e => by rw [(GNat.isOne_iff _).2 e] at h; contradiction
    simp [this]
  · simp [(GNat.isOne_iff _).1 h]

/-! ## Comparison -/

/-- Whether `x < y`: by the signs of the numerators, else `x.num y.den < y.num x.den`. -/
@[expose, specialize] public def blt (x y : GRat A) : Bool :=
  bif x.num.isNeg != y.num.isNeg then x.num.isNeg
  else GInt.blt (GInt.mulN x.num y.den) (GInt.mulN y.num x.den)

public theorem blt_iff (x y : GRat A) : blt x y = true ↔ x.toRat < y.toRat := by
  rw [Rat.lt_iff, num_toRat, num_toRat, den_toRat, den_toRat, blt]
  have hx := GInt.isNeg_iff x.num
  have hy := GInt.isNeg_iff y.num
  have dx : (0 : Int) < x.den.toNat := by have := x.den_nz; lia
  have dy : (0 : Int) < y.den.toNat := by have := y.den_nz; lia
  cases h1 : x.num.isNeg <;> cases h2 : y.num.isNeg <;>
    simp only [bne_self_eq_false, Bool.cond_false, Bool.bne_true, Bool.not_false, Bool.bne_false,
      Bool.cond_true, GInt.blt_iff, GInt.toInt_mulN] <;>
    simp only [h1, h2, Bool.false_eq_true, false_iff, true_iff] at hx hy <;>
    first
    | rfl
    | (have := Int.mul_neg_of_neg_of_pos hx dy
       have := Int.mul_nonneg (Int.not_lt.1 hy) (Int.le_of_lt dx)
       simp; lia)
    | (have := Int.mul_neg_of_neg_of_pos hy dx
       have := Int.mul_nonneg (Int.not_lt.1 hx) (Int.le_of_lt dy)
       simp; lia)

/-- Decides equality on the representation, which is unique. -/
@[expose, specialize] public def decEq (x y : GRat A) : Decidable (x = y) :=
  if h : x.num = y.num ∧ x.den = y.den then
    isTrue (by
      rcases x with ⟨xn, xd, _, _⟩; rcases y with ⟨yn, yd, _, _⟩
      obtain ⟨h1, h2⟩ := h
      simp only at h1 h2; subst h1 h2; rfl)
  else isFalse fun e => h ⟨e ▸ rfl, e ▸ rfl⟩

/-! ## Decimal strings -/

/-- The numerator, and `/` and the denominator unless it is `1`, like `Rat`'s `toString`. -/
@[expose, specialize] public def repr (x : GRat A) : String :=
  bif GNat.isOne x.den then x.num.repr else x.num.repr ++ "/" ++ x.den.repr

public theorem repr_eq (x : GRat A) : x.repr = toString x.toRat := by
  show _ = if x.toRat.den = 1 then toString x.toRat.num else s!"{x.toRat.num}/{x.toRat.den}"
  rw [repr]
  cases h : GNat.isOne x.den
  · have : ¬ x.den.toNat = 1 := fun e => by rw [(GNat.isOne_iff _).2 e] at h; contradiction
    simp [this, GInt.repr_eq, GNat.repr_eq, Int.toString_eq_repr]
    rfl
  · simp [(GNat.isOne_iff _).1 h, GInt.repr_eq, Int.toString_eq_repr]

/-! ## Instances -/

public instance : DecidableEq (GRat A) := decEq
public instance : Neg (GRat A) := ⟨neg⟩
public instance [GcdLimbs A] : Add (GRat A) := ⟨add⟩
public instance [GcdLimbs A] : Sub (GRat A) := ⟨sub⟩
public instance [GcdLimbs A] : Mul (GRat A) := ⟨mul⟩
public instance [GcdLimbs A] : Div (GRat A) := ⟨div⟩
public instance : Inv (GRat A) := ⟨inv⟩
public instance : Pow (GRat A) Nat := ⟨pow⟩
public instance : Pow (GRat A) Int := ⟨zpow⟩
public instance : LT (GRat A) := ⟨fun x y => x.toRat < y.toRat⟩
public instance : LE (GRat A) := ⟨fun x y => x.toRat ≤ y.toRat⟩
public instance (x y : GRat A) : Decidable (x < y) :=
  decidable_of_iff (blt x y = true) (blt_iff x y)
public instance (x y : GRat A) : Decidable (x ≤ y) :=
  decidable_of_iff (blt y x = false) (by
    show blt y x = false ↔ x.toRat ≤ y.toRat
    rw [← Bool.not_eq_true, blt_iff, Rat.not_lt])
public instance : Ord (GRat A) := ⟨fun x y => compareOfLessAndEq x y⟩
public instance (n : Nat) : OfNat (GRat A) n := ⟨ofNat n⟩
public instance : IntCast (GRat A) := ⟨ofInt⟩
public instance : NatCast (GRat A) := ⟨ofNat⟩
public instance : Inhabited (GRat A) := ⟨ofNat 0⟩
public instance : Hashable (GRat A) := ⟨fun x => mixHash (hash x.num) (hash x.den)⟩
public instance : ToString (GRat A) := ⟨repr⟩
public instance : Repr (GRat A) := ⟨fun x _ => x.repr⟩

@[simp] public theorem toRat_hNeg (x : GRat A) : (-x).toRat = -x.toRat := toRat_neg x
@[simp] public theorem toRat_hAdd [GcdLimbs A] (x y : GRat A) :
    (x + y).toRat = x.toRat + y.toRat := toRat_add x y
@[simp] public theorem toRat_hSub [GcdLimbs A] (x y : GRat A) :
    (x - y).toRat = x.toRat - y.toRat := toRat_sub x y
@[simp] public theorem toRat_hMul [GcdLimbs A] (x y : GRat A) :
    (x * y).toRat = x.toRat * y.toRat := toRat_mul x y
@[simp] public theorem toRat_hDiv [GcdLimbs A] (x y : GRat A) :
    (x / y).toRat = x.toRat / y.toRat := toRat_div x y
@[simp] public theorem toRat_hInv (x : GRat A) : (x⁻¹).toRat = x.toRat⁻¹ := toRat_inv x
@[simp] public theorem toRat_hPow (x : GRat A) (n : Nat) : (x ^ n).toRat = x.toRat ^ n :=
  toRat_pow x n
@[simp] public theorem toRat_hZPow (x : GRat A) (i : Int) : (x ^ i).toRat = x.toRat ^ i :=
  toRat_zpow x i
@[simp] public theorem toRat_ofNat' (n : Nat) : (OfNat.ofNat n : GRat A).toRat = n :=
  toRat_ofNat n
@[simp] public theorem toRat_intCast (i : Int) : ((i : GRat A)).toRat = i := toRat_ofInt i
@[simp] public theorem toRat_natCast (n : Nat) : ((n : GRat A)).toRat = n := toRat_ofNat n
public theorem lt_iff_toRat_lt {x y : GRat A} : x < y ↔ x.toRat < y.toRat := Iff.rfl
public theorem le_iff_toRat_le {x y : GRat A} : x ≤ y ↔ x.toRat ≤ y.toRat := Iff.rfl

end GRat

end MPN
