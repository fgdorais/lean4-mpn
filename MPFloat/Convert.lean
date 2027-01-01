/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPFloat.Div
public import MPN.Rational

/-!
# Comparison and conversions

`cmp` compares two floats as MPFR's `mpfr_cmp` does, with `none` when either is NaN; on finite
floats it is the comparison of their values (`cmp_spec`). It compares the positions of the top bits
first, so that it shifts only floats whose top bits are at the same position.

`ofGNat`, `ofGInt` and `ofGRat` round an integer or a fraction of lean4-mpn to `p` bits, correctly
(`ofGNat_spec`, `ofGInt_spec`, `ofGRat_spec`). `ofFloat` is the exact value of a Lean `Float`, and
`toFloat` rounds to the nearest `Float`, with its subnormals and overflow; these two are tested,
not proved.
-/

namespace MPN

namespace GFloat

open FloatSpec

variable {A : Type} [C : NatLimbs A]

/-! ### Comparison -/

/-- The comparison of two naturals. -/
@[expose, specialize] public def cmpNat (X Y : GNat A) : Ordering :=
  if GNat.blt X Y then .lt else if GNat.blt Y X then .gt else .eq

public theorem cmpNat_eq (X Y : GNat A) : cmpNat X Y = cmpRat (X.toNat : Rat) Y.toNat := by
  unfold cmpNat
  split
  · rename_i h; rw [GNat.blt_iff] at h
    exact (cmpRat_eq_lt.2 (Rat.natCast_lt_natCast.2 h)).symm
  · rename_i h1
    split
    · rename_i h2; rw [GNat.blt_iff] at h2
      exact (cmpRat_eq_gt.2 (Rat.natCast_lt_natCast.2 h2)).symm
    · rename_i h2
      rw [GNat.blt_iff] at h1 h2
      exact (cmpRat_eq_eq.2 (by rw [Rat.natCast_inj]; lia)).symm

/-- The comparison of `m 2ᵉ` and `n 2ᶠ` for `m, n > 0`. -/
@[expose, specialize] public def cmpMag (m : GNat A) (e : Int) (n : GNat A) (f : Int) : Ordering :=
  if e + (m.log2 : Nat) < f + (n.log2 : Nat) then .lt
  else if f + (n.log2 : Nat) < e + (m.log2 : Nat) then .gt
  else cmpNat (m <<< (e - min e f).toNat) (n <<< (f - min e f).toNat)

/-- A positive significand is at least `2` to the position of its top bit. -/
public theorem pow2_log2_le {n : GNat A} (hn : 0 < n.toNat) (f : Int) :
    pow2 (f + (n.log2 : Nat)) ≤ (n.toNat : Rat) * pow2 f := by
  rw [pow2_add, pow2_natCast, Rat.mul_comm (pow2 f), GNat.log2_eq]
  exact Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.2 (Nat.log2_self_le (by lia))) (Rat.le_of_lt (pow2_pos f))

private theorem lt_of_top_lt {m n : GNat A} (hn : 0 < n.toNat) {e f : Int}
    (h : e + (m.log2 : Nat) < f + (n.log2 : Nat)) : (m.toNat : Rat) * pow2 e < n.toNat * pow2 f := by
  have h1 := lt_pow2_bits m e
  have h2 := pow2_le_pow2 (show e + ((m.log2 + 1 : Nat) : Int) ≤ f + (n.log2 : Nat) by lia)
  have h3 := pow2_log2_le hn f
  grind

public theorem cmpMag_eq {m n : GNat A} (hm : 0 < m.toNat) (hn : 0 < n.toNat) (e f : Int) :
    cmpMag m e n f = cmpRat ((m.toNat : Rat) * pow2 e) (n.toNat * pow2 f) := by
  unfold cmpMag
  split
  · rename_i h; exact (cmpRat_eq_lt.2 (lt_of_top_lt hn h)).symm
  · split
    · rename_i _ h; exact (cmpRat_eq_gt.2 (lt_of_top_lt hm h)).symm
    · rw [cmpNat_eq]
      have hX := shift_value m (Int.min_le_left e f)
      have hY := shift_value n (Int.min_le_right e f)
      generalize m <<< (e - min e f).toNat = X at hX
      generalize n <<< (f - min e f).toNat = Y at hY
      rw [← hX, ← hY]
      generalize min e f = E
      cases h : cmpRat (X.toNat : Rat) Y.toNat
      · rw [cmpRat_eq_lt] at h; exact (cmpRat_eq_lt.2 ((mul_pow2_lt_iff E).2 h)).symm
      · rw [cmpRat_eq_eq] at h; rw [h]; exact (cmpRat_self _).symm
      · rw [cmpRat_eq_gt] at h; exact (cmpRat_eq_gt.2 ((mul_pow2_lt_iff E).2 h)).symm

/-- Whether a finite float is zero. -/
@[expose] public def isZeroVal : GFloat A → Bool
  | zero _ => true
  | num _ m _ => m.isZero
  | _ => false

/-- The comparison of two finite floats. -/
@[expose, specialize] public def cmpFinite (x y : GFloat A) : Ordering :=
  match x, y with
  | num a m e, num b n f =>
    if m.isZero then
      (if n.isZero then .eq else if b then .gt else .lt)
    else if n.isZero then (if a then .lt else .gt)
    else if a != b then (if a then .lt else .gt)
    else if a then cmpMag n f m e else cmpMag m e n f
  | num a m _, _ => if m.isZero then .eq else if a then .lt else .gt
  | _, num b n _ => if n.isZero then .eq else if b then .gt else .lt
  | _, _ => .eq

/-- The comparison of two floats, `none` when one is NaN, like MPFR's `mpfr_cmp`. -/
@[expose, specialize] public def cmp : GFloat A → GFloat A → Option Ordering
  | nan, _ => none
  | _, nan => none
  | inf a, inf b => some (if a == b then .eq else if a then .lt else .gt)
  | inf a, _ => some (if a then .lt else .gt)
  | _, inf b => some (if b then .gt else .lt)
  | x, y => some (cmpFinite x y)

private theorem cmpRat_neg_neg (a b : Rat) : cmpRat (-a) (-b) = cmpRat b a := by
  cases h : cmpRat b a
  · rw [cmpRat_eq_lt] at h; exact cmpRat_eq_lt.2 (Rat.neg_lt_neg h)
  · rw [cmpRat_eq_eq] at h; rw [h]; exact cmpRat_self _
  · rw [cmpRat_eq_gt] at h; exact cmpRat_eq_gt.2 (Rat.neg_lt_neg h)

private theorem pos_of_not_isZero'' {m : GNat A} (h : ¬m.isZero = true) : 0 < m.toNat :=
  Nat.pos_of_ne_zero fun h' => h ((GNat.isZero_iff m).2 h')

/-- The sign of a nonzero `num`. -/
private theorem num_sign {a : Bool} {m : GNat A} (hm : ¬m.isZero = true) (e : Int) :
    (a = true → (num a m e : GFloat A).toRat < 0) ∧ (a = false → 0 < (num a m e : GFloat A).toRat) := by
  have := natCast_mul_pow2_pos (pos_of_not_isZero'' hm) e
  constructor
  · intro h; subst h; simp only [toRat, signed, ↓reduceIte]; grind
  · intro h; subst h; simpa [toRat, signed] using this

/-- `cmp` is the comparison of the values of finite floats. -/
public theorem cmpFinite_eq {x y : GFloat A} (hx : x.Finite) (hy : y.Finite) :
    cmpFinite x y = cmpRat x.toRat y.toRat := by
  cases x <;> cases y <;> simp only [Finite, isFinite, Bool.false_eq_true] at hx hy
  case zero.zero => exact (cmpRat_self _).symm
  case zero.num a b n f =>
    simp only [cmpFinite]
    split
    · rename_i hn; rw [toRat_num_of_zero hn]; exact (cmpRat_self _).symm
    · rename_i hn
      have := num_sign (a := b) hn f
      cases b
      · exact (cmpRat_eq_lt.2 (this.2 rfl)).symm
      · exact (cmpRat_eq_gt.2 (this.1 rfl)).symm
  case num.zero a m e b =>
    simp only [cmpFinite]
    split
    · rename_i hm; rw [toRat_num_of_zero hm]; exact (cmpRat_self _).symm
    · rename_i hm
      have := num_sign (a := a) hm e
      cases a
      · exact (cmpRat_eq_gt.2 (this.2 rfl)).symm
      · exact (cmpRat_eq_lt.2 (this.1 rfl)).symm
  case num.num a m e b n f =>
    simp only [cmpFinite]
    split
    · rename_i hm
      rw [toRat_num_of_zero hm]
      split
      · rename_i hn; rw [toRat_num_of_zero hn]; exact (cmpRat_self _).symm
      · rename_i hn
        have := num_sign (a := b) hn f
        cases b
        · exact (cmpRat_eq_lt.2 (this.2 rfl)).symm
        · exact (cmpRat_eq_gt.2 (this.1 rfl)).symm
    · rename_i hm
      have hsm := num_sign (a := a) hm e
      split
      · rename_i hn
        rw [toRat_num_of_zero hn]
        cases a
        · exact (cmpRat_eq_gt.2 (hsm.2 rfl)).symm
        · exact (cmpRat_eq_lt.2 (hsm.1 rfl)).symm
      · rename_i hn
        have hsn := num_sign (a := b) hn f
        split
        · rename_i hab
          cases a <;> cases b <;> simp at hab
          · exact (cmpRat_eq_gt.2 (by have := hsn.1 rfl; have := hsm.2 rfl; grind)).symm
          · exact (cmpRat_eq_lt.2 (by have := hsm.1 rfl; have := hsn.2 rfl; grind)).symm
        · rename_i hab
          have hab : a = b := by simpa using hab
          subst hab
          rw [toRat_num, toRat_num]
          cases a
          · exact cmpMag_eq (pos_of_not_isZero'' hm) (pos_of_not_isZero'' hn) e f
          · simp only [signed, ↓reduceIte, cmpRat_neg_neg]
            exact cmpMag_eq (pos_of_not_isZero'' hn) (pos_of_not_isZero'' hm) f e

/-- `cmp` on finite floats is the comparison of their values. -/
public theorem cmp_spec {x y : GFloat A} (hx : x.Finite) (hy : y.Finite) :
    cmp x y = some (cmpRat x.toRat y.toRat) := by
  rw [← cmpFinite_eq hx hy]
  cases x <;> cases y <;> simp_all [Finite, isFinite, cmp]

/-! ### From integers and fractions -/

/-- A natural number, rounded to `p` bits. -/
@[expose, specialize] public def ofGNat (p : Nat) (mode : RoundMode) (n : GNat A) :
    GFloat A × Ordering :=
  round p mode false n 0 false

/-- An integer, rounded to `p` bits. -/
@[expose, specialize] public def ofGInt (p : Nat) (mode : RoundMode) (z : GInt A) :
    GFloat A × Ordering :=
  round p mode z.isNeg z.natAbs 0 false

/-- A fraction, rounded to `p` bits. -/
@[expose, specialize] public def ofGRat (p : Nat) (mode : RoundMode) (q : GRat A) :
    GFloat A × Ordering :=
  if q.num.natAbs.isZero then (zero false, .eq)
  else divNum p mode q.num.isNeg q.num.natAbs 0 q.den 0

public theorem pow2_zero : pow2 0 = 1 := Rat.zpow_zero 2

public theorem ofGNat_spec {p : Nat} (hp : 0 < p) (mode : RoundMode) (n : GNat A) :
    RoundsTo mode p (Cut.ofRat n.toNat) (ofGNat p mode n).1.toRat ∧
      (ofGNat p mode n).2 = (Cut.ofRat n.toNat).cmp (ofGNat p mode n).1.toRat := by
  have := round_exact (A := A) hp mode false n 0
  unfold ofGNat
  simpa [signed, pow2_zero, Rat.mul_one] using this

private theorem signed_isNeg (z : GInt A) :
    ((z.toInt : Rat)) = signed z.isNeg (z.natAbs.toNat : Rat) := by
  rw [GInt.Internal.toInt_eq_signed]
  cases z.isNeg <;> simp [signed, GInt.Internal.signed, Rat.intCast_natCast]

public theorem ofGInt_spec {p : Nat} (hp : 0 < p) (mode : RoundMode) (z : GInt A) :
    RoundsTo mode p (Cut.ofRat z.toInt) (ofGInt p mode z).1.toRat ∧
      (ofGInt p mode z).2 = (Cut.ofRat z.toInt).cmp (ofGInt p mode z).1.toRat := by
  have := round_exact (A := A) hp mode z.isNeg z.natAbs 0
  rw [pow2_zero, Rat.mul_one, ← signed_isNeg] at this
  exact this

public theorem ofGRat_spec {p : Nat} (hp : 0 < p) (mode : RoundMode) (q : GRat A) :
    RoundsTo mode p (Cut.ofRat q.toRat) (ofGRat p mode q).1.toRat ∧
      (ofGRat p mode q).2 = (Cut.ofRat q.toRat).cmp (ofGRat p mode q).1.toRat := by
  have hq : q.toRat = (q.num.toInt : Rat) / (q.den.toNat : Rat) := by
    rw [GRat.toRat, Rat.mk_eq_divInt, Rat.divInt_eq_div]; rfl
  unfold ofGRat
  split
  · rename_i h
    have : q.num.toInt = 0 := by
      have := (GNat.isZero_iff _).1 h; rw [GInt.toNat_natAbs] at this; lia
    rw [hq, this]
    rw [show ((0 : Int) : Rat) = 0 from rfl, rat_zero_div]
    exact zero_spec (A := A) mode p false
  · rename_i h
    have hd : 0 < q.den.toNat := Nat.pos_of_ne_zero q.den_nz
    have := divNum_spec (A := A) hp mode q.num.isNeg (pos_of_not_isZero'' h) 0 hd 0
    rw [pow2_zero, Rat.mul_one, Rat.mul_one] at this
    rw [hq, signed_isNeg, ← signed_div_den]
    exact this
where
  signed_div_den : ∀ (s : Bool) (a b : Rat), signed s (a / b) = signed s a / b := by
    intro s a b; cases s <;> simp [signed, Rat.div_def, Rat.neg_mul]

/-! ### Lean's `Float` -/

/-- The exact value of a `Float`. -/
@[expose] public def ofFloat (x : Float) : GFloat A :=
  let b := x.toBits
  let neg := b >>> 63 == 1
  let ex := ((b >>> 52) &&& 0x7FF).toNat
  let mant := (b &&& 0xFFFFFFFFFFFFF).toNat
  if ex == 0x7FF then (if mant == 0 then inf neg else nan)
  else if ex == 0 then (if mant == 0 then zero neg else num neg (GNat.ofNat mant) (-1074))
  else num neg (GNat.ofNat (mant + 2 ^ 52)) ((ex : Int) - 1075)

/-- The nearest `Float`, ties to even, with subnormals and overflow to infinity. -/
@[expose, specialize] public def toFloat : GFloat A → Float
  | nan => Float.ofBits 0x7FF8000000000000
  | inf neg => Float.ofBits (if neg then 0xFFF0000000000000 else 0x7FF0000000000000)
  | zero neg => Float.ofBits (if neg then 0x8000000000000000 else 0)
  | num neg m e =>
    let sgn : UInt64 := if neg then 0x8000000000000000 else 0
    if m.isZero then Float.ofBits sgn
    else
      -- The position of the top bit, and the number of bits the result can keep.
      let t := e + (m.log2 : Nat)
      let keep : Int := if t < -1022 then t + 1075 else 53
      if keep ≤ 0 then
        -- Below half the least subnormal, or equal to it (a tie to zero), or above it.
        if keep < 0 then Float.ofBits sgn
        else if (m.toNat == 2 ^ m.log2) then Float.ofBits sgn
        else Float.ofBits (sgn ||| 1)
      else
        let r := roundMag none keep.toNat m e false
        let T := r.1.toNat
        let k := r.2.1
        -- The value is `T 2ᵏ` with `T` of `keep` bits, or `2^keep` carried into the next binade.
        let top := k + (T.log2 : Int)
        if 1023 < top then Float.ofBits (sgn ||| 0x7FF0000000000000)
        else if top < -1022 then
          Float.ofBits (sgn ||| (T * 2 ^ (k + 1074).toNat).toUInt64)
        else
          let frac := T * 2 ^ (52 - T.log2) - 2 ^ 52
          Float.ofBits (sgn ||| ((top + 1023).toNat.toUInt64 <<< 52) ||| frac.toUInt64)

end GFloat

end MPN
