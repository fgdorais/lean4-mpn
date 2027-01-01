/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPFloat.Add

/-!
# Division and square root

`div` shifts the dividend's significand so that the quotient of the significands has at least
`p + 1` bits, and rounds the quotient with the remainder as its sticky bit: the exact quotient is
in `[Q, Q + 1)`, and equal to `Q` exactly when the remainder is zero.

`sqrt` shifts the significand to at least `2p` bits with an exponent of even parity, and rounds the
integer square root with the remainder `N - Q²` as its sticky bit. The exact square root is not
rational in general, so its specification is a cut: `Cut.sqrt x` compares a rational number `r`
with `√x` by `r < 0` or `r² ≤ x`. The square root of the significands comes from the class
`FloatLimbs`, which each width instantiates with its fastest square root.

The special values follow IEEE 754 as MPFR documents them: `x / 0` is a signed infinity for
`x ≠ 0` (MPFR's divide-by-zero), `0 / 0` and `∞ / ∞` are NaN, `√-0 = -0`, and the square root of a
negative number is NaN.
-/

namespace MPN

open FloatSpec

/-- The operations of `GFloat A` that depend on the limbs. -/
public class FloatLimbs (A : Type) [NatLimbs A] where
  /-- The integer square root. -/
  sqrt : GNat A → GNat A
  toNat_sqrt : ∀ n, (sqrt n).toNat = Nat.sqrt n.toNat

namespace FloatSpec

/-- The square root of a nonnegative rational number, as a cut. -/
@[expose] public def Cut.sqrt (x : Rat) : Cut where
  cmp r := if r < 0 then .lt else cmpRat (r * r) x
  lt_of_le a b h hb := by
    split
    · rfl
    · rename_i ha
      split at hb
      · rename_i hb'; exact absurd (by grind : a < 0) ha
      · rw [cmpRat_eq_lt] at hb ⊢
        have ha0 : 0 ≤ a := Rat.not_lt.1 ha
        have h1 := Rat.mul_le_mul_of_nonneg_left h ha0
        have h2 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_trans ha0 h)
        grind
  gt_of_le a b h ha := by
    split at ha
    · exact absurd ha (by decide)
    · rename_i ha'
      have ha0 : 0 ≤ a := Rat.not_lt.1 ha'
      have hb : ¬b < 0 := Rat.not_lt.2 (Rat.le_trans ha0 h)
      simp only [hb, ↓reduceIte]
      rw [cmpRat_eq_gt] at ha ⊢
      have h1 := Rat.mul_le_mul_of_nonneg_left h ha0
      have h2 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_trans ha0 h)
      grind
  eq_unique a b ha hb := by
    split at ha
    · exact absurd ha (by decide)
    split at hb
    · exact absurd hb (by decide)
    rename_i ha' hb'
    rw [cmpRat_eq_eq] at ha hb
    have ha0 : 0 ≤ a := Rat.not_lt.1 ha'
    have hb0 : 0 ≤ b := Rat.not_lt.1 hb'
    apply Classical.byContradiction
    intro hne
    rcases (by grind : a < b ∨ b < a) with h | h
    · have h1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h) ha0
      have h2 := Rat.mul_lt_mul_of_pos_right (c := b) h (by grind)
      grind
    · have h1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h) hb0
      have h2 := Rat.mul_lt_mul_of_pos_right (c := a) h (by grind)
      grind

end FloatSpec

namespace GFloat

variable {A : Type} [C : NatLimbs A]

/-! ### Division -/

/-- `±(m 2ᵉ) / (n 2ᶠ)` for `m, n > 0`, rounded. -/
@[expose, specialize] public def divNum (p : Nat) (mode : RoundMode) (s : Bool) (m : GNat A)
    (e : Int) (n : GNat A) (f : Int) : GFloat A × Ordering :=
  let k := p + 1 + (n.log2 + 1) - (m.log2 + 1)
  let qr := GNat.divMod (m <<< k) n
  round p mode s qr.1 (e - f - k) (!qr.2.isZero)

/-- The quotient `x / y`, rounded to `p` bits in the mode `mode`, and its ternary value. -/
@[expose, specialize] public def div (p : Nat) (mode : RoundMode) :
    GFloat A → GFloat A → GFloat A × Ordering
  | nan, _ => (nan, .eq)
  | _, nan => (nan, .eq)
  | inf _, inf _ => (nan, .eq)
  | inf a, zero b => (inf (a ^^ b), .eq)
  | inf a, num b _ _ => (inf (a ^^ b), .eq)
  | zero _, zero _ => (nan, .eq)
  | zero a, inf b => (zero (a ^^ b), .eq)
  | zero a, num b n _ => (if n.isZero then nan else zero (a ^^ b), .eq)
  | num a _ _, inf b => (zero (a ^^ b), .eq)
  | num a m _, zero b => (if m.isZero then nan else inf (a ^^ b), .eq)
  | num a m e, num b n f =>
    if n.isZero then (if m.isZero then nan else inf (a ^^ b), .eq)
    else if m.isZero then (zero (a ^^ b), .eq)
    else divNum p mode (a ^^ b) m e n f

public theorem rat_zero_div (r : Rat) : 0 / r = 0 := by rw [Rat.div_def, Rat.zero_mul]

public theorem rat_inv_neg (r : Rat) : (-r)⁻¹ = -r⁻¹ := by
  rw [show -r = -1 * r by grind, Rat.inv_mul_rev, show (-1 : Rat)⁻¹ = -1 from Rat.inv_eq_of_mul_eq_one (by grind)]; grind

public theorem signed_div (a b : Bool) (q r : Rat) :
    signed a q / signed b r = signed (a ^^ b) (q / r) := by
  cases a <;> cases b <;> simp [signed, Rat.div_def, rat_inv_neg, Rat.neg_mul, Rat.mul_neg]

private theorem pos_of_not_isZero' {m : GNat A} (h : ¬m.isZero = true) : 0 < m.toNat :=
  Nat.pos_of_ne_zero fun h' => h ((GNat.isZero_iff m).2 h')

public theorem divNum_spec {p : Nat} (hp : 0 < p) (mode : RoundMode) (s : Bool) {m : GNat A}
    (hm : 0 < m.toNat) (e : Int) {n : GNat A} (hn : 0 < n.toNat) (f : Int) :
    RoundsTo mode p (Cut.ofRat (signed s ((m.toNat * pow2 e) / (n.toNat * pow2 f))))
      (divNum p mode s m e n f).1.toRat ∧
    (divNum p mode s m e n f).2 =
      (Cut.ofRat (signed s ((m.toNat * pow2 e) / (n.toNat * pow2 f)))).cmp
        (divNum p mode s m e n f).1.toRat := by
  unfold divNum
  dsimp only
  generalize hk : p + 1 + (n.log2 + 1) - (m.log2 + 1) = k
  rw [GNat.divMod_eq]
  dsimp only
  have hN : (m <<< k).toNat = m.toNat * 2 ^ k := toNat_shiftLeft' m k
  generalize hQ : GNat.div (m <<< k) n = Q
  generalize hR : GNat.mod (m <<< k) n = R
  have hQn : Q.toNat = m.toNat * 2 ^ k / n.toNat := by rw [← hQ, GNat.toNat_div, hN]
  have hRn : R.toNat = m.toNat * 2 ^ k % n.toNat := by rw [← hR, GNat.toNat_mod, hN]
  have hdm : n.toNat * Q.toNat + R.toNat = m.toNat * 2 ^ k := by
    rw [hQn, hRn]; exact Nat.div_add_mod _ _
  have hRlt : R.toNat < n.toNat := by rw [hRn]; exact Nat.mod_lt _ hn
  -- The exact quotient is `(m 2ᵏ / n) 2ᴱ`.
  have hn0 : (n.toNat : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.2 hn)
  have hq : (m.toNat * pow2 e) / (n.toNat * pow2 f) =
      ((m.toNat * 2 ^ k : Nat) : Rat) / n.toNat * pow2 (e - f - k) := by
    have he : e = (e - f - k) + f + (k : Nat) := by lia
    rw [he, pow2_add, pow2_add, pow2_natCast, Rat.natCast_mul]
    have := pow2_ne_zero f
    rw [show e - f - k + f + (k : Nat) - f - (k : Int) = e - f - k by lia]
    generalize pow2 (e - f - ↑k) = P
    generalize pow2 f = F at this
    rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
    grind
  rw [hq]
  apply round_rat hp
  have hP := pow2_pos (e - f - k)
  generalize pow2 (e - f - k) = P at hP ⊢
  have hnpos : (0 : Rat) < n.toNat := Rat.natCast_pos.2 hn
  have hval : ((m.toNat * 2 ^ k : Nat) : Rat) / n.toNat =
      Q.toNat + (R.toNat : Rat) / n.toNat := by
    rw [← hdm, Rat.natCast_add, Rat.natCast_mul, Rat.div_def, Rat.add_mul, Rat.div_def]
    congr 1
    rw [Rat.mul_comm (n.toNat : Rat), Rat.mul_assoc, Rat.mul_inv_cancel _ hn0, Rat.mul_one]
  rw [hval]
  by_cases hR0 : R.toNat = 0
  · left
    have : R.isZero = true := (GNat.isZero_iff R).2 hR0
    rw [this, hR0]
    simp [Rat.div_def, Rat.add_zero]
  · right
    have hRz : R.isZero = false := by
      cases h : R.isZero
      · rfl
      · exact absurd ((GNat.isZero_iff R).1 h) hR0
    rw [hRz]
    have hr0 : (0 : Rat) < (R.toNat : Rat) / n.toNat :=
      (Rat.lt_div_iff hnpos).2 (by rw [Rat.zero_mul]; exact Rat.natCast_pos.2 (by lia))
    have hr1 : (R.toNat : Rat) / n.toNat < 1 :=
      (Rat.div_lt_iff hnpos).2 (by rw [Rat.one_mul]; exact Rat.natCast_lt_natCast.2 hRlt)
    refine ⟨?_, ?_, rfl, ?_⟩
    · have := Rat.mul_lt_mul_of_pos_right hr0 hP
      rw [Rat.add_mul]; grind
    · have := Rat.mul_lt_mul_of_pos_right hr1 hP
      rw [Rat.add_mul, Rat.natCast_add, Rat.add_mul]; grind
    · -- The quotient has at least `p + 1` bits.
      rw [hQn, Nat.le_div_iff_mul_le hn]
      have h1 : 2 ^ m.toNat.log2 ≤ m.toNat := Nat.log2_self_le (by lia)
      have h2 : n.toNat < 2 ^ (n.toNat.log2 + 1) := Nat.lt_log2_self
      have h3 : 2 ^ p * 2 ^ (n.toNat.log2 + 1) ≤ 2 ^ m.toNat.log2 * 2 ^ k := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        apply Nat.pow_le_pow_right (by decide)
        rw [GNat.log2_eq, GNat.log2_eq] at hk; lia
      have h4 := Nat.mul_le_mul_left (2 ^ p) (Nat.le_of_lt h2)
      have h5 := Nat.mul_le_mul_right (2 ^ k) h1
      exact Nat.le_trans (Nat.le_trans h4 h3) h5

/--
`div` is correctly rounded: for finite `x` and `y` with `y ≠ 0`, its result is the rounding of
`x / y` to `p` bits in the mode `mode`, and its ternary value is the comparison of the result with
`x / y`.
-/
public theorem div_spec {p : Nat} (hp : 0 < p) (mode : RoundMode) {x y : GFloat A}
    (hx : x.Finite) (hy : y.Finite) (hy0 : y.toRat ≠ 0) :
    RoundsTo mode p (Cut.ofRat (x.toRat / y.toRat)) (div p mode x y).1.toRat ∧
      (div p mode x y).2 = (Cut.ofRat (x.toRat / y.toRat)).cmp (div p mode x y).1.toRat := by
  cases x <;> cases y <;> simp only [Finite, isFinite, Bool.false_eq_true] at hx hy
  case zero.zero => exact absurd rfl hy0
  case num.zero => exact absurd rfl hy0
  case zero.num a b n f =>
    have hn : ¬n.isZero = true := fun h => hy0 (toRat_num_of_zero h f)
    simp only [div, hn, Bool.false_eq_true, ↓reduceIte, toRat, rat_zero_div]
    exact zero_spec (A := A) mode p false
  case num.num a m e b n f =>
    have hn : ¬n.isZero = true := fun h => hy0 (toRat_num_of_zero h f)
    simp only [div, hn, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hm
      rw [toRat_num_of_zero hm, rat_zero_div]
      exact zero_spec (A := A) mode p false
    · rename_i hm
      rw [toRat_num, toRat_num, signed_div]
      exact divNum_spec hp mode _ (pos_of_not_isZero' hm) e (pos_of_not_isZero' hn) f

/-! ### Square root -/

variable [FloatLimbs A]

/-- `√(m 2ᵉ)` for `m > 0`, rounded. -/
@[expose, specialize] public def sqrtNum (p : Nat) (mode : RoundMode) (m : GNat A) (e : Int) :
    GFloat A × Ordering :=
  let k0 := 2 * p + 1 - m.log2
  let k := if (e - k0) % 2 == 0 then k0 else k0 + 1
  let N := m <<< k
  let Q := FloatLimbs.sqrt N
  round p mode false Q ((e - k) / 2) (!(N - Q * Q).isZero)

/-- The square root, rounded to `p` bits in the mode `mode`, and its ternary value. -/
@[expose, specialize] public def sqrt (p : Nat) (mode : RoundMode) : GFloat A → GFloat A × Ordering
  | nan => (nan, .eq)
  | inf false => (inf false, .eq)
  | inf true => (nan, .eq)
  | zero s => (zero s, .eq)
  | num s m e =>
    if m.isZero then (zero s, .eq)
    else if s then (nan, .eq)
    else sqrtNum p mode m e

public theorem sqrtNum_spec {p : Nat} (hp : 0 < p) (mode : RoundMode) {m : GNat A}
    (hm : 0 < m.toNat) (e : Int) :
    RoundsTo mode p (Cut.sqrt (m.toNat * pow2 e)) (sqrtNum p mode m e).1.toRat ∧
    (sqrtNum p mode m e).2 = (Cut.sqrt (m.toNat * pow2 e)).cmp (sqrtNum p mode m e).1.toRat := by
  unfold sqrtNum
  dsimp only
  generalize hk0 : 2 * p + 1 - m.log2 = k0
  generalize hk : (if (e - k0) % 2 == 0 then k0 else k0 + 1) = k
  have hk1 : k0 ≤ k := by rw [← hk]; split <;> lia
  have hpar : (e - k) % 2 = 0 := by
    rw [← hk]; split
    · rename_i h; simpa using h
    · rename_i h; simp at h; lia
  have hN : (m <<< k).toNat = m.toNat * 2 ^ k := toNat_shiftLeft' m k
  generalize m <<< k = N at hN
  generalize hQ : FloatLimbs.sqrt N = Q
  have hQn : Q.toNat = Nat.sqrt N.toNat := by rw [← hQ, FloatLimbs.toNat_sqrt]
  have hsq := Nat.sqrt_le N.toNat
  have hsq' := Nat.lt_succ_sqrt N.toNat
  rw [← hQn] at hsq hsq'
  have hR : (N - Q * Q).toNat = N.toNat - Q.toNat * Q.toNat := by
    rw [GNat.toNat_hSub, GNat.toNat_hMul]
  -- `2E = e - k` and the value is `N 2²ᴱ`.
  generalize hE : (e - k) / 2 = E
  have hE2 : e - k = E + E := by lia
  have hv : (m.toNat : Rat) * pow2 e = (N.toNat : Rat) * pow2 (E + E) := by
    rw [hN, ← natCast_mul_pow2_add, ← hE2, show e - (k : Int) + ((k : Nat) : Int) = e by lia]
  rw [hv]
  have hsqv : ∀ a : Nat, ((a : Rat) * pow2 E) * ((a : Rat) * pow2 E) =
      ((a * a : Nat) : Rat) * pow2 (E + E) := by
    intro a; rw [pow2_add, Rat.natCast_mul]
    simp only [Rat.mul_assoc]; congr 1
    rw [← Rat.mul_assoc, Rat.mul_comm (pow2 E), Rat.mul_assoc]
  have hcmp : ∀ a : Nat, (Cut.sqrt ((N.toNat : Rat) * pow2 (E + E))).cmp ((a : Rat) * pow2 E) =
      cmpRat ((a * a : Nat) : Rat) N.toNat := by
    intro a
    simp only [Cut.sqrt]
    simp only [Rat.not_lt.2 (natCast_mul_pow2_nonneg a E), ↓reduceIte]
    rw [hsqv]
    cases h : cmpRat ((a * a : Nat) : Rat) N.toNat
    · rw [cmpRat_eq_lt] at h ⊢; exact (mul_pow2_lt_iff _).2 h
    · rw [cmpRat_eq_eq] at h ⊢; rw [h]
    · rw [cmpRat_eq_gt] at h ⊢; exact (mul_pow2_lt_iff _).2 h
  apply round_spec hp mode _ false Q E
  · show (Cut.sqrt _).cmp _ = _
    rw [hcmp]
    split
    · rename_i h
      rw [cmpRat_eq_lt, Rat.natCast_lt_natCast]
      have : (N - Q * Q).toNat ≠ 0 := by
        intro h0; rw [(GNat.isZero_iff _).2 h0] at h; simp at h
      lia
    · rename_i h
      rw [cmpRat_eq_eq, Rat.natCast_inj]
      have : (N - Q * Q).toNat = 0 := by
        apply (GNat.isZero_iff _).1; simpa using h
      lia
  · intro _
    show (Cut.sqrt _).cmp _ = _
    rw [hcmp, cmpRat_eq_gt, Rat.natCast_lt_natCast]
    simpa [Nat.succ_eq_add_one] using hsq'
  · intro _
    -- `N ≥ 2²ᵖ`, so its square root has at least `p + 1` bits.
    apply Classical.byContradiction
    intro hlt
    have hlt : Q.toNat + 1 ≤ 2 ^ p := by lia
    have h1 : 2 ^ m.toNat.log2 ≤ m.toNat := Nat.log2_self_le (by lia)
    have h2 : 2 ^ (2 * p) ≤ N.toNat := by
      rw [hN]
      have : 2 ^ (2 * p) ≤ 2 ^ m.toNat.log2 * 2 ^ k := by
        rw [← Nat.pow_add]; apply Nat.pow_le_pow_right (by decide)
        rw [GNat.log2_eq] at hk0; lia
      exact Nat.le_trans this (Nat.mul_le_mul_right _ h1)
    have h3 : (Q.toNat + 1) * (Q.toNat + 1) ≤ 2 ^ p * 2 ^ p := Nat.mul_le_mul hlt hlt
    rw [← Nat.pow_add, show p + p = 2 * p by lia] at h3
    simp only [Nat.succ_eq_add_one] at hsq'
    lia

/--
`sqrt` is correctly rounded: for a finite `x ≥ 0`, its result is the rounding of `√x` to `p` bits
in the mode `mode`, and its ternary value is the comparison of the result with `√x`.
-/
public theorem sqrt_spec {p : Nat} (hp : 0 < p) (mode : RoundMode) {x : GFloat A}
    (hx : x.Finite) (hx0 : 0 ≤ x.toRat) :
    RoundsTo mode p (Cut.sqrt x.toRat) (sqrt p mode x).1.toRat ∧
      (sqrt p mode x).2 = (Cut.sqrt x.toRat).cmp (sqrt p mode x).1.toRat := by
  have hz : RoundsTo mode p (Cut.sqrt 0) 0 ∧ Ordering.eq = (Cut.sqrt 0).cmp 0 := by
    simp only [RoundsTo, Cut.sqrt, Rat.lt_irrefl, ↓reduceIte, Rat.mul_zero, cmpRat_self]
    exact ⟨trivial, trivial⟩
  cases x <;> simp only [Finite, isFinite, Bool.false_eq_true] at hx
  case zero s => exact hz
  case num s m e =>
    simp only [sqrt]
    split
    · rename_i hm; rw [toRat_num_of_zero hm]; exact hz
    · rename_i hm
      have hm' := pos_of_not_isZero' hm
      cases s
      · exact sqrtNum_spec hp mode hm' e
      · exfalso
        have := natCast_mul_pow2_pos hm' e
        simp only [toRat, signed, ↓reduceIte] at hx0
        grind

end GFloat

end MPN
