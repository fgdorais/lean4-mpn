/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPFloat.Mul

/-!
# Addition, subtraction and fused multiply-add

`add` aligns the two significands at the lower exponent and rounds their exact sum or difference,
unless the operand with the lower top bit is too small to matter: below `2ᴱ'`, where `2ᴱ'` is the
weight of the bit two places below the last of the `p + 1` top bits of the other operand. Then
only its sign matters: the other operand, shifted to `M` at exponent `E'` with at least `p + 2`
bits, gives `[M 2ᴱ', (M + 1) 2ᴱ')` for a sum and `[(M - 1) 2ᴱ', M 2ᴱ')` for a difference, and the
sticky bit is set. So the shifts are bounded by the precision and the sizes of the operands, never
by the difference of their exponents.

An exact zero sum is `+0`, or `-0` when rounding down, unless both operands are zeros of the same
sign (IEEE 754, as MPFR documents). `fma x y z` is `add` of the exact product `mulExact x y` and `z`,
so it rounds once.
-/

namespace MPN

namespace GFloat

open FloatSpec

variable {A : Type} [C : NatLimbs A]

/-! ### Rounding a rational value -/

/--
`round` of a rational value `±q`: `q` is `M 2ᴱ` and `sticky` is not set, or `q` is in the open
interval `(M 2ᴱ, (M + 1) 2ᴱ)`, `sticky` is set and `M` has more than `p` bits.
-/
public theorem round_rat {p : Nat} (hp : 0 < p) (mode : RoundMode) (neg : Bool) (M : GNat A)
    (E : Int) (sticky : Bool) (q : Rat)
    (h : (M.toNat * pow2 E = q ∧ sticky = false) ∨
      (M.toNat * pow2 E < q ∧ q < (M.toNat + 1 : Nat) * pow2 E ∧ sticky = true ∧
        2 ^ p ≤ M.toNat)) :
    RoundsTo mode p (Cut.ofRat (signed neg q)) (round p mode neg M E sticky).1.toRat ∧
      (round p mode neg M E sticky).2 =
        (Cut.ofRat (signed neg q)).cmp (round p mode neg M E sticky).1.toRat := by
  rcases h with ⟨hq, hs⟩ | ⟨h1, h2, hs, hb⟩
  · subst hq hs; exact round_exact hp mode neg M E
  · subst hs
    refine round_spec hp mode _ neg M E true ?_ (fun _ => ?_) (fun _ => hb)
    · rw [signedCut_ofRat_signed, cmpRat_eq_lt.2 h1]; rfl
    · rw [signedCut_ofRat_signed, cmpRat_eq_gt.2 h2]

/-! ### Powers of two and bits -/

public theorem natCast_one' : ((1 : Nat) : Rat) = 1 := rfl

public theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

public theorem pow2_le_pow2 {a b : Int} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  have : b = a + ((b - a).toNat : Nat) := by lia
  rw [this, pow2_add, pow2_natCast]
  have h1 : (1 : Rat) ≤ ((2 ^ (b - a).toNat : Nat) : Rat) := by
    rw [← natCast_one', Rat.natCast_le_natCast]; exact Nat.one_le_two_pow
  have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (pow2_pos a))
  rwa [Rat.mul_one] at this

/-- A significand is below `2` to the number of its bits. -/
public theorem lt_pow2_bits (n : GNat A) (f : Int) :
    (n.toNat : Rat) * pow2 f < pow2 (f + (n.log2 + 1 : Nat)) := by
  rw [GNat.log2_eq, pow2_add, pow2_natCast, Rat.mul_comm (pow2 f)]
  exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.2 Nat.lt_log2_self) (pow2_pos f)

/-- `m 2ᵉ` as a multiple of `2ᴱ` for `E ≤ e`. -/
public theorem shift_value (m : GNat A) {e E : Int} (h : E ≤ e) :
    ((m <<< (e - E).toNat).toNat : Rat) * pow2 E = m.toNat * pow2 e := by
  rw [toNat_shiftLeft', ← natCast_mul_pow2_add, show E + ((e - E).toNat : Int) = e by lia]

public theorem natCast_sub_of_le {a b : Nat} (h : b ≤ a) : ((a - b : Nat) : Rat) = a - b := by
  have : a = (a - b) + b := by lia
  conv => rhs; rw [this, Rat.natCast_add]
  grind

/-! ### Sum of two nonzero numbers -/

/-- `±m 2ᵉ ± n 2ᶠ` for `m, n > 0`, in the order of the arguments (see the module docstring). -/
@[expose, specialize] public def addOrd (p : Nat) (mode : RoundMode) (a : Bool) (m : GNat A)
    (e : Int) (b : Bool) (n : GNat A) (f : Int) : GFloat A × Ordering :=
  let E' : Int := min e (e + (m.log2 + 1 : Nat) - p - 2)
  if f + (n.log2 + 1 : Nat) ≤ E' then
    let X := m <<< (e - E').toNat
    if a == b then round p mode a X E' true else round p mode a (X - 1) E' true
  else
    let E := min e f
    let X := m <<< (e - E).toNat
    let Y := n <<< (f - E).toNat
    if a == b then round p mode a (X + Y) E false
    else if GNat.blt Y X then round p mode a (X - Y) E false
    else if GNat.blt X Y then round p mode b (Y - X) E false
    else (zero (mode == .down), .eq)

/-- `±m 2ᵉ ± n 2ᶠ` for `m, n > 0`, with the operand of the higher top bit first. -/
@[expose, specialize] public def addNum (p : Nat) (mode : RoundMode) (a : Bool) (m : GNat A)
    (e : Int) (b : Bool) (n : GNat A) (f : Int) : GFloat A × Ordering :=
  if f + (n.log2 : Nat) ≤ e + (m.log2 : Nat) then addOrd p mode a m e b n f
  else addOrd p mode b n f a m e

public theorem addOrd_spec {p : Nat} (hp : 0 < p) (mode : RoundMode) (a : Bool) {m : GNat A}
    (hm : 0 < m.toNat) (e : Int) (b : Bool) {n : GNat A} (hn : 0 < n.toNat) (f : Int) :
    RoundsTo mode p (Cut.ofRat (signed a (m.toNat * pow2 e) + signed b (n.toNat * pow2 f)))
      (addOrd p mode a m e b n f).1.toRat ∧
    (addOrd p mode a m e b n f).2 =
      (Cut.ofRat (signed a (m.toNat * pow2 e) + signed b (n.toNat * pow2 f))).cmp
        (addOrd p mode a m e b n f).1.toRat := by
  unfold addOrd
  dsimp only
  generalize hE' : min e (e + (m.log2 + 1 : Nat) - p - 2) = E'
  have hy0 : 0 < (n.toNat : Rat) * pow2 f := natCast_mul_pow2_pos hn f
  split
  · -- The second operand only gives the sticky bit.
    rename_i hneg
    have hEe : E' ≤ e := by lia
    have hX := shift_value m hEe
    generalize m <<< (e - E').toNat = X at hX
    have hy : (n.toNat : Rat) * pow2 f < pow2 E' := by
      have := lt_pow2_bits n f; have := pow2_le_pow2 hneg; grind
    -- `X` has at least `p + 2` bits.
    have hXb : 2 ^ (p + 1) ≤ X.toNat := by
      have hX' : X.toNat = m.toNat * 2 ^ (e - E').toNat := by
        have := (natCast_mul_pow2_add m.toNat (e - E').toNat E')
        rw [show E' + ((e - E').toNat : Int) = e by lia, ← hX] at this
        exact (natCast_mul_pow2_inj E').1 this
      rw [hX']
      have h1 : 2 ^ m.toNat.log2 ≤ m.toNat := Nat.log2_self_le (by lia)
      have h2 : 2 ^ (p + 1) ≤ 2 ^ m.toNat.log2 * 2 ^ (e - E').toNat := by
        rw [← Nat.pow_add]
        apply Nat.pow_le_pow_right (by decide)
        have := GNat.log2_eq m
        lia
      exact Nat.le_trans h2 (Nat.mul_le_mul_right _ h1)
    have hp2 : 2 ^ p ≤ 2 ^ (p + 1) - 1 := by rw [Nat.pow_succ]; have := Nat.two_pow_pos p; lia
    split
    · rename_i hab
      have hab : b = a := (by simpa using hab : a = b).symm
      subst hab
      have : signed b (m.toNat * pow2 e) + signed b (n.toNat * pow2 f) =
          signed b (X.toNat * pow2 E' + n.toNat * pow2 f) := by
        rw [← hX]; cases b <;> simp [signed, Rat.neg_add]
      rw [this]
      apply round_rat hp
      right
      refine ⟨by grind, ?_, rfl, by lia⟩
      rw [Rat.natCast_add, Rat.add_mul, natCast_one', Rat.one_mul]
      grind
    · rename_i hab
      have hab : b = !a := by cases a <;> cases b <;> simp_all
      subst hab
      have h2p := Nat.two_pow_pos (p + 1)
      have hX1 : ((X - 1).toNat : Rat) = X.toNat - 1 := by
        rw [GNat.toNat_hSub, toNat_one, natCast_sub_of_le (by lia), natCast_one']
      have : signed a (m.toNat * pow2 e) + signed (!a) (n.toNat * pow2 f) =
          signed a (X.toNat * pow2 E' - n.toNat * pow2 f) := by
        rw [← hX]; cases a <;> simp [signed, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      rw [this]
      apply round_rat hp
      right
      refine ⟨?_, ?_, rfl, ?_⟩
      · rw [hX1, rat_sub_mul, Rat.one_mul]; grind
      · rw [Rat.natCast_add, hX1, natCast_one']; grind
      · rw [GNat.toNat_hSub, toNat_one]; lia
  · -- Exact.
    have hX := shift_value m (Int.min_le_left e f)
    have hY := shift_value n (Int.min_le_right e f)
    generalize m <<< (e - min e f).toNat = X at hX
    generalize n <<< (f - min e f).toNat = Y at hY
    generalize min e f = E at hX hY
    rw [← hX, ← hY]
    split
    · rename_i hab
      have hab : b = a := (by simpa using hab : a = b).symm
      subst hab
      have : signed b (X.toNat * pow2 E) + signed b (Y.toNat * pow2 E) =
          signed b ((X + Y).toNat * pow2 E) := by
        rw [GNat.toNat_hAdd, Rat.natCast_add, Rat.add_mul]
        cases b <;> simp [signed, Rat.neg_add]
      rw [this]
      exact round_exact hp mode b _ E
    · rename_i hab
      have hab : b = !a := by cases a <;> cases b <;> simp_all
      subst hab
      split
      · rename_i hlt
        rw [GNat.blt_iff] at hlt
        have : signed a (X.toNat * pow2 E) + signed (!a) (Y.toNat * pow2 E) =
            signed a ((X - Y).toNat * pow2 E) := by
          rw [GNat.toNat_hSub, natCast_sub_of_le (by lia), rat_sub_mul]
          cases a <;> simp [signed, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        rw [this]
        exact round_exact hp mode a _ E
      · split
        · rename_i _ hlt
          rw [GNat.blt_iff] at hlt
          have : signed a (X.toNat * pow2 E) + signed (!a) (Y.toNat * pow2 E) =
              signed (!a) ((Y - X).toNat * pow2 E) := by
            rw [GNat.toNat_hSub, natCast_sub_of_le (by lia), rat_sub_mul]
            cases a <;> simp [signed, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg] <;> grind
          rw [this]
          exact round_exact hp mode (!a) _ E
        · rename_i h1 h2
          rw [GNat.blt_iff] at h1 h2
          have : X.toNat = Y.toNat := by lia
          have : signed a (X.toNat * pow2 E) + signed (!a) (Y.toNat * pow2 E) = 0 := by
            rw [this]; cases a <;> simp [signed] <;> grind
          rw [this]
          exact zero_spec (A := A) mode p false

public theorem addNum_spec {p : Nat} (hp : 0 < p) (mode : RoundMode) (a : Bool) {m : GNat A}
    (hm : 0 < m.toNat) (e : Int) (b : Bool) {n : GNat A} (hn : 0 < n.toNat) (f : Int) :
    RoundsTo mode p (Cut.ofRat (signed a (m.toNat * pow2 e) + signed b (n.toNat * pow2 f)))
      (addNum p mode a m e b n f).1.toRat ∧
    (addNum p mode a m e b n f).2 =
      (Cut.ofRat (signed a (m.toNat * pow2 e) + signed b (n.toNat * pow2 f))).cmp
        (addNum p mode a m e b n f).1.toRat := by
  unfold addNum
  split
  · exact addOrd_spec hp mode a hm e b hn f
  · rw [Rat.add_comm]; exact addOrd_spec hp mode b hn f a hm e

/-! ### Addition, subtraction and fused multiply-add -/

/-- The exact zero sum of zeros of signs `a` and `b`: `-0` when both are negative, or when they
differ and the mode rounds down. -/
@[expose] public def zeroSum (mode : RoundMode) (a b : Bool) : GFloat A :=
  zero (if a == b then a else mode == .down)

/-- The sum, rounded to `p` bits in the mode `mode`, and its ternary value. -/
@[expose, specialize] public def add (p : Nat) (mode : RoundMode) :
    GFloat A → GFloat A → GFloat A × Ordering
  | nan, _ => (nan, .eq)
  | _, nan => (nan, .eq)
  | inf a, inf b => (if a == b then inf a else nan, .eq)
  | inf a, _ => (inf a, .eq)
  | _, inf b => (inf b, .eq)
  | zero a, zero b => (zeroSum mode a b, .eq)
  | zero a, num b n f => if n.isZero then (zeroSum mode a b, .eq) else round p mode b n f false
  | num a m e, zero b => if m.isZero then (zeroSum mode a b, .eq) else round p mode a m e false
  | num a m e, num b n f =>
    if m.isZero then
      if n.isZero then (zeroSum mode a b, .eq) else round p mode b n f false
    else if n.isZero then round p mode a m e false
    else addNum p mode a m e b n f

/-- The difference `x - y`, rounded. -/
@[expose, specialize] public def sub (p : Nat) (mode : RoundMode) (x y : GFloat A) :
    GFloat A × Ordering :=
  add p mode x y.neg

/-- The fused multiply-add `x y + z`, rounded once. -/
@[expose, specialize] public def fma (p : Nat) (mode : RoundMode) (x y z : GFloat A) :
    GFloat A × Ordering :=
  add p mode (mulExact x y) z

public theorem toRat_num_of_zero {a : Bool} {m : GNat A} (hm : m.isZero = true) (e : Int) :
    (num a m e : GFloat A).toRat = 0 := by
  rw [GNat.isZero_iff] at hm
  simp [toRat, hm, signed]

public theorem toRat_num (a : Bool) (m : GNat A) (e : Int) :
    (num a m e : GFloat A).toRat = signed a (m.toNat * pow2 e) := rfl

private theorem pos_of_not_isZero {m : GNat A} (h : ¬m.isZero = true) : 0 < m.toNat :=
  Nat.pos_of_ne_zero fun h' => h ((GNat.isZero_iff m).2 h')

/--
`add` is correctly rounded: for finite `x` and `y`, its result is the rounding of `x + y` to `p`
bits in the mode `mode`, and its ternary value is the comparison of the result with `x + y`.
-/
public theorem add_spec {p : Nat} (hp : 0 < p) (mode : RoundMode) {x y : GFloat A}
    (hx : x.Finite) (hy : y.Finite) :
    RoundsTo mode p (Cut.ofRat (x.toRat + y.toRat)) (add p mode x y).1.toRat ∧
      (add p mode x y).2 = (Cut.ofRat (x.toRat + y.toRat)).cmp (add p mode x y).1.toRat := by
  cases x <;> cases y <;> simp only [Finite, isFinite, Bool.false_eq_true] at hx hy
  case zero.zero a b =>
    simp only [add, zeroSum, toRat, Rat.add_zero]
    exact zero_spec (A := A) mode p false
  case zero.num a b n f =>
    simp only [add]
    split
    · rename_i hn
      rw [toRat_num_of_zero hn]
      simp only [toRat, Rat.add_zero, zeroSum]
      exact zero_spec (A := A) mode p false
    · simp only [toRat, Rat.zero_add]
      exact round_exact hp mode b n f
  case num.zero a m e b =>
    simp only [add]
    split
    · rename_i hm
      rw [toRat_num_of_zero hm]
      simp only [toRat, Rat.add_zero, zeroSum]
      exact zero_spec (A := A) mode p false
    · simp only [toRat, Rat.add_zero]
      exact round_exact hp mode a m e
  case num.num a m e b n f =>
    simp only [add]
    split
    · rename_i hm
      rw [toRat_num_of_zero hm, Rat.zero_add]
      split
      · rename_i hn
        rw [toRat_num_of_zero hn]
        simp only [zeroSum]
        exact zero_spec (A := A) mode p false
      · exact round_exact hp mode b n f
    · rename_i hm
      split
      · rename_i hn
        rw [toRat_num_of_zero hn, Rat.add_zero]
        exact round_exact hp mode a m e
      · rename_i hn
        exact addNum_spec hp mode a (pos_of_not_isZero hm) e b (pos_of_not_isZero hn) f

/-- `sub` is correctly rounded. -/
public theorem sub_spec {p : Nat} (hp : 0 < p) (mode : RoundMode) {x y : GFloat A}
    (hx : x.Finite) (hy : y.Finite) :
    RoundsTo mode p (Cut.ofRat (x.toRat - y.toRat)) (sub p mode x y).1.toRat ∧
      (sub p mode x y).2 = (Cut.ofRat (x.toRat - y.toRat)).cmp (sub p mode x y).1.toRat := by
  have hy' : y.neg.Finite := by cases y <;> simp_all [Finite, isFinite, neg]
  rw [Rat.sub_eq_add_neg, ← toRat_neg]
  exact add_spec hp mode hx hy'

/-- `fma` is correctly rounded: it rounds `x y + z` once. -/
public theorem fma_spec {p : Nat} (hp : 0 < p) (mode : RoundMode) {x y z : GFloat A}
    (hx : x.Finite) (hy : y.Finite) (hz : z.Finite) :
    RoundsTo mode p (Cut.ofRat (x.toRat * y.toRat + z.toRat)) (fma p mode x y z).1.toRat ∧
      (fma p mode x y z).2 =
        (Cut.ofRat (x.toRat * y.toRat + z.toRat)).cmp (fma p mode x y z).1.toRat := by
  rw [← toRat_mulExact hx hy]
  exact add_spec hp mode (mulExact_finite hx hy) hz

end GFloat

end MPN
