/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.WordH

/-!
# Double-width word operations

The high-word operations of limb arithmetic on `UInt32` and `UInt64`, each computing the high
word of a double-width result:

* `addh c x y` adds the carry out of `x + y` to `c`;
* `subh b x y` adds the borrow out of `x - y` to `b`;
* `mulh x y` is the high word of `x * y`;
* `div2 hi lo d` is the quotient of the double word `hi lo` by `d`.

The low words are the ordinary wrapping `x + y`, `x - y` and `x * y`, so a limb loop computes
the low word and the carry, borrow or high word separately, without allocating a pair.

The `UInt32` operations compute in `UInt64`. The `UInt64` operations are plain Lean: `mulh` and
`div2` are core's `UInt64.mulHi` and `UInt64.divWide`, which the runtime implements with
`__uint128_t` where the C compiler has it and portably otherwise, and the carries and borrows are
comparisons of wrapped words, `x + y < x` and `x < y`, which C compilers turn into the carry flag.
So `MPN64` has no C of its own, and the interpreter runs it.

Each operation comes with a `toNat_*` theorem that states its value in `Nat`.
-/

/-! ## `UInt64` -/

/-- A decided proposition as a word: `1` or `0`. -/
public theorem UInt64.toNat_decide (p : Prop) [Decidable p] :
    (decide p).toUInt64.toNat = if p then 1 else 0 := by
  by_cases h : p <;> simp [h] <;> rfl

/-- The carry out of `x + y`, from the wrapped sum. -/
public theorem UInt64.toNat_carry (x y : UInt64) :
    (decide (x + y < x)).toUInt64.toNat = (x.toNat + y.toNat) / 2 ^ 64 := by
  have := x.toNat_lt; have := y.toNat_lt
  rw [UInt64.toNat_decide]
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  by_cases h : x.toNat + y.toNat < 2 ^ 64
  · rw [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, ite_eq_right (by lia)]
  · rw [show x.toNat + y.toNat = x.toNat + y.toNat - 2 ^ 64 + 2 ^ 64 by lia, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by lia), ite_eq_left (by lia), Nat.add_div_right _ (by decide),
      Nat.div_eq_of_lt (by lia)]

/-- Adds the high word of `x + y`, which is its carry out, to `c`. -/
@[inline, expose]
public def UInt64.addh (c x y : UInt64) : UInt64 :=
  c + (decide (x + y < x)).toUInt64

public theorem UInt64.toNat_addh (c x y : UInt64) :
    (UInt64.addh c x y).toNat = (c.toNat + (x.toNat + y.toNat) / 2 ^ 64) % 2 ^ 64 := by
  rw [UInt64.addh, UInt64.toNat_add, UInt64.toNat_carry]

/-- Adds the borrow out of `x - y` to `b`. -/
@[inline, expose]
public def UInt64.subh (b x y : UInt64) : UInt64 :=
  b + (decide (x < y)).toUInt64

public theorem UInt64.toNat_subh (b x y : UInt64) :
    (UInt64.subh b x y).toNat = (b.toNat + if x.toNat < y.toNat then 1 else 0) % 2 ^ 64 := by
  rw [UInt64.subh, UInt64.toNat_add, UInt64.toNat_decide]
  simp only [UInt64.lt_iff_toNat_lt]

/-- The high word of `x * y`: core's `UInt64.mulHi`. -/
@[inline, expose]
public def UInt64.mulh (x y : UInt64) : UInt64 :=
  x.mulHi y

public theorem UInt64.toNat_mulh (x y : UInt64) :
    (UInt64.mulh x y).toNat = x.toNat * y.toNat / 2 ^ 64 :=
  UInt64.toNat_mulHi x y

/--
The low word of the quotient of `hi β + lo` by `d`, where `β = 2⁶⁴`, or `0` when `d = 0`: core's
`UInt64.divWide`. When `hi < d` the quotient fits in a word, and `lo - q d` is the remainder
(`toNat_div2_rem`).
-/
@[inline, expose]
public def UInt64.div2 (hi lo d : UInt64) : UInt64 :=
  UInt64.divWide hi lo d

public theorem UInt64.toNat_div2 (hi lo d : UInt64) (h : hi.toNat < d.toNat) :
    (UInt64.div2 hi lo d).toNat = (hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat :=
  UInt64.toNat_divWide h

/-- The remainder of `hi β + lo` by `d`, for `hi < d`, from the quotient `q = div2 hi lo d`. -/
public theorem UInt64.toNat_div2_rem (hi lo d : UInt64) (h : hi.toNat < d.toNat) :
    (lo - UInt64.div2 hi lo d * d).toNat = (hi.toNat * 2 ^ 64 + lo.toNat) % d.toNat ∧
      d.toNat * (UInt64.div2 hi lo d).toNat + (lo - UInt64.div2 hi lo d * d).toNat =
        hi.toNat * 2 ^ 64 + lo.toNat := by
  have e := UInt64.toNat_sub_mul_divWide (lo := lo) h
  refine ⟨e, ?_⟩
  rw [UInt64.div2, e, UInt64.toNat_divWide h]
  exact Nat.div_add_mod ..

/-! ## Karatsuba's middle term -/

/-- The sum of two words with its carry. -/
private theorem UInt64.add_carry (u v : UInt64) :
    (u + v).toNat + 2 ^ 64 * (decide (u + v < u)).toUInt64.toNat = u.toNat + v.toNat := by
  rw [UInt64.toNat_carry, UInt64.toNat_add]
  exact Nat.mod_add_div ..

/-- The difference of two words with its borrow. -/
private theorem UInt64.sub_borrow (u v : UInt64) :
    (u - v).toNat + v.toNat = u.toNat + 2 ^ 64 * (decide (u < v)).toUInt64.toNat := by
  have := u.toNat_lt; have := v.toNat_lt
  rw [UInt64.toNat_decide, UInt64.toNat_sub]
  simp only [UInt64.lt_iff_toNat_lt]
  split
  · rw [Nat.mod_eq_of_lt (by lia)]; lia
  · rw [show 2 ^ 64 - v.toNat + u.toNat = (u.toNat - v.toNat) + 2 ^ 64 by lia, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by lia)]; lia

/--
The high word of `v + x + c + 2⁶⁵ - 2 - y - z` in double width, which is between `0` and `3` when
`c ≤ 3`: the carry out of `v + x + (c - 2) - y - z`, plus `2`, from the carries and borrows of the
steps of the low word.
-/
@[inline, expose]
public def UInt64.addDiffh (v x y z c : UInt64) : UInt64 :=
  let s₁ := v + x
  let s₂ := s₁ + c
  let s₃ := s₂ - 2
  let s₄ := s₃ - y
  (2 + (decide (s₁ < v)).toUInt64 + (decide (s₂ < s₁)).toUInt64) -
    ((decide (s₂ < 2)).toUInt64 + (decide (s₃ < y)).toUInt64 + (decide (s₄ < z)).toUInt64)

/-- The step of the loop: limb `v + x + (c - 2) - y - z` and the next carry plus `2`. -/
public theorem UInt64.addDiff_step (v x y z c : UInt64) (hc : c.toNat ≤ 3) :
    (v + x + c - 2 - y - z).toNat + 2 ^ 64 * (UInt64.addDiffh v x y z c).toNat + y.toNat +
        z.toNat + 2 = v.toNat + x.toNat + c.toNat + 2 ^ 65 ∧
      (UInt64.addDiffh v x y z c).toNat ≤ 3 := by
  have := v.toNat_lt; have := x.toNat_lt; have := y.toNat_lt; have := z.toNat_lt
  have e₁ := UInt64.add_carry v x
  have e₂ := UInt64.add_carry (v + x) c
  have e₃ := UInt64.sub_borrow (v + x + c) 2
  have e₄ := UInt64.sub_borrow (v + x + c - 2) y
  have e₅ := UInt64.sub_borrow (v + x + c - 2 - y) z
  have h2 : (2 : UInt64).toNat = 2 := rfl
  rw [h2] at e₃
  have hdef : UInt64.addDiffh v x y z c =
      (2 + (decide (v + x < v)).toUInt64 + (decide (v + x + c < v + x)).toUInt64) -
        ((decide (v + x + c < 2)).toUInt64 + (decide (v + x + c - 2 < y)).toUInt64 +
          (decide (v + x + c - 2 - y < z)).toUInt64) := rfl
  rw [hdef]
  have hb (b : Bool) : b.toUInt64.toNat ≤ 1 := by cases b <;> decide
  have := hb (decide (v + x < v)); have := hb (decide (v + x + c < v + x))
  have := hb (decide (v + x + c < 2)); have := hb (decide (v + x + c - 2 < y))
  have := hb (decide (v + x + c - 2 - y < z))
  have := (v + x + c - 2 - y - z).toNat_lt
  generalize (decide (v + x < v)).toUInt64 = k₁ at *
  generalize (decide (v + x + c < v + x)).toUInt64 = k₂ at *
  generalize (decide (v + x + c < 2)).toUInt64 = b₃ at *
  generalize (decide (v + x + c - 2 < y)).toUInt64 = b₄ at *
  generalize (decide (v + x + c - 2 - y < z)).toUInt64 = b₅ at *
  have hs : (b₃ + b₄ + b₅).toNat = b₃.toNat + b₄.toNat + b₅.toNat := by
    simp only [UInt64.toNat_add]; lia
  have ha : (2 + k₁ + k₂).toNat = 2 + k₁.toNat + k₂.toNat := by
    simp only [UInt64.toNat_add, h2]; lia
  generalize (v + x).toNat = s₁ at *
  generalize (v + x + c).toNat = s₂ at *
  generalize (v + x + c - 2).toNat = s₃ at *
  generalize (v + x + c - 2 - y).toNat = s₄ at *
  generalize (v + x + c - 2 - y - z).toNat = s₅ at *
  have hle : b₃.toNat + b₄.toNat + b₅.toNat ≤ 2 + k₁.toNat + k₂.toNat := by lia
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hs, ha]; exact hle), hs, ha]
  constructor <;> lia
