/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Prime
public import MPN.Integer
import all MPN.Prime
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2

/-!
# Runs of the Jacobi symbol's textbook steps on leading words

The textbook algorithm of the Jacobi symbol (`Prime.jacobi`) takes, from odd `0 < b < n`, the
remainder `r = n % b`, its odd part `b' = r / 2ᵗ`, and goes on with `(b', b)`, the symbol picking up
a sign from `b mod 8`, `n mod 4` and `t` (`Prime.jacobi_step`). Quadratic reciprocity is not
proved, so a faster algorithm must take the same steps: any other path would need properties of
the symbol that are not proved here.

`batch` runs such steps on words, like Lehmer's algorithm for the greatest common divisor: from
the leading words `nh = ⌊N / 2ˢ⌋`, `bh = ⌊B / 2ˢ⌋` and the low words of two numbers, it finds the
quotients and the trailing zeros of the steps of `(B, N)`, and the cofactors that give the numbers
reached. Every step is checked on the words: each number `c` reached is known as
`c 2ᴱ = ±(a N - d B)` for cofactors `a`, `d` (`Row`), and the bounds of `N` and `B` bound this by
`lo 2ˢ ≤ c 2ᴱ ≤ (lo + a + d) 2ˢ`, which checks the quotient (`step_rows`); the low bits of the
numbers, `64 - E` of them, give the trailing zeros and the signs (`low_step`). `batch_spec` is the
result: the symbol of the numbers that the cofactors give, with the sign of the steps.
-/

namespace MPN

namespace Prime

public theorem jacobi_mod (a n : Nat) : jacobi (a % n) n = jacobi a n := by
  conv => lhs; rw [jacobi]
  conv => rhs; rw [jacobi]
  simp only [Nat.mod_mod]

/-- `twoAdic z` is the position of the lowest one bit of `z ≠ 0`. -/
public theorem twoAdic_eq (z t : Nat) (h₁ : z.testBit t = true) (h₂ : ∀ j < t, z.testBit j = false) :
    twoAdic z = t := by
  induction t generalizing z with
  | zero =>
    have hz : z % 2 = 1 := by rw [Nat.testBit_zero] at h₁; simpa using h₁
    rw [twoAdic, dite_eq_right (by lia)]
  | succ t ih =>
    have h0 := h₂ 0 (by lia)
    rw [Nat.testBit_zero] at h0
    have hz : z % 2 = 0 := by simpa using h0
    have hz0 : z ≠ 0 := by
      intro h; subst h; simp at h₁
    rw [twoAdic, dite_eq_left ⟨hz0, hz⟩, ih (z / 2)]
    · rwa [Nat.testBit_add_one] at h₁
    · intro j hj; have := h₂ (j + 1) (by lia); rwa [Nat.testBit_add_one] at this

/-- The odd part of `r ≠ 0` is odd. -/
public theorem odd_div_twoAdic (r : Nat) (hr : r ≠ 0) : r / 2 ^ twoAdic r % 2 = 1 := by
  induction r using twoAdic.induct with
  | case1 r h ih =>
    rw [twoAdic, dite_eq_left h, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    exact ih (by lia)
  | case2 r h =>
    rw [twoAdic, dite_eq_right h, Nat.pow_zero, Nat.div_one]
    lia

/-- The sign `-1` when `neg`. -/
@[expose] public def sgn (neg : Bool) : Int := if neg then -1 else 1

/-- The textbook step from an odd `b < n`, without factors `2`: reciprocity. -/
public theorem jacobi_odd_lt (b n : Nat) (hb : b % 2 = 1) (hbn : b < n) :
    jacobi b n = sgn (b % 4 == 3 && n % 4 == 3) * jacobi (n % b) b := by
  rw [jacobi, dite_eq_right (by lia), dite_eq_right (by rw [Nat.mod_eq_of_lt hbn]; lia)]
  have ht : twoAdic b = 0 := by rw [twoAdic, dite_eq_right (by lia)]
  simp only [Nat.mod_eq_of_lt hbn, ht, Nat.pow_zero, Nat.div_one, sgn]
  by_cases h : b % 4 = 3 ∧ n % 4 = 3 <;> simp [h]

/-- Taking out the factors `2` of `0 < r < n`. -/
public theorem jacobi_two (r n : Nat) (hr : 0 < r) (hrn : r < n) (hn : n % 2 = 1) :
    jacobi r n = sgn (twoAdic r % 2 == 1 && (n % 8 == 3 || n % 8 == 5)) *
      jacobi (r / 2 ^ twoAdic r) n := by
  have hb := odd_div_twoAdic r (by lia)
  have hbr : r / 2 ^ twoAdic r ≤ r := Nat.div_le_self _ _
  rw [jacobi_odd_lt _ _ hb (by lia)]
  rw [jacobi, dite_eq_right (by lia), dite_eq_right (by rw [Nat.mod_eq_of_lt hrn]; lia)]
  simp only [Nat.mod_eq_of_lt hrn, sgn]
  have e : (n % 8 = 3 ∨ n % 8 = 5) → n % 4 = 3 ∨ n % 4 = 1 := by lia
  by_cases h₁ : twoAdic r % 2 = 1 <;> by_cases h₂ : (n % 8 = 3 ∨ n % 8 = 5) <;>
    by_cases h₃ : r / 2 ^ twoAdic r % 4 = 3 ∧ n % 4 = 3 <;> simp [h₁, h₂, h₃]

/--
The textbook step from odd `0 < b < n` with `n % b ≠ 0`: the symbol of `(b, n)` from that of
`(r / 2ᵗ, b)`, for `r = n % b` and `t` its trailing zeros.
-/
public theorem jacobi_step (b n : Nat) (hb : b % 2 = 1) (hbn : b < n) (hr : n % b ≠ 0) :
    jacobi b n = sgn (b % 4 == 3 && n % 4 == 3) *
      (sgn (twoAdic (n % b) % 2 == 1 && (b % 8 == 3 || b % 8 == 5)) *
        jacobi (n % b / 2 ^ twoAdic (n % b)) b) := by
  rw [jacobi_odd_lt _ _ hb hbn, jacobi_two _ _ (by lia) (Nat.mod_lt _ (by lia)) hb]

/-- The first step from any `a`, for odd `n` with `a % n ≠ 0`: the odd part of `a % n`. -/
public theorem jacobi_first (a n : Nat) (hn : n % 2 = 1) (hr : a % n ≠ 0) :
    jacobi a n = sgn (twoAdic (a % n) % 2 == 1 && (n % 8 == 3 || n % 8 == 5)) *
      jacobi (a % n / 2 ^ twoAdic (a % n)) n := by
  rw [← jacobi_mod, jacobi_two _ _ (by lia) (Nat.mod_lt _ (by lia)) hn]

end Prime

namespace JacobiStep

/-! ## Rows: numbers as combinations of `N` and `B` -/

/--
`c 2ᴱ = u P - v Q`, and `lo = u ph - v (qh + 1)` for the leading words `ph`, `qh` of `P`, `Q`, which
makes `lo 2ˢ ≤ c 2ᴱ ≤ (lo + u + v) 2ˢ` (`Row.bounds`).
-/
@[expose] public def Row (c E u v P Q ph qh lo : Nat) : Prop :=
  c * 2 ^ E + v * Q = u * P ∧ lo + v * (qh + 1) = u * ph

theorem Row.bounds {c E u v P Q ph qh lo s : Nat} (h : Row c E u v P Q ph qh lo)
    (hP : P / 2 ^ s = ph) (hQ : Q / 2 ^ s = qh) :
    lo * 2 ^ s ≤ c * 2 ^ E ∧ c * 2 ^ E ≤ (lo + u + v) * 2 ^ s := by
  obtain ⟨h₁, h₂⟩ := h
  have hP₁ : ph * 2 ^ s ≤ P := by rw [← hP]; exact Nat.div_mul_le_self _ _
  have hP₂ : P < (ph + 1) * 2 ^ s := by
    rw [← hP]; exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (Nat.two_pow_pos _)
  have hQ₁ : qh * 2 ^ s ≤ Q := by rw [← hQ]; exact Nat.div_mul_le_self _ _
  have hQ₂ : Q < (qh + 1) * 2 ^ s := by
    rw [← hQ]; exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (Nat.two_pow_pos _)
  have a₁ : u * (ph * 2 ^ s) ≤ u * P := Nat.mul_le_mul_left _ hP₁
  have a₂ : u * P ≤ u * ((ph + 1) * 2 ^ s) := Nat.mul_le_mul_left _ (Nat.le_of_lt hP₂)
  have a₃ : v * (qh * 2 ^ s) ≤ v * Q := Nat.mul_le_mul_left _ hQ₁
  have a₄ : v * Q ≤ v * ((qh + 1) * 2 ^ s) := Nat.mul_le_mul_left _ (Nat.le_of_lt hQ₂)
  have e₁ : lo * 2 ^ s + v * ((qh + 1) * 2 ^ s) = u * (ph * 2 ^ s) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul, h₂]
  have e₂ : (lo + u + v) * 2 ^ s + v * (qh * 2 ^ s) = u * ((ph + 1) * 2 ^ s) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_add u ph 1, ← h₂]
    congr 1; rw [Nat.mul_add]; lia
  constructor <;> lia

theorem Row.scale {c E u v P Q ph qh lo : Nat} (h : Row c E u v P Q ph qh lo) (t : Nat) :
    Row c (E + t) (u * 2 ^ t) (v * 2 ^ t) P Q ph qh (lo * 2 ^ t) := by
  obtain ⟨h₁, h₂⟩ := h
  constructor
  · rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_right_comm v, Nat.mul_right_comm u, ← Nat.add_mul, h₁]
  · rw [Nat.mul_right_comm v, Nat.mul_right_comm u, ← Nat.add_mul, h₂]

/--
A step checked on rows: `X` of `cx` and `Y` of `cy`, of opposite orientations, and a quotient `q`
whose bounds hold on the leading words give `q cy < cx < (q + 1) cy` and the row of the remainder.
-/
theorem step_rows {cx cy E u v u' v' P Q ph qh xlo ylo q s : Nat}
    (hP : P / 2 ^ s = ph) (hQ : Q / 2 ^ s = qh)
    (hX : Row cx E u v P Q ph qh xlo) (hY : Row cy E u' v' Q P qh ph ylo)
    (hq₁ : q * (ylo + u' + v') < xlo) (hq₂ : xlo + u + v < (q + 1) * ylo) :
    q * cy < cx ∧ cx < (q + 1) * cy ∧
      Row (cx - q * cy) E (u + q * v') (v + q * u') P Q ph qh (xlo - q * (ylo + u' + v')) := by
  obtain ⟨x₁, x₂⟩ := Row.bounds hX hP hQ
  obtain ⟨y₁, y₂⟩ := Row.bounds hY hQ hP
  have hE : 0 < 2 ^ E := Nat.two_pow_pos _
  have hs : 0 < 2 ^ s := Nat.two_pow_pos _
  have l₁ : q * cy * 2 ^ E < cx * 2 ^ E := by
    calc q * cy * 2 ^ E = q * (cy * 2 ^ E) := Nat.mul_assoc _ _ _
      _ ≤ q * ((ylo + u' + v') * 2 ^ s) := Nat.mul_le_mul_left _ y₂
      _ = q * (ylo + u' + v') * 2 ^ s := (Nat.mul_assoc _ _ _).symm
      _ < xlo * 2 ^ s := Nat.mul_lt_mul_of_pos_right hq₁ hs
      _ ≤ cx * 2 ^ E := x₁
  have l₂ : cx * 2 ^ E < (q + 1) * cy * 2 ^ E := by
    calc cx * 2 ^ E ≤ (xlo + u + v) * 2 ^ s := x₂
      _ < (q + 1) * ylo * 2 ^ s := Nat.mul_lt_mul_of_pos_right hq₂ hs
      _ = (q + 1) * (ylo * 2 ^ s) := Nat.mul_assoc _ _ _
      _ ≤ (q + 1) * (cy * 2 ^ E) := Nat.mul_le_mul_left _ y₁
      _ = (q + 1) * cy * 2 ^ E := (Nat.mul_assoc _ _ _).symm
  have r₁ := Nat.lt_of_mul_lt_mul_right l₁
  have r₂ := Nat.lt_of_mul_lt_mul_right l₂
  refine ⟨r₁, r₂, ?_, ?_⟩
  · obtain ⟨h₁, -⟩ := hX
    obtain ⟨h₂, -⟩ := hY
    have e : (cx - q * cy) * 2 ^ E + q * (cy * 2 ^ E) = cx * 2 ^ E := by
      rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt r₁)]
    have f : q * (cy * 2 ^ E) + q * (v' * P) = q * (u' * Q) := by rw [← Nat.mul_add, h₂]
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc q u' Q, Nat.mul_assoc q v' P]
    generalize (cx - q * cy) * 2 ^ E = R at *
    generalize cy * 2 ^ E = Y at *
    generalize cx * 2 ^ E = X at *
    generalize q * Y = qY at *
    generalize q * (u' * Q) = a at *
    generalize q * (v' * P) = b at *
    lia
  · obtain ⟨-, h₁⟩ := hX
    obtain ⟨-, h₂⟩ := hY
    have h₃ : (ylo + u' + v') + v' * ph = u' * (qh + 1) := by
      rw [Nat.mul_add, Nat.mul_one] at h₂ ⊢; lia
    have f : q * (ylo + u' + v') + q * (v' * ph) = q * (u' * (qh + 1)) := by
      rw [← Nat.mul_add, h₃]
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc q u', Nat.mul_assoc q v'] at *
    lia

/-! ## Low bits -/

theorem modeq_of_mod {a b m : Nat} (h : a % m = b % m) : (m : Int) ∣ (a : Int) - b :=
  Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 (by exact_mod_cast h))

theorem mod_of_modeq {a b m : Nat} (h : (m : Int) ∣ (a : Int) - b) : a % m = b % m := by
  have := Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h)
  exact_mod_cast this

/-- The low `w` bits of the remainder `cx - q cy`, from those of `cx` and `cy`. -/
theorem low_step {cx cy q r w : Nat} {ux uy qw : UInt64} (hw : w ≤ 64) (hq : qw.toNat = q)
    (hr : r + q * cy = cx) (hux : cx % 2 ^ w = ux.toNat % 2 ^ w)
    (huy : cy % 2 ^ w = uy.toNat % 2 ^ w) : r % 2 ^ w = (ux - qw * uy).toNat % 2 ^ w := by
  apply mod_of_modeq
  have d₁ := modeq_of_mod hux
  have d₂ := modeq_of_mod huy
  have dw : ((2 ^ w : Nat) : Int) ∣ ((2 ^ 64 : Nat) : Int) :=
    Int.natCast_dvd_natCast.2 (Nat.pow_dvd_pow 2 hw)
  rw [UInt64.toNat_sub, UInt64.toNat_mul, hq]
  have hb := Nat.mod_lt (q * uy.toNat) (Nat.two_pow_pos 64)
  have e₁ := Nat.mod_add_div (q * uy.toNat) (2 ^ 64)
  have e₂ := Nat.mod_add_div (2 ^ 64 - q * uy.toNat % 2 ^ 64 + ux.toNat) (2 ^ 64)
  generalize q * uy.toNat % 2 ^ 64 = b at *
  generalize (2 ^ 64 - b + ux.toNat) % 2 ^ 64 = T at *
  have k : ((T : Nat) : Int) - (ux.toNat - q * uy.toNat) =
      ((2 ^ 64 : Nat) : Int) * (1 - ((2 ^ 64 - b + ux.toNat) / 2 ^ 64 : Nat) + (q * uy.toNat / 2 ^ 64 : Nat)) := by
    rw [Int.mul_add, Int.mul_sub, Int.mul_one]
    have : ((q * uy.toNat : Nat) : Int) = q * uy.toNat := by push_cast; rfl
    rw [← this]
    lia
  have k₂ : ((r : Nat) : Int) - T = ((cx : Int) - ux.toNat) - q * ((cy : Int) - uy.toNat) -
      (((T : Nat) : Int) - (ux.toNat - q * uy.toNat)) := by
    rw [Int.mul_sub]
    have : ((r : Nat) : Int) = cx - q * cy := by rw [← hr]; push_cast; lia
    rw [this]; lia
  rw [k₂]
  exact Int.dvd_sub (Int.dvd_sub d₁ (Int.dvd_trans d₂ (Int.dvd_mul_left _ _)))
    (by rw [k]; exact Int.dvd_trans dw (Int.dvd_mul_right _ _))

/-- The loop of `ctz`: `t` plus the trailing zeros of `x`, one bit at a time. -/
public def ctzGo (x : UInt64) (t : Nat) : Nat → Nat
  | 0 => t
  | f + 1 => if x &&& 1 = 0 then ctzGo (x >>> 1) (t + 1) f else t

/--
The trailing zeros of a nonzero word, one bit at a time: most words have few, and a quarter have
more than one.
-/
@[inline, expose] public def ctz (x : UInt64) : Nat := ctzGo x 0 64

theorem ctzGo_spec (f : Nat) (x : UInt64) (t : Nat) (hx : x.toNat ≠ 0) (hf : x.toNat < 2 ^ f) :
    ∃ c, ctzGo x t f = t + c ∧ x.toNat.testBit c = true ∧ (∀ j < c, x.toNat.testBit j = false) ∧
      c < f := by
  induction f generalizing x t with
  | zero => simp at hf; lia
  | succ f ih =>
    rw [ctzGo]
    have h1 : (x &&& 1).toNat = x.toNat % 2 := by
      rw [UInt64.toNat_and]; exact Nat.and_one_is_mod _
    split
    · rename_i h
      have h0 : x.toNat % 2 = 0 := by rw [← h1, h]; rfl
      have hs : (x >>> 1).toNat = x.toNat / 2 := by
        rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
      obtain ⟨c, e, b₁, b₂, cf⟩ := ih (x >>> 1) (t + 1) (by rw [hs]; lia)
        (by rw [hs, Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ]; exact hf)
      refine ⟨c + 1, by rw [e]; lia, ?_, ?_, by lia⟩
      · rw [Nat.testBit_add_one, ← hs]; exact b₁
      · intro j hj
        cases j with
        | zero => rw [Nat.testBit_zero]; simp [h0]
        | succ j => rw [Nat.testBit_add_one, ← hs]; exact b₂ j (by lia)
    · rename_i h
      have h0 : x.toNat % 2 = 1 := by
        have : (x &&& 1).toNat ≠ 0 := fun e => h (UInt64.toNat_inj.1 (by rw [e]; rfl))
        lia
      refine ⟨0, rfl, ?_, fun j hj => absurd hj (by lia), by lia⟩
      rw [Nat.testBit_zero]; simp [h0]

public theorem ctz_spec {x : UInt64} (hx : x ≠ 0) :
    x.toNat.testBit (ctz x) = true ∧ (∀ j < ctz x, x.toNat.testBit j = false) ∧ ctz x < 64 := by
  have hx' : x.toNat ≠ 0 := fun h => hx (UInt64.toNat_inj.1 (by rw [h]; rfl))
  obtain ⟨c, e, b₁, b₂, cf⟩ := ctzGo_spec 64 x 0 hx' x.toNat_lt
  rw [ctz, e, Nat.zero_add]
  exact ⟨b₁, b₂, cf⟩

/-- `x % y`, by a comparison or a subtraction when the quotient is `0` or `1`. -/
@[inline, expose] public def modFast (x y : UInt64) : UInt64 :=
  if x < y then x else if x - y < y then x - y else x % y

public theorem modFast_eq (x y : UInt64) : modFast x y = x % y := by
  unfold modFast
  split
  · rename_i h
    rw [UInt64.lt_iff_toNat_lt] at h
    exact UInt64.toNat_inj.1 (by rw [UInt64.toNat_mod, Nat.mod_eq_of_lt h])
  · rename_i h
    split
    · rename_i h'
      rw [UInt64.lt_iff_toNat_lt] at h h'
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; lia)] at h'
      apply UInt64.toNat_inj.1
      rw [UInt64.toNat_mod, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; lia),
        Nat.mod_eq_sub_mod (by lia), Nat.mod_eq_of_lt h']
    · rfl

/-- The trailing zeros of `r`, from its low `w` bits, when they are not all zero. -/
theorem twoAdic_of_low {r w : Nat} {x : UInt64} (hx : x ≠ 0) (hw : ctz x < w)
    (h : r % 2 ^ w = x.toNat % 2 ^ w) : Prime.twoAdic r = ctz x := by
  obtain ⟨h₁, h₂, -⟩ := ctz_spec hx
  have bit : ∀ j < w, r.testBit j = x.toNat.testBit j := by
    intro j hj
    have := congrArg (Nat.testBit · j) h
    simp only [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and] at this
    exact this
  apply Prime.twoAdic_eq
  · rw [bit _ hw]; exact h₁
  · intro j hj; rw [bit _ (by lia)]; exact h₂ j hj

/-- The low bits of the odd part. -/
theorem low_shift {r w t : Nat} {x : UInt64} (ht : t ≤ w) (ht' : t < 64)
    (h : r % 2 ^ w = x.toNat % 2 ^ w) :
    r / 2 ^ t % 2 ^ (w - t) = (x >>> t.toUInt64).toNat % 2 ^ (w - t) := by
  have hs : (x >>> t.toUInt64).toNat = x.toNat / 2 ^ t := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    congr
    simp only [UInt64.toNat_ofNat', Nat.toUInt64_eq]
    rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
  have p : 2 ^ w = 2 ^ t * 2 ^ (w - t) := by rw [← Nat.pow_add]; congr 1; lia
  rw [hs, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← p, h]

theorem mod_of_low {c w : Nat} {u : UInt64} (m : Nat) (hm : 2 ^ m ∣ 2 ^ w)
    (h : c % 2 ^ w = u.toNat % 2 ^ w) : c % 2 ^ m = u.toNat % 2 ^ m := by
  rw [← Nat.mod_mod_of_dvd c hm, h, Nat.mod_mod_of_dvd _ hm]

public theorem sgn_xor (a b : Bool) : Prime.sgn (a ^^ b) = Prime.sgn a * Prime.sgn b := by
  cases a <;> cases b <;> decide

/-! ## Steps on rows -/

/-- `step_rows` with the scaling by `2ᵗ`: the rows of `cy` and of the odd part of the remainder. -/
theorem rows_step {cx cy E u v u' v' P Q ph qh xlo ylo q s t : Nat}
    (hP : P / 2 ^ s = ph) (hQ : Q / 2 ^ s = qh)
    (hX : Row cx E u v P Q ph qh xlo) (hY : Row cy E u' v' Q P qh ph ylo)
    (hq₁ : q * (ylo + u' + v') < xlo) (hq₂ : xlo + u + v < (q + 1) * ylo)
    (ht : 2 ^ t ∣ cx - q * cy) :
    q * cy < cx ∧ cx < (q + 1) * cy ∧ Row cy (E + t) (u' * 2 ^ t) (v' * 2 ^ t) Q P qh ph (ylo * 2 ^ t) ∧
      Row ((cx - q * cy) / 2 ^ t) (E + t) (u + q * v') (v + q * u') P Q ph qh
        (xlo - q * (ylo + u' + v')) := by
  obtain ⟨r₁, r₂, hZ⟩ := step_rows hP hQ hX hY hq₁ hq₂
  refine ⟨r₁, r₂, hY.scale t, ?_, hZ.2⟩
  obtain ⟨h₁, -⟩ := hZ
  rw [Nat.pow_add, Nat.mul_comm (2 ^ E), ← Nat.mul_assoc, Nat.div_mul_cancel ht]
  exact h₁

/-! ## The loop on words -/

/-- The result of a run: the cofactors of the last two numbers, the bits left, the orientation,
the sign and the number of steps. -/
public structure Batch where
  xa : UInt64
  xd : UInt64
  ya : UInt64
  yd : UInt64
  w : Nat
  par : Bool
  neg : Bool
  k : Nat

/--
The steps on words. The row `X` of the larger number `cx` and the row `Y` of the smaller `cy`:
`lo` and the cofactors `a`, `d` of `N`, `B`, and the low word `u` of the number, whose low `w`
bits are exact; `X` has the orientation `par` (`cx 2ᴱ = a N - d B` when `par` is false) and `Y`
the other. A step takes the quotient `q` of the bounds, checks it, takes the trailing zeros `t`
of the remainder from its low bits, and scales `Y` by `2ᵗ` for the next step.
-/
public def loop (xlo xa xd ux ylo ya yd uy : UInt64) (w : Nat) (par neg : Bool) (k : Nat) :
    Nat → Batch
  | 0 => ⟨xa, xd, ya, yd, w, par, neg, k⟩
  | f + 1 =>
    let yhi := ylo + ya + yd
    let q := if xlo < yhi + yhi then 1 else xlo / yhi
    let rl := ux - q * uy
    let t := ctz rl
    if q * yhi < xlo ∧ xlo + xa + xd < (q + 1) * ylo ∧ rl ≠ 0 ∧ t + 3 ≤ w ∧
        yhi >>> (62 - t).toUInt64 = 0 then
      let neg := (neg ^^ (uy % 4 == 3 && ux % 4 == 3)) ^^
        (t % 2 == 1 && (uy % 8 == 3 || uy % 8 == 5))
      loop (ylo <<< t.toUInt64) (ya <<< t.toUInt64) (yd <<< t.toUInt64) uy (xlo - q * yhi)
        (xa + q * ya) (xd + q * yd) (rl >>> t.toUInt64) (w - t) (!par) neg (k + 1) f
    else ⟨xa, xd, ya, yd, w, par, neg, k⟩

/-- The invariant of `loop`, for `N / 2ˢ = nh` and `B / 2ˢ = bh`. -/
@[expose] public def Inv (N B nh bh : Nat) (xlo xa xd ux ylo ya yd uy : UInt64) (w : Nat)
    (par neg : Bool) (k cx cy : Nat) : Prop :=
  (if par then Row cx (64 - w) xd.toNat xa.toNat B N bh nh xlo.toNat ∧
      Row cy (64 - w) ya.toNat yd.toNat N B nh bh ylo.toNat
    else Row cx (64 - w) xa.toNat xd.toNat N B nh bh xlo.toNat ∧
      Row cy (64 - w) yd.toNat ya.toNat B N bh nh ylo.toNat) ∧
  xlo.toNat + xa.toNat + xd.toNat < 2 ^ 62 ∧ ylo.toNat + ya.toNat + yd.toNat < 2 ^ 62 ∧
  0 < ylo.toNat ∧ 3 ≤ w ∧ w ≤ 64 ∧ cx % 2 ^ w = ux.toNat % 2 ^ w ∧
  cy % 2 ^ w = uy.toNat % 2 ^ w ∧ cx % 2 = 1 ∧ cy % 2 = 1 ∧ 0 < cy ∧ cy < cx ∧ cy ≤ B ∧
  (0 < k → cx ≤ B) ∧ Prime.jacobi B N = Prime.sgn neg * Prime.jacobi cy cx

public theorem beq_mod (x m c : UInt64) : (x % m == c) = (x.toNat % m.toNat == c.toNat) := by
  rw [← UInt64.toNat_mod]
  apply Bool.eq_iff_iff.2
  simp only [beq_iff_eq]
  exact ⟨fun e => by rw [e], fun e => UInt64.toNat_inj.1 e⟩

theorem toNat_shl {x : UInt64} {t : Nat} (ht : t < 64) (hx : x.toNat * 2 ^ t < 2 ^ 64) :
    (x <<< t.toUInt64).toNat = x.toNat * 2 ^ t := by
  rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
  have : t.toUInt64.toNat % 64 = t := by
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by lia : t < 2 ^ 64), Nat.mod_eq_of_lt ht]
  rw [this, Nat.mod_eq_of_lt hx]

theorem inv_step {N B nh bh s : Nat} (hN : N / 2 ^ s = nh) (hB : B / 2 ^ s = bh)
    {xlo xa xd ux ylo ya yd uy : UInt64} {w : Nat} {par neg : Bool} {k cx cy : Nat}
    (hI : Inv N B nh bh xlo xa xd ux ylo ya yd uy w par neg k cx cy)
    (hc : q = (if xlo < ylo + ya + yd + (ylo + ya + yd) then 1 else xlo / (ylo + ya + yd)))
    (c₁ : q * (ylo + ya + yd) < xlo) (c₂ : xlo + xa + xd < (q + 1) * ylo)
    (c₃ : ux - q * uy ≠ 0) (c₄ : ctz (ux - q * uy) + 3 ≤ w)
    (c₅ : (ylo + ya + yd) >>> (62 - ctz (ux - q * uy)).toUInt64 = 0) :
    Inv N B nh bh (ylo <<< (ctz (ux - q * uy)).toUInt64) (ya <<< (ctz (ux - q * uy)).toUInt64)
      (yd <<< (ctz (ux - q * uy)).toUInt64) uy (xlo - q * (ylo + ya + yd)) (xa + q * ya)
      (xd + q * yd) ((ux - q * uy) >>> (ctz (ux - q * uy)).toUInt64) (w - ctz (ux - q * uy))
      (!par) ((neg ^^ (uy % 4 == 3 && ux % 4 == 3)) ^^
        (ctz (ux - q * uy) % 2 == 1 && (uy % 8 == 3 || uy % 8 == 5))) (k + 1) cy
      ((cx - q.toNat * cy) / 2 ^ ctz (ux - q * uy)) := by
  obtain ⟨hR, bx, by', hy0, hw₁, hw₂, lx, ly, ox, oy, cy0, cyx, cyB, -, hJ⟩ := hI
  generalize ht : ctz (ux - q * uy) = t at *
  generalize hrl : ux - q * uy = rl at *
  have t64 : t < 64 := by lia
  -- the words as numbers
  have hyhi : (ylo + ya + yd).toNat = ylo.toNat + ya.toNat + yd.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
  have hxhi : (xlo + xa + xd).toNat = xlo.toNat + xa.toNat + xd.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
  generalize hY : ylo + ya + yd = yhi at *
  have hqy : q.toNat * yhi.toNat ≤ xlo.toNat ∨ q = 1 := by
    rw [hc]; split
    · exact .inr rfl
    · left; rw [UInt64.toNat_div]; exact Nat.div_mul_le_self _ _
  have hq1 : q.toNat * yhi.toNat < 2 ^ 64 := by
    rcases hqy with h | h
    · have := xlo.toNat_lt; lia
    · rw [h]; simp; lia
  have hmq : (q * yhi).toNat = q.toNat * yhi.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hq1]
  rw [UInt64.lt_iff_toNat_lt, hmq] at c₁
  have hqx : q.toNat < 2 ^ 62 := by
    rcases Nat.eq_zero_or_pos q.toNat with h | h
    · lia
    · have : q.toNat ≤ q.toNat * yhi.toNat := Nat.le_mul_of_pos_right _ (by lia)
      have := xlo.toNat_lt; lia
  have hq1' : (q + 1).toNat = q.toNat + 1 := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by simp; lia)]; rfl
  have hyl : q.toNat * ylo.toNat ≤ q.toNat * yhi.toNat := Nat.mul_le_mul_left _ (by lia)
  have hm2 : ((q + 1) * ylo).toNat = (q.toNat + 1) * ylo.toNat := by
    rw [UInt64.toNat_mul, hq1', Nat.mod_eq_of_lt (by rw [Nat.add_mul]; have := xlo.toNat_lt; lia)]
  rw [UInt64.lt_iff_toNat_lt, hm2, hxhi] at c₂
  -- the shift bound
  have hsh : yhi.toNat < 2 ^ (62 - t) := by
    have := congrArg UInt64.toNat c₅
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] at this
    have e : (62 - t).toUInt64.toNat % 64 = 62 - t := by
      simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
      rw [Nat.mod_eq_of_lt (by lia : 62 - t < 2 ^ 64), Nat.mod_eq_of_lt (by lia)]
    rw [e] at this
    simp only [UInt64.toNat_zero] at this
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 this
  have p62 : 2 ^ (62 - t) * 2 ^ t = 2 ^ 62 := by rw [← Nat.pow_add]; congr 1; lia
  have sh : ∀ x : UInt64, x.toNat ≤ yhi.toNat → (x <<< t.toUInt64).toNat = x.toNat * 2 ^ t := by
    intro x hx
    apply toNat_shl t64
    have : x.toNat * 2 ^ t < 2 ^ (62 - t) * 2 ^ t :=
      Nat.mul_lt_mul_of_pos_right (by lia) (Nat.two_pow_pos _)
    lia
  have sYl := sh ylo (by lia)
  have sYa := sh ya (by lia)
  have sYd := sh yd (by lia)
  have bnd : yhi.toNat * 2 ^ t < 2 ^ 62 := by
    have : yhi.toNat * 2 ^ t < 2 ^ (62 - t) * 2 ^ t :=
      Nat.mul_lt_mul_of_pos_right hsh (Nat.two_pow_pos _)
    lia
  have qa : q.toNat * ya.toNat ≤ q.toNat * yhi.toNat := Nat.mul_le_mul_left _ (by lia)
  have qd : q.toNat * yd.toNat ≤ q.toNat * yhi.toNat := Nat.mul_le_mul_left _ (by lia)
  have hza : (xa + q * ya).toNat = xa.toNat + q.toNat * ya.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt (by have := xlo.toNat_lt; lia),
      Nat.mod_eq_of_lt (by have := xlo.toNat_lt; lia)]
  have hzd : (xd + q * yd).toNat = xd.toNat + q.toNat * yd.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt (by have := xlo.toNat_lt; lia),
      Nat.mod_eq_of_lt (by have := xlo.toNat_lt; lia)]
  have hzl : (xlo - q * yhi).toNat = xlo.toNat - q.toNat * yhi.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hmq]; lia), hmq]
  -- the remainder and its low bits
  have hE : 64 - (w - t) = (64 - w) + t := by lia
  -- the rows
  have rows : ∀ {P Q ph qh u v u' v' : Nat}, P / 2 ^ s = ph → Q / 2 ^ s = qh →
      Row cx (64 - w) u v P Q ph qh xlo.toNat → Row cy (64 - w) u' v' Q P qh ph ylo.toNat →
      u + v = xa.toNat + xd.toNat → u' + v' = ya.toNat + yd.toNat →
      2 ^ t ∣ cx - q.toNat * cy →
      q.toNat * cy < cx ∧ cx < (q.toNat + 1) * cy ∧
      Row cy (64 - (w - t)) (u' * 2 ^ t) (v' * 2 ^ t) Q P qh ph (ylo.toNat * 2 ^ t) ∧
      Row ((cx - q.toNat * cy) / 2 ^ t) (64 - (w - t)) (u + q.toNat * v') (v + q.toNat * u') P Q ph qh
        (xlo.toNat - q.toNat * yhi.toNat) := by
    intro P Q ph qh u v u' v' hP hQ hX hY' e e' hd
    rw [hE]
    have r := rows_step (q := q.toNat) (t := t) hP hQ hX hY'
      (by rw [Nat.add_assoc, e', ← Nat.add_assoc, ← hyhi]; exact c₁)
      (by rw [Nat.add_assoc, e, ← Nat.add_assoc]; exact c₂) hd
    rw [Nat.add_assoc, e', ← Nat.add_assoc, ← hyhi] at r
    exact r
  have core : q.toNat * cy < cx ∧ cx < (q.toNat + 1) * cy := by
    cases par
    · obtain ⟨hX, hY'⟩ := hR
      have := step_rows (q := q.toNat) hN hB hX hY'
        (by rw [show ylo.toNat + yd.toNat + ya.toNat = yhi.toNat by lia]; exact c₁) c₂
      exact ⟨this.1, this.2.1⟩
    · obtain ⟨hX, hY'⟩ := hR
      have := step_rows (q := q.toNat) hB hN hX hY'
        (by rw [show ylo.toNat + ya.toNat + yd.toNat = yhi.toNat by lia]; exact c₁)
        (by rw [show xlo.toNat + xd.toNat + xa.toNat = xlo.toNat + xa.toNat + xd.toNat by lia]
            exact c₂)
      exact ⟨this.1, this.2.1⟩
  obtain ⟨r₁, r₂⟩ := core
  have hr : (cx - q.toNat * cy) + q.toNat * cy = cx := Nat.sub_add_cancel (Nat.le_of_lt r₁)
  have hlow := low_step (r := cx - q.toNat * cy) (qw := q) hw₂ rfl hr lx ly
  rw [hrl] at hlow
  have htw : Prime.twoAdic (cx - q.toNat * cy) = t := by
    rw [← ht]; exact twoAdic_of_low c₃ (by lia) hlow
  have hd : 2 ^ t ∣ cx - q.toNat * cy := htw ▸ Prime.pow_twoAdic_dvd _
  have rlt : cx - q.toNat * cy < cy := by rw [Nat.add_mul, Nat.one_mul] at r₂; lia
  have hmod : cx % cy = cx - q.toNat * cy := by
    have := Nat.add_mul_mod_self_left (cx - q.toNat * cy) cy q.toNat
    rw [Nat.mul_comm cy, hr] at this
    rw [this, Nat.mod_eq_of_lt rlt]
  have hJ' := Prime.jacobi_step cy cx oy cyx (by rw [hmod]; lia)
  rw [hmod, htw] at hJ'
  have oz := Prime.odd_div_twoAdic (cx - q.toNat * cy) (by lia)
  rw [htw] at oz
  have zle : (cx - q.toNat * cy) / 2 ^ t ≤ cx - q.toNat * cy := Nat.div_le_self _ _
  have m4x : cx % 4 = ux.toNat % 4 := mod_of_low 2 (Nat.pow_dvd_pow 2 (by lia)) lx
  have m4y : cy % 4 = uy.toNat % 4 := mod_of_low 2 (Nat.pow_dvd_pow 2 (by lia)) ly
  have m8y : cy % 8 = uy.toNat % 8 := mod_of_low 3 (Nat.pow_dvd_pow 2 (by lia)) ly
  have hsum : q.toNat * yhi.toNat = q.toNat * ylo.toNat + q.toNat * ya.toNat + q.toNat * yd.toNat := by
    rw [hyhi, Nat.mul_add, Nat.mul_add]
  refine ⟨?_, ?_, ?_, ?_, by lia, by lia, ?_, low_shift (by lia) t64 hlow, oy, oz, by lia,
    by lia, by lia, fun _ => cyB, ?_⟩
  · rw [sYl, sYa, sYd, hzl, hza, hzd]
    cases par
    · obtain ⟨hX, hY'⟩ := hR
      obtain ⟨-, -, a, b⟩ := rows hN hB hX hY' rfl (by lia) hd
      exact ⟨a, b⟩
    · obtain ⟨hX, hY'⟩ := hR
      obtain ⟨-, -, a, b⟩ := rows hB hN hX hY' (by lia) rfl hd
      exact ⟨a, b⟩
  · rw [sYl, sYa, sYd, ← Nat.add_mul, ← Nat.add_mul, ← hyhi]; exact bnd
  · rw [hzl, hza, hzd]; lia
  · rw [hzl]; lia
  · exact mod_of_low _ (Nat.pow_dvd_pow 2 (by lia)) ly
  · rw [hJ, hJ', sgn_xor, sgn_xor, beq_mod, beq_mod, beq_mod, beq_mod]
    simp only [UInt64.reduceToNat]
    rw [← m4x, ← m4y, ← m8y, Int.mul_assoc, Int.mul_assoc]

theorem loop_spec {N B nh bh s : Nat} (hN : N / 2 ^ s = nh) (hB : B / 2 ^ s = bh)
    (f : Nat) {xlo xa xd ux ylo ya yd uy : UInt64} {w : Nat} {par neg : Bool} {k cx cy : Nat}
    (hI : Inv N B nh bh xlo xa xd ux ylo ya yd uy w par neg k cx cy) :
    ∃ xlo' ux' ylo' uy' cx' cy', Inv N B nh bh xlo' (loop xlo xa xd ux ylo ya yd uy w par neg k f).xa
      (loop xlo xa xd ux ylo ya yd uy w par neg k f).xd ux' ylo'
      (loop xlo xa xd ux ylo ya yd uy w par neg k f).ya
      (loop xlo xa xd ux ylo ya yd uy w par neg k f).yd uy'
      (loop xlo xa xd ux ylo ya yd uy w par neg k f).w
      (loop xlo xa xd ux ylo ya yd uy w par neg k f).par
      (loop xlo xa xd ux ylo ya yd uy w par neg k f).neg
      (loop xlo xa xd ux ylo ya yd uy w par neg k f).k cx' cy' := by
  induction f generalizing xlo xa xd ux ylo ya yd uy w par neg k cx cy with
  | zero => exact ⟨xlo, ux, ylo, uy, cx, cy, hI⟩
  | succ f ih =>
    rw [loop]
    dsimp only
    generalize hq : (if xlo < ylo + ya + yd + (ylo + ya + yd) then (1 : UInt64)
      else xlo / (ylo + ya + yd)) = q
    split
    · rename_i h
      obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := h
      exact ih (inv_step hN hB hI hq.symm c₁ c₂ c₃ c₄ c₅)
    · exact ⟨xlo, ux, ylo, uy, cx, cy, hI⟩

/--
A run of the textbook steps from `(B, N)` on words: `nh`, `bh` the leading words `⌊N / 2ˢ⌋`,
`⌊B / 2ˢ⌋`, and `nl`, `bl` the low words of `N` and `B` (`batch_spec`).
-/
@[inline] public def batch (nh bh nl bl : UInt64) : Batch :=
  loop nh 1 0 nl bh 0 1 bl 64 false false 0 64

/--
What a run with at least one step gives, for odd `0 < B < N`: numbers `cx`, `cy` from the
cofactors, `cx 2ᴱ = ±(xa N - xd B)` and `cy 2ᴱ = ∓(ya N - yd B)` with the orientation `par`, whose
symbol is that of `(B, N)` with the sign `neg`.
-/
public theorem batch_spec {N B s : Nat} {nh bh nl bl : UInt64}
    (hN : N / 2 ^ s = nh.toNat) (hB : B / 2 ^ s = bh.toNat) (hnl : N % 2 ^ 64 = nl.toNat)
    (hbl : B % 2 ^ 64 = bl.toNat) (hnh : nh.toNat < 2 ^ 61) (hbh : 0 < bh.toNat)
    (oN : N % 2 = 1) (oB : B % 2 = 1) (hBN : B < N) (hk : (batch nh bh nl bl).k ≠ 0) :
    ∃ cx cy,
      (if (batch nh bh nl bl).par then
        cx * 2 ^ (64 - (batch nh bh nl bl).w) + (batch nh bh nl bl).xa.toNat * N =
            (batch nh bh nl bl).xd.toNat * B ∧
          cy * 2 ^ (64 - (batch nh bh nl bl).w) + (batch nh bh nl bl).yd.toNat * B =
            (batch nh bh nl bl).ya.toNat * N
      else
        cx * 2 ^ (64 - (batch nh bh nl bl).w) + (batch nh bh nl bl).xd.toNat * B =
            (batch nh bh nl bl).xa.toNat * N ∧
          cy * 2 ^ (64 - (batch nh bh nl bl).w) + (batch nh bh nl bl).ya.toNat * N =
            (batch nh bh nl bl).yd.toNat * B) ∧
      (batch nh bh nl bl).w ≤ 64 ∧ 3 ≤ (batch nh bh nl bl).w ∧
      (batch nh bh nl bl).xa.toNat < 2 ^ 62 ∧ (batch nh bh nl bl).xd.toNat < 2 ^ 62 ∧
      (batch nh bh nl bl).ya.toNat < 2 ^ 62 ∧ (batch nh bh nl bl).yd.toNat < 2 ^ 62 ∧
      cx % 2 = 1 ∧ cy % 2 = 1 ∧ 0 < cy ∧ cy < cx ∧ cx ≤ B ∧
      Prime.jacobi B N = Prime.sgn (batch nh bh nl bl).neg * Prime.jacobi cy cx := by
  have hI : Inv N B nh.toNat bh.toNat nh 1 0 nl bh 0 1 bl 64 false false 0 N B := by
    have hbn : bh.toNat ≤ nh.toNat := by rw [← hN, ← hB]; exact Nat.div_le_div_right (by lia)
    refine ⟨?_, ?_, ?_, hbh, by decide, by decide, ?_, ?_, oN, oB, by lia, hBN, Nat.le_refl _,
      fun h => absurd h (by decide), ?_⟩
    · simp only [Bool.false_eq_true, ite_false]
      exact ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩⟩
    · simp; lia
    · simp; lia
    · rw [hnl, Nat.mod_eq_of_lt nl.toNat_lt]
    · rw [hbl, Nat.mod_eq_of_lt bl.toNat_lt]
    · simp [Prime.sgn]
  obtain ⟨xlo, ux, ylo, uy, cx, cy, hR, bx, by', -, hw₁, hw₂, -, -, ox, oy, cy0, cyx, -, hcx, hJ⟩ :=
    loop_spec hN hB 64 hI
  unfold batch at hk ⊢
  refine ⟨cx, cy, ?_, hw₂, hw₁, by lia, by lia, by lia, by lia, ox, oy, cy0, cyx,
    hcx (Nat.pos_of_ne_zero hk), hJ⟩
  split
  · rename_i h; simp only [h, ↓reduceIte] at hR; exact ⟨hR.1.1, hR.2.1⟩
  · rename_i h; simp only [h, Bool.false_eq_true, ↓reduceIte] at hR; exact ⟨hR.1.1, hR.2.1⟩

end JacobiStep

end MPN
