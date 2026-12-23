/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Integer
public import MPN.Prime
import all MPN.Prime

/-!
# k-th roots

`GNat.rootRem n k` is `(s, n - sᵏ)` for the integer `k`-th root `s` of `n`, the one with
`sᵏ ≤ n < (s + 1)ᵏ`, and `GInt.rootRem` is it on magnitudes, like GMP's `mpz_rootrem`.

The algorithm is Newton's iteration at growing precision, as in Paul Zimmermann's `mpn_rootrem`
(Brent and Zimmermann, *Modern Computer Arithmetic*, chapter 1). With `n = N 2ᵏᵇ + N'` for
`N' < 2ᵏᵇ`, the root `s'` of `N` and its remainder `r' = N - s'ᵏ` give the next `b` bits `q` of
the root of `n` as the quotient of `r' 2ᵇ + ⌊N' / 2⁽ᵏ⁻¹⁾ᵇ⌋` by `k s'ᵏ⁻¹`: the first term of the
binomial expansion of `(s' 2ᵇ + q)ᵏ` past `s'ᵏ 2ᵏᵇ`. The quotient is never below the right
digits, so `s' 2ᵇ + q` is never below the root; a final check of `sᵏ ≤ n` steps it down. The
number of bits `b` is about half the bits of `s'` less those of `k`, so that the quotient is
within one or two of the right digits; that matters only for speed, since the check proves the
result whatever the quotient. Roots of up to 50 bits start from a `Float` estimate instead,
stepped up and down to the root.

`k = 2` is the square root (`sqrtNewton`, or the instance's square root through `rootRemWith`).

`GNat.rootExactWith` is GMP's `mpz_root`, the root and whether it is exact. From about `3k` limbs it
skips the final check: one Newton step on `n 2⁶⁴ᵏ` from the root of its top half is the root of
`n 2⁶⁴ᵏ` or one more (`le_step`), so the low word of the result tells the root of `n` and that it
is not exact unless that word is `0` or `1`, when the full computation decides.

`GNat.isPerfectPowerWith` is GMP's `mpz_perfect_power_p`: `n` is a perfect power when it is a
`p`-th power for a prime `p`, which must divide the exponents of `2` and of the odd primes below
`64` in `n` (`remPow`, `valuation`), and be at most `log₂ n / 6` when none of those divides `n`.
For odd `p` the odd part of `n` has at most one `p`-th root mod `2ᵐ` (`odd_pow_inj`), found on a
word or by Newton's iteration (not proved, but checked), and a `p`-th root of `n` must be it.
-/

namespace MPN

/-! ## Natural-number lemmas -/

namespace Root

/-- Bernoulli's inequality on `Nat`: `aᵏ + k aᵏ⁻¹ t ≤ (a + t)ᵏ`. -/
public theorem pow_add_ge (a t : Nat) {k : Nat} (hk : 0 < k) :
    a ^ k + k * a ^ (k - 1) * t ≤ (a + t) ^ k := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    have ih := ih h
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by lia⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [Nat.pow_succ (a + t)]
    have h1 : (a ^ (j + 1) + (j + 1) * a ^ j * t) * (a + t) ≤ (a + t) ^ (j + 1) * (a + t) :=
      Nat.mul_le_mul_right _ ih
    have h2 : a ^ (j + 1) * a + (j + 1 + 1) * a ^ (j + 1) * t ≤
        (a ^ (j + 1) + (j + 1) * a ^ j * t) * (a + t) := by
      have e : (j + 1) * a ^ j * t * a = (j + 1) * a ^ (j + 1) * t := by
        rw [Nat.pow_succ]; ac_rfl
      have e2 : (a ^ (j + 1) + (j + 1) * a ^ j * t) * (a + t) =
          a ^ (j + 1) * a + (j + 1) * a ^ (j + 1) * t + a ^ (j + 1) * t +
            (j + 1) * a ^ j * t * t := by
        rw [← e]; simp only [Nat.add_mul, Nat.mul_add]; lia
      rw [e2, Nat.add_mul (j + 1) 1, Nat.one_mul, Nat.add_mul ((j + 1) * a ^ (j + 1))]
      lia
    rw [Nat.pow_succ a]
    exact Nat.le_trans h2 h1

/-- `x ≤ y → xᵏ ≤ yᵏ`. -/
theorem pow_le_pow {x y : Nat} (k : Nat) (h : x ≤ y) : x ^ k ≤ y ^ k := Nat.pow_le_pow_left h k

/--
One Newton step: if `s'` is the root of `⌊n / 2ᵏᵇ⌋`, the digits `q` of the quotient (capped at
`2ᵇ - 1`, and all ones when `s' = 0`) put `s' 2ᵇ + q` at or above the root of `n`.
-/
public theorem lt_step (n k b s' q : Nat) (hk : 0 < k)
    (hs : n / 2 ^ (k * b) < (s' + 1) ^ k) (hle : s' ^ k ≤ n / 2 ^ (k * b))
    (hq : q = 2 ^ b - 1 ∨
      (0 < s' ^ (k - 1) * k ∧
        q = (n / 2 ^ ((k - 1) * b) - s' ^ k * 2 ^ b) / (s' ^ (k - 1) * k))) :
    n < (s' * 2 ^ b + q + 1) ^ k := by
  have hkb : k * b = (k - 1) * b + b := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by lia⟩
    simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
  have hmain : n < (s' + 1) ^ k * 2 ^ (k * b) := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).1 hs
  -- The capped digits: `s' 2ᵇ + 2ᵇ = (s' + 1) 2ᵇ`.
  have hcap : n < (s' * 2 ^ b + (2 ^ b - 1) + 1) ^ k := by
    have : s' * 2 ^ b + (2 ^ b - 1) + 1 = (s' + 1) * 2 ^ b := by
      have := Nat.two_pow_pos b; rw [Nat.add_mul]; lia
    rw [this, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm b k]
    exact hmain
  rcases hq with hq | ⟨hD, hq⟩
  · subst hq; exact hcap
  by_cases hqc : 2 ^ b - 1 ≤ q
  · exact Nat.lt_of_lt_of_le hcap (pow_le_pow k (by lia))
  apply Nat.lt_of_not_le
  intro hc
  -- Bernoulli: `k aᵏ⁻¹ (q + 1) ≤ n - aᵏ` for `a = s' 2ᵇ`.
  have hb := pow_add_ge (s' * 2 ^ b) (q + 1) hk
  rw [Nat.add_assoc] at hc
  have hak : (s' * 2 ^ b) ^ k = s' ^ k * 2 ^ b * 2 ^ ((k - 1) * b) := by
    rw [Nat.mul_pow, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm b k, hkb,
      Nat.add_comm b]
  have hak1 : (s' * 2 ^ b) ^ (k - 1) = s' ^ (k - 1) * 2 ^ ((k - 1) * b) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm b]
  rw [hak, hak1] at hb
  have h3 : s' ^ (k - 1) * k * (q + 1) * 2 ^ ((k - 1) * b) ≤
      n - 2 ^ ((k - 1) * b) * (s' ^ k * 2 ^ b) := by
    have : k * (s' ^ (k - 1) * 2 ^ ((k - 1) * b)) * (q + 1) =
        s' ^ (k - 1) * k * (q + 1) * 2 ^ ((k - 1) * b) := by ac_rfl
    have : 2 ^ ((k - 1) * b) * (s' ^ k * 2 ^ b) = s' ^ k * 2 ^ b * 2 ^ ((k - 1) * b) := by ac_rfl
    lia
  have h4 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 h3
  rw [Nat.sub_mul_div] at h4
  have h5 := (Nat.le_div_iff_mul_le hD).2 (by rw [Nat.mul_comm]; exact h4)
  lia

/-- Steps `c` up while `(c + 1)ᵏ ≤ a`. -/
@[expose] public def fixUp (a k c : Nat) : Nat :=
  if _h : c < a ∧ (c + 1) ^ k ≤ a then fixUp a k (c + 1) else c
termination_by a - c

/-- Steps `c` down while `cᵏ > a`. -/
@[expose] public def fixDown (a k c : Nat) : Nat :=
  if _h : 0 < c ∧ a < c ^ k then fixDown a k (c - 1) else c
termination_by c

theorem fixUp_spec (a k c : Nat) (hk : 0 < k) : a < (fixUp a k c + 1) ^ k := by
  induction c using fixUp.induct a k with
  | case1 c h ih => rw [fixUp, dite_eq_left h]; exact ih
  | case2 c h =>
    rw [fixUp, dite_eq_right h]
    rcases Nat.lt_or_ge c a with hc | hc
    · exact Nat.lt_of_not_le fun h' => h ⟨hc, h'⟩
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hc) (Nat.le_self_pow (by lia) _)

theorem fixDown_spec (a k c : Nat) (hk : 0 < k) (hc : a < (c + 1) ^ k) :
    fixDown a k c ^ k ≤ a ∧ a < (fixDown a k c + 1) ^ k := by
  induction c using fixDown.induct a k with
  | case1 c h ih =>
    rw [fixDown, dite_eq_left h]
    exact ih (by rw [Nat.sub_add_cancel h.1]; exact h.2)
  | case2 c h =>
    rw [fixDown, dite_eq_right h]
    refine ⟨?_, hc⟩
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, Nat.zero_pow hk]; exact Nat.zero_le _
    · exact Nat.le_of_not_lt fun h' => h ⟨h0, h'⟩

/--
The root of a word `a`: from the `Float` estimate `a ^ (1 / k)`, stepped up and down to the
root, which only the speed depends on; `0` or `1` for `k ≥ 64`.
-/
@[expose] public def wordRoot (a k : Nat) : Nat :=
  if 64 ≤ k then (if a = 0 then 0 else 1)
  else
    let est := Float.pow a.toUInt64.toFloat (1 / k.toUInt64.toFloat)
    fixDown a k (fixUp a k est.toUInt64.toNat)

public theorem wordRoot_spec (a k : Nat) (hk : 0 < k) (ha : a < 2 ^ 64) :
    wordRoot a k ^ k ≤ a ∧ a < (wordRoot a k + 1) ^ k := by
  unfold wordRoot
  split
  · rename_i h
    have : a < 2 ^ k := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) h)
    split
    · rename_i h0; subst h0; rw [Nat.zero_pow hk]; exact ⟨Nat.le_refl _, by simp⟩
    · rename_i h0; rw [Nat.one_pow]; exact ⟨by lia, this⟩
  · exact fixDown_spec a k _ hk (fixUp_spec a k _ hk)

/-- `(a + y)ᵏ ≤ aᵏ + k aᵏ⁻¹ y + k² aᵏ⁻² y²` for `k y ≤ a`, times `a²`. -/
theorem pow_add_le (a y : Nat) : ∀ k, k * y ≤ a →
    a ^ 2 * (a + y) ^ k ≤ a ^ (k + 2) + k * a ^ (k + 1) * y + k ^ 2 * a ^ k * y ^ 2
  | 0, _ => by simp
  | k + 1, h => by
    have ih := pow_add_le a y k (by rw [Nat.add_mul, Nat.one_mul] at h; lia)
    have e1 : a ^ 2 * (a + y) ^ (k + 1) = (a + y) * (a ^ 2 * (a + y) ^ k) := by
      rw [Nat.pow_succ (a + y)]; ac_rfl
    have h2 := Nat.mul_le_mul_left (a + y) ih
    have e2 : (a + y) * (a ^ (k + 2) + k * a ^ (k + 1) * y + k ^ 2 * a ^ k * y ^ 2) =
        a ^ (k + 3) + (k + 1) * a ^ (k + 2) * y + (k ^ 2 + k) * a ^ (k + 1) * y ^ 2 +
          k ^ 2 * a ^ k * y ^ 3 := by
      simp only [Nat.pow_succ]; grind
    have h3 : k ^ 2 * a ^ k * y ^ 3 ≤ (k + 1) * a ^ (k + 1) * y ^ 2 := by
      have hk : k ^ 2 * y ≤ (k + 1) * a := by
        have : k * (k * y) ≤ (k + 1) * a :=
          Nat.mul_le_mul (Nat.le_succ k) (by rw [Nat.add_mul, Nat.one_mul] at h; lia)
        rw [Nat.pow_two, Nat.mul_assoc]; exact this
      have := Nat.mul_le_mul_right (a ^ k * y ^ 2) hk
      have e3 : k ^ 2 * y * (a ^ k * y ^ 2) = k ^ 2 * a ^ k * y ^ 3 := by
        simp only [Nat.pow_succ]; grind
      have e4 : (k + 1) * a * (a ^ k * y ^ 2) = (k + 1) * a ^ (k + 1) * y ^ 2 := by
        simp only [Nat.pow_succ]; grind
      rw [e3, e4] at this; exact this
    have e5 : a ^ (k + 1 + 2) + (k + 1) * a ^ (k + 1 + 1) * y + (k + 1) ^ 2 * a ^ (k + 1) * y ^ 2 =
        a ^ (k + 3) + (k + 1) * a ^ (k + 2) * y + (k ^ 2 + k) * a ^ (k + 1) * y ^ 2 +
          (k + 1) * a ^ (k + 1) * y ^ 2 := by
      simp only [Nat.pow_succ]; grind
    rw [e1, e5]
    lia

/--
The Newton step is at most one above the root when `k 2ᵇ ≤ s'`: then `s' 2ᵇ + q - 1` is at most the
root of `n`, for any `q` at most the quotient and below `2ᵇ`.
-/
theorem le_step (n k b s' q : Nat) (hk : 0 < k) (h₁ : s' ^ k ≤ n / 2 ^ (k * b))
    (hb : k * 2 ^ b ≤ s') (hq2 : q ≤ 2 ^ b - 1)
    (hq : q ≤ (n / 2 ^ ((k - 1) * b) - s' ^ k * 2 ^ b) / (s' ^ (k - 1) * k)) :
    (s' * 2 ^ b + q - 1) ^ k ≤ n := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by lia⟩
  simp only [Nat.add_sub_cancel] at hq
  have hB := Nat.two_pow_pos b
  have hB' := Nat.two_pow_pos (j * b)
  have hs : 1 ≤ s' := Nat.le_trans (Nat.mul_pos (by lia) hB) hb
  generalize ha : s' * 2 ^ b = a
  have hkb : 2 ^ ((j + 1) * b) = 2 ^ b * 2 ^ (j * b) := by
    rw [← Nat.pow_add]; congr 1; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hak : a ^ (j + 1) = s' ^ (j + 1) * 2 ^ b * 2 ^ (j * b) := by
    rw [← ha, Nat.mul_pow, Nat.mul_assoc, ← hkb, ← Nat.pow_mul, Nat.mul_comm b]
  have haj : a ^ j = s' ^ j * 2 ^ (j * b) := by
    rw [← ha, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm b]
  have hle : a ^ (j + 1) ≤ n := by
    have := Nat.mul_le_mul_right (2 ^ ((j + 1) * b)) h₁
    rw [hak, Nat.mul_assoc, ← hkb]
    exact Nat.le_trans this (Nat.div_mul_le_self _ _)
  apply Nat.le_of_not_lt
  intro hc
  have hq1 : 2 ≤ q := by
    refine Nat.le_of_not_lt fun h => ?_
    have : a + q - 1 ≤ a := by lia
    exact absurd (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_left this _)) (Nat.not_lt.2 hle)
  obtain ⟨y, rfl⟩ : ∃ y, q = y + 1 := ⟨q - 1, by lia⟩
  rw [Nat.add_sub_assoc (by lia), Nat.add_sub_cancel] at hc
  have hy : y ≤ 2 ^ b := by lia
  have hky : (j + 1) * y ≤ s' := Nat.le_trans (Nat.mul_le_mul_left _ hy) hb
  have hkya : (j + 1) * y ≤ a := Nat.le_trans hky (by rw [← ha]; exact Nat.le_mul_of_pos_right _ hB)
  have hD : 0 < s' ^ j * (j + 1) := Nat.mul_pos (Nat.pow_pos hs) (by lia)
  have h3 := (Nat.le_div_iff_mul_le hD).1 hq
  -- `q k aʲ ≤ n - aᵏ`.
  have h4 : (y + 1) * ((j + 1) * a ^ j) + a ^ (j + 1) ≤ n := by
    have := Nat.mul_le_mul_right (2 ^ (j * b)) h3
    have e : (y + 1) * (s' ^ j * (j + 1)) * 2 ^ (j * b) = (y + 1) * ((j + 1) * a ^ j) := by
      rw [haj]; ac_rfl
    rw [e, Nat.sub_mul] at this
    have h5 := Nat.div_mul_le_self n (2 ^ (j * b))
    have e2 : s' ^ (j + 1) * 2 ^ b * 2 ^ (j * b) = a ^ (j + 1) := hak.symm
    rw [e2] at this
    lia
  have hup := pow_add_le a y (j + 1) hkya
  have h6 : a ^ 2 * ((y + 1) * ((j + 1) * a ^ j) + a ^ (j + 1)) < a ^ 2 * (a + y) ^ (j + 1) :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt h4 hc) (Nat.pow_pos (by lia))
  have e3 : a ^ 2 * ((y + 1) * ((j + 1) * a ^ j) + a ^ (j + 1)) =
      a ^ (j + 1 + 2) + (j + 1) * a ^ (j + 1 + 1) * y + (j + 1) * a ^ (j + 1 + 1) := by
    simp only [Nat.pow_succ]; grind
  rw [e3] at h6
  have h7 : (j + 1) * a ^ (j + 1) * a < (j + 1) * a ^ (j + 1) * ((j + 1) * y ^ 2) := by
    have e4 : (j + 1) * a ^ (j + 1) * a = (j + 1) * a ^ (j + 1 + 1) := by
      rw [Nat.pow_succ a (j + 1)]; ac_rfl
    have e5 : (j + 1) * a ^ (j + 1) * ((j + 1) * y ^ 2) = (j + 1) ^ 2 * a ^ (j + 1) * y ^ 2 := by
      rw [Nat.pow_two (j + 1)]; ac_rfl
    rw [e4, e5]; lia
  have h8 := Nat.lt_of_mul_lt_mul_left h7
  have h9 : (j + 1) * y ^ 2 ≤ a := by
    rw [Nat.pow_two, ← Nat.mul_assoc, ← ha]
    exact Nat.mul_le_mul hky hy
  lia

/-- `Σ_{i<j} xⁱ yʲ⁻¹⁻ⁱ`, the cofactor of `x - y` in `xʲ - yʲ`. -/
def geom (x y : Int) : Nat → Int
  | 0 => 0
  | i + 1 => x * geom x y i + y ^ i

theorem pow_sub_pow (x y : Int) : ∀ i, x ^ i - y ^ i = (x - y) * geom x y i
  | 0 => by simp [geom]
  | i + 1 => by
    have := pow_sub_pow x y i
    simp only [geom, Int.pow_succ]
    grind

theorem odd_pow (y : Int) (hy : y % 2 = 1) : ∀ i, (y ^ i) % 2 = 1
  | 0 => by simp
  | i + 1 => by
    rw [Int.pow_succ, Int.mul_emod, odd_pow y hy i, hy]; decide

theorem geom_mod (x y : Int) (hx : x % 2 = 1) (hy : y % 2 = 1) :
    ∀ i, geom x y i % 2 = ((i % 2 : Nat) : Int)
  | 0 => by simp [geom]
  | i + 1 => by
    have ih := geom_mod x y hx hy i
    have hyi := odd_pow y hy i
    simp only [geom]
    rw [Int.add_emod, Int.mul_emod, ih, hx, hyi]
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [h, show (i + 1) % 2 = 1 by lia]; decide
    · rw [h, show (i + 1) % 2 = 0 by lia]; decide

/-- Odd `p`-th powers of odd numbers agree mod `2ᵐ` only for numbers that agree mod `2ᵐ`. -/
theorem odd_pow_inj (m x y p : Nat) (hx : x % 2 = 1) (hy : y % 2 = 1) (hp : p % 2 = 1)
    (h : x ^ p % 2 ^ m = y ^ p % 2 ^ m) : x % 2 ^ m = y % 2 ^ m := by
  have hd : ((2 ^ m : Nat) : Int) ∣ (x : Int) ^ p - (y : Int) ^ p := by
    apply Int.dvd_of_emod_eq_zero
    have : ((x ^ p : Nat) : Int) % ((2 ^ m : Nat) : Int) =
        ((y ^ p : Nat) : Int) % ((2 ^ m : Nat) : Int) := by
      rw [← Int.natCast_emod, ← Int.natCast_emod, h]
    rw [← Int.natCast_pow, ← Int.natCast_pow, Int.sub_emod, this, Int.sub_self, Int.zero_emod]
  rw [pow_sub_pow] at hd
  have hg := geom_mod x y (by lia) (by lia) p
  rw [hp] at hg
  have hc : Nat.Coprime (2 ^ m) (geom x y p).natAbs := by
    apply Nat.Coprime.pow_left
    show Nat.gcd 2 _ = 1
    rw [Nat.gcd_rec]
    have : (geom x y p).natAbs % 2 = 1 := by lia
    rw [this]; decide
  have h2 := Int.natAbs_dvd_natAbs.2 hd
  rw [Int.natAbs_mul] at h2
  have h3 := hc.dvd_of_dvd_mul_right h2
  have h4 : ((2 ^ m : Nat) : Int) ∣ (x : Int) - y := Int.natAbs_dvd_natAbs.1 (by simpa using h3)
  have h5 := Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h4)
  rw [← Int.natCast_emod, ← Int.natCast_emod] at h5
  exact Int.ofNat_inj.1 h5

/--
A `p`-th root `a` of an odd `N < 2ᵖᵐ`, for odd `p`, is the number `R < 2ᵐ` with `Rᵖ ≡ N (mod 2ᵐ)`.
-/
theorem two_adic_root (N p m R a : Nat) (hp : p % 2 = 1) (hN : N % 2 = 1) (hm : 0 < m)
    (hNm : N < 2 ^ (p * m)) (hR : R < 2 ^ m) (hRp : R ^ p % 2 ^ m = N % 2 ^ m) (ha : a ^ p = N) :
    a = R := by
  have hp0 : p ≠ 0 := by lia
  have h2m : 2 ∣ 2 ^ m := Nat.dvd_trans (by decide) (Nat.pow_dvd_pow 2 hm)
  have hodd : ∀ x : Nat, x ^ p % 2 = 1 → x % 2 = 1 := fun x hx => by
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [Nat.pow_mod, h, Nat.zero_pow (by lia)] at hx; simp at hx
    · exact h
  have hax : a % 2 = 1 := hodd a (by rw [ha]; exact hN)
  have hRx : R % 2 = 1 := hodd _ (by
    have h1 := Nat.mod_mod_of_dvd (R ^ p) h2m
    have h2 := Nat.mod_mod_of_dvd N h2m
    rw [hRp] at h1; lia)
  have hlt : a < 2 ^ m := by
    rw [Nat.pow_mul', ← ha] at hNm
    exact (Nat.pow_lt_pow_iff_left hp0).1 hNm
  have := odd_pow_inj m a R p hax hRx hp (by rw [ha, hRp])
  rwa [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hR] at this

/-- `a = 2ᶠ g` with `g` odd, for `a ≠ 0`. -/
theorem two_pow_mul_odd (a : Nat) (ha : a ≠ 0) : ∃ f g, a = 2 ^ f * g ∧ g % 2 = 1 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · obtain ⟨f, g, h₁, h₂⟩ := ih (a / 2) (by lia) (by lia)
      exact ⟨f + 1, g, by rw [Nat.pow_succ]; lia, h₂⟩
    · exact ⟨0, a, by simp, h⟩

/-- If `aᵖ = n` and `2ᵉ` is the power of 2 in `n`, then `p ∣ e`. -/
theorem dvd_two_adic (a p n e : Nat) (ha : a ≠ 0) (hn : a ^ p = n) (h₁ : 2 ^ e ∣ n)
    (h₂ : ¬ 2 ^ (e + 1) ∣ n) : p ∣ e := by
  obtain ⟨f, g, rfl, hg⟩ := two_pow_mul_odd a ha
  rw [Nat.mul_pow, ← Nat.pow_mul] at hn
  have hgp : g ^ p % 2 = 1 := by rw [Nat.pow_mod, hg, Nat.one_pow]
  subst hn
  have hle : f * p ≤ e := by
    refine Nat.le_of_not_lt fun h => h₂ ?_
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 h) (Nat.dvd_mul_right _ _)
  have hge : e ≤ f * p := by
    refine Nat.le_of_not_lt fun h => ?_
    have := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt h)) h₁
    rw [Nat.pow_succ, Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)] at this
    have := Nat.mod_eq_zero_of_dvd this
    lia
  exact ⟨f, by rw [Nat.mul_comm]; lia⟩

/-- `a = qᶠ g` with `q ∤ g`, for `a ≠ 0` and `q ≥ 2`. -/
theorem pow_mul_coprime (q a : Nat) (hq : 2 ≤ q) (ha : a ≠ 0) :
    ∃ f g, a = q ^ f * g ∧ g % q ≠ 0 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : a % q = 0
    · have hlt : a / q < a := Nat.div_lt_self (by lia) (by lia)
      have h0 : a / q ≠ 0 := by
        intro h0; have := Nat.div_add_mod a q; rw [h0, h] at this; lia
      obtain ⟨f, g, h₁, h₂⟩ := ih (a / q) hlt h0
      refine ⟨f + 1, g, ?_, h₂⟩
      have := Nat.div_add_mod a q
      rw [Nat.pow_succ, h, Nat.add_zero] at *
      rw [← this, h₁]; ac_rfl
    · exact ⟨0, a, by simp, h⟩

/-- If `aᵖ = n` and `qᵛ` is the power of the prime `q` in `n`, then `p ∣ v`. -/
theorem dvd_valuation (q a p n v : Nat) (hq : Prime.IsPrime q) (ha : a ≠ 0) (hn : a ^ p = n)
    (h₁ : q ^ v ∣ n) (h₂ : ¬ q ^ (v + 1) ∣ n) : p ∣ v := by
  have hq2 : 2 ≤ q := hq.1
  obtain ⟨f, g, rfl, hg⟩ := pow_mul_coprime q a hq2 ha
  rw [Nat.mul_pow, ← Nat.pow_mul] at hn
  have hcop : Nat.Coprime q g := by
    rcases hq.2 (Nat.gcd q g) (Nat.gcd_dvd_left q g) with h | h
    · exact h
    · exfalso; apply hg; apply Nat.mod_eq_zero_of_dvd; rw [← h]; exact Nat.gcd_dvd_right q g
  have hgp : ¬ q ∣ g ^ p := by
    intro hd
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right p hcop) hd
    lia
  have hqpos : 0 < q := by lia
  subst hn
  have hle : f * p ≤ v := by
    refine Nat.le_of_not_lt fun h => h₂ ?_
    exact Nat.dvd_trans (Nat.pow_dvd_pow q h) (Nat.dvd_mul_right _ _)
  have hge : v ≤ f * p := by
    refine Nat.le_of_not_lt fun h => ?_
    have := Nat.dvd_trans (Nat.pow_dvd_pow q (Nat.succ_le_of_lt h)) h₁
    rw [Nat.pow_succ, Nat.mul_dvd_mul_iff_left (Nat.pow_pos hqpos)] at this
    exact hgp this
  exact ⟨f, by rw [Nat.mul_comm]; lia⟩

/-- With `2ᵉ` the power of `2` in `n` and `p ∣ e`, `n` is a `p`-th power iff its odd part is. -/
theorem pow_iff_odd_part (n p e : Nat) (hp : 0 < p) (hn : n ≠ 0) (h₁ : 2 ^ e ∣ n)
    (h₂ : ¬ 2 ^ (e + 1) ∣ n) (hpe : p ∣ e) :
    (∃ a, a ^ p = n) ↔ ∃ a, a ^ p = n / 2 ^ e := by
  constructor
  · rintro ⟨a, ha⟩
    have ha0 : a ≠ 0 := by rintro rfl; rw [Nat.zero_pow hp] at ha; lia
    obtain ⟨f, g, rfl, hg⟩ := two_pow_mul_odd a ha0
    have he : e = f * p := by
      have hgp : g ^ p % 2 = 1 := by rw [Nat.pow_mod, hg, Nat.one_pow]
      rw [Nat.mul_pow, ← Nat.pow_mul] at ha
      subst ha
      have hle : f * p ≤ e := by
        refine Nat.le_of_not_lt fun h => h₂ ?_
        exact Nat.dvd_trans (Nat.pow_dvd_pow 2 h) (Nat.dvd_mul_right _ _)
      have hge : e ≤ f * p := by
        refine Nat.le_of_not_lt fun h => ?_
        have := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt h)) h₁
        rw [Nat.pow_succ, Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)] at this
        have := Nat.mod_eq_zero_of_dvd this
        lia
      lia
    refine ⟨g, ?_⟩
    rw [← ha, he, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  · rintro ⟨b, hb⟩
    obtain ⟨c, rfl⟩ := hpe
    refine ⟨2 ^ c * b, ?_⟩
    rw [Nat.mul_pow, hb, ← Nat.pow_mul, Nat.mul_comm c p, Nat.mul_div_cancel' h₁]

/-- A number `b ≥ 2` has a prime factor. -/
theorem exists_prime_dvd (b : Nat) (hb : 2 ≤ b) : ∃ p, Prime.IsPrime p ∧ p ∣ b := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases h : ∀ d, d ∣ b → d = 1 ∨ d = b
    · exact ⟨b, by unfold Prime.IsPrime; exact ⟨hb, h⟩, Nat.dvd_refl b⟩
    · simp only [Classical.not_forall, not_or] at h
      obtain ⟨d, hd, hd1, hdb⟩ := h
      have hd0 : d ≠ 0 := by rintro rfl; obtain ⟨c, hc⟩ := hd; lia
      have hle := Nat.le_of_dvd (by lia) hd
      obtain ⟨p, hp, hpd⟩ := ih d (by lia) (by lia)
      exact ⟨p, hp, Nat.dvd_trans hpd hd⟩

/-- `xᵉ mod 2⁶⁴` by repeated squaring. -/
@[expose] public def powW (x : UInt64) (e : Nat) : UInt64 :=
  if e = 0 then 1
  else
    let h := powW (x * x) (e / 2)
    if e % 2 = 0 then h else x * h
termination_by e
decreasing_by lia

theorem toNat_powW (x : UInt64) (e : Nat) : (powW x e).toNat = x.toNat ^ e % 2 ^ 64 := by
  induction e using Nat.strongRecOn generalizing x with
  | ind e ih =>
    rw [powW]
    split
    · rename_i h; subst h; simp
    · rename_i h0
      have hh := ih (e / 2) (by lia) (x * x)
      rw [UInt64.toNat_mul, ← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul] at hh
      have he := Nat.div_add_mod e 2
      split
      · rename_i h; rw [hh]; congr 2; lia
      · rename_i h
        dsimp only
        rw [UInt64.toNat_mul, hh, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_succ']
        congr 2; lia

/-- The inverse of an odd word mod `2⁶⁴`, by Newton's iteration from `p`, right to 3 bits. -/
@[expose] public def invW (p : UInt64) : UInt64 :=
  let step := fun i : UInt64 => i * (2 - p * i)
  step (step (step (step (step p))))

/--
The `p`-th root of an odd word `a` mod `2⁶⁴`, for odd `p`: `a` to the inverse of `p`, since the
odd residues form a group of exponent `2⁶²`. Only checked, not proved.
-/
@[expose] public def root2adic (a p : UInt64) : UInt64 :=
  let rec go (x e acc : UInt64) (i : Nat) : UInt64 :=
    match i with
    | 0 => acc
    | i + 1 => go (x * x) (e >>> 1) (if e &&& 1 = 1 then acc * x else acc) i
  go a (invW p) 1 64

end Root

namespace GNat

variable {A : Type} [C : NatLimbs A]

/-- The spec of the root `s` and remainder `r` of `n`, with `p = sᵏ⁻¹`. -/
@[expose] public def RootSpec (n : Nat) (k : Nat) (t : GNat A × GNat A × GNat A) : Prop :=
  t.1.toNat ^ k ≤ n ∧ n < (t.1.toNat + 1) ^ k ∧ t.2.1.toNat = n - t.1.toNat ^ k ∧
    t.2.2.toNat = t.1.toNat ^ (k - 1)

/-- `(c, n - cᵏ, cᵏ⁻¹)`, after stepping `c` down while `cᵏ > n`. -/
@[expose, specialize] public def rootFix (n : GNat A) (k : Nat) (c : GNat A) :
    GNat A × GNat A × GNat A :=
  let p := pow c (k - 1)
  let ck := mul p c
  if _h : blt n ck = true ∧ blt (small 0) c = true then rootFix n k (subW c 1)
  else (c, sub n ck, p)
termination_by c.toNat
decreasing_by
  simp only [blt_iff, toNat_small] at _h
  rw [toNat_subW]
  simp only [UInt64.toNat_zero, UInt64.toNat_one] at *
  lia

theorem rootFix_spec (n : GNat A) (k : Nat) (hk : 0 < k) (c : GNat A)
    (hc : n.toNat < (c.toNat + 1) ^ k) : RootSpec n.toNat k (rootFix n k c) := by
  have hpc : ∀ x : Nat, x ^ (k - 1) * x = x ^ k := fun x => by
    rw [← Nat.pow_succ]; congr 1; lia
  induction c using rootFix.induct (C := C) n k with
  | case1 c p ck h ih =>
    rw [rootFix, dite_eq_left h]
    rw [blt_iff, blt_iff, toNat_small] at h
    simp only [ck, p, toNat_mul, toNat_pow, UInt64.toNat_zero, hpc] at h
    apply ih
    rw [toNat_subW]
    simp only [UInt64.toNat_one]
    rw [Nat.sub_add_cancel (by lia)]
    exact h.1
  | case2 c p ck h =>
    rw [rootFix, dite_eq_right h]
    rw [blt_iff, blt_iff, toNat_small] at h
    simp only [ck, p, toNat_mul, toNat_pow, UInt64.toNat_zero, hpc] at h
    refine ⟨?_, hc, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos c.toNat with h0 | h0
      · rw [h0, Nat.zero_pow hk]; exact Nat.zero_le _
      · lia
    · simp [hpc]
    · simp

/--
A `Float` estimate of the root of `n`: `2 ^ ((log₂ t + e) / k)` for the top 64 bits `t` of
`n ≈ t 2ᵉ`, within one or two of the root for roots of up to 50 bits.
-/
@[expose, specialize] public def rootEst (n : GNat A) (k : Nat) : UInt64 :=
  let e := log2 n - 63
  let t : UInt64 := match shiftRight n e with
    | small w => w
    | large _ _ => 0
  (Float.exp2 ((Float.log2 t.toFloat + e.toUInt64.toFloat) / k.toUInt64.toFloat)).toUInt64

/-- Steps `c` up while `(c + 1)ᵏ ≤ n`. -/
@[expose, specialize] public def rootUp (n : GNat A) (k : Nat) (c : GNat A) : GNat A :=
  if _h : blt c n = true ∧ blt n (pow (addW c 1) k) = false then rootUp n k (addW c 1) else c
termination_by n.toNat - c.toNat
decreasing_by
  rw [blt_iff] at _h
  rw [toNat_addW]
  simp only [UInt64.toNat_one]
  lia

theorem rootUp_spec (n : GNat A) (k : Nat) (hk : 0 < k) (c : GNat A) :
    n.toNat < ((rootUp n k c).toNat + 1) ^ k := by
  induction c using rootUp.induct (C := C) n k with
  | case1 c h ih => rw [rootUp, dite_eq_left h]; exact ih
  | case2 c h =>
    rw [rootUp, dite_eq_right h]
    rw [blt_iff, Bool.eq_false_iff, ne_eq, blt_iff, toNat_pow, toNat_addW,
      UInt64.toNat_one] at h
    rcases Nat.lt_or_ge c.toNat n.toNat with hc | hc
    · exact Nat.lt_of_not_le fun h' => h ⟨hc, by lia⟩
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hc) (Nat.le_self_pow (by lia) _)

/--
The root of `n` with `(s, n - sᵏ, sᵏ⁻¹)`: of a word by `Root.wordRoot`, else from the `Float`
estimate `rootEst`, stepped up and down to the root.
-/
@[expose, specialize] public def rootSmall (n : GNat A) (k : Nat) : GNat A × GNat A × GNat A :=
  match n with
  | small a =>
    let s : GNat A := ofNat (Root.wordRoot a.toNat k)
    let p := pow s (k - 1)
    (s, sub n (mul p s), p)
  | large _ _ => rootFix n k (rootUp n k (small (rootEst n k)))

theorem rootSmall_spec (n : GNat A) (k : Nat) (hk : 0 < k) :
    RootSpec n.toNat k (rootSmall n k) := by
  unfold rootSmall
  split
  · rename_i a
    have := Root.wordRoot_spec a.toNat k hk a.toNat_lt
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [toNat_ofNat, toNat_small, *]
  · exact rootFix_spec _ k hk _ (rootUp_spec _ k hk _)

/--
The Newton step: from the root `s'` of `⌊n / 2ᵏᵇ⌋`, its remainder `r'` and `s'ᵏ⁻¹` (in `t`), with
`m = ⌊n / 2⁽ᵏ⁻¹⁾ᵇ⌋` and `nh = ⌊m / 2ᵇ⌋`, `s' 2ᵇ + q` for the quotient `q` of `m - s'ᵏ 2ᵇ` by
`k s'ᵏ⁻¹`, capped at `2ᵇ - 1`: at or above the root of `n`.
-/
@[expose, specialize] public def rootNext (k b : Nat) (m nh : GNat A)
    (t : GNat A × GNat A × GNat A) : GNat A :=
  let num := sub m (shiftLeft (sub nh t.2.1) b)
  let d := mulW t.2.2 k.toUInt64
  let qmax := subW (shiftLeft (small 1) b) 1
  let q := if isZero d || k ≥ 2 ^ 64 then qmax else
    let q₀ := div num d
    if blt q₀ qmax then q₀ else qmax
  add (shiftLeft t.1 b) q

theorem rootNext_spec (n : Nat) (k b : Nat) (hk : 0 < k) (m nh : GNat A)
    (t : GNat A × GNat A × GNat A) (hm : m.toNat = n / 2 ^ ((k - 1) * b))
    (hnh : nh.toNat = n / 2 ^ (k * b)) (ht : RootSpec nh.toNat k t) :
    n < ((rootNext k b m nh t).toNat + 1) ^ k := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := ht
  rw [hnh] at h₁ h₂ h₃
  unfold rootNext
  simp only [toNat_add, toNat_shiftLeft]
  apply Root.lt_step n k b t.1.toNat _ hk h₂ h₁
  have hqmax : (subW (shiftLeft (small 1) b) 1 : GNat A).toNat = 2 ^ b - 1 := by
    simp [toNat_subW, toNat_shiftLeft, toNat_small]
  split
  · left; exact hqmax
  · rename_i hz
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hz
    obtain ⟨hz, hk64⟩ := hz
    have hd : (mulW t.2.2 k.toUInt64).toNat = t.1.toNat ^ (k - 1) * k := by
      rw [toNat_mulW, h₄, Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by lia)]
    rw [GNat.isZero_iff, hd] at hz
    split
    · right
      refine ⟨by lia, ?_⟩
      rw [toNat_div, hd, toNat_sub, toNat_shiftLeft, toNat_sub, hm, h₃, hnh,
        Nat.sub_sub_self h₁]
    · left; exact hqmax

/--
`(s, n - sᵏ, sᵏ⁻¹)` for the root `s` of `n`, for `k ≥ 1`: by `rootSmall` for words and roots
of at most 50 bits, else by one Newton step (`rootNext`) from the root of
`⌊n / 2ᵏᵇ⌋`, with `b` about half the bits of that root less those of `k`.
-/
@[expose, specialize] public def rootAux (k : Nat) (n : GNat A) : GNat A × GNat A × GNat A :=
  let L := log2 n
  let rb := L / k + 1
  if hb : L < 64 ∨ rb ≤ 50 ∨ rb ≤ k.log2 + 4 then rootSmall n k
  else
    let b := (rb - k.log2 - 2) / 2
    let m := shiftRight n ((k - 1) * b)
    let nh := shiftRight m b
    rootFix n k (rootNext k b m nh (rootAux k nh))
termination_by n.toNat
decreasing_by
  rw [toNat_shiftRight, toNat_shiftRight, Nat.div_div_eq_div_mul]
  have hL : L = n.toNat.log2 := log2_eq n
  have hn : 2 ^ 64 ≤ n.toNat := by
    rcases Nat.eq_zero_or_pos n.toNat with h0 | h0
    · exfalso; apply hb; left; rw [hL, h0]; decide
    refine Nat.le_of_not_lt fun h => hb (Or.inl ?_)
    rw [hL]; exact (Nat.log2_lt (by lia)).2 h
  apply Nat.div_lt_self (by lia)
  have : 1 ≤ b := by simp only [b]; lia
  have := Nat.pow_le_pow_right (n := 2) (by decide) this
  have := Nat.le_mul_of_pos_left (2 ^ b) (Nat.two_pow_pos ((k - 1) * b))
  lia

theorem rootAux_spec (k : Nat) (hk : 0 < k) (n : GNat A) : RootSpec n.toNat k (rootAux k n) := by
  induction n using rootAux.induct (C := C) k with
  | case1 n L rb hb =>
    rw [rootAux, dite_eq_left hb]
    exact rootSmall_spec n k hk
  | case2 n L rb hb b m nh ih =>
    rw [rootAux, dite_eq_right hb]
    show RootSpec _ k (rootFix n k (rootNext k b m nh (rootAux k nh)))
    have hkb : (k - 1) * b + b = k * b := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by lia⟩
      simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
    have hm : m.toNat = n.toNat / 2 ^ ((k - 1) * b) := by simp only [m, toNat_shiftRight]
    have hnh : nh.toNat = n.toNat / 2 ^ (k * b) := by
      simp only [nh, hm, toNat_shiftRight, Nat.div_div_eq_div_mul, ← Nat.pow_add, hkb]
    exact rootFix_spec n k hk _ (rootNext_spec n.toNat k b hk m nh _ hm hnh ih)

/--
`(s, n - sᵏ)` for the integer `k`-th root `s` of `n`, the one with `sᵏ ≤ n < (s + 1)ᵏ`, where
`sqrt` is a square root for `k = 2`; `(n, 0)` for `k ≤ 1`.
-/
@[expose, specialize] public def rootRemWith (sqrt : GNat A → GNat A) (n : GNat A) (k : Nat) :
    GNat A × GNat A :=
  if k ≤ 1 then (n, small 0)
  else if k = 2 then
    let s := sqrt n
    (s, sub n (sqr s))
  else
    let t := rootAux k n
    (t.1, t.2.1)

public theorem rootRemWith_spec (sqrt : GNat A → GNat A)
    (hsqrt : ∀ n, (sqrt n).toNat = _root_.Nat.sqrt n.toNat) (n : GNat A) {k : Nat} (hk : 0 < k) :
    (rootRemWith sqrt n k).1.toNat ^ k ≤ n.toNat ∧
      n.toNat < ((rootRemWith sqrt n k).1.toNat + 1) ^ k ∧
      (rootRemWith sqrt n k).2.toNat = n.toNat - (rootRemWith sqrt n k).1.toNat ^ k := by
  unfold rootRemWith
  split
  · rename_i h
    obtain rfl : k = 1 := by lia
    simp [toNat_small]
  split
  · rename_i h
    subst h
    simp only [toNat_sub, toNat_sqr, hsqrt, Nat.pow_two]
    exact ⟨Nat.sqrt_le _, Nat.lt_succ_sqrt _, by first | rfl | trivial⟩
  · obtain ⟨h₁, h₂, h₃, -⟩ := rootAux_spec k hk n
    exact ⟨h₁, h₂, h₃⟩

/-- `(s, n - sᵏ)` for the integer `k`-th root `s` of `n`; `(n, 0)` for `k ≤ 1`. -/
@[expose, specialize] public def rootRem (n : GNat A) (k : Nat) : GNat A × GNat A :=
  rootRemWith sqrtNewton n k

/-- The integer `k`-th root of `n`, the `s` with `sᵏ ≤ n < (s + 1)ᵏ`; `n` for `k ≤ 1`. -/
@[expose, specialize] public def root (n : GNat A) (k : Nat) : GNat A := (rootRem n k).1

public theorem rootRem_spec (n : GNat A) {k : Nat} (hk : 0 < k) :
    (rootRem n k).1.toNat ^ k ≤ n.toNat ∧ n.toNat < ((rootRem n k).1.toNat + 1) ^ k ∧
      (rootRem n k).2.toNat = n.toNat - (rootRem n k).1.toNat ^ k :=
  rootRemWith_spec _ toNat_sqrtNewton n hk

public theorem root_spec (n : GNat A) {k : Nat} (hk : 0 < k) :
    (root n k).toNat ^ k ≤ n.toNat ∧ n.toNat < ((root n k).toNat + 1) ^ k :=
  ⟨(rootRem_spec n hk).1, (rootRem_spec n hk).2.1⟩

/--
One Newton step at the top without the final check: `some c` for `c` the root of `n` or one
above it (`rootTop_spec`), when `n` takes a Newton step and the step's root `s'` of the top part
is at least `k 2ᵇ`, which bounds the step's error.
-/
@[expose, specialize] public def rootTop (k : Nat) (n : GNat A) : Option (GNat A) :=
  let L := log2 n
  let rb := L / k + 1
  if L < 64 ∨ rb ≤ 50 ∨ rb ≤ k.log2 + 4 ∨ 2 ^ 64 ≤ k then none
  else
    let b := (rb - k.log2 - 2) / 2
    let m := shiftRight n ((k - 1) * b)
    let nh := shiftRight m b
    let t := rootAux k nh
    if blt t.1 (shiftLeft (ofNat k) b) then none
    else some (rootNext k b m nh t)

theorem rootNext_eq (n k b : Nat) (hk : 0 < k) (hk64 : k < 2 ^ 64) (m nh : GNat A)
    (t : GNat A × GNat A × GNat A) (hm : m.toNat = n / 2 ^ ((k - 1) * b))
    (hnh : nh.toNat = n / 2 ^ (k * b)) (ht : RootSpec nh.toNat k t) (hs : 0 < t.1.toNat) :
    ∃ q, (rootNext k b m nh t).toNat = t.1.toNat * 2 ^ b + q ∧ q ≤ 2 ^ b - 1 ∧
      q ≤ (n / 2 ^ ((k - 1) * b) - t.1.toNat ^ k * 2 ^ b) / (t.1.toNat ^ (k - 1) * k) := by
  obtain ⟨h₁, -, h₃, h₄⟩ := ht
  rw [hnh] at h₁ h₃
  unfold rootNext
  have hqmax : (subW (shiftLeft (small 1) b) 1 : GNat A).toNat = 2 ^ b - 1 := by
    simp [toNat_subW, toNat_shiftLeft, toNat_small]
  have hd : (mulW t.2.2 k.toUInt64).toNat = t.1.toNat ^ (k - 1) * k := by
    rw [toNat_mulW, h₄, Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by lia)]
  have hdpos : 0 < t.1.toNat ^ (k - 1) * k := Nat.mul_pos (Nat.pow_pos hs) hk
  have hz : (isZero (mulW t.2.2 k.toUInt64) || decide (k ≥ 2 ^ 64)) = false := by
    have : isZero (mulW t.2.2 k.toUInt64) = false := by
      rw [Bool.eq_false_iff, ne_eq, GNat.isZero_iff, hd]; lia
    rw [this]; simp only [Bool.false_or, decide_eq_false_iff_not]; lia
  have hnum : (div (sub m (shiftLeft (sub nh t.2.1) b)) (mulW t.2.2 k.toUInt64)).toNat =
      (n / 2 ^ ((k - 1) * b) - t.1.toNat ^ k * 2 ^ b) / (t.1.toNat ^ (k - 1) * k) := by
    rw [toNat_div, hd, toNat_sub, toNat_shiftLeft, toNat_sub, hm, h₃, hnh, Nat.sub_sub_self h₁]
  simp only [hz, Bool.false_eq_true, ite_false, toNat_add, toNat_shiftLeft]
  split
  · rename_i hlt
    rw [blt_iff, hqmax, hnum] at hlt
    exact ⟨_, rfl, by rw [hnum]; lia, by rw [hnum]; exact Nat.le_refl _⟩
  · rename_i hlt
    rw [blt_iff, hqmax, hnum] at hlt
    exact ⟨_, rfl, by rw [hqmax]; exact Nat.le_refl _, by rw [hqmax]; lia⟩

theorem rootTop_spec (k : Nat) (hk : 0 < k) (n c : GNat A) (h : rootTop k n = some c) :
    n.toNat < (c.toNat + 1) ^ k ∧ (c.toNat - 1) ^ k ≤ n.toNat := by
  unfold rootTop at h
  dsimp only at h
  split at h
  · contradiction
  rename_i hb
  split at h
  · contradiction
  rename_i hs
  obtain rfl := Option.some.inj h
  simp only [not_or, Nat.not_le, Nat.not_lt] at hb
  generalize hbdef : ((n.log2 / k + 1 - k.log2 - 2) / 2) = b at hs ⊢
  have hkb : (k - 1) * b + b = k * b := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by lia⟩
    simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
  have hm : (shiftRight n ((k - 1) * b)).toNat = n.toNat / 2 ^ ((k - 1) * b) := by
    simp only [toNat_shiftRight]
  have hnh : (shiftRight (shiftRight n ((k - 1) * b)) b).toNat = n.toNat / 2 ^ (k * b) := by
    simp only [toNat_shiftRight, Nat.div_div_eq_div_mul, ← Nat.pow_add, hkb]
  have ht := rootAux_spec k hk (shiftRight (shiftRight n ((k - 1) * b)) b)
  rw [blt_iff, Nat.not_lt, toNat_shiftLeft, toNat_ofNat] at hs
  have hs0 : 0 < (rootAux k (shiftRight (shiftRight n ((k - 1) * b)) b)).1.toNat :=
    Nat.lt_of_lt_of_le (Nat.mul_pos hk (Nat.two_pow_pos b)) hs
  refine ⟨rootNext_spec n.toNat k b hk _ _ _ hm hnh ht, ?_⟩
  obtain ⟨q, hq, hq2, hq3⟩ := rootNext_eq n.toNat k b hk hb.2.2.2 _ _ _ hm hnh ht hs0
  rw [hq]
  obtain ⟨h₁, -⟩ := ht
  rw [hnh] at h₁
  exact Root.le_step n.toNat k b _ q hk h₁ hs hq2 hq3

/--
The root of `n` and whether it is exact, `sᵏ = n`, like GMP's `mpz_root`: for `n` of more than
`3 k` limbs (and `3 ≤ k < 2³²`), from one Newton step without the final check on `n 2⁶⁴ᵏ`, whose
root has an extra low limb; that step is the root or one above it, so an extra limb of 2 or more
gives the root and shows it is not exact. Otherwise, and for an extra limb of 0 or 1, by
`rootRemWith`.
-/
@[expose, specialize] public def rootExactWith (sqrt : GNat A → GNat A) (n : GNat A) (k : Nat) :
    GNat A × Bool :=
  if 3 ≤ k ∧ k < 2 ^ 32 ∧ 192 * k ≤ log2 n then
    match rootTop k (shiftLeft n (64 * k)) with
    | some c =>
      if blt (small 1) (land c (small 0xFFFFFFFFFFFFFFFF)) then (shiftRight c 64, false)
      else
        let p := rootRemWith sqrt n k
        (p.1, isZero p.2)
    | none =>
      let p := rootRemWith sqrt n k
      (p.1, isZero p.2)
  else
    let p := rootRemWith sqrt n k
    (p.1, isZero p.2)

theorem rootExact_shortcut (n k c : Nat) (hk : 0 < k) (hc : n * 2 ^ (64 * k) < (c + 1) ^ k)
    (hc' : (c - 1) ^ k ≤ n * 2 ^ (64 * k)) (hr : 1 < c % 2 ^ 64) :
    (c / 2 ^ 64) ^ k ≤ n ∧ n < (c / 2 ^ 64 + 1) ^ k ∧ (c / 2 ^ 64) ^ k ≠ n := by
  have hd := Nat.div_add_mod c (2 ^ 64)
  have hm := Nat.mod_lt c (Nat.two_pow_pos 64)
  have hP : 0 < (2 ^ 64) ^ k := Nat.pow_pos (Nat.two_pow_pos 64)
  have e : 2 ^ (64 * k) = (2 ^ 64) ^ k := Nat.pow_mul 2 64 k
  rw [e] at hc hc'
  refine ⟨?_, ?_, ?_⟩
  · have : (c / 2 ^ 64 * 2 ^ 64) ^ k ≤ n * (2 ^ 64) ^ k :=
      Nat.le_trans (Nat.pow_le_pow_left (by lia) k) hc'
    rw [Nat.mul_pow] at this
    exact Nat.le_of_mul_le_mul_right this hP
  · have : n * (2 ^ 64) ^ k < ((c / 2 ^ 64 + 1) * 2 ^ 64) ^ k :=
      Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_left (by rw [Nat.add_mul, Nat.one_mul]; lia) k)
    rw [Nat.mul_pow] at this
    exact Nat.lt_of_mul_lt_mul_right this
  · intro h
    rw [← h, ← Nat.mul_pow] at hc'
    have := (Nat.pow_le_pow_iff_left (by lia)).1 hc'
    lia

public theorem rootExactWith_spec (sqrt : GNat A → GNat A)
    (hsqrt : ∀ n, (sqrt n).toNat = _root_.Nat.sqrt n.toNat) (n : GNat A) {k : Nat} (hk : 0 < k) :
    (rootExactWith sqrt n k).1.toNat ^ k ≤ n.toNat ∧
      n.toNat < ((rootExactWith sqrt n k).1.toNat + 1) ^ k ∧
      ((rootExactWith sqrt n k).2 = true ↔ (rootExactWith sqrt n k).1.toNat ^ k = n.toNat) := by
  have hfull : ∀ p : GNat A × Bool,
      p = ((rootRemWith sqrt n k).1, isZero (rootRemWith sqrt n k).2) →
      p.1.toNat ^ k ≤ n.toNat ∧ n.toNat < (p.1.toNat + 1) ^ k ∧
        (p.2 = true ↔ p.1.toNat ^ k = n.toNat) := by
    rintro p rfl
    obtain ⟨h₁, h₂, h₃⟩ := rootRemWith_spec sqrt hsqrt n hk
    refine ⟨h₁, h₂, ?_⟩
    simp only [GNat.isZero_iff, h₃]
    lia
  unfold rootExactWith
  split
  · split
    · rename_i c hc
      split
      · rename_i hr
        obtain ⟨h₁, h₂⟩ := rootTop_spec k hk _ c hc
        rw [toNat_shiftLeft, Nat.mul_comm 64 k] at h₁ h₂
        rw [Nat.mul_comm k 64] at h₁ h₂
        rw [blt_iff, toNat_land, toNat_small, toNat_small] at hr
        simp only [UInt64.reduceToNat] at hr
        rw [show (18446744073709551615 : Nat) = 2 ^ 64 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod]
          at hr
        obtain ⟨e₁, e₂, e₃⟩ := rootExact_shortcut n.toNat k c.toNat hk h₁ h₂ hr
        simp only [toNat_shiftRight]
        exact ⟨e₁, e₂, by simp only [Bool.false_eq_true, false_iff]; exact e₃⟩
      · exact hfull _ rfl
    · exact hfull _ rfl
  · exact hfull _ rfl


/-! ### Perfect powers -/

/-- The low word of `n`, `n mod 2⁶⁴`. -/
@[expose, specialize] public def lowWord (n : GNat A) : UInt64 :=
  match land n (small 0xFFFFFFFFFFFFFFFF) with
  | small w => w
  | large _ _ => 0

theorem toNat_lowWord (n : GNat A) : (lowWord n).toNat = n.toNat % 2 ^ 64 := by
  have hx : (land n (small 0xFFFFFFFFFFFFFFFF) : GNat A).toNat = n.toNat % 2 ^ 64 := by
    rw [toNat_land, toNat_small]
    simp only [UInt64.reduceToNat]
    rw [show (18446744073709551615 : Nat) = 2 ^ 64 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  unfold lowWord
  split
  · rename_i w hw
    rw [hw, toNat_small] at hx; exact hx
  · rename_i a h hw
    rw [hw] at hx
    have := h.2
    have := Nat.mod_lt n.toNat (Nat.two_pow_pos 64)
    simp only [toNat] at hx
    lia

/-- Two roots of `n` are equal. -/
theorem root_unique {a b n k : Nat} (hk : 0 < k) (ha : a ^ k ≤ n) (ha' : n < (a + 1) ^ k)
    (hb : b ^ k ≤ n) (hb' : n < (b + 1) ^ k) : a = b := by
  have h1 : a < b + 1 := (Nat.pow_lt_pow_iff_left (by lia)).1 (Nat.lt_of_le_of_lt ha hb')
  have h2 : b < a + 1 := (Nat.pow_lt_pow_iff_left (by lia)).1 (Nat.lt_of_le_of_lt hb ha')
  lia

/-- `x mod 2ᴷ`. -/
@[expose, specialize] public def lowBits (x : GNat A) (K : Nat) : GNat A :=
  land x (subW (shiftLeft (small 1) K) 1)

theorem toNat_lowBits (x : GNat A) (K : Nat) : (lowBits x K).toNat = x.toNat % 2 ^ K := by
  rw [lowBits, toNat_land, toNat_subW, toNat_shiftLeft, toNat_small]
  simp only [UInt64.toNat_one, Nat.one_mul]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

/-- `xᵉ mod 2ᴷ`, by repeated squaring mod `2ᴷ`. -/
@[expose, specialize] public def powLow (x : GNat A) (e K : Nat) : GNat A :=
  if e = 0 then lowBits (small 1) K
  else
    let h := powLow (lowBits (sqr x) K) (e / 2) K
    if e % 2 = 0 then h else lowBits (mul x h) K
termination_by e
decreasing_by lia

theorem toNat_powLow (x : GNat A) (e K : Nat) : (powLow x e K).toNat = x.toNat ^ e % 2 ^ K := by
  induction e using Nat.strongRecOn generalizing x with
  | ind e ih =>
    rw [powLow]
    split
    · rename_i h; subst h; rw [toNat_lowBits, toNat_small]; simp
    · rename_i h0
      have hh := ih (e / 2) (by lia) (lowBits (sqr x) K)
      rw [toNat_lowBits, toNat_sqr, ← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul] at hh
      have he := Nat.div_add_mod e 2
      split
      · rename_i h; rw [hh]; congr 2; lia
      · rename_i h
        dsimp only
        rw [toNat_lowBits, toNat_mul, hh, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_succ']
        congr 2; lia

/-- The inverse of odd `p` mod `2ᴷ` from `z`, its inverse mod `2ᵏ`, doubling `k` (not proved). -/
@[expose, specialize] public def invLift (p z : GNat A) (k K : Nat) : GNat A :=
  if h : K ≤ k ∨ k = 0 then lowBits z K
  else
    let k₂ := min (2 * k) K
    let pz := lowBits (mul p z) k₂
    invLift p (lowBits (mul z (sub (addW (shiftLeft (small 1) k₂) 2) pz)) k₂) k₂ K
termination_by K - k

/--
An inverse `p`-th root `y` of odd `a` mod `2ᴷ`, `a yᵖ ≡ 1`, from one mod `2ᵏ`, doubling `k` by
Newton's step `y + y (1 - a yᵖ) / p`, with `ip` the inverse of `p` (not proved).
-/
@[expose, specialize] public def invRootLift (a : GNat A) (p : Nat) (ip y : GNat A) (k K : Nat) :
    GNat A :=
  if h : K ≤ k ∨ k = 0 then lowBits y K
  else
    let k₂ := min (2 * k) K
    let t := lowBits (mul (lowBits a k₂) (powLow y p k₂)) k₂
    let u := lowBits (sub (addW (shiftLeft (small 1) k₂) 1) t) k₂
    let y₂ := lowBits (add y (mul (lowBits (mul y u) k₂) ip)) k₂
    invRootLift a p ip y₂ k₂ K
termination_by K - k

/--
The `p`-th root of odd `a` mod `2ᵐ` in the 2-adic numbers, for odd `p`: `a y^(p-1)` for the
inverse root `y` lifted from the word root `Root.root2adic`. Only checked, not proved.
-/
@[expose, specialize] public def root2adicN (a : GNat A) (p m : Nat) : GNat A :=
  let r₀ := Root.root2adic (lowWord a) p.toUInt64
  let ip := invLift (small p.toUInt64) (small (Root.invW p.toUInt64)) 64 m
  let am := lowBits a m
  let y := invRootLift am p ip (small (Root.invW r₀)) 64 m
  lowBits (mul am (powLow y (p - 1) m)) m

/-- `n < 2 ^ (p (⌊log₂ n⌋ / p + 1))`: a `p`-th root of `n` has at most `⌊log₂ n⌋ / p + 1` bits. -/
theorem lt_pow_bits (n p : Nat) (hp : 0 < p) : n < 2 ^ (p * (n.log2 / p + 1)) := by
  refine Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) ?_)
  have := Nat.div_add_mod n.log2 p
  have := Nat.mod_lt n.log2 hp
  rw [Nat.mul_add, Nat.mul_one]
  lia

/--
Whether `n` is a `p`-th power, for `p ≥ 1`. For odd `n` and odd `p ≥ 3`, a root of `n` can only be
the `p`-th root `r` of `n mod 2ᵐ` in the 2-adic numbers, for `m` the bits a root can have: on a
word by `Root.root2adic`, else `root2adicN`; `r` is checked, then compared with `n` mod `2ᵐ⁺⁶⁴`
(or by its size, on a word), which rules out almost every `n`, and one power decides. Otherwise
the root and whether it is exact (`rootExactWith`).
-/
@[expose, specialize] public def isPowWith (sqrt : GNat A → GNat A) (n : GNat A) (p : Nat) : Bool :=
  let L := log2 n
  let a0 := lowWord n
  if 3 ≤ p ∧ p % 2 = 1 ∧ a0 % 2 = 1 ∧ p < 2 ^ 64 then
    if L < 64 * p then
      let r := Root.root2adic a0 p.toUInt64
      if Root.powW r p = a0 then
        let lr := r.toNat.log2
        if p * lr ≤ L ∧ L < p * (lr + 1) then decide (pow (small r) p = n) else false
      else (rootExactWith sqrt n p).2
    else
      let m := L / p + 1
      let r := lowBits (root2adicN n p m) m
      let t := powLow r p (m + 64)
      if lowBits t m = lowBits n m then
        if t = lowBits n (m + 64) then decide (pow r p = n) else false
      else (rootExactWith sqrt n p).2
  else (rootExactWith sqrt n p).2

public theorem isPowWith_spec (sqrt : GNat A → GNat A)
    (hsqrt : ∀ n, (sqrt n).toNat = _root_.Nat.sqrt n.toNat) (n : GNat A) {p : Nat} (hp : 0 < p) :
    isPowWith sqrt n p = true ↔ ∃ a, a ^ p = n.toNat := by
  have hfull : (rootExactWith sqrt n p).2 = true ↔ ∃ a, a ^ p = n.toNat := by
    obtain ⟨h₁, h₂, h₃⟩ := rootExactWith_spec sqrt hsqrt n hp
    rw [h₃]
    constructor
    · intro h; exact ⟨_, h⟩
    · rintro ⟨a, ha⟩
      have := root_unique hp h₁ h₂ (Nat.le_of_eq ha)
        (by rw [← ha]; exact Nat.pow_lt_pow_left (Nat.lt_succ_self a) (by lia))
      rw [this, ha]
  unfold isPowWith
  dsimp only
  split
  · rename_i hc
    obtain ⟨h3, hp2, ha0, hp64⟩ := hc
    replace ha0 : n.toNat % 2 = 1 := by
      have := congrArg UInt64.toNat ha0
      rw [UInt64.toNat_mod, toNat_lowWord] at this
      have h := Nat.mod_mod_of_dvd n.toNat (show 2 ∣ 2 ^ 64 by decide)
      simp only [UInt64.reduceToNat] at this
      lia
    split
    · rename_i hL
      split
      · rename_i hr
        have hr' : (Root.root2adic (lowWord n) p.toUInt64).toNat ^ p % 2 ^ 64 =
            n.toNat % 2 ^ 64 := by
          rw [← Root.toNat_powW, hr, toNat_lowWord]
        have key : ∀ a, a ^ p = n.toNat → a = (Root.root2adic (lowWord n) p.toUInt64).toNat :=
          fun a ha => Root.two_adic_root n.toNat p 64 _ a hp2 ha0 (by decide)
            (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide)
              (by rw [← log2_eq]; lia))) (UInt64.toNat_lt _) hr' ha
        split
        · rename_i hlog
          rw [decide_eq_true_iff, ← toNat_inj, toNat_pow, toNat_small]
          constructor
          · intro h; exact ⟨_, h⟩
          · rintro ⟨a, ha⟩; rw [← key a ha]; exact ha
        · rename_i hlog
          simp only [Bool.false_eq_true, false_iff]
          rintro ⟨a, ha⟩
          apply hlog
          have hk := key a ha
          subst hk
          have hr0 : (Root.root2adic (lowWord n) p.toUInt64).toNat ≠ 0 := by
            intro h0; rw [h0, Nat.zero_pow hp] at ha; rw [← ha] at ha0; simp at ha0
          generalize (Root.root2adic (lowWord n) p.toUInt64).toNat = R at hr0 ha
          rw [log2_eq, ← ha]
          have h1 := Nat.log2_self_le hr0
          have h2 := Nat.lt_log2_self (n := R)
          constructor
          · rw [Nat.le_log2 (by rw [ha]; lia), Nat.pow_mul']
            exact Nat.pow_le_pow_left h1 p
          · rw [Nat.log2_lt (by rw [ha]; lia), Nat.pow_mul']
            exact Nat.pow_lt_pow_left h2 (by lia)
      · exact hfull
    · rename_i hL
      generalize hR : lowBits (root2adicN n p (log2 n / p + 1)) (log2 n / p + 1) = r
      have hrlt : r.toNat < 2 ^ (log2 n / p + 1) := by
        rw [← hR, toNat_lowBits]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      split
      · rename_i hr
        have hr' : r.toNat ^ p % 2 ^ (log2 n / p + 1) = n.toNat % 2 ^ (log2 n / p + 1) := by
          have := congrArg GNat.toNat hr
          rwa [toNat_lowBits, toNat_lowBits, toNat_powLow,
            Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by lia))] at this
        have key : ∀ a, a ^ p = n.toNat → a = r.toNat := fun a ha =>
          Root.two_adic_root n.toNat p _ _ a hp2 ha0 (by lia)
            (by rw [log2_eq]; exact lt_pow_bits _ _ hp) hrlt hr' ha
        split
        · rw [decide_eq_true_iff, ← toNat_inj, toNat_pow]
          constructor
          · intro h; exact ⟨_, h⟩
          · rintro ⟨a, ha⟩; rw [← key a ha]; exact ha
        · rename_i hne
          simp only [Bool.false_eq_true, false_iff]
          rintro ⟨a, ha⟩
          apply hne
          rw [← toNat_inj, toNat_powLow, toNat_lowBits, ← key a ha, ha]
      · exact hfull
  · exact hfull

/-- The exponent `ctz n` of `2` in `n ≠ 0`: `2ᵉ ∣ n` and `2ᵉ⁺¹ ∤ n`. -/
theorem ctz_dvd (n : GNat A) (hn : n.toNat ≠ 0) :
    2 ^ n.ctz ∣ n.toNat ∧ ¬ 2 ^ (n.ctz + 1) ∣ n.toNat := by
  obtain ⟨h₁, h₂⟩ := ctz_spec n hn
  constructor
  · apply Nat.dvd_of_mod_eq_zero
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < n.ctz
    · rw [h₂ i hi]; simp
    · simp [hi]
  · intro h
    have := Nat.mod_eq_zero_of_dvd h
    have h3 := Nat.testBit_mod_two_pow n.toNat (n.ctz + 1) n.ctz
    rw [this, Nat.zero_testBit, h₁] at h3
    simp at h3

/-- One level of `remPow` on the way out: `n = d * (d²)ᵛ * m`, with one more `d` if `d ∣ m`. -/
@[expose, inline] public def remPowUp (d : GNat A) (r : Nat × GNat A) : Nat × GNat A :=
  if isZero (mod r.2 d) then (2 * r.1 + 2, div r.2 d) else (2 * r.1 + 1, r.2)

/--
`(v, m)` with `n = dᵛ * m` and `d ∤ m`, for `d ≥ 2` and `n ≠ 0`: divides by `d`, then by `d²`, `d⁴`,
… and puts back at most one `d` per level on the way out, so the cost grows with `log v`, not `v`.
-/
@[expose, specialize] public def remPow (n d : GNat A) : Nat × GNat A :=
  if _h : blt (small 1) d = true ∧ isZero n = false ∧ isZero (mod n d) = true then
    remPowUp d (remPow (div n d) (mul d d))
  else (0, n)
termination_by n.toNat
decreasing_by
  have h1 := (blt_iff _ _).1 _h.1
  have h2 : n.toNat ≠ 0 := fun h0 => by
    have := (isZero_iff n).2 h0; rw [_h.2.1] at this; contradiction
  rw [toNat_small] at h1
  rw [toNat_div]; exact Nat.div_lt_self (by lia) (by simp at h1; lia)

theorem remPow_spec (n d : GNat A) (hd : 2 ≤ d.toNat) :
    n.toNat = d.toNat ^ (remPow n d).1 * (remPow n d).2.toNat ∧
      (n.toNat ≠ 0 → ¬ d.toNat ∣ (remPow n d).2.toNat) := by
  induction n, d using remPow.induct (C := C) with
  | case1 n d h ih =>
    rw [remPow, dite_eq_left h]
    have hz := (isZero_iff _).1 h.2.2
    rw [toNat_mod] at hz
    have hd2 : 2 ≤ (mul d d).toNat := by rw [toNat_mul]; exact Nat.le_trans hd (Nat.le_mul_self _)
    obtain ⟨ih₁, ih₂⟩ := ih hd2
    have hn : n.toNat ≠ 0 := fun h0 => by
      have := (isZero_iff n).2 h0; rw [h.2.1] at this; contradiction
    have hdn : n.toNat = d.toNat * (div n d).toNat := by
      rw [toNat_div]; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hz)).symm
    have hne : (div n d).toNat ≠ 0 := by intro h0; rw [h0] at hdn; lia
    have ih₂ := ih₂ hne
    rw [toNat_mul] at ih₁ ih₂
    unfold remPowUp
    generalize remPow (div n d) (mul d d) = r at ih₁ ih₂
    by_cases hm : isZero (mod r.2 d) = true
    · simp only [hm, ite_true]
      have hz' := (isZero_iff _).1 hm
      rw [toNat_mod] at hz'
      obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hz'
      have hc' : (div r.2 d).toNat = c := by
        rw [toNat_div, hc, Nat.mul_div_cancel_left _ (by lia)]
      rw [hc']
      refine ⟨?_, fun _ hdc => ih₂ ?_⟩
      · rw [hdn, ih₁, hc, show 2 * r.1 + 2 = 2 * r.1 + 1 + 1 by lia, Nat.pow_succ, Nat.pow_succ,
          Nat.pow_mul, Nat.pow_two]
        ac_rfl
      · rw [hc]; exact Nat.mul_dvd_mul (Nat.dvd_refl _) hdc
    · simp only [hm, Bool.false_eq_true, ite_false]
      refine ⟨?_, fun _ hdc => hm ?_⟩
      · rw [hdn, ih₁, ← Nat.pow_two, ← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_succ']
      · rw [isZero_iff, toNat_mod]; exact Nat.mod_eq_zero_of_dvd hdc
  | case2 n d h =>
    rw [remPow, dite_eq_right h]
    refine ⟨by simp, fun hn hdn => h ⟨?_, ?_, ?_⟩⟩
    · rw [blt_iff, toNat_small]; simp; lia
    · cases hz : isZero n
      · rfl
      · exact absurd ((isZero_iff n).1 hz) hn
    · rw [isZero_iff, toNat_mod]; exact Nat.mod_eq_zero_of_dvd hdn

/-- The exponent of `q ≥ 2` in `n ≠ 0`. -/
@[expose, specialize] public def valuation (n : GNat A) (q : UInt64) : Nat :=
  (remPow n (small q)).1

theorem valuation_spec (n : GNat A) (q : UInt64) (hq : 2 ≤ q.toNat) (hn : n.toNat ≠ 0) :
    q.toNat ^ valuation n q ∣ n.toNat ∧ ¬ q.toNat ^ (valuation n q + 1) ∣ n.toNat := by
  obtain ⟨h₁, h₂⟩ := remPow_spec n (small q) (by rw [toNat_small]; exact hq)
  have h₂ := h₂ hn
  rw [toNat_small] at h₁ h₂
  unfold valuation
  generalize remPow n (small q) = r at h₁ h₂
  refine ⟨⟨_, h₁⟩, fun h => h₂ ?_⟩
  rw [h₁, Nat.pow_succ] at h
  exact (Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by lia))).1 h

/-- The exponents in `n` of the odd primes below `64`. -/
@[expose, specialize] public def smallValuations (n : GNat A) : List Nat :=
  ((List.range' 3 61).filter Prime.trialPrime).map fun q => valuation n q.toUInt64

theorem dvd_smallValuations (n : GNat A) (a p : Nat) (ha : a ^ p = n.toNat) (hn : n.toNat ≠ 0) :
    ∀ v ∈ smallValuations n, v % p = 0 := by
  intro v hv
  simp only [smallValuations, List.mem_map, List.mem_filter, List.mem_range'_1] at hv
  obtain ⟨q, ⟨⟨hq1, hq2⟩, hqp⟩, rfl⟩ := hv
  have hqt : (q.toUInt64).toNat = q := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by lia)]
  have := valuation_spec n q.toUInt64 (by rw [hqt]; lia) hn
  rw [hqt] at this
  rcases Nat.eq_zero_or_pos p with hp0 | hp0
  · subst hp0
    rw [Nat.pow_zero] at ha
    rw [← ha] at this
    have h1 := Nat.le_of_dvd (by lia) this.1
    have h2 : 1 ≤ q ^ valuation n q.toUInt64 := Nat.pow_pos (by lia)
    have h3 : q ^ valuation n q.toUInt64 = 1 := by lia
    rw [Nat.mod_zero]
    exact (Nat.pow_eq_one.1 h3).resolve_left (by lia)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [Nat.zero_pow hp0] at ha; lia
  exact Nat.mod_eq_zero_of_dvd
    (Root.dvd_valuation q a p _ _ ((Prime.trialPrime_iff q).1 hqp) ha0 ha this.1 this.2)

theorem six_mul_le_log2 (o : GNat A) (b p : Nat) (hp : 0 < p) (hb : b ^ p = o.toNat)
    (ho : 2 ≤ o.toNat) (hodd : o.toNat % 2 = 1) (hvs : ∀ v ∈ smallValuations o, v = 0) :
    6 * p ≤ o.toNat.log2 := by
  have hb2 : 2 ≤ b := by
    refine Nat.le_of_not_lt fun h => ?_
    rcases (show b = 0 ∨ b = 1 by lia) with h0 | h0 <;>
      simp [h0, Nat.zero_pow hp] at hb <;> lia
  have hb64 : 64 ≤ b := by
    refine Nat.le_of_not_lt fun hlt => ?_
    obtain ⟨q, hq, hqb⟩ := Root.exists_prime_dvd b hb2
    have hq2 : 2 ≤ q := hq.1
    have hqle := Nat.le_of_dvd (by lia) hqb
    have hqo : q ∣ o.toNat := Nat.dvd_trans hqb ⟨b ^ (p - 1), by
      rw [← hb, ← Nat.pow_succ']; congr 1; lia⟩
    have hq3 : 3 ≤ q := by
      refine Nat.le_of_not_lt fun h => ?_
      have : q = 2 := by lia
      subst this
      have := Nat.mod_eq_zero_of_dvd hqo; lia
    have hqt : (q.toUInt64).toNat = q := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by lia)]
    have hmem : valuation o q.toUInt64 ∈ smallValuations o := by
      simp only [smallValuations, List.mem_map, List.mem_filter, List.mem_range'_1]
      exact ⟨q, ⟨⟨hq3, by lia⟩, (Prime.trialPrime_iff q).2 hq⟩, rfl⟩
    have h0 := hvs _ hmem
    have := (valuation_spec o q.toUInt64 (by rw [hqt]; lia) (by lia)).2
    rw [h0, hqt, Nat.zero_add, Nat.pow_one] at this
    exact this hqo
  rw [Nat.le_log2 (by lia), ← hb, Nat.pow_mul]
  exact Nat.pow_le_pow_left hb64 p

/--
Whether `n ≥ 2` is a perfect power `aᵇ` with `b ≥ 2`, and `b` odd if `oddOnly`: whether it is a
`p`-th power for a prime `p` at most `log₂ n` that divides the exponent `e` of `2` in `n`, that is,
whether `n / 2ᵉ` is (`isPowWith`), like GMP's `mpz_perfect_power_p`. As there, `p` must also
divide the exponents of the small primes in `n`, which rules most numbers out at once.
-/
@[expose, specialize] public def isPerfectPowerWith (sqrt : GNat A → GNat A) (n : GNat A)
    (oddOnly : Bool) : Bool :=
  let e := ctz n
  let o := shiftRight n e
  let g := (smallValuations o).foldl Nat.gcd e
  let top := if g == 0 then log2 o / 6 else g
  (List.range' 2 (top - 1)).any fun p =>
    g % p == 0 && (!oddOnly || p % 2 == 1) && Prime.trialPrime p && isPowWith sqrt o p

theorem dvd_foldl_gcd (p e : Nat) (vs : List Nat) :
    p ∣ vs.foldl Nat.gcd e ↔ p ∣ e ∧ ∀ v ∈ vs, p ∣ v := by
  induction vs generalizing e with
  | nil => simp
  | cons v vs ih =>
    rw [List.foldl_cons, ih, Nat.dvd_gcd_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

public theorem isPerfectPowerWith_spec (sqrt : GNat A → GNat A)
    (hsqrt : ∀ n, (sqrt n).toNat = _root_.Nat.sqrt n.toNat) (n : GNat A) (oddOnly : Bool)
    (hn : 2 ≤ n.toNat) :
    isPerfectPowerWith sqrt n oddOnly = true ↔
      ∃ a b, 2 ≤ b ∧ (oddOnly = true → b % 2 = 1) ∧ a ^ b = n.toNat := by
  unfold isPerfectPowerWith
  simp only [List.any_eq_true, List.mem_range'_1, Bool.and_eq_true, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true']
  obtain ⟨hc₁, hc₂⟩ := ctz_dvd n (by lia)
  have hodd_part : ∀ p, 0 < p → n.ctz % p = 0 →
      (isPowWith sqrt (shiftRight n n.ctz) p = true ↔ ∃ a, a ^ p = n.toNat) := fun p hp he => by
    rw [isPowWith_spec sqrt hsqrt _ hp, toNat_shiftRight,
      ← Root.pow_iff_odd_part n.toNat p n.ctz hp (by lia) hc₁ hc₂ (Nat.dvd_of_mod_eq_zero he)]
  generalize hg : (smallValuations (shiftRight n n.ctz)).foldl Nat.gcd n.ctz = g
  have hgp : ∀ p, g % p = 0 ↔
      p ∣ n.ctz ∧ ∀ v ∈ smallValuations (shiftRight n n.ctz), p ∣ v := fun p => by
    rw [← hg, ← dvd_foldl_gcd, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨p, ⟨hp1, -⟩, ⟨⟨hg0, hodd⟩, -⟩, hpow⟩
    have he := Nat.mod_eq_zero_of_dvd ((hgp p).1 hg0).1
    obtain ⟨a, ha⟩ := (hodd_part p (by lia) he).1 hpow
    refine ⟨a, p, hp1, fun h => ?_, ha⟩
    rcases hodd with h' | h'
    · rw [h] at h'; contradiction
    · exact h'
  · rintro ⟨a, b, hb, hodd, hab⟩
    obtain ⟨p, hp, hpb⟩ := Root.exists_prime_dvd b hb
    have hp2 : 2 ≤ p := hp.1
    obtain ⟨c, rfl⟩ := hpb
    have ha' : (a ^ c) ^ p = n.toNat := by rw [← Nat.pow_mul, Nat.mul_comm, hab]
    have hac : a ^ c ≠ 0 := by
      intro h0; rw [h0, Nat.zero_pow (by lia)] at ha'; lia
    have hpe := Root.dvd_two_adic _ p _ _ hac ha' hc₁ hc₂
    obtain ⟨b, hb⟩ :=
      (Root.pow_iff_odd_part n.toNat p n.ctz (by lia) (by lia) hc₁ hc₂ hpe).1 ⟨_, ha'⟩
    have hne : (shiftRight n n.ctz).toNat ≠ 0 := by
      rw [toNat_shiftRight]; intro h0
      obtain ⟨c, hc⟩ := hc₁
      rw [hc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)] at h0
      rw [h0] at hc; lia
    have hb' : b ^ p = (shiftRight n n.ctz).toNat := by rw [toNat_shiftRight]; exact hb
    have hvs := dvd_smallValuations _ b p hb' hne
    have hgd : g % p = 0 :=
      (hgp p).2 ⟨hpe, fun v hv => Nat.dvd_of_mod_eq_zero (hvs v hv)⟩
    have htop : p ≤ (if g = 0 then log2 (shiftRight n n.ctz) / 6 else g) := by
      split
      · next h0 =>
        have hz := (hgp 0).1 (by rw [h0])
        have he0 : n.ctz = 0 := Nat.eq_zero_of_zero_dvd hz.1
        have hodd : (shiftRight n n.ctz).toNat % 2 = 1 := by
          rw [toNat_shiftRight]
          refine (Nat.mod_two_eq_zero_or_one _).resolve_left fun h0 => hc₂ ?_
          obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h0
          exact ⟨c, by rw [Nat.pow_succ, Nat.mul_assoc, ← hc, Nat.mul_div_cancel' hc₁]⟩
        have hge : 2 ≤ (shiftRight n n.ctz).toNat := by
          rw [toNat_shiftRight, he0, Nat.pow_zero, Nat.div_one]; exact hn
        have := six_mul_le_log2 _ b p (by lia) hb' hge hodd
          (fun v hv => Nat.eq_zero_of_zero_dvd (hz.2 v hv))
        rw [log2_eq]; lia
      · next h0 => exact Nat.le_of_dvd (by lia) (Nat.dvd_of_mod_eq_zero hgd)
    refine ⟨p, ⟨hp2, by lia⟩, ⟨⟨hgd, ?_⟩, (Prime.trialPrime_iff p).2 hp⟩, ?_⟩
    · cases oddOnly
      · left; rfl
      · right
        have := hodd rfl
        rcases Nat.mod_two_eq_zero_or_one p with h | h
        · rw [Nat.mul_mod, h, Nat.zero_mul] at this; simp at this
        · exact h
    · exact (hodd_part p (by lia) (Nat.mod_eq_zero_of_dvd hpe)).2 ⟨_, ha'⟩


/-- Whether `n = aᵇ` for some `a` and `b ≥ 2` (so `0` and `1` are), like `mpz_perfect_power_p`. -/
@[expose, specialize] public def isPerfectPowerOfWith (sqrt : GNat A → GNat A) (n : GNat A) :
    Bool :=
  blt n (small 2) || isPerfectPowerWith sqrt n false

public theorem isPerfectPowerOfWith_spec (sqrt : GNat A → GNat A)
    (hsqrt : ∀ n, (sqrt n).toNat = _root_.Nat.sqrt n.toNat) (n : GNat A) :
    isPerfectPowerOfWith sqrt n = true ↔ ∃ a b, 2 ≤ b ∧ a ^ b = n.toNat := by
  unfold isPerfectPowerOfWith
  rw [Bool.or_eq_true, blt_iff, toNat_small]
  simp only [UInt64.reduceToNat]
  by_cases h : n.toNat < 2
  · simp only [h, true_or, true_iff]
    exact ⟨n.toNat, 2, Nat.le_refl _, by
      rcases (show n.toNat = 0 ∨ n.toNat = 1 by lia) with h | h <;>
      rw [h] <;> decide⟩
  · simp only [h, false_or]
    rw [isPerfectPowerWith_spec sqrt hsqrt n false (by lia)]
    simp

end GNat

namespace GInt

open GNat Internal

variable {A : Type} [C : NatLimbs A]

/--
The root of `|x|` and its remainder, both with the sign of `x`, from `GNat.rootRemWith sqrt`: for
odd `k` or `x ≥ 0`, `(s, x - sᵏ)` for the root `s` of `x` rounded toward zero, like GMP's
`mpz_rootrem`, which has no answer for even `k` and `x < 0`.
-/
@[expose, specialize] public def rootRemWith (sqrt : GNat A → GNat A) (x : GInt A) (k : Nat) :
    GInt A × GInt A :=
  let p := GNat.rootRemWith sqrt x.natAbs k
  (ofSign x.isNeg p.1, ofSign x.isNeg p.2)

/-- `rootRemWith` with `GNat.sqrtNewton`. -/
@[expose, specialize] public def rootRem (x : GInt A) (k : Nat) : GInt A × GInt A :=
  rootRemWith GNat.sqrtNewton x k

public theorem rootRemWith_spec (sqrt : GNat A → GNat A)
    (hsqrt : ∀ n, (sqrt n).toNat = _root_.Nat.sqrt n.toNat) (x : GInt A) {k : Nat} (hk : 0 < k)
    (hx : 0 ≤ x.toInt ∨ k % 2 = 1) :
    (rootRemWith sqrt x k).1.toInt.natAbs ^ k ≤ x.toInt.natAbs ∧
      x.toInt.natAbs < ((rootRemWith sqrt x k).1.toInt.natAbs + 1) ^ k ∧
      (0 ≤ (rootRemWith sqrt x k).1.toInt ↔ 0 ≤ x.toInt) ∧
      (rootRemWith sqrt x k).2.toInt = x.toInt - (rootRemWith sqrt x k).1.toInt ^ k := by
  obtain ⟨h₁, h₂, h₃⟩ := GNat.rootRemWith_spec sqrt hsqrt x.natAbs hk
  simp only [rootRemWith, toInt_ofSign]
  generalize hp : GNat.rootRemWith sqrt x.natAbs k = p at h₁ h₂ h₃
  rw [toNat_natAbs] at h₁ h₂ h₃
  have hneg := isNeg_iff x
  cases hs : x.isNeg
  · have : 0 ≤ x.toInt := by
      rcases Int.lt_or_le x.toInt 0 with h | h
      · exact absurd (hneg.2 h) (by simp [hs])
      · exact h
    simp only [signed_false, Int.natAbs_natCast]
    refine ⟨h₁, h₂, by lia, ?_⟩
    rw [h₃, Int.natCast_sub h₁, Int.natCast_pow]
    lia
  · have hlt : x.toInt < 0 := hneg.1 hs
    have hodd : k % 2 = 1 := by lia
    simp only [signed_true, Int.natAbs_neg, Int.natAbs_natCast]
    refine ⟨h₁, h₂, ?_, ?_⟩
    · constructor
      · intro h
        have : p.1.toNat = 0 := by lia
        rw [this, Nat.zero_add, Nat.one_pow] at h₂
        lia
      · intro h; lia
    · rw [h₃, Int.natCast_sub h₁, Int.natCast_pow, Int.neg_pow, hodd]
      lia

public theorem rootRem_spec (x : GInt A) {k : Nat} (hk : 0 < k)
    (hx : 0 ≤ x.toInt ∨ k % 2 = 1) :
    (rootRem x k).1.toInt.natAbs ^ k ≤ x.toInt.natAbs ∧
      x.toInt.natAbs < ((rootRem x k).1.toInt.natAbs + 1) ^ k ∧
      (0 ≤ (rootRem x k).1.toInt ↔ 0 ≤ x.toInt) ∧
      (rootRem x k).2.toInt = x.toInt - (rootRem x k).1.toInt ^ k :=
  rootRemWith_spec _ toNat_sqrtNewton x hk hx


/-- Whether `x = aᵇ` for an integer `a` and `b ≥ 2`, like GMP's `mpz_perfect_power_p`. -/
@[expose, specialize] public def isPerfectPowerWith (sqrt : GNat A → GNat A) (x : GInt A) : Bool :=
  if GNat.blt x.natAbs (small 2) then true
  else GNat.isPerfectPowerWith sqrt x.natAbs x.isNeg

theorem even_pow_nonneg (a : Int) (b : Nat) (hb : b % 2 = 0) : 0 ≤ a ^ b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = 2 * c := ⟨b / 2, by lia⟩
  rw [Int.pow_mul]
  apply Int.pow_nonneg
  rw [Int.pow_succ, Int.pow_one]
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

public theorem isPerfectPowerWith_spec (sqrt : GNat A → GNat A)
    (hsqrt : ∀ n, (sqrt n).toNat = _root_.Nat.sqrt n.toNat) (x : GInt A) :
    isPerfectPowerWith sqrt x = true ↔ ∃ (a : Int) (b : Nat), 2 ≤ b ∧ a ^ b = x.toInt := by
  unfold isPerfectPowerWith
  have hneg := isNeg_iff x
  split
  · rename_i h
    rw [GNat.blt_iff, toNat_natAbs, GNat.toNat_small] at h
    simp only [UInt64.reduceToNat] at h
    simp only [true_iff]
    refine ⟨x.toInt, 3, by decide, ?_⟩
    rcases (show x.toInt = -1 ∨ x.toInt = 0 ∨ x.toInt = 1 by lia) with h | h | h <;>
      rw [h] <;> decide
  · rename_i h
    rw [GNat.blt_iff, toNat_natAbs, GNat.toNat_small] at h
    simp only [UInt64.reduceToNat] at h
    rw [GNat.isPerfectPowerWith_spec sqrt hsqrt _ _ (by rw [toNat_natAbs]; lia), toNat_natAbs]
    constructor
    · rintro ⟨a, b, hb, hodd, hab⟩
      cases hs : x.isNeg
      · have : 0 ≤ x.toInt := by
          rcases Int.lt_or_le x.toInt 0 with h' | h'
          · rw [hneg.2 h'] at hs; contradiction
          · exact h'
        exact ⟨a, b, hb, by rw [← Int.natCast_pow, hab]; lia⟩
      · have hlt := hneg.1 hs
        have hb1 := hodd hs
        refine ⟨-(a : Int), b, hb, ?_⟩
        rw [Int.neg_pow, hb1, ← Int.natCast_pow, hab]
        lia
    · rintro ⟨a, b, hb, hab⟩
      refine ⟨a.natAbs, b, hb, fun hs => ?_, by rw [← Int.natAbs_pow, hab]⟩
      have hlt := hneg.1 hs
      rcases Nat.mod_two_eq_zero_or_one b with h0 | h0
      · have := even_pow_nonneg a b h0; lia
      · exact h0

/--
The root of `|x|` with the sign of `x`, and whether it is exact, from `GNat.rootExactWith`: for
odd `k` or `x ≥ 0`, the root of `x` rounded toward zero and whether `sᵏ = x`, like `mpz_root`.
-/
@[expose, specialize] public def rootExactWith (sqrt : GNat A → GNat A) (x : GInt A) (k : Nat) :
    GInt A × Bool :=
  let p := GNat.rootExactWith sqrt x.natAbs k
  (ofSign x.isNeg p.1, p.2)

public theorem rootExactWith_spec (sqrt : GNat A → GNat A)
    (hsqrt : ∀ n, (sqrt n).toNat = _root_.Nat.sqrt n.toNat) (x : GInt A) {k : Nat} (hk : 0 < k)
    (hx : 0 ≤ x.toInt ∨ k % 2 = 1) :
    (rootExactWith sqrt x k).1.toInt.natAbs ^ k ≤ x.toInt.natAbs ∧
      x.toInt.natAbs < ((rootExactWith sqrt x k).1.toInt.natAbs + 1) ^ k ∧
      (0 ≤ (rootExactWith sqrt x k).1.toInt ↔ 0 ≤ x.toInt) ∧
      ((rootExactWith sqrt x k).2 = true ↔ (rootExactWith sqrt x k).1.toInt ^ k = x.toInt) := by
  obtain ⟨h₁, h₂, h₃⟩ := GNat.rootExactWith_spec sqrt hsqrt x.natAbs hk
  simp only [rootExactWith, toInt_ofSign]
  generalize GNat.rootExactWith sqrt x.natAbs k = p at h₁ h₂ h₃
  rw [toNat_natAbs] at h₁ h₂ h₃
  have hneg := isNeg_iff x
  cases hs : x.isNeg
  · have : 0 ≤ x.toInt := by
      rcases Int.lt_or_le x.toInt 0 with h | h
      · exact absurd (hneg.2 h) (by simp [hs])
      · exact h
    simp only [signed_false, Int.natAbs_natCast]
    refine ⟨h₁, h₂, by lia, ?_⟩
    rw [h₃, ← Int.natCast_pow]
    lia
  · have hlt : x.toInt < 0 := hneg.1 hs
    have hodd : k % 2 = 1 := by lia
    simp only [signed_true, Int.natAbs_neg, Int.natAbs_natCast]
    refine ⟨h₁, h₂, ?_, ?_⟩
    · constructor
      · intro h
        have : p.1.toNat = 0 := by lia
        rw [this, Nat.zero_add, Nat.one_pow] at h₂
        lia
      · intro h; lia
    · rw [h₃, Int.neg_pow, hodd, ← Int.natCast_pow]
      lia

end GInt

end MPN
