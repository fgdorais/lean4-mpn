/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Prime
public import MPN.Integer
import all MPN.Prime
import all Init.Data.ByteArray.Extra

/-!
# Combinatorial functions

Factorials, multifactorials, primorials, binomial coefficients, Fibonacci and Lucas numbers, like
GMP's `mpz_fac_ui`, `mpz_2fac_ui`, `mpz_mfac_uiui`, `mpz_primorial_ui`, `mpz_bin_ui`,
`mpz_bin_uiui`, `mpz_fib_ui`, `mpz_fib2_ui`, `mpz_lucnum_ui` and `mpz_lucnum2_ui`, and the
removal of a factor, like `mpz_remove`.

Each is proved equal to a plain definition on `Nat` or `Int` in `MPN.Comb`: `factorial`, `mfac`
and `choose` by their recurrences, `primorial` as the product of the primes up to `n` (by trial
division, `Prime.trialPrime`), and `fib` and `lucas` by their recurrences.

The products are product trees: `GNat.apProd a d k` is `a (a + d) ⋯ (a + (k - 1) d)` as the
product of the two halves of the terms, each computed the same way, down to runs of `16` terms
multiplied one word at a time, so that the large multiplications are balanced. Factorials and
multifactorials are such products. The primorial is `2` times the product tree of the odd primes up
to `n`, found by the sieve of Eratosthenes on odd numbers (`Comb.oddSieve`). Fibonacci numbers are
computed by doubling the index, from `F₂ₖ = Fₖ (2 Fₖ₊₁ - Fₖ)` and `F₂ₖ₊₁ = Fₖ² + Fₖ₊₁²`, and Lucas
numbers from them.

A binomial coefficient `n choose k` with `j = min k (n - k)` small next to `n` is
`n (n - 1) ⋯ (n - j + 1)` divided by `j!`. Otherwise it is the product of its prime powers: by
Legendre's formula, the exponent of a prime `p` in `m!` is `⌊m / p⌋ + ⌊m / p²⌋ + ⋯`
(`Comb.legendre`), so its exponent in `n choose k` is
`legendre p n - legendre p k - legendre p (n - k)` (`Comb.chooseExp`, the number of carries when
adding `k` and `n - k` in base `p`, by Kummer's theorem), and `Comb.choose_eq_rangeProd` proves
that `n choose k` is the product of these prime powers. The proof needs only that every number is
the product of its prime powers, which follows from Euclid's lemma. The prime powers are gathered
into words and multiplied by a product tree over the sieve.
-/

namespace MPN

namespace Comb

/-! ## Reference definitions -/

/-- `n! = 1 ⋅ 2 ⋯ n`. -/
public def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

/-- The product `a (a + d) ⋯ (a + (k - 1) d)` of `k` terms of an arithmetic progression. -/
public def apProd (a d : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => apProd a d k * (a + k * d)

/--
The `m`-multifactorial `n (n - m) (n - 2m) ⋯` of the terms above `0`, like GMP's `mpz_mfac_uiui`:
`1` for `n = 0`, and `n` for `m = 0`.
-/
public def mfac (n m : Nat) : Nat :=
  if _ : n = 0 then 1 else if m = 0 then n else n * mfac (n - m) m
termination_by n
decreasing_by lia

/-- The binomial coefficient, by Pascal's rule. -/
public def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- The product of the numbers `lo ≤ i < lo + k` for which `P i` holds. -/
public def filterProd (P : Nat → Bool) (lo : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => filterProd P lo k * (if P (lo + k) then lo + k else 1)

/-- The product of the primes up to `n`. -/
public def primorial (n : Nat) : Nat := filterProd Prime.trialPrime 0 (n + 1)

/-- The Fibonacci numbers: `F₀ = 0`, `F₁ = 1` and `Fₙ₊₂ = Fₙ + Fₙ₊₁`. -/
public def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

/-- The Lucas numbers: `L₀ = 2`, `L₁ = 1` and `Lₙ₊₂ = Lₙ + Lₙ₊₁`. -/
public def lucas : Nat → Nat
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas n + lucas (n + 1)

/-! ## Lemmas -/

public theorem factorial_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [factorial]; exact Nat.mul_pos (by lia) ih

public theorem apProd_add (a d j l : Nat) :
    apProd a d (j + l) = apProd a d j * apProd (a + j * d) d l := by
  induction l with
  | zero => simp [apProd]
  | succ l ih =>
    rw [← Nat.add_assoc, apProd, ih, apProd, Nat.mul_assoc, Nat.add_mul, Nat.add_assoc]

theorem apProd_succ' (a d k : Nat) : apProd a d (k + 1) = a * apProd (a + d) d k := by
  rw [Nat.add_comm, apProd_add]; simp [apProd]

public theorem factorial_eq_apProd (n : Nat) : factorial n = apProd 1 1 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [factorial, apProd, ih, Nat.mul_comm]; simp [Nat.add_comm]

theorem mfac_eq_apProd (n m : Nat) (hm : 0 < m) (hn : 0 < n) :
    mfac n m = apProd ((n - 1) % m + 1) m ((n - 1) / m + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [mfac, dite_eq_right (by lia), ite_eq_right (by lia)]
    rcases Nat.lt_or_ge m n with hlt | hle
    · obtain ⟨t, rfl⟩ : ∃ t, n = t + m + 1 := ⟨n - m - 1, by lia⟩
      have e1 : t + m + 1 - 1 = t + m := by lia
      have e2 : t + m + 1 - m = t + 1 := by lia
      rw [e1, e2, ih (t + 1) (by lia) (by lia), Nat.add_sub_cancel, Nat.add_mod_right,
        Nat.add_div_right _ hm]
      have := Nat.mod_add_div t m
      have e3 : t % m + 1 + (t / m + 1) * m = t + m + 1 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; lia
      conv => rhs; rw [apProd]
      rw [e3, Nat.mul_comm]
    · have e1 : (n - 1) % m = n - 1 := Nat.mod_eq_of_lt (by lia)
      have e2 : (n - 1) / m = 0 := Nat.div_eq_of_lt (by lia)
      rw [e1, e2, show n - m = 0 by lia, mfac, dite_eq_left rfl]
      simp [apProd]; lia

public theorem choose_eq_zero (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by lia⟩
    simp [choose]
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by lia⟩
    rw [choose, ih _ (by lia), ih _ (by lia)]

public theorem choose_mul_factorial (n k : Nat) (h : k ≤ n) :
    choose n k * factorial k * factorial (n - k) = factorial n := by
  induction n generalizing k with
  | zero => obtain rfl : k = 0 := by lia
            rfl
  | succ n ih =>
    rcases k with _ | k
    · simp [choose, factorial]
    rw [choose, show n + 1 - (k + 1) = n - k by lia]
    rcases Nat.lt_or_ge k n with hk | hk
    · have h1 := ih k (by lia)
      have h2 := ih (k + 1) hk
      have ef : factorial (n - k) = (n - k) * factorial (n - (k + 1)) := by
        rw [show n - k = n - (k + 1) + 1 by lia, factorial]
      rw [factorial] at h2
      rw [factorial, factorial, show n + 1 = (k + 1) + (n - k) by lia]
      calc (choose n k + choose n (k + 1)) * ((k + 1) * factorial k) * factorial (n - k)
          = (k + 1) * (choose n k * factorial k * factorial (n - k)) +
              (n - k) * (choose n (k + 1) * ((k + 1) * factorial k) *
                factorial (n - (k + 1))) := by
            rw [ef]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm]
            ac_rfl
        _ = ((k + 1) + (n - k)) * factorial n := by
            rw [h1, h2, ← Nat.add_mul]
    · have hkn : k = n := by lia
      have h1 := ih n (Nat.le_refl _)
      rw [Nat.sub_self, factorial, Nat.mul_one] at h1
      rw [hkn, choose_eq_zero n (n + 1) (by lia), Nat.add_zero, Nat.sub_self]
      simp only [factorial, Nat.mul_one]
      rw [Nat.mul_left_comm, h1]

public theorem choose_symm (n k : Nat) (h : k ≤ n) : choose n (n - k) = choose n k := by
  have h1 := choose_mul_factorial n k h
  have h2 := choose_mul_factorial n (n - k) (by lia)
  rw [show n - (n - k) = k by lia] at h2
  have hp := Nat.mul_pos (factorial_pos k) (factorial_pos (n - k))
  refine Nat.eq_of_mul_eq_mul_right hp ?_
  calc choose n (n - k) * (factorial k * factorial (n - k))
      = choose n (n - k) * factorial (n - k) * factorial k := by ac_rfl
    _ = choose n k * factorial k * factorial (n - k) := by rw [h2, h1]
    _ = _ := by ac_rfl

/-- `n (n - 1) ⋯ (n - k + 1) = k! (n choose k)`. -/
public theorem apProd_eq_choose (n k : Nat) (h : k ≤ n) :
    apProd (n - k + 1) 1 k = choose n k * factorial k := by
  have e := factorial_eq_apProd n
  rw [show n = (n - k) + k by lia, apProd_add, ← factorial_eq_apProd,
    show 1 + (n - k) * 1 = n - k + 1 by lia, show n - k + k = n by lia] at e
  have h1 := choose_mul_factorial n k h
  apply Nat.eq_of_mul_eq_mul_left (factorial_pos (n - k))
  rw [← e, ← h1, Nat.mul_comm]

public theorem filterProd_add (P : Nat → Bool) (lo j l : Nat) :
    filterProd P lo (j + l) = filterProd P lo j * filterProd P (lo + j) l := by
  induction l with
  | zero => simp [filterProd]
  | succ l ih => rw [← Nat.add_assoc, filterProd, ih, filterProd, Nat.mul_assoc, Nat.add_assoc]

public theorem fib_add (m n : Nat) : fib (m + n + 1) = fib m * fib n + fib (m + 1) * fib (n + 1) := by
  induction n generalizing m with
  | zero => simp [fib]
  | succ n ih =>
    have := ih (m + 1)
    rw [show m + 1 + n + 1 = m + (n + 1) + 1 by lia] at this
    rw [this, show m + 1 + 1 = m + 2 by lia, show n + 1 + 1 = n + 2 by lia, fib, fib]
    simp only [Nat.mul_add, Nat.add_mul]; lia

/-- `F₂ₖ = Fₖ (2 Fₖ₊₁ - Fₖ)`. -/
public theorem fib_two_mul (k : Nat) : fib (2 * k) = fib k * (2 * fib (k + 1) - fib k) := by
  rcases k with _ | k
  · simp [fib]
  have := fib_add (k + 1) k
  rw [show k + 1 + k + 1 = 2 * (k + 1) by lia] at this
  rw [this, show k + 1 + 1 = k + 2 by lia, fib, show 2 * (fib k + fib (k + 1)) - fib (k + 1) =
    fib k + (fib k + fib (k + 1)) by lia]
  simp only [Nat.mul_add, Nat.add_mul]; rw [Nat.mul_comm (fib k)]

/-- `F₂ₖ₊₁ = Fₖ² + Fₖ₊₁²`. -/
public theorem fib_two_mul_add_one (k : Nat) :
    fib (2 * k + 1) = fib k * fib k + fib (k + 1) * fib (k + 1) := by
  rw [show 2 * k + 1 = k + k + 1 by lia, fib_add]

/-- `Lₙ + Fₙ = 2 Fₙ₊₁`. -/
public theorem lucas_add_fib (n : Nat) : lucas n + fib n = 2 * fib (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | n + 2, ih =>
      have h0 := ih n (by lia)
      have h1 := ih (n + 1) (by lia)
      rw [lucas, fib, show n + 2 + 1 = (n + 1) + 2 by lia, fib, show n + 1 + 1 = n + 2 by lia,
        fib] at *
      lia

/-! ## Sieve of Eratosthenes on odd numbers -/

/-- `s` with `0` at `j, j + m, j + 2m, …` up to `n`. -/
@[expose] public def cross (s : ByteArray) (m j n : Nat) : ByteArray :=
  if _ : j ≤ n ∧ 0 < m then cross (s.set! j 0) m (j + m) n else s
termination_by n + 1 - j

theorem cross_spec (s : ByteArray) (m j n : Nat) (hm : 0 < m) :
    (cross s m j n).size = s.size ∧ ∀ i, i < s.size →
      ((cross s m j n)[i]! = 0 ↔ s[i]! = 0 ∨ (j ≤ i ∧ i ≤ n ∧ m ∣ i - j)) := by
  fun_induction cross s m j n with
  | case1 s j h ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨by rw [ih1, ByteArray.size_set!], fun i hi => ?_⟩
    rw [ih2 i (by rw [ByteArray.size_set!]; exact hi)]
    by_cases hij : i = j
    · subst hij
      simp [ByteArray.getElem!_set!_self _ _ _ hi, h.1]
    · rw [ByteArray.getElem!_set!_ne _ _ _ _ (Ne.symm hij)]
      constructor
      · rintro (h0 | ⟨h1, h2, h3⟩)
        · exact Or.inl h0
        · refine Or.inr ⟨by lia, h2, ?_⟩
          have : i - j = (i - (j + m)) + m := by lia
          rw [this]; exact Nat.dvd_add h3 (Nat.dvd_refl m)
      · rintro (h0 | ⟨h1, h2, h3⟩)
        · exact Or.inl h0
        · refine Or.inr ⟨?_, h2, ?_⟩
          · rcases Nat.lt_or_ge i (j + m) with hlt | hge
            · exfalso
              have := Nat.le_of_dvd (by lia) h3
              lia
            · exact hge
          · have : i - (j + m) = (i - j) - m := by lia
            rw [this]; exact Nat.dvd_sub h3 (Nat.dvd_refl m)
  | case2 s j h =>
    refine ⟨rfl, fun i _ => ⟨Or.inl, ?_⟩⟩
    rintro (h0 | ⟨h1, h2, _⟩)
    · exact h0
    · exact absurd ⟨by lia, hm⟩ h

/-- `2 ≤ i` without a divisor `d` with `2 ≤ d` and `d d ≤ i` is prime. -/
theorem trialPrime_iff_noDiv (i : Nat) :
    Prime.trialPrime i = true ↔ 2 ≤ i ∧ ∀ d, 2 ≤ d → d * d ≤ i → ¬ d ∣ i := by
  rw [Prime.trialPrime, Bool.and_eq_true, decide_eq_true_iff, Prime.noDivFrom_spec _ _ (by decide)]
  constructor
  · rintro ⟨h2, H⟩
    exact ⟨h2, fun d hd hdi hdv => H d hd (by lia) hdi (Nat.mod_eq_zero_of_dvd hdv)⟩
  · rintro ⟨h2, H⟩
    exact ⟨h2, fun d hd _ hdi hm => H d hd hdi (Nat.dvd_of_mod_eq_zero hm)⟩

/-- `2 i + 1` has no divisor `d` with `2 ≤ d < M` and `d d ≤ 2 i + 1`. -/
def OddNoDiv (M i : Nat) : Prop := ∀ d, 2 ≤ d → d < M → d * d ≤ 2 * i + 1 → ¬ d ∣ 2 * i + 1

/-- Crosses out byte `i < M` for each `2 i + 1 = m (m + 2 r)` with `m = 2 t + 1` and `m m < 2 M`,
skipping `m` already crossed out. -/
@[expose] public def oddSieveLoop (s : ByteArray) (t M : Nat) : ByteArray :=
  if h : t < M ∧ (2 * t + 1) * (2 * t + 1) / 2 < M then
    oddSieveLoop (if s[t]! != 0 then cross s (2 * t + 1) ((2 * t + 1) * (2 * t + 1) / 2) (M - 1)
      else s) (t + 1) M
  else s
termination_by M - t

theorem odd_dvd_iff (m i j : Nat) (hm : m % 2 = 1) (hj : 2 * j + 1 = m * m) :
    (m * m ≤ 2 * i + 1 ∧ m ∣ 2 * i + 1) ↔ (j ≤ i ∧ m ∣ i - j) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by lia, ?_⟩
    have h3 : m ∣ 2 * (i - j) := by
      have : 2 * (i - j) = (2 * i + 1) - m * m := by lia
      rw [this]; exact Nat.dvd_sub h2 (Nat.dvd_mul_left m m)
    have hc : Nat.Coprime m 2 := by
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm]; rfl
    exact hc.dvd_of_dvd_mul_left h3
  · rintro ⟨h1, h2⟩
    refine ⟨by lia, ?_⟩
    have : 2 * i + 1 = 2 * (i - j) + m * m := by lia
    rw [this]
    exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd h2 2) (Nat.dvd_mul_left m m)

theorem oddSieveLoop_spec (s : ByteArray) (t M : Nat) (ht : 1 ≤ t) (hs1 : s.size = M)
    (hs : ∀ i, i < M → (s[i]! = 0 ↔ ¬ OddNoDiv (2 * t + 1) i)) :
    (oddSieveLoop s t M).size = M ∧ ∀ i, i < M →
      ((oddSieveLoop s t M)[i]! = 0 ↔ ¬ ∀ d, 2 ≤ d → d * d ≤ 2 * i + 1 → ¬ d ∣ 2 * i + 1) := by
  fun_induction oddSieveLoop s t M with
  | case1 s t h ih =>
    generalize hmd : 2 * t + 1 = m at *
    -- the invariant moves from `m` to `m + 2`; `m + 1` is even and divides no odd number
    have step : ∀ i, i < M → (¬ OddNoDiv (m + 2) i ↔
        ¬ OddNoDiv m i ∨ (m * m ≤ 2 * i + 1 ∧ m ∣ 2 * i + 1)) := by
      intro i _
      unfold OddNoDiv
      constructor
      · intro H
        by_cases H' : ∀ d, 2 ≤ d → d < m → d * d ≤ 2 * i + 1 → ¬ d ∣ 2 * i + 1
        · right
          refine Classical.byContradiction fun hn => H fun d hd1 hd2 hd3 hd4 => ?_
          rcases Nat.lt_or_ge d m with hlt | hge
          · exact H' d hd1 hlt hd3 hd4
          · rcases Nat.lt_or_ge d (m + 1) with hlt' | hge'
            · obtain rfl : d = m := by lia
              exact hn ⟨hd3, hd4⟩
            · obtain rfl : d = m + 1 := by lia
              obtain ⟨e, he⟩ : 2 ∣ 2 * i + 1 := Nat.dvd_trans ⟨t + 1, by lia⟩ hd4
              lia
        · left; exact H'
      · rintro (H | ⟨h1, h2⟩) H'
        · exact H fun d hd1 hd2 hd3 => H' d hd1 (by lia) hd3
        · exact H' m (by lia) (by lia) h1 h2
    have hm1 : m % 2 = 1 := by lia
    have hj : 2 * (m * m / 2) + 1 = m * m := by
      have : m * m % 2 = 1 := by rw [Nat.mul_mod, hm1]
      lia
    have hs' : ∀ i, i < M →
        ((if s[t]! != 0 then cross s m (m * m / 2) (M - 1) else s)[i]! = 0 ↔
          ¬ OddNoDiv (2 * (t + 1) + 1) i) := by
      intro i hi
      rw [show 2 * (t + 1) + 1 = m + 2 by lia, step i hi]
      split
      · obtain ⟨_, c2⟩ := cross_spec s m (m * m / 2) (M - 1) (by lia)
        rw [c2 i (by lia), hs i hi]
        constructor
        · rintro (h0 | ⟨h1, _, h3⟩)
          · exact Or.inl h0
          · exact Or.inr ((odd_dvd_iff m i _ hm1 hj).2 ⟨h1, h3⟩)
        · rintro (h0 | h1)
          · exact Or.inl h0
          · obtain ⟨a, b⟩ := (odd_dvd_iff m i _ hm1 hj).1 h1
            exact Or.inr ⟨a, by lia, b⟩
      · rename_i hz
        have hz : s[t]! = 0 := by simpa using hz
        rw [hs i hi]
        constructor
        · exact Or.inl
        · rintro (h0 | ⟨h1, h2⟩)
          · exact h0
          · -- `m` is crossed out: a divisor `d` of `m` with `d d ≤ m` also divides `2 i + 1`
            have := (hs t h.1).1 hz
            unfold OddNoDiv at this ⊢
            intro H
            apply this
            intro d hd1 hd2 hd3 hd4
            refine H d hd1 hd2 ?_ (Nat.dvd_trans (hmd ▸ hd4) h2)
            have : m ≤ m * m := Nat.le_mul_self m
            lia
    have hsz : (if s[t]! != 0 then cross s m (m * m / 2) (M - 1) else s).size = M := by
      split
      · rw [(cross_spec s m (m * m / 2) (M - 1) (by lia)).1, hs1]
      · exact hs1
    exact ih (by lia) hsz hs'
  | case2 s t h =>
    refine ⟨hs1, fun i hi => ?_⟩
    rw [hs i hi]
    unfold OddNoDiv
    constructor
    · intro H H'; exact H fun d hd1 _ hd3 => H' d hd1 hd3
    · intro H H'
      apply H
      intro d hd1 hd3
      rcases Nat.lt_or_ge d (2 * t + 1) with hlt | hge
      · exact H' d hd1 hlt hd3
      · exfalso
        have : (2 * t + 1) * (2 * t + 1) ≤ d * d := Nat.mul_le_mul hge hge
        have : t ≤ (2 * t + 1) * (2 * t + 1) / 2 := by
          have := Nat.le_mul_self (2 * t + 1); lia
        exact h ⟨by lia, by lia⟩

/-- The sieve of Eratosthenes on the odd numbers up to `n`: byte `i < (n + 1) / 2` is nonzero for
`i ≥ 1` exactly when `2 i + 1` is prime. -/
@[expose] public def oddSieve (n : Nat) : ByteArray :=
  oddSieveLoop (ByteArray.replicate ((n + 1) / 2) 1) 1 ((n + 1) / 2)

theorem oddSieve_spec (n i : Nat) (h1 : 1 ≤ i) (h2 : i < (n + 1) / 2) :
    ((oddSieve n)[i]! != 0) = Prime.trialPrime (2 * i + 1) := by
  have hr : ∀ j, j < (n + 1) / 2 → (ByteArray.replicate ((n + 1) / 2) 1)[j]! = 1 := by
    intro j hj
    rw [getElem!_pos _ _ (by simp [ByteArray.replicate, ByteArray.size]; exact hj)]
    simp [ByteArray.replicate, ByteArray.getElem_eq_getElem_data]
  obtain ⟨_, l2⟩ := oddSieveLoop_spec (ByteArray.replicate ((n + 1) / 2) 1) 1 ((n + 1) / 2)
    (Nat.le_refl 1) (by simp [ByteArray.replicate, ByteArray.size]) (by
      intro j hj
      rw [hr j hj]
      simp only [OddNoDiv]
      constructor
      · intro h; exact absurd h (by decide)
      · intro H; exfalso; apply H
        intro d hd1 hd2 _ hd
        obtain rfl : d = 2 := by lia
        obtain ⟨c, hc⟩ := hd
        lia)
  have := l2 i h2
  rw [oddSieve]
  apply Bool.eq_iff_iff.2
  rw [bne_iff_ne, ne_eq, this, Classical.not_not, trialPrime_iff_noDiv]
  constructor
  · intro H; exact ⟨by lia, H⟩
  · intro H; exact H.2

/-! ## Legendre's formula and Kummer's factorization of binomial coefficients -/

/-- The product `f lo ⋅ f (lo + 1) ⋯ f (lo + k - 1)`. -/
public def rangeProd (f : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => rangeProd f lo k * f (lo + k)

/-- Legendre's `⌊n / p⌋ + ⌊n / p²⌋ + ⋯`, the exponent of the prime `p` in `n!`; `0` for `p ≤ 1`. -/
public def legendre (p n : Nat) : Nat :=
  if _ : p ≤ 1 ∨ n = 0 then 0 else n / p + legendre p (n / p)
termination_by n
decreasing_by exact Nat.div_lt_self (by lia) (by lia)

/-- The multiplicity of `p` in `n`: the largest `e` with `p ^ e ∣ n`, for `2 ≤ p` and `0 < n`. -/
public def mult (p n : Nat) : Nat :=
  if _ : p ≤ 1 ∨ n = 0 then 0 else if n % p = 0 then mult p (n / p) + 1 else 0
termination_by n
decreasing_by exact Nat.div_lt_self (by lia) (by lia)

/-- The exponent of the prime `p` in `n choose k`, for `k ≤ n`. -/
public def chooseExp (p n k : Nat) : Nat := legendre p n - legendre p k - legendre p (n - k)


public theorem rangeProd_add (f : Nat → Nat) (lo j l : Nat) :
    rangeProd f lo (j + l) = rangeProd f lo j * rangeProd f (lo + j) l := by
  induction l with
  | zero => simp [rangeProd]
  | succ l ih => rw [← Nat.add_assoc, rangeProd, ih, rangeProd, Nat.mul_assoc, Nat.add_assoc]

public theorem rangeProd_congr (f g : Nat → Nat) (lo k : Nat)
    (h : ∀ i, lo ≤ i → i < lo + k → f i = g i) : rangeProd f lo k = rangeProd g lo k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rangeProd, rangeProd, ih (fun i h1 h2 => h i h1 (by lia)), h _ (by lia) (by lia)]

theorem rangeProd_mul (f g : Nat → Nat) (lo k : Nat) :
    rangeProd (fun i => f i * g i) lo k = rangeProd f lo k * rangeProd g lo k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rangeProd, rangeProd, rangeProd, ih, Nat.mul_mul_mul_comm]

theorem rangeProd_one (lo k : Nat) : rangeProd (fun _ => 1) lo k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rangeProd, ih]

theorem rangeProd_single (q v lo k : Nat) (h : q < lo + k) :
    rangeProd (fun i => if i = q then v else 1) lo k = if lo ≤ q then v else 1 := by
  induction k with
  | zero => rw [rangeProd, ite_eq_right (by lia)]
  | succ k ih =>
    rw [rangeProd]
    by_cases hq : q < lo + k
    · rw [ih hq, ite_eq_right (show ¬ (lo + k = q) by lia), Nat.mul_one]
    · have h1 : rangeProd (fun i => if i = q then v else 1) lo k = 1 := by
        rw [rangeProd_congr _ (fun _ => 1) _ _ (fun i _ hi => ite_eq_right (by lia)), rangeProd_one]
      rw [h1, ite_eq_left (show lo + k = q by lia), ite_eq_left (show lo ≤ q by lia), Nat.one_mul]

theorem legendre_eq (p n : Nat) (hp : 2 ≤ p) : legendre p n = n / p + legendre p (n / p) := by
  rw [legendre]
  split
  · have : n = 0 := by lia
    subst this
    rw [Nat.zero_div, legendre, dite_eq_left (by lia)]
  · rfl

theorem mult_of_mod (p n : Nat) (hp : 2 ≤ p) (hn : 0 < n) (h : n % p = 0) :
    mult p n = mult p (n / p) + 1 := by
  rw [mult, dite_eq_right (by lia), ite_eq_left h]

theorem mult_of_not_mod (p n : Nat) (h : n % p ≠ 0) : mult p n = 0 := by
  rw [mult]
  split <;> simp_all

theorem legendre_succ (p m : Nat) (hp : 2 ≤ p) :
    legendre p (m + 1) = legendre p m + mult p (m + 1) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hd : (m + 1) % p = 0
    · obtain ⟨t, ht⟩ : ∃ t, m + 1 = p * t := ⟨(m + 1) / p, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)).symm⟩
      have ht1 : 1 ≤ t := by
        rcases t with _ | t
        · simp at ht
        · lia
      have e1 : (m + 1) / p = t := by rw [ht, Nat.mul_div_cancel_left _ (by lia)]
      have e2 : m / p = t - 1 := by
        apply Nat.div_eq_of_lt_le
        · have : (t - 1) * p = p * t - p := by
            rw [Nat.mul_comm, Nat.mul_sub, Nat.mul_one]
          lia
        · have : (t - 1 + 1) * p = p * t := by rw [Nat.sub_add_cancel ht1, Nat.mul_comm]
          lia
      have tlt : t - 1 < m := by
        have : p * t ≥ 2 * t := Nat.mul_le_mul_right _ hp
        lia
      have := ih (t - 1) tlt
      rw [Nat.sub_add_cancel ht1] at this
      rw [legendre_eq _ _ hp, legendre_eq p m hp, e1, e2, this, mult_of_mod _ _ hp (by lia) hd, e1]
      lia
    · have e : (m + 1) / p = m / p := by
        rw [Nat.succ_div, ite_eq_right]
        · rfl
        · intro h; exact hd (Nat.mod_eq_zero_of_dvd h)
      rw [legendre_eq _ _ hp, legendre_eq p m hp, e, mult_of_not_mod _ _ hd]
      rfl

theorem legendre_add_le (p : Nat) (hp : 2 ≤ p) (c : Nat) :
    ∀ a b, a + b ≤ c → legendre p a + legendre p b ≤ legendre p c := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro a b h
    rcases Nat.eq_zero_or_pos c with hc | hc
    · have ha : a = 0 := by lia
      have hb : b = 0 := by lia
      subst ha hb
      rw [legendre, dite_eq_left (by lia)]
      lia
    · have hdiv : a / p + b / p ≤ c / p := by
        rw [Nat.le_div_iff_mul_le (by lia), Nat.add_mul]
        have := Nat.div_mul_le_self a p
        have := Nat.div_mul_le_self b p
        lia
      have := ih (c / p) (Nat.div_lt_self hc (by lia)) (a / p) (b / p) hdiv
      rw [legendre_eq p a hp, legendre_eq p b hp, legendre_eq p c hp]
      lia


theorem isPrime_of_trialPrime {p : Nat} (h : Prime.trialPrime p = true) : Prime.IsPrime p :=
  (Prime.trialPrime_iff p).1 h

theorem coprime_of_primes {p q : Nat} (hp : Prime.IsPrime p) (hq : Prime.IsPrime q) (hne : p ≠ q) :
    Nat.Coprime p q := by
  rcases hq.2 _ (Nat.gcd_dvd_right p q) with h | h
  · exact h
  · have : q ∣ p := h ▸ Nat.gcd_dvd_left p q
    rcases hp.2 _ this with h' | h'
    · have := hq.1; lia
    · exact absurd h'.symm hne

theorem exists_prime_dvd (m : Nat) (hm : 2 ≤ m) : ∃ q, Prime.IsPrime q ∧ q ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : Prime.IsPrime m
    · exact ⟨m, h, Nat.dvd_refl m⟩
    · have : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        apply Classical.byContradiction
        intro hn
        apply h
        refine ⟨hm, fun d hd => ?_⟩
        apply Classical.byContradiction
        intro hd'
        exact hn ⟨d, hd, by lia, by lia⟩
      obtain ⟨d, hd, h1, h2⟩ := this
      have := Nat.le_of_dvd (by lia) hd
      have : d ≠ 0 := by rintro rfl; simp at hd; lia
      obtain ⟨q, hq, hqd⟩ := ih d (by lia) (by lia)
      exact ⟨q, hq, Nat.dvd_trans hqd hd⟩

theorem mult_mul_self (q m : Nat) (hq : 2 ≤ q) (hm : 0 < m) : mult q (q * m) = mult q m + 1 := by
  rw [mult_of_mod _ _ hq (Nat.mul_pos (by lia) hm) (Nat.mul_mod_right q m),
    Nat.mul_div_cancel_left _ (by lia)]

theorem mult_mul_ne (p q : Nat) (hp : Prime.IsPrime p) (hq : Prime.IsPrime q) (hne : p ≠ q) (m : Nat)
    (hm : 0 < m) : mult p (q * m) = mult p m := by
  have hp2 := hp.1
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hd : (q * m) % p = 0
    · have hdm : p ∣ m :=
        (coprime_of_primes hp hq hne).dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hd)
      obtain ⟨m', rfl⟩ := hdm
      have hm' : 0 < m' := Nat.pos_of_mul_pos_left hm
      have e : q * (p * m') / p = q * m' := by
        rw [Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by lia)]
      rw [mult_of_mod _ _ (by lia) (Nat.mul_pos (by have := hq.1; lia) hm) hd, e,
        ih m' (by have : 1 * m' < p * m' := Nat.mul_lt_mul_of_pos_right (by lia) hm'; lia) hm',
        mult_mul_self _ _ hp2 hm']
    · have hd' : m % p ≠ 0 := by
        intro h
        exact hd (Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero h) q))
      rw [mult_of_not_mod _ _ hd, mult_of_not_mod _ _ hd']

/-- Every `1 ≤ m ≤ N` is the product of its prime powers `p ^ mult p m` over `p ≤ N`. -/
theorem rangeProd_mult (N m : Nat) (h1 : 1 ≤ m) (h2 : m ≤ N) :
    rangeProd (fun p => if Prime.trialPrime p then p ^ mult p m else 1) 0 (N + 1) = m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases Nat.lt_or_ge m 2 with hm | hm
    · have : m = 1 := by lia
      subst this
      rw [rangeProd_congr _ (fun _ => 1), rangeProd_one]
      intro p _ _
      split
      · have := (isPrime_of_trialPrime (by assumption)).1
        rw [mult_of_not_mod _ _ (by rw [Nat.mod_eq_of_lt (by lia)]; lia), Nat.pow_zero]
      · rfl
    · obtain ⟨q, hq, ⟨m', rfl⟩⟩ := exists_prime_dvd m hm
      have hq2 := hq.1
      have hm' : 0 < m' := Nat.pos_of_mul_pos_left (by lia : 0 < q * m')
      have hlt : m' < q * m' := by
        have : 1 * m' < q * m' := Nat.mul_lt_mul_of_pos_right (by lia) hm'
        lia
      have hqN : q ≤ N := by
        have : q * 1 ≤ q * m' := Nat.mul_le_mul_left _ hm'
        lia
      rw [rangeProd_congr _ (fun p => (if Prime.trialPrime p then p ^ mult p m' else 1) *
          (if p = q then q else 1)), rangeProd_mul, ih m' hlt hm' (by lia),
        rangeProd_single _ _ _ _ (by lia), ite_eq_left (by lia), Nat.mul_comm]
      intro p _ _
      by_cases hpq : p = q
      · subst hpq
        rw [ite_eq_left ((Prime.trialPrime_iff p).2 hq), ite_eq_left ((Prime.trialPrime_iff p).2 hq),
          ite_eq_left rfl, mult_mul_self _ _ hq2 hm', Nat.pow_succ]
      · rw [ite_eq_right hpq, Nat.mul_one]
        split
        · rw [mult_mul_ne _ _ (isPrime_of_trialPrime (by assumption)) hq hpq _ hm']
        · rfl

/-- Legendre's formula: for `n ≤ N`, `n!` is the product of `p ^ legendre p n` over the primes
`p ≤ N`. -/
theorem rangeProd_legendre (N n : Nat) (h : n ≤ N) :
    rangeProd (fun p => if Prime.trialPrime p then p ^ legendre p n else 1) 0 (N + 1) =
      factorial n := by
  induction n with
  | zero =>
    rw [rangeProd_congr _ (fun _ => 1), rangeProd_one]
    · rfl
    · intro p _ _
      split
      · rw [legendre, dite_eq_left (by lia), Nat.pow_zero]
      · rfl
  | succ n ih =>
    rw [rangeProd_congr _ (fun p => (if Prime.trialPrime p then p ^ legendre p n else 1) *
        (if Prime.trialPrime p then p ^ mult p (n + 1) else 1)), rangeProd_mul, ih (by lia),
      rangeProd_mult N (n + 1) (by lia) h, factorial, Nat.mul_comm]
    intro p _ _
    split
    · rw [legendre_succ _ _ (isPrime_of_trialPrime (by assumption)).1, Nat.pow_add]
    · rfl

/-- `n choose k` is the product of `p ^ chooseExp p n k` over the primes `p ≤ n`. -/
public theorem choose_eq_rangeProd (n k : Nat) (h : k ≤ n) :
    choose n k =
      rangeProd (fun p => if Prime.trialPrime p then p ^ chooseExp p n k else 1) 0 (n + 1) := by
  have key : rangeProd (fun p => if Prime.trialPrime p then p ^ chooseExp p n k else 1) 0 (n + 1) *
      factorial k * factorial (n - k) = factorial n := by
    rw [← rangeProd_legendre n k h, ← rangeProd_legendre n (n - k) (by lia),
      ← rangeProd_legendre n n (Nat.le_refl n), ← rangeProd_mul, ← rangeProd_mul]
    apply rangeProd_congr
    intro p _ _
    split
    · have hp := (isPrime_of_trialPrime (by assumption)).1
      have := legendre_add_le p hp n k (n - k) (by lia)
      rw [← Nat.pow_add, ← Nat.pow_add, chooseExp]
      congr 1
      lia
    · rfl
  rw [← choose_mul_factorial n k h, Nat.mul_assoc, Nat.mul_assoc] at key
  exact (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (factorial_pos k) (factorial_pos (n - k))) key).symm


theorem rangeProd_evenOdd (f : Nat → Nat) (a : Nat) :
    rangeProd f 0 (2 * a) =
      rangeProd (fun i => f (2 * i)) 0 a * rangeProd (fun i => f (2 * i + 1)) 0 a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [show 2 * (a + 1) = 2 * a + 1 + 1 by lia, rangeProd, rangeProd, ih, rangeProd, rangeProd]
    simp only [Nat.zero_add]
    ac_rfl

theorem legendre_lt (p x : Nat) (h : x < p) : legendre p x = 0 := by
  rw [legendre]
  split
  · rfl
  · rw [Nat.div_eq_of_lt h, legendre, dite_eq_left (by lia), Nat.add_zero]

theorem trialPrime_two : Prime.trialPrime 2 = true :=
  (trialPrime_iff_noDiv 2).2 ⟨Nat.le_refl 2, fun d hd _ _ => by have := Nat.mul_le_mul hd hd; lia⟩

theorem trialPrime_even (i : Nat) (hi : i ≠ 1) : Prime.trialPrime (2 * i) = false := by
  cases h' : Prime.trialPrime (2 * i)
  · rfl
  · have hp := (Prime.trialPrime_iff _).1 h'
    rcases hp.2 2 ⟨i, rfl⟩ with h2 | h2 <;> lia

/-- A product over `[0, n]` that is `1` at `1`, at the even numbers other than `2` and above `n`,
as its value at `2` times the product over the odd numbers `2 i + 1`, `1 ≤ i ≤ n / 2`. -/
theorem rangeProd_oddSplit (F : Nat → Nat) (n : Nat) (hF : ∀ p, n < p → F p = 1)
    (hE : ∀ i, i ≠ 1 → F (2 * i) = 1) (h1 : F 1 = 1) :
    rangeProd F 0 (n + 1) = F 2 * rangeProd (fun i => F (2 * i + 1)) 1 (n / 2) := by
  have e1 : rangeProd F 0 (2 * (n / 2 + 1)) = rangeProd F 0 (n + 1) := by
    rw [show 2 * (n / 2 + 1) = (n + 1) + (2 * (n / 2 + 1) - (n + 1)) by lia, rangeProd_add,
      rangeProd_congr F (fun _ => 1) (0 + (n + 1)) _ (fun i hi _ => hF i (by lia)), rangeProd_one,
      Nat.mul_one]
  have ev : rangeProd (fun i => F (2 * i)) 0 (n / 2 + 1) = F 2 := by
    rw [rangeProd_congr _ (fun i => if i = 1 then F 2 else 1)]
    · by_cases hn : 2 ≤ n
      · rw [rangeProd_single _ _ _ _ (by lia), ite_eq_left (by lia)]
      · rw [rangeProd_congr _ (fun _ => 1) _ _ (fun i _ hi => ite_eq_right (by lia)), rangeProd_one,
          hF 2 (by lia)]
    · intro i _ _
      by_cases hi : i = 1
      · subst hi; rfl
      · rw [ite_eq_right hi, hE i hi]
  rw [← e1, rangeProd_evenOdd, ev, Nat.add_comm (n / 2) 1, rangeProd_add _ 0 1, Nat.zero_add]
  simp only [rangeProd, Nat.zero_add, Nat.one_mul, Nat.mul_zero, h1]

/-- `n choose k` as `2 ^ chooseExp 2 n k` times the product of the odd prime powers
`p ^ chooseExp p n k`, `p = 2 i + 1`, over `1 ≤ i ≤ n / 2`. -/
theorem choose_eq_oddProd (n k : Nat) (h : k ≤ n) :
    choose n k = 2 ^ chooseExp 2 n k * rangeProd (fun i =>
      if Prime.trialPrime (2 * i + 1) then (2 * i + 1) ^ chooseExp (2 * i + 1) n k else 1)
      1 (n / 2) := by
  rw [choose_eq_rangeProd n k h, rangeProd_oddSplit, trialPrime_two]
  · rfl
  · intro p hp
    simp only [chooseExp, legendre_lt p n hp, Nat.zero_sub, Nat.pow_zero, ite_self]
  · intro i hi
    rw [trialPrime_even i hi]; rfl
  · rfl

theorem filterProd_eq_rangeProd (P : Nat → Bool) (lo k : Nat) :
    filterProd P lo k = rangeProd (fun i => if P i then i else 1) lo k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [filterProd, rangeProd, ih]

/-- The primorial as `2` (for `2 ≤ n`) times the product of the odd primes `p = 2 i + 1`, over
`1 ≤ i ≤ n / 2`. -/
theorem primorial_eq_oddProd (n : Nat) :
    primorial n = (if 2 ≤ n then 2 else 1) * rangeProd (fun i =>
      if Prime.trialPrime (2 * i + 1) then (2 * i + 1) ^ (if 2 * i + 1 ≤ n then 1 else 0) else 1)
      1 (n / 2) := by
  rw [primorial, filterProd_eq_rangeProd, rangeProd_congr _
    (fun p => if p ≤ n && Prime.trialPrime p then p else 1) _ _ (fun i _ hi => by
      simp only [show i ≤ n by lia, decide_true, Bool.true_and]),
    rangeProd_oddSplit]
  · simp only [trialPrime_two, Bool.and_true]
    congr 1
    · by_cases h : 2 ≤ n <;> simp [h]
    · apply rangeProd_congr
      intro i _ _
      by_cases h : 2 * i + 1 ≤ n <;> simp [h]
  · intro p hp
    simp only [show ¬ p ≤ n by lia, decide_false, Bool.false_and]; rfl
  · intro i hi
    rw [trialPrime_even i hi, Bool.and_false]; rfl
  · exact ite_self 1

/-- `chooseExp p n k`, with a shortcut for `n < p p`, where only `⌊n / p⌋` counts. -/
@[inline, expose] public def chooseExpFast (p n k : Nat) : Nat :=
  if n < p * p then n / p - k / p - (n - k) / p else chooseExp p n k

theorem legendre_of_lt_sq (p x : Nat) (h : x < p * p) : legendre p x = x / p := by
  rcases Nat.lt_or_ge p 2 with hp | hp
  · have : x = 0 := by
      rcases p with _ | _ | p
      · simp at h
      · simp at h; lia
      · lia
    subst this
    rw [legendre, dite_eq_left (by lia), Nat.zero_div]
  · rw [legendre_eq p x hp, legendre_lt p (x / p) ((Nat.div_lt_iff_lt_mul (by lia)).2 h), Nat.add_zero]

theorem chooseExpFast_eq (p n k : Nat) (h : k ≤ n) : chooseExpFast p n k = chooseExp p n k := by
  rw [chooseExpFast]
  split
  · rw [chooseExp, legendre_of_lt_sq p n (by assumption), legendre_of_lt_sq p k (by lia),
      legendre_of_lt_sq p (n - k) (by lia)]
  · rfl

end Comb

/-! ## Fast versions -/

namespace GNat

variable {A : Type} [C : NatLimbs A]

open Comb

@[simp] theorem toNat_one' : (1 : GNat A).toNat = 1 := toNat_ofNat 1
@[simp] theorem toNat_zero' : (0 : GNat A).toNat = 0 := toNat_ofNat 0

/-- `acc t`, with a word `t` multiplied without making a `GNat` of it. -/
@[inline, expose] public def mulNat (acc : GNat A) (t : Nat) : GNat A :=
  if t < 2 ^ 64 then acc.mulW t.toUInt64 else acc * ofNat t

@[simp] public theorem toNat_mulNat (acc : GNat A) (t : Nat) :
    (mulNat acc t).toNat = acc.toNat * t := by
  unfold mulNat
  split
  · rw [toNat_mulW, Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by assumption)]
  · simp

/-- `acc a (a + d) ⋯ (a + (k - 1) d)`, one term at a time. -/
@[expose, specialize] public def apLeaf (a d : Nat) : Nat → GNat A → GNat A
  | 0, acc => acc
  | k + 1, acc => apLeaf (a + d) d k (mulNat acc a)

/-- `a (a + d) ⋯ (a + (k - 1) d)`, as the product of its two halves. -/
@[expose, specialize] public def apProd (a d k : Nat) : GNat A :=
  if k ≤ 16 then apLeaf a d k 1 else
  apProd a d (k / 2) * apProd (a + k / 2 * d) d (k - k / 2)
termination_by k

theorem toNat_apLeaf (a d k : Nat) (acc : GNat A) :
    (apLeaf a d k acc).toNat = acc.toNat * Comb.apProd a d k := by
  induction k generalizing a acc with
  | zero => simp [apLeaf, Comb.apProd]
  | succ k ih => rw [apLeaf, ih, toNat_mulNat, apProd_succ', Nat.mul_assoc]

@[simp] public theorem toNat_apProd (a d k : Nat) :
    (apProd a d k : GNat A).toNat = Comb.apProd a d k := by
  induction k using Nat.strongRecOn generalizing a with
  | ind k ih =>
    rw [apProd]
    split
    · rw [toNat_apLeaf]; simp
    · rw [toNat_hMul, ih _ (by lia), ih _ (by lia), ← apProd_add,
        show k / 2 + (k - k / 2) = k by lia]

/-- `n!`, like GMP's `mpz_fac_ui`. -/
@[expose, specialize] public def factorial (n : Nat) : GNat A := apProd 1 1 n

@[simp] public theorem toNat_factorial (n : Nat) : (factorial n : GNat A).toNat = Comb.factorial n := by
  rw [factorial, toNat_apProd, factorial_eq_apProd]

/-- The `m`-multifactorial `n (n - m) (n - 2m) ⋯`, like GMP's `mpz_mfac_uiui`. -/
@[expose, specialize] public def mfac (n m : Nat) : GNat A :=
  if n = 0 then 1 else if m = 0 then ofNat n else apProd ((n - 1) % m + 1) m ((n - 1) / m + 1)

@[simp] public theorem toNat_mfac (n m : Nat) : (mfac n m : GNat A).toNat = Comb.mfac n m := by
  unfold mfac
  split
  · subst_vars; simp [Comb.mfac]
  · split
    · subst_vars; rw [Comb.mfac]; simp_all
    · rw [toNat_apProd, mfac_eq_apProd _ _ (by lia) (by lia)]

/-- `acc w` times `(2 i + 1) ^ f i` for the `i` in `[lo, lo + len)` with a nonzero byte `i` in `s`:
the factors are gathered in the word `w`, and `acc` is multiplied by `w` when the next factor does
not fit. -/
@[expose, specialize] public def oddPowLeaf (s : ByteArray) (f : Nat → Nat) (lo : Nat) :
    Nat → GNat A → Nat → GNat A
  | 0, acc, w => mulNat acc w
  | len + 1, acc, w =>
    if s[lo]! != 0 then
      let e := f lo
      if e = 0 then oddPowLeaf s f (lo + 1) len acc w else
      let t := if e = 1 then 2 * lo + 1 else (2 * lo + 1) ^ e
      if w * t < 4611686018427387904 then oddPowLeaf s f (lo + 1) len acc (w * t)
      else oddPowLeaf s f (lo + 1) len (mulNat acc w) t
    else oddPowLeaf s f (lo + 1) len acc w

/-- `oddPowLeaf` as a product tree. -/
@[expose, specialize] public def oddPowProd (s : ByteArray) (f : Nat → Nat) (lo len : Nat) : GNat A :=
  if len ≤ 128 then oddPowLeaf s f lo len 1 1 else
  oddPowProd s f lo (len / 2) * oddPowProd s f (lo + len / 2) (len - len / 2)
termination_by len

theorem toNat_oddPowLeaf (s : ByteArray) (f : Nat → Nat) (lo len : Nat) (acc : GNat A) (w : Nat) :
    (oddPowLeaf s f lo len acc w).toNat = acc.toNat * w *
      rangeProd (fun i => if s[i]! != 0 then (2 * i + 1) ^ f i else 1) lo len := by
  induction len generalizing lo acc w with
  | zero => simp [oddPowLeaf, rangeProd]
  | succ len ih =>
    rw [oddPowLeaf, Nat.add_comm len 1, rangeProd_add]
    simp only [rangeProd, Nat.add_zero, Nat.one_mul]
    split
    · split
      · rename_i h0
        rw [ih, h0, Nat.pow_zero, Nat.one_mul]
      · have ht : (if f lo = 1 then 2 * lo + 1 else (2 * lo + 1) ^ f lo) = (2 * lo + 1) ^ f lo := by
          split
          · rename_i h1; rw [h1, Nat.pow_one]
          · rfl
        rw [ht]
        split
        · rw [ih]; simp only [Nat.mul_assoc]
        · rw [ih, toNat_mulNat]; simp only [Nat.mul_assoc]
    · rw [ih, Nat.one_mul]

theorem toNat_oddPowProd (s : ByteArray) (f : Nat → Nat) (lo len : Nat) :
    (oddPowProd s f lo len : GNat A).toNat =
      rangeProd (fun i => if s[i]! != 0 then (2 * i + 1) ^ f i else 1) lo len := by
  induction len using Nat.strongRecOn generalizing lo with
  | ind len ih =>
    rw [oddPowProd]
    split
    · rw [toNat_oddPowLeaf]; simp
    · rw [toNat_hMul, ih _ (by lia), ih _ (by lia), ← rangeProd_add,
        show len / 2 + (len - len / 2) = len by lia]

/-- `oddPowProd` on the sieve of the odd numbers up to `n`: the product of `p ^ f i` over the odd
primes `p = 2 i + 1 ≤ n`, when `f i = 0` for `2 i + 1 > n`. -/
theorem toNat_oddPowProd_sieve (n : Nat) (f : Nat → Nat) (hf : ∀ i, n < 2 * i + 1 → f i = 0) :
    (oddPowProd (oddSieve n) f 1 ((n + 1) / 2 - 1) : GNat A).toNat = rangeProd (fun i =>
      if Prime.trialPrime (2 * i + 1) then (2 * i + 1) ^ f i else 1) 1 (n / 2) := by
  rw [toNat_oddPowProd]
  -- for even `n`, the last term `i = n / 2` is `(n + 1) ^ 0`
  rw [show n / 2 = ((n + 1) / 2 - 1) + (n / 2 - ((n + 1) / 2 - 1)) by lia, rangeProd_add,
    rangeProd_congr _ (fun _ => 1) (1 + ((n + 1) / 2 - 1)), rangeProd_one, Nat.mul_one]
  · apply rangeProd_congr
    intro i h1 h2
    rw [oddSieve_spec n i h1 (by lia)]
  · intro i h1 _
    rw [hf i (by lia), Nat.pow_zero, ite_self]

/-- `n choose k`, for `k ≤ n`, as the product of its prime powers `p ^ chooseExp p n k` over the
primes `p ≤ n`, found by the sieve of Eratosthenes on odd numbers. -/
@[expose, specialize] public def chooseKummer (n k : Nat) : GNat A :=
  mulNat (oddPowProd (oddSieve n) (fun i => chooseExpFast (2 * i + 1) n k) 1 ((n + 1) / 2 - 1))
    (2 ^ chooseExp 2 n k)

@[simp] public theorem toNat_chooseKummer (n k : Nat) (h : k ≤ n) :
    (chooseKummer n k : GNat A).toNat = Comb.choose n k := by
  rw [chooseKummer, toNat_mulNat, toNat_oddPowProd_sieve, choose_eq_oddProd n k h, Nat.mul_comm]
  · congr 1
    apply rangeProd_congr
    intro i _ _
    rw [chooseExpFast_eq _ _ _ h]
  · intro i hi
    rw [chooseExpFast_eq _ _ _ h, chooseExp, legendre_lt _ n hi, Nat.zero_sub, Nat.zero_sub]

/-- The product of the primes up to `n`, like GMP's `mpz_primorial_ui`: `2` times the product tree
of the odd primes, found by the sieve of Eratosthenes on odd numbers. -/
@[expose, specialize] public def primorial (n : Nat) : GNat A :=
  mulNat (oddPowProd (oddSieve n) (fun i => if 2 * i + 1 ≤ n then 1 else 0) 1 ((n + 1) / 2 - 1))
    (if 2 ≤ n then 2 else 1)

@[simp] public theorem toNat_primorial (n : Nat) :
    (primorial n : GNat A).toNat = Comb.primorial n := by
  rw [primorial, toNat_mulNat, toNat_oddPowProd_sieve, primorial_eq_oddProd, Nat.mul_comm]
  intro i hi
  rw [ite_eq_right (by lia)]

/--
The binomial coefficient `n choose k`, like GMP's `mpz_bin_uiui`. With `j` the smaller of `k` and
`n - k`: the product of its prime powers (`chooseKummer`), whose cost grows with `n`, when
`32 ≤ j` and `4 n² ≤ j³`; otherwise `n (n - 1) ⋯ (n - j + 1) / j!`, whose cost grows faster with
`j`. (The bound is where the two took the same time on x86-64, for `j` from `32` to `65536`.)
-/
@[expose, specialize] public def choose (n k : Nat) : GNat A :=
  if n < k then 0 else
  let j := min k (n - k)
  if 32 ≤ j && 4 * n * n ≤ j * j * j then chooseKummer n k else
  apProd (n - j + 1) 1 j / apProd 1 1 j

@[simp] public theorem toNat_choose (n k : Nat) : (choose n k : GNat A).toNat = Comb.choose n k := by
  unfold choose
  split
  · simp [choose_eq_zero n k (by assumption)]
  · have hk : k ≤ n := by lia
    simp only
    split
    · exact toNat_chooseKummer n k hk
    have key : Comb.choose n (min k (n - k)) = Comb.choose n k := by
      rcases Nat.le_total k (n - k) with h | h
      · rw [Nat.min_eq_left h]
      · rw [Nat.min_eq_right h, choose_symm _ _ hk]
    simp only [toNat_hDiv, toNat_apProd]
    rw [apProd_eq_choose _ _ (by lia), ← factorial_eq_apProd,
      Nat.mul_div_cancel _ (factorial_pos _), key]

/-- `(Fₙ, Fₙ₊₁)`, by doubling the index. -/
@[expose, specialize] public def fib2 (n : Nat) : GNat A × GNat A :=
  if _ : n = 0 then (0, 1) else
  let p := fib2 (n / 2)
  let c := p.1 * (p.2 + p.2 - p.1)
  let d := sqr p.1 + sqr p.2
  if n % 2 = 0 then (c, d) else (d, c + d)
termination_by n
decreasing_by lia

public theorem fib2_spec (n : Nat) :
    (fib2 n : GNat A × GNat A).1.toNat = Comb.fib n ∧
      (fib2 n : GNat A × GNat A).2.toNat = Comb.fib (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [fib2]
    split
    · subst_vars; simp [Comb.fib]
    · obtain ⟨h1, h2⟩ := ih (n / 2) (by lia)
      have ec := fib_two_mul (n / 2)
      have ed := fib_two_mul_add_one (n / 2)
      dsimp only
      split
      · rw [show 2 * (n / 2) = n by lia] at ec
        rw [show 2 * (n / 2) + 1 = n + 1 by lia] at ed
        simp only [toNat_hMul, toNat_hSub, toNat_hAdd, toNat_sqr, h1, h2]
        rw [ec, ed, Nat.two_mul]; exact ⟨rfl, rfl⟩
      · rw [show 2 * (n / 2) + 1 = n by lia] at ed
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
        rw [show 2 * ((m + 1) / 2) = m by lia] at ec
        simp only [toNat_hMul, toNat_hSub, toNat_hAdd, toNat_sqr, h1, h2]
        refine ⟨by rw [ed], ?_⟩
        rw [show m + 1 + 1 = m + 2 by lia, Comb.fib, ← Nat.two_mul, ← ec, ← ed]

/-- `Fₙ`, like GMP's `mpz_fib_ui`. -/
@[expose, specialize] public def fib (n : Nat) : GNat A := (fib2 n).1

@[simp] public theorem toNat_fib (n : Nat) : (fib n : GNat A).toNat = Comb.fib n := (fib2_spec n).1

/-- `Lₙ = 2 Fₙ₊₁ - Fₙ`, like GMP's `mpz_lucnum_ui`. -/
@[expose, specialize] public def lucas (n : Nat) : GNat A :=
  let p := fib2 n
  p.2 + p.2 - p.1

@[simp] public theorem toNat_lucas (n : Nat) : (lucas n : GNat A).toNat = Comb.lucas n := by
  have := lucas_add_fib n
  obtain ⟨h1, h2⟩ := fib2_spec (A := A) n
  simp only [lucas, toNat_hSub, toNat_hAdd, h1, h2]
  lia

/-- `(Fₙ, Fₙ₋₁)`, with `F₋₁ = 1`, like GMP's `mpz_fib2_ui`. -/
@[expose, specialize] public def fibPair (n : Nat) : GNat A × GNat A :=
  let p := fib2 n
  (p.1, p.2 - p.1)

public theorem fibPair_spec (n : Nat) :
    (fibPair n : GNat A × GNat A).1.toNat = Comb.fib n ∧
      (fibPair n : GNat A × GNat A).2.toNat = if n = 0 then 1 else Comb.fib (n - 1) := by
  obtain ⟨h1, h2⟩ := fib2_spec (A := A) n
  simp only [fibPair, toNat_hSub, h1, h2, true_and]
  rcases n with _ | m
  · rfl
  · rw [show m + 1 + 1 = m + 2 by lia, Comb.fib]; simp

/-- `(Lₙ, Lₙ₋₁)` for `n ≥ 1`, like GMP's `mpz_lucnum2_ui`: `2 Fₙ₊₁ - Fₙ` and `3 Fₙ - Fₙ₊₁`. -/
@[expose, specialize] public def lucasPair (n : Nat) : GNat A × GNat A :=
  let p := fib2 n
  (p.2 + p.2 - p.1, p.1 + p.1 + p.1 - p.2)

public theorem lucasPair_spec (n : Nat) (hn : 0 < n) :
    (lucasPair n : GNat A × GNat A).1.toNat = Comb.lucas n ∧
      (lucasPair n : GNat A × GNat A).2.toNat = Comb.lucas (n - 1) := by
  obtain ⟨h1, h2⟩ := fib2_spec (A := A) n
  simp only [lucasPair, toNat_hSub, toNat_hAdd, h1, h2]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  have l1 := lucas_add_fib (m + 1)
  have l0 := lucas_add_fib m
  rw [show m + 1 + 1 = m + 2 by lia, Comb.fib] at *
  rw [Nat.add_sub_cancel]
  constructor <;> lia

end GNat

namespace GInt

variable {A : Type} [C : NatLimbs A]

open GNat Internal

/--
The binomial coefficient of an integer `x` and `k`, like GMP's `mpz_bin_ui`: `x choose k` for
`x ≥ 0`, and `(-1)ᵏ (-x + k - 1 choose k)` for `x < 0`.
-/
@[expose, specialize] public def choose (x : GInt A) (k : Nat) : GInt A :=
  if x.isNeg then ofSign (k % 2 == 1) (GNat.choose (x.natAbs.toNat + k - 1) k)
  else nonneg (GNat.choose x.natAbs.toNat k)

theorem neg_one_pow (k : Nat) : ((-1 : Int) ^ k) = if k % 2 = 1 then -1 else 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Int.pow_succ, ih]; grind

public theorem toInt_choose (x : GInt A) (k : Nat) :
    (choose x k).toInt = if 0 ≤ x.toInt then (Comb.choose x.toInt.natAbs k : Int)
      else (-1) ^ k * Comb.choose (x.toInt.natAbs + k - 1) k := by
  unfold choose
  by_cases hn : x.isNeg = true
  · have := (isNeg_iff x).1 hn
    rw [ite_eq_left hn, ite_eq_right (by lia), Internal.toInt_ofSign, toNat_choose, toNat_natAbs, neg_one_pow]
    cases h : k % 2 == 1 <;> simp_all
  · have : 0 ≤ x.toInt := by
      have : ¬ x.toInt < 0 := fun h => hn ((isNeg_iff x).2 h)
      lia
    rw [ite_eq_right hn, ite_eq_left this, toInt_nonneg, toNat_choose, toNat_natAbs]

/--
`(z, k)` with `y = z fᵏ` and `f ∤ z`, for `|f| ≥ 2` and `y ≠ 0`, by squaring: if `f` divides `y`,
the factor `f²` removed from `y / f` `k` times leaves `z`, and `f` divides `z` at most once more.
-/
@[expose, specialize] public def removeSq (f y : GInt A) : GInt A × Nat :=
  if h : 2 ≤ f.natAbs.toNat ∧ y.natAbs.toNat ≠ 0 then
    let p := y.tdivMod f
    if p.2.isZero then
      let r := removeSq (f * f) p.1
      let q := r.1.tdivMod f
      if q.2.isZero then (q.1, 2 * r.2 + 2) else (r.1, 2 * r.2 + 1)
    else (y, 0)
  else (y, 0)
termination_by y.natAbs.toNat
decreasing_by
  have h1 := h.1
  have h2 := h.2
  rw [toNat_natAbs] at h1 h2
  rw [tdivMod_eq, toNat_natAbs, toInt_tdiv, Int.natAbs_tdiv, toNat_natAbs]
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h2) h1

theorem tdivMod_dvd {y f : GInt A} (hz : (y.tdivMod f).2.isZero = true) :
    y.toInt = (y.tdivMod f).1.toInt * f.toInt := by
  have hr : y.toInt.tmod f.toInt = 0 := by
    have := (isZero_iff (y.tdivMod f).2).1 hz
    rwa [tdivMod_eq, toInt_tmod] at this
  rw [tdivMod_eq, toInt_tdiv, Int.tdiv_mul_cancel_of_tmod_eq_zero hr]

theorem tdivMod_not_dvd {y f : GInt A} (hz : ¬ (y.tdivMod f).2.isZero = true) :
    ¬ f.toInt ∣ y.toInt := fun hd => hz (by
  rw [isZero_iff, tdivMod_eq, toInt_tmod]
  exact Int.tmod_eq_zero_of_dvd hd)

theorem removeSq_spec (f y : GInt A) :
    y.toInt = (removeSq f y).1.toInt * f.toInt ^ (removeSq f y).2 ∧
      (2 ≤ f.toInt.natAbs → y.toInt ≠ 0 → ¬ f.toInt ∣ (removeSq f y).1.toInt) := by
  fun_induction removeSq f y with
  | case1 f y h p hz r q hq ih =>
    have hy := tdivMod_dvd hz
    have hr := tdivMod_dvd hq
    obtain ⟨ih1, ih2⟩ := ih
    rw [toInt_hMul] at ih1 ih2
    refine ⟨?_, fun hf hy0 hd => ?_⟩
    · rw [hy, ih1, hr, Int.mul_pow, ← Int.pow_add, show 2 * r.2 + 2 = (r.2 + r.2) + 1 + 1 by lia,
        Int.pow_succ, Int.pow_succ]
      simp only [r, q, p]
      ac_rfl
    · have hp0 : (y.tdivMod f).1.toInt ≠ 0 := fun h0 => hy0 (by rw [hy, h0, Int.zero_mul])
      have hff : 2 ≤ (f.toInt * f.toInt).natAbs := by
        rw [Int.natAbs_mul]; exact Nat.le_trans hf (Nat.le_mul_of_pos_right _ (by lia))
      refine ih2 hff hp0 ?_
      rw [hr]; exact Int.mul_dvd_mul hd (Int.dvd_refl _)
  | case2 f y h p hz r q hq ih =>
    have hy := tdivMod_dvd hz
    obtain ⟨ih1, _⟩ := ih
    rw [toInt_hMul] at ih1
    refine ⟨?_, fun _ _ => tdivMod_not_dvd hq⟩
    rw [hy, ih1, Int.mul_pow, ← Int.pow_add, show 2 * r.2 + 1 = (r.2 + r.2) + 1 by lia,
      Int.pow_succ, Int.mul_assoc]
  | case3 f y h p hz =>
    exact ⟨by simp, fun _ _ => tdivMod_not_dvd hz⟩
  | case4 f y h =>
    refine ⟨by simp, fun hf hy0 _ => h ⟨?_, ?_⟩⟩
    · rw [toNat_natAbs]; exact hf
    · rw [toNat_natAbs]; lia

/--
`(y, k)` with `x = y fᵏ` and `k` as large as can be, like GMP's `mpz_remove`, for `|f| ≥ 2`: then
`f` does not divide `y` unless `x = 0`, where `(0, 0)`. `(x, 0)` for `|f| ≤ 1`.
-/
@[expose, specialize] public def remove (x f : GInt A) : GInt A × Nat := removeSq f x

public theorem remove_spec (x f : GInt A) :
    x.toInt = (remove x f).1.toInt * f.toInt ^ (remove x f).2 ∧
      (2 ≤ f.toInt.natAbs → x.toInt ≠ 0 → ¬ f.toInt ∣ (remove x f).1.toInt) :=
  removeSq_spec f x

end GInt

end MPN
