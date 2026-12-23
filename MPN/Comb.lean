/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Prime
public import MPN.Integer
import all MPN.Prime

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
multifactorials are such products, and so is a binomial coefficient: `n (n - 1) ⋯ (n - k + 1)`
divided by `k!`, with `k ≤ n - k`. The primorial is the product tree of the primes up to `n`,
found by the sieve of Eratosthenes. Fibonacci numbers are computed by doubling the index, from
`F₂ₖ = Fₖ (2 Fₖ₊₁ - Fₖ)` and `F₂ₖ₊₁ = Fₖ² + Fₖ₊₁²`, and Lucas numbers from them.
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

theorem filterProd_succ' (P : Nat → Bool) (lo k : Nat) :
    filterProd P lo (k + 1) = (if P lo then lo else 1) * filterProd P (lo + 1) k := by
  rw [Nat.add_comm, filterProd_add]; simp [filterProd]

theorem filterProd_congr (P Q : Nat → Bool) (lo k : Nat)
    (h : ∀ i, lo ≤ i → i < lo + k → P i = Q i) : filterProd P lo k = filterProd Q lo k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [filterProd, filterProd, ih (fun i h1 h2 => h i h1 (by lia)), h _ (by lia) (by lia)]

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

/-! ## Sieve of Eratosthenes -/

/-- `s` with `1` pushed `k` times. -/
@[expose] public def pushOnes (s : ByteArray) : Nat → ByteArray
  | 0 => s
  | k + 1 => pushOnes (s.push 1) k

theorem pushOnes_spec (s : ByteArray) (k : Nat) :
    (pushOnes s k).size = s.size + k ∧
      ∀ i, (pushOnes s k)[i]! = if i < s.size then s[i]! else if i < s.size + k then 1 else 0 := by
  induction k generalizing s with
  | zero =>
    refine ⟨rfl, fun i => ?_⟩
    simp only [pushOnes]
    split
    · rfl
    · rw [ite_eq_right (by lia)]
      exact getElem!_neg _ _ (by simp; lia)
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (s.push 1)
    refine ⟨by rw [pushOnes, h1, ByteArray.size_push]; lia, fun i => ?_⟩
    rw [pushOnes, h2, ByteArray.size_push, ByteArray.getElem!_push]
    grind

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

/-- Crosses out the multiples `m m, m (m + 1), …` up to `n` of each `m` with `m m ≤ n`. -/
@[expose] public def sieveLoop (s : ByteArray) (m n : Nat) : ByteArray :=
  if h : m * m ≤ n ∧ 0 < m then sieveLoop (cross s m (m * m) n) (m + 1) n else s
termination_by n + 1 - m
decreasing_by have := Nat.le_mul_self m; lia

/-- `i` has no divisor `d` with `2 ≤ d < M` and `d d ≤ i`. -/
def NoSmallDiv (M i : Nat) : Prop := ∀ d, 2 ≤ d → d < M → d * d ≤ i → ¬ d ∣ i

theorem sieveLoop_spec (s : ByteArray) (m n : Nat) (hm : 2 ≤ m)
    (hs : ∀ i, i ≤ n → i < s.size → (s[i]! = 0 ↔ ¬ NoSmallDiv m i)) :
    (sieveLoop s m n).size = s.size ∧ ∀ i, i ≤ n → i < s.size →
      ((sieveLoop s m n)[i]! = 0 ↔ ¬ ∀ d, 2 ≤ d → d * d ≤ i → ¬ d ∣ i) := by
  fun_induction sieveLoop s m n with
  | case1 s m h ih =>
    obtain ⟨c1, c2⟩ := cross_spec s m (m * m) n h.2
    have hs' : ∀ i, i ≤ n → i < (cross s m (m * m) n).size →
        ((cross s m (m * m) n)[i]! = 0 ↔ ¬ NoSmallDiv (m + 1) i) := by
      intro i hin hi
      rw [c1] at hi
      rw [c2 i hi, hs i hin hi]
      unfold NoSmallDiv
      constructor
      · rintro (h0 | ⟨h1, _, h3⟩)
        · intro H; exact h0 fun d hd1 hd2 => H d hd1 (by lia)
        · intro H
          refine H m hm (by lia) h1 ?_
          have : i = (i - m * m) + m * m := by lia
          rw [this]; exact Nat.dvd_add h3 (Nat.dvd_mul_left m m)
      · intro H
        by_cases H' : ∀ d, 2 ≤ d → d < m → d * d ≤ i → ¬ d ∣ i
        · right
          refine Classical.byContradiction fun hn => H fun d hd1 hd2 hd3 hd4 => ?_
          rcases Nat.lt_or_ge d m with hlt | hge
          · exact H' d hd1 hlt hd3 hd4
          · obtain rfl : d = m := by lia
            exact hn ⟨hd3, hin, Nat.dvd_sub hd4 (Nat.dvd_mul_left d d)⟩
        · left; exact H'
    obtain ⟨l1, l2⟩ := ih (by lia) hs'
    exact ⟨by rw [l1, c1], fun i h1 h2 => l2 i h1 (by rw [c1]; exact h2)⟩
  | case2 s m h =>
    refine ⟨rfl, fun i hin hi => ?_⟩
    rw [hs i hin hi]
    unfold NoSmallDiv
    constructor
    · intro H H'; exact H fun d hd1 _ hd3 => H' d hd1 hd3
    · intro H H'
      apply H
      intro d hd1 hd3
      rcases Nat.lt_or_ge d m with hlt | hge
      · exact H' d hd1 hlt hd3
      · exfalso
        have : m * m ≤ d * d := Nat.mul_le_mul hge hge
        exact h ⟨by lia, by lia⟩

/-- `2 ≤ i` without a divisor `d` with `2 ≤ d` and `d d ≤ i` is prime. -/
theorem trialPrime_iff_noDiv (i : Nat) :
    Prime.trialPrime i = true ↔ 2 ≤ i ∧ ∀ d, 2 ≤ d → d * d ≤ i → ¬ d ∣ i := by
  rw [Prime.trialPrime, Bool.and_eq_true, decide_eq_true_iff, Prime.noDivFrom_spec _ _ (by decide)]
  constructor
  · rintro ⟨h2, H⟩
    exact ⟨h2, fun d hd hdi hdv => H d hd (by lia) hdi (Nat.mod_eq_zero_of_dvd hdv)⟩
  · rintro ⟨h2, H⟩
    exact ⟨h2, fun d hd _ hdi hm => H d hd hdi (Nat.dvd_of_mod_eq_zero hm)⟩

/-- The sieve of Eratosthenes up to `n`: byte `i ≤ n` is `0` when `i` has a divisor `d ≥ 2` with
`d d ≤ i`, and `1` otherwise. -/
@[expose] public def sieve (n : Nat) : ByteArray := sieveLoop (pushOnes (ByteArray.emptyWithCapacity (n + 1)) (n + 1)) 2 n

theorem sieve_spec (n i : Nat) (hi : i ≤ n) :
    ((2 ≤ i && (sieve n)[i]! != 0) = true) ↔ Prime.trialPrime i = true := by
  have e0 : (ByteArray.emptyWithCapacity (n + 1)).size = 0 := rfl
  obtain ⟨p1, p2⟩ := pushOnes_spec (ByteArray.emptyWithCapacity (n + 1)) (n + 1)
  rw [e0, Nat.zero_add] at p1 p2
  have hs : ∀ j, j ≤ n → j < (pushOnes (ByteArray.emptyWithCapacity (n + 1)) (n + 1)).size →
      ((pushOnes (ByteArray.emptyWithCapacity (n + 1)) (n + 1))[j]! = 0 ↔ ¬ NoSmallDiv 2 j) := by
    intro j hj _
    rw [p2, ite_eq_right (by lia), ite_eq_left (by lia)]
    simp only [NoSmallDiv]
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; exact absurd (fun d hd1 hd2 => absurd hd2 (by lia)) h
  obtain ⟨_, q2⟩ := sieveLoop_spec _ 2 n (by lia) hs
  have := q2 i hi (by rw [p1]; lia)
  rw [trialPrime_iff_noDiv, Bool.and_eq_true, decide_eq_true_iff, bne_iff_ne, ne_eq]
  unfold sieve
  rw [this, Classical.not_not]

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

/-- The binomial coefficient `n choose k`, like GMP's `mpz_bin_uiui`: `n (n - 1) ⋯ (n - k + 1) / k!`
for the smaller of `k` and `n - k`. -/
@[expose, specialize] public def choose (n k : Nat) : GNat A :=
  if n < k then 0 else
  let j := min k (n - k)
  apProd (n - j + 1) 1 j / apProd 1 1 j

@[simp] public theorem toNat_choose (n k : Nat) : (choose n k : GNat A).toNat = Comb.choose n k := by
  unfold choose
  split
  · simp [choose_eq_zero n k (by assumption)]
  · have hk : k ≤ n := by lia
    have key : Comb.choose n (min k (n - k)) = Comb.choose n k := by
      rcases Nat.le_total k (n - k) with h | h
      · rw [Nat.min_eq_left h]
      · rw [Nat.min_eq_right h, choose_symm _ _ hk]
    simp only [toNat_hDiv, toNat_apProd]
    rw [apProd_eq_choose _ _ (by lia), ← factorial_eq_apProd,
      Nat.mul_div_cancel _ (factorial_pos _), key]

/-- The product of the `i` in `[lo, lo + k)` with `2 ≤ i` and a nonzero byte `i` in `s`. -/
@[expose, specialize] public def sieveLeaf (s : ByteArray) (lo : Nat) : Nat → GNat A → GNat A
  | 0, acc => acc
  | k + 1, acc =>
    sieveLeaf s (lo + 1) k (if 2 ≤ lo && s[lo]! != 0 then mulNat acc lo else acc)

/-- `sieveLeaf` as a product tree. -/
@[expose, specialize] public def sieveProd (s : ByteArray) (lo k : Nat) : GNat A :=
  if k ≤ 256 then sieveLeaf s lo k 1 else
  sieveProd s lo (k / 2) * sieveProd s (lo + k / 2) (k - k / 2)
termination_by k

theorem toNat_sieveLeaf (s : ByteArray) (lo k : Nat) (acc : GNat A) :
    (sieveLeaf s lo k acc).toNat = acc.toNat * filterProd (fun i => 2 ≤ i && s[i]! != 0) lo k := by
  induction k generalizing lo acc with
  | zero => simp [sieveLeaf, filterProd]
  | succ k ih =>
    rw [sieveLeaf, ih, filterProd_succ', ← Nat.mul_assoc]
    congr 1
    split <;> simp_all

theorem toNat_sieveProd (s : ByteArray) (lo k : Nat) :
    (sieveProd s lo k : GNat A).toNat = filterProd (fun i => 2 ≤ i && s[i]! != 0) lo k := by
  induction k using Nat.strongRecOn generalizing lo with
  | ind k ih =>
    rw [sieveProd]
    split
    · rw [toNat_sieveLeaf]; simp
    · rw [toNat_hMul, ih _ (by lia), ih _ (by lia), ← filterProd_add,
        show k / 2 + (k - k / 2) = k by lia]

/-- The product of the primes up to `n`, like GMP's `mpz_primorial_ui`. -/
@[expose, specialize] public def primorial (n : Nat) : GNat A := sieveProd (sieve n) 0 (n + 1)

@[simp] public theorem toNat_primorial (n : Nat) :
    (primorial n : GNat A).toNat = Comb.primorial n := by
  rw [primorial, toNat_sieveProd, Comb.primorial]
  apply filterProd_congr
  intro i _ hi
  have := sieve_spec n i (by lia)
  cases h1 : (2 ≤ i && (sieve n)[i]! != 0) <;> cases h2 : Prime.trialPrime i <;> simp_all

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
