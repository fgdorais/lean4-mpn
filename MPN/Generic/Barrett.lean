/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Generic.Ops

/-!
# Division by a reciprocal, at any base

Barrett's division of `x` by an `n`-limb divisor `d` with `μ ≈ B²ⁿ / d`: the quotient estimate
`q = ⌊⌊x / Bⁿ⁻¹⌋ μ / Bⁿ⁺¹⌋` costs one product, the remainder `x - q d` another, and a good `μ`
leaves `q` at most a few units below the quotient. Longer dividends are divided `n` limbs at a
time (`divBlocks`). The reciprocal comes from Newton's iteration on the top half of `d`
(`recip`), at about the cost of a product.

None of the estimates needs a proof: `fixQuot` checks every quotient estimate exactly against
`x = q d + r` with `0 ≤ r < d`, corrects it a few units up or down, and falls back to the slow
division of `NatOps` when it is further off. The specifications therefore hold for any `μ`;
the quality of `μ` only decides how fast they are met.

`divMuW` saves part of the remainder's product. When `d μ ≤ B²ⁿ < d (μ + 5)` for a normalized `d`,
the remainder `x - q d` is less than `7 d`, so it is its residue modulo `B^N - 1` for `N > n`, which
`mulMod`, a wrapped product, computes faster (`barrettW`). That bound on `μ` is checked rather than
assumed: `recipG` makes every Newton step with a wrapped product `d μₕ`, whose error term
`e = B^(n+h) - d μₕ` is less than `Bⁿ⁺¹` when `μₕ` is good, hence exact modulo `B^N - 1`; the
step then checks its own result (`recipG_spec`). When a check fails, `divMuW` is `divMu`.

`divQMuW` computes the quotient alone. Barrett's estimate of the quotient of `x B`, one limb more,
decides `⌊x / d⌋` without the last block's remainder unless its last limb is within 7 of `B`
(`divQBlocksW`); then it divides as `divMuW`.
-/

namespace MPN

/-! ## Inequalities of the checked reciprocal -/

/-- The Barrett estimate is at most 6 below the quotient, for a good reciprocal. -/
private theorem barrett_bound {P n x d μ : Nat} (hP : 2 ≤ P) (hn : 1 ≤ n) (hnorm : P ^ n ≤ 2 * d)
    (hA : d * μ ≤ P ^ (2 * n)) (hB : P ^ (2 * n) < d * (μ + 5)) (hx : x < P ^ (2 * n)) :
    x / P ^ (n - 1) * μ / P ^ (n + 1) * d ≤ x ∧
      x < (x / P ^ (n - 1) * μ / P ^ (n + 1) + 7) * d := by
  generalize hS : P ^ (n - 1) = S
  generalize hT : P ^ (n + 1) = T
  generalize hU : P ^ (2 * n) = U at hA hB hx
  have hST : S * T = U := by
    rw [← hS, ← hT, ← hU, ← Nat.pow_add]; congr 1; lia -filterFacts +splitMatch
  have hS0 : 0 < S := by rw [← hS]; exact Nat.pow_pos (by lia -filterFacts +splitMatch)
  have hT0 : 0 < T := by rw [← hT]; exact Nat.pow_pos (by lia -filterFacts +splitMatch)
  have hSd : S ≤ d := by
    have : P ^ n = P * S := by rw [← hS, ← Nat.pow_succ']; congr 1; lia -filterFacts +splitMatch
    have := Nat.mul_le_mul_right S hP
    lia -filterFacts +splitMatch
  have hd0 : 0 < d := by lia -filterFacts +splitMatch
  generalize hx₁ : x / S = x₁
  have e₁ : x₁ * S ≤ x := by rw [← hx₁]; exact Nat.div_mul_le_self x S
  have e₂ : x < (x₁ + 1) * S := by
    have := Nat.lt_mul_div_succ x hS0; rw [hx₁, Nat.mul_comm] at this; exact this
  generalize hq : x₁ * μ / T = q
  have f₁ : q * T ≤ x₁ * μ := by rw [← hq]; exact Nat.div_mul_le_self _ T
  have f₂ : x₁ * μ < (q + 1) * T := by
    have := Nat.lt_mul_div_succ (x₁ * μ) hT0
    rw [hq] at this; rw [Nat.mul_comm (q + 1) T]; exact this
  constructor
  · -- `q d U ≤ x U`.
    have g₁ : q * d * U ≤ x * U := by
      calc q * d * U = q * T * (d * S) := by rw [← hST]; grind
        _ ≤ x₁ * μ * (d * S) := Nat.mul_le_mul_right _ f₁
        _ = x₁ * S * (d * μ) := by grind
        _ ≤ x₁ * S * U := Nat.mul_le_mul_left _ hA
        _ ≤ x * U := Nat.mul_le_mul_right _ e₁
    exact Nat.le_of_mul_le_mul_right g₁ (by lia -filterFacts +splitMatch)
  · -- `x U < ((q + 1) d + S + 5 d) U`.
    have g₁ : x * U ≤ x * (d * μ) + 5 * (x * d) := by
      calc x * U ≤ x * (d * (μ + 5)) := Nat.mul_le_mul_left x (Nat.le_of_lt hB)
        _ = x * (d * μ) + 5 * (x * d) := by grind
    have g₂ : x * (d * μ) < (q + 1) * d * U + S * U := by
      calc x * (d * μ) ≤ (x₁ + 1) * S * (d * μ) := Nat.mul_le_mul_right _ (Nat.le_of_lt e₂)
        _ = x₁ * μ * (d * S) + S * (d * μ) := by grind
        _ < (q + 1) * T * (d * S) + S * (d * μ) :=
          Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right f₂ (Nat.mul_pos hd0 hS0)) _
        _ ≤ (q + 1) * T * (d * S) + S * U := Nat.add_le_add_left (Nat.mul_le_mul_left _ hA) _
        _ = (q + 1) * d * U + S * U := by rw [← hST]; grind
    have g₃ : 5 * (x * d) < 5 * d * U := by
      have := Nat.mul_lt_mul_of_pos_right hx hd0
      lia -filterFacts +splitMatch
    have g₄ : x * U < ((q + 1) * d + S + 5 * d) * U := by
      rw [Nat.add_mul, Nat.add_mul]
      lia -filterFacts +splitMatch
    have := Nat.lt_of_mul_lt_mul_right g₄
    rw [Nat.add_mul]
    lia -filterFacts +splitMatch

/-- Barrett's estimate from the reciprocal of the top limbs is at most 7 below the quotient. -/
private theorem trunc_bound {P n k x d μ : Nat} (hP : 8 ≤ P) (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (hd : d < P ^ n) (hnorm : P ^ n ≤ 2 * d)
    (hA : (d / P ^ (n - k - 1) + 1) * μ ≤ P ^ (2 * (k + 1)))
    (hB : P ^ (2 * (k + 1)) < (d / P ^ (n - k - 1) + 1) * (μ + 5)) (hx : x < 2 * P ^ k * d) :
    x / P ^ (n - 1) * μ / P ^ (k + 2) * d ≤ x ∧
      x < (x / P ^ (n - 1) * μ / P ^ (k + 2) + 8) * d := by
  generalize hS : P ^ (n - k - 1) = S at hA hB
  have hS0 : 0 < S := by rw [← hS]; exact Nat.pow_pos (by lia -filterFacts +splitMatch)
  have hPn1 : P ^ (n - 1) = S * P ^ k := by rw [← hS, ← Nat.pow_add]; congr 1; lia -filterFacts +splitMatch
  have hPn : P ^ n = S * P ^ k * P := by rw [← hPn1, ← Nat.pow_succ]; congr 1; lia -filterFacts +splitMatch
  have hT : P ≤ P ^ k := by
    have := Nat.pow_le_pow_right (show 0 < P by lia -filterFacts +splitMatch) hk; rwa [Nat.pow_one] at this
  have hP2 : P ^ (2 * (k + 1)) = P ^ k * P * (P ^ k * P) := by
    rw [show 2 * (k + 1) = (k + 1) + (k + 1) by lia -filterFacts +splitMatch, Nat.pow_add, Nat.pow_succ]
  have hP3 : P ^ (k + 1) = P ^ k * P := Nat.pow_succ ..
  have hP4 : P ^ (k + 2) = P ^ k * P * P := by rw [Nat.pow_succ, Nat.pow_succ]
  -- The estimate from `X = ⌊x / S⌋` by `D`.
  have hXq : x / P ^ (n - 1) = x / S / P ^ (k + 1 - 1) := by
    rw [hPn1, Nat.div_div_eq_div_mul, show k + 1 - 1 = k by lia -filterFacts +splitMatch]
  rw [hXq, show k + 2 = k + 1 + 1 by lia -filterFacts +splitMatch]
  rw [hPn] at hd hnorm
  rw [hP2] at hA hB
  generalize hTk : P ^ k = T at *
  generalize hD : d / S + 1 = D at hA hB
  -- `D` bounds `d` from above, by less than `S`.
  have hdm := Nat.div_add_mod d S
  have hmS := Nat.mod_lt d hS0
  have hDS : D * S = S * (d / S) + S := by rw [← hD]; grind
  have hd₁ : d < D * S := by lia -filterFacts +splitMatch
  have hd₂ : D * S ≤ d + S := by lia -filterFacts +splitMatch
  -- `D` is normalized: `S T P ≤ 2 d < 2 D S`.
  have hnormD : P ^ (k + 1) ≤ 2 * D := by
    rw [hP3]
    have h₁ : S * (T * P) < S * (2 * D) := by
      have e₁ : S * (T * P) = S * T * P := by grind
      have e₂ : S * (2 * D) = 2 * (D * S) := by grind
      lia -filterFacts +splitMatch
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left h₁)
  -- `⌊x / S⌋ < 2 T² P ≤ (T P)²`.
  have hX : x / S < P ^ (2 * (k + 1)) := by
    rw [hP2, Nat.div_lt_iff_lt_mul hS0]
    have h₁ : 2 * T * d < 2 * T * (S * T * P) := Nat.mul_lt_mul_of_pos_left hd (by lia -filterFacts +splitMatch)
    have h₂ : T * T * P * 2 ≤ T * T * P * P := Nat.mul_le_mul_left _ (by lia -filterFacts +splitMatch)
    have e₁ : 2 * T * (S * T * P) = T * T * P * 2 * S := by grind
    have e₂ : T * P * (T * P) * S = T * T * P * P * S := by grind
    have h₃ := Nat.mul_le_mul_right S h₂
    lia -filterFacts +splitMatch
  rw [hP2] at hX
  have hB' : T * P * (T * P) < D * (μ + 5) := hB
  obtain ⟨b₁, b₂⟩ := barrett_bound (n := k + 1) (x := x / S) (show 2 ≤ P by lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch)
    hnormD (by rw [hP2]; exact hA) (by rw [hP2]; exact hB') (by rw [hP2]; exact hX)
  generalize x / S / P ^ (k + 1 - 1) * μ / P ^ (k + 1 + 1) = q at *
  have hxS₁ : x / S * S ≤ x := Nat.div_mul_le_self x S
  have hxS₂ : x < (x / S + 1) * S := by
    have := Nat.lt_mul_div_succ x hS0; rw [Nat.mul_comm] at this; exact this
  generalize x / S = X at *
  -- `q d ≤ q D S ≤ X S ≤ x`.
  have c₁ : q * d ≤ x := by
    have : q * d ≤ q * D * S := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_of_lt hd₁)
    have := Nat.mul_le_mul_right S b₁
    lia -filterFacts +splitMatch
  refine ⟨c₁, ?_⟩
  -- `x < (X + 1) S ≤ (q + 7) D S ≤ (q + 7) (d + S)`, and `(q + 7) S ≤ d`.
  have hq : q < 2 * T := by
    have : q * d < 2 * T * d := Nat.lt_of_le_of_lt c₁ hx
    exact Nat.lt_of_mul_lt_mul_right this
  have c₂ : x < (q + 7) * D * S := by
    have : (X + 1) * S ≤ (q + 7) * D * S := Nat.mul_le_mul_right S (by lia -filterFacts +splitMatch)
    lia -filterFacts +splitMatch
  have c₃ : (q + 7) * D * S ≤ (q + 7) * d + (q + 7) * S := by
    rw [Nat.mul_assoc, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ hd₂
  have c₄ : (q + 7) * S ≤ d := by
    have h₁ : (q + 7) * S ≤ (2 * T + 6) * S := Nat.mul_le_mul_right S (by lia -filterFacts +splitMatch)
    have h₂ : S * T * 8 ≤ S * T * P := Nat.mul_le_mul_left _ hP
    have h₃ : S * 8 ≤ S * T := Nat.mul_le_mul_left _ (by lia -filterFacts +splitMatch)
    have e₁ : (2 * T + 6) * S = 2 * (S * T) + 6 * S := by grind
    lia -filterFacts +splitMatch
  rw [Nat.add_mul (q + 7) 1, Nat.one_mul] at *
  lia -filterFacts +splitMatch

/-- The floors of the Newton correction `δ = ⌊μₕ ⌊e / Bᵗ⌋ / Bʰ⁺²⌋`, with `t + h + 2 = 2 h`. -/
private theorem newton_floors {P t h μh e : Nat} (hP : 2 ≤ P) (ht : t + 2 = h) :
    μh * (e / P ^ t) / P ^ (h + 2) * P ^ (2 * h) ≤ μh * e ∧
      μh * e < (μh * (e / P ^ t) / P ^ (h + 2) + 1) * P ^ (2 * h) + μh * P ^ t := by
  have hU : P ^ (2 * h) = P ^ (h + 2) * P ^ t := by rw [← Nat.pow_add]; congr 1; lia -filterFacts +splitMatch
  have hT0 : 0 < P ^ t := Nat.pow_pos (by lia -filterFacts +splitMatch)
  have hH0 : 0 < P ^ (h + 2) := Nat.pow_pos (by lia -filterFacts +splitMatch)
  generalize hE : e / P ^ t = E at *
  have e₁ : E * P ^ t ≤ e := by rw [← hE]; exact Nat.div_mul_le_self e _
  have e₂ : e < (E + 1) * P ^ t := by
    have := Nat.lt_mul_div_succ e hT0; rw [hE] at this; rw [Nat.mul_comm (E + 1)]; exact this
  generalize hδ : μh * E / P ^ (h + 2) = δ
  have f₁ : δ * P ^ (h + 2) ≤ μh * E := by rw [← hδ]; exact Nat.div_mul_le_self _ _
  have f₂ : μh * E < (δ + 1) * P ^ (h + 2) := by
    have := Nat.lt_mul_div_succ (μh * E) hH0; rw [hδ] at this
    rw [Nat.mul_comm (δ + 1)]; exact this
  rw [hU]
  generalize P ^ (h + 2) = H at *
  generalize P ^ t = T at *
  constructor
  · calc δ * (H * T) = δ * H * T := by rw [Nat.mul_assoc]
      _ ≤ μh * E * T := Nat.mul_le_mul_right _ f₁
      _ = μh * (E * T) := by rw [Nat.mul_assoc]
      _ ≤ μh * e := Nat.mul_le_mul_left _ e₁
  · calc μh * e ≤ μh * ((E + 1) * T) := Nat.mul_le_mul_left _ (Nat.le_of_lt e₂)
      _ = μh * E * T + μh * T := by grind
      _ < (δ + 1) * H * T + μh * T :=
          Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right f₂ hT0) _
      _ = (δ + 1) * (H * T) + μh * T := by rw [Nat.mul_assoc]

/-- The Newton step when `d μₕ ≤ B^(n+h)`: the reciprocal from below, within 4. -/
private theorem newton_pos {P n k h d μh e : Nat} (hP : 2 ≤ P) (hkh : k + h = n)
    (h2 : n + 2 ≤ 2 * h) (hh : 2 ≤ h) (hnorm : P ^ n ≤ 2 * d) (he : d * μh + e = P ^ (n + h))
    (heb : e < P ^ (n + 1)) :
    d * (μh * P ^ k + μh * (e / P ^ (h - 2)) / P ^ (h + 2)) ≤ P ^ (2 * n) ∧
      P ^ (2 * n) < d * (μh * P ^ k + μh * (e / P ^ (h - 2)) / P ^ (h + 2) + 4) := by
  obtain ⟨f₁, f₂⟩ := newton_floors (μh := μh) (e := e) hP (show h - 2 + 2 = h by lia -filterFacts +splitMatch)
  generalize μh * (e / P ^ (h - 2)) / P ^ (h + 2) = δ at *
  have hQ : P ^ (n + h) = P ^ (2 * h) * P ^ k := by rw [← Nat.pow_add]; congr 1; lia -filterFacts +splitMatch
  have h2n : P ^ (2 * n) = P ^ (n + h) * P ^ k := by rw [← Nat.pow_add]; congr 1; lia -filterFacts +splitMatch
  have hQt : P ^ (n + h) * P ^ (h - 2) = P ^ (2 * h) * P ^ (n - 2) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; lia -filterFacts +splitMatch
  have hn2 : P ^ (n - 2) ≤ d := by
    have : P ^ n = P ^ (n - 2) * (P * P) := by
      rw [← Nat.pow_two, ← Nat.pow_add]; congr 1; lia -filterFacts +splitMatch
    have := Nat.mul_le_mul_left (P ^ (n - 2)) (Nat.mul_le_mul hP hP)
    lia -filterFacts +splitMatch
  have he2 : e * e < P ^ (2 * h) * (2 * d) := by
    have h₁ : e * e < P ^ (n + 1) * P ^ (n + 1) := Nat.mul_lt_mul'' heb heb
    have h₂ : P ^ (n + 1) * P ^ (n + 1) ≤ P ^ (2 * h) * P ^ n := by
      rw [← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch)
    have h₃ := Nat.mul_le_mul_left (P ^ (2 * h)) hnorm
    lia -filterFacts +splitMatch
  have hU0 : 0 < P ^ (2 * h) := Nat.pow_pos (by lia -filterFacts +splitMatch)
  rw [h2n, ← he]
  generalize P ^ (2 * h) = U at *
  generalize P ^ k = K at *
  generalize P ^ (n + h) = Q at *
  generalize P ^ (h - 2) = T at *
  generalize P ^ (n - 2) = R at *
  subst hQ
  -- `d δ U ≤ d μₕ e ≤ Q e = U K e`, and `U K e < U (d (δ + 1) + d + 2 d)`.
  have hA : d * δ * U ≤ U * K * e := by
    calc d * δ * U = d * (δ * U) := by rw [Nat.mul_assoc]
      _ ≤ d * (μh * e) := Nat.mul_le_mul_left _ f₁
      _ = (d * μh) * e := by rw [Nat.mul_assoc]
      _ ≤ (d * μh + e) * e := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      _ = U * K * e := by rw [he]
  have hdK : d * δ ≤ K * e := by
    have : d * δ * U ≤ K * e * U := by rw [Nat.mul_comm (K * e), ← Nat.mul_assoc]; exact hA
    exact Nat.le_of_mul_le_mul_right this hU0
  have hB : U * K * e < U * (d * (δ + 1) + d + 2 * d) := by
    have g₁ : d * (μh * e) < d * ((δ + 1) * U + μh * T) := Nat.mul_lt_mul_of_pos_left f₂ (by lia -filterFacts +splitMatch)
    have g₂ : d * μh * T ≤ U * d := by
      calc d * μh * T ≤ (d * μh + e) * T := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        _ = U * K * T := by rw [he]
        _ = U * R := hQt
        _ ≤ U * d := Nat.mul_le_mul_left _ hn2
    have g₃ : d * μh * e + e * e = U * K * e := by rw [← Nat.add_mul, he]
    have g₄ : d * ((δ + 1) * U + μh * T) = d * (δ + 1) * U + d * μh * T := by grind
    have g₅ : U * (d * (δ + 1) + d + 2 * d) = d * (δ + 1) * U + U * d + U * (2 * d) := by grind
    rw [Nat.mul_assoc d μh e] at g₃
    lia -filterFacts +splitMatch
  constructor
  · calc d * (μh * K + δ) = d * μh * K + d * δ := by grind
      _ ≤ d * μh * K + K * e := Nat.add_le_add_left hdK _
      _ = (d * μh + e) * K := by grind
  · have hKe : K * e < d * δ + 4 * d := by
      have : K * e * U < (d * (δ + 1) + d + 2 * d) * U := by
        rw [Nat.mul_comm (K * e), ← Nat.mul_assoc, Nat.mul_comm _ U]; exact hB
      have := Nat.lt_of_mul_lt_mul_right this
      lia -filterFacts +splitMatch
    calc (d * μh + e) * K = d * μh * K + K * e := by grind
      _ < d * μh * K + (d * δ + 4 * d) := Nat.add_lt_add_left hKe _
      _ = d * (μh * K + δ + 4) := by grind

/-- The Newton step when `d μₕ > B^(n+h)`: the reciprocal, less one, from below, within 5. -/
private theorem newton_neg {P n k h d μh e : Nat} (hP : 2 ≤ P) (hkh : k + h = n)
    (h2 : n + 2 ≤ 2 * h) (hh : 2 ≤ h) (hnorm : P ^ n ≤ 2 * d) (he : d * μh = P ^ (n + h) + e)
    (heb : e < P ^ (n + 1))
    (hc : μh * (e / P ^ (h - 2)) / P ^ (h + 2) + 2 ≤ μh * P ^ k) :
    d * (μh * P ^ k - (μh * (e / P ^ (h - 2)) / P ^ (h + 2) + 1) - 1) ≤ P ^ (2 * n) ∧
      P ^ (2 * n) < d * (μh * P ^ k - (μh * (e / P ^ (h - 2)) / P ^ (h + 2) + 1) - 1 + 5) := by
  obtain ⟨f₁, f₂⟩ := newton_floors (μh := μh) (e := e) hP (show h - 2 + 2 = h by lia -filterFacts +splitMatch)
  generalize μh * (e / P ^ (h - 2)) / P ^ (h + 2) = δ at *
  have hQ : P ^ (n + h) = P ^ (2 * h) * P ^ k := by rw [← Nat.pow_add]; congr 1; lia -filterFacts +splitMatch
  have h2n : P ^ (2 * n) = P ^ (n + h) * P ^ k := by rw [← Nat.pow_add]; congr 1; lia -filterFacts +splitMatch
  have hQt : P ^ (n + h) * P ^ (h - 2) = P ^ (2 * h) * P ^ (n - 2) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; lia -filterFacts +splitMatch
  have hn2 : 2 * P ^ (n - 2) ≤ d := by
    have : P ^ n = P ^ (n - 2) * (P * P) := by
      rw [← Nat.pow_two, ← Nat.pow_add]; congr 1; lia -filterFacts +splitMatch
    have := Nat.mul_le_mul_left (P ^ (n - 2)) (Nat.mul_le_mul hP hP)
    lia -filterFacts +splitMatch
  have heQ : e ≤ P ^ (n + h) := Nat.le_of_lt (Nat.lt_of_lt_of_le heb
    (Nat.pow_le_pow_right (by lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch)))
  have he2 : e * e < P ^ (2 * h) * (2 * d) := by
    have h₁ : e * e < P ^ (n + 1) * P ^ (n + 1) := Nat.mul_lt_mul'' heb heb
    have h₂ : P ^ (n + 1) * P ^ (n + 1) ≤ P ^ (2 * h) * P ^ n := by
      rw [← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch)
    have h₃ := Nat.mul_le_mul_left (P ^ (2 * h)) hnorm
    lia -filterFacts +splitMatch
  have hU0 : 0 < P ^ (2 * h) := Nat.pow_pos (by lia -filterFacts +splitMatch)
  rw [h2n]
  generalize P ^ (2 * h) = U at *
  generalize P ^ k = K at *
  generalize P ^ (n + h) = Q at *
  generalize P ^ (h - 2) = T at *
  generalize P ^ (n - 2) = R at *
  subst hQ
  have g₀ : d * μh * e = U * K * e + e * e := by rw [he]; grind
  constructor
  · -- `K e ≤ d (δ + 2)`.
    have hKe : K * e ≤ d * (δ + 2) := by
      have g₁ : d * (μh * e) < d * ((δ + 1) * U + μh * T) :=
        Nat.mul_lt_mul_of_pos_left f₂ (by lia -filterFacts +splitMatch)
      have g₂ : d * μh * T ≤ U * d := by
        calc d * μh * T = (U * K + e) * T := by rw [he]
          _ ≤ (U * K + U * K) * T := Nat.mul_le_mul_right _ (Nat.add_le_add_left heQ _)
          _ = 2 * (U * K * T) := by grind
          _ = 2 * (U * R) := by rw [hQt]
          _ ≤ U * d := by
            have := Nat.mul_le_mul_left U hn2
            grind
      have g₃ : d * ((δ + 1) * U + μh * T) = d * (δ + 1) * U + d * μh * T := by grind
      rw [← Nat.mul_assoc] at g₁
      have : K * e * U < (d * (δ + 2)) * U := by
        have e₁ : K * e * U = U * K * e := by grind
        have e₂ : d * (δ + 2) * U = d * (δ + 1) * U + U * d := by grind
        lia -filterFacts +splitMatch
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right this)
    have e₁ : d * (μh * K - (δ + 1) - 1) = d * μh * K - d * (δ + 2) := by
      rw [Nat.sub_sub, Nat.mul_sub, ← Nat.mul_assoc]
    rw [e₁, he]
    have : (U * K + e) * K = U * K * K + K * e := by grind
    lia -filterFacts +splitMatch
  · -- `d δ < K e + 2 d`.
    have hdδ : d * δ < K * e + 2 * d := by
      have g₁ : d * (δ * U) ≤ d * (μh * e) := Nat.mul_le_mul_left _ f₁
      have : d * δ * U < (K * e + 2 * d) * U := by
        have e₁ : d * (δ * U) = d * δ * U := by rw [Nat.mul_assoc]
        have e₂ : (K * e + 2 * d) * U = U * K * e + U * (2 * d) := by grind
        rw [← Nat.mul_assoc] at g₁
        lia -filterFacts +splitMatch
      exact Nat.lt_of_mul_lt_mul_right this
    have e₁ : μh * K - (δ + 1) - 1 + 5 = μh * K - δ + 3 := by lia -filterFacts +splitMatch
    rw [e₁, Nat.mul_add, Nat.mul_sub, ← Nat.mul_assoc, he]
    have : (U * K + e) * K = U * K * K + K * e := by grind
    lia -filterFacts +splitMatch

/-- One fold modulo `P - 1`: `x ≡ x % P + x / P`. -/
private theorem fold_mod {x P : Nat} (hP : 2 ≤ P) : (x % P + x / P) % (P - 1) = x % (P - 1) := by
  have h := Nat.div_add_mod x P
  generalize x / P = q at *
  generalize x % P = r at *
  subst h
  rw [show P * q + r = (r + q) + q * (P - 1) by
    rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm q P]
    have : q ≤ P * q := Nat.le_mul_of_pos_left _ (by lia -filterFacts +splitMatch)
    lia -filterFacts +splitMatch, Nat.add_mul_mod_self_right]

/-- `a - b` from the residues of `a` and `b`, when it is less than the modulus. -/
private theorem sub_of_mod {a b M : Nat} (hba : b ≤ a) (hlt : a - b < M) :
    a - b = if b % M ≤ a % M then a % M - b % M else a % M + M - b % M := by
  have hM : 0 < M := by lia -filterFacts +splitMatch
  have ha := Nat.div_add_mod a M
  have hb := Nat.div_add_mod b M
  have hra := Nat.mod_lt a hM
  have hrb := Nat.mod_lt b hM
  generalize a / M = qa at *
  generalize b / M = qb at *
  generalize a % M = ra at *
  generalize b % M = rb at *
  subst ha hb
  split
  · -- `qa = qb`.
    have : qa ≤ qb := by
      rcases Nat.lt_or_ge qb qa with h | h
      · have := Nat.mul_le_mul_left M (show qb + 1 ≤ qa by lia -filterFacts +splitMatch)
        rw [Nat.mul_add, Nat.mul_one] at this; lia -filterFacts +splitMatch
      · exact h
    have : qb ≤ qa := by
      rcases Nat.lt_or_ge qa qb with h | h
      · have := Nat.mul_le_mul_left M (show qa + 1 ≤ qb by lia -filterFacts +splitMatch)
        rw [Nat.mul_add, Nat.mul_one] at this; lia -filterFacts +splitMatch
      · exact h
    have : qa = qb := by lia -filterFacts +splitMatch
    subst this; lia -filterFacts +splitMatch
  · -- `qa = qb + 1`.
    have h₁ : qb + 1 ≤ qa := by
      rcases Nat.lt_or_ge qb qa with h | h
      · exact h
      · have := Nat.mul_le_mul_left M h; lia -filterFacts +splitMatch
    have h₂ : qa ≤ qb + 1 := by
      rcases Nat.lt_or_ge (qb + 1) qa with h | h
      · have := Nat.mul_le_mul_left M (show qb + 2 ≤ qa by lia -filterFacts +splitMatch)
        rw [Nat.mul_add] at this; lia -filterFacts +splitMatch
      · exact h
    have : qa = qb + 1 := by lia -filterFacts +splitMatch
    subst this
    rw [Nat.mul_add, Nat.mul_one]; lia -filterFacts +splitMatch

/-- The top limbs of a normalized number are normalized, at an even base. -/
private theorem norm_hi {P n k d : Nat} (hP2 : P % 2 = 0) (hP : 2 ≤ P) (hk : k < n)
    (hnorm : P ^ n ≤ 2 * d) : P ^ (n - k) ≤ 2 * (d / P ^ k) := by
  have hK : 0 < P ^ k := Nat.pow_pos (by lia -filterFacts +splitMatch)
  have hsplit : P ^ n = P ^ (n - k) * P ^ k := by rw [← Nat.pow_add]; congr 1; lia -filterFacts +splitMatch
  have hd := Nat.lt_mul_div_succ d hK
  have h₁ : P ^ (n - k) * P ^ k < (2 * (d / P ^ k) + 2) * P ^ k := by
    have := Nat.mul_lt_mul_of_pos_left hd (show 0 < 2 by decide)
    rw [hsplit] at hnorm
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (d / P ^ k)]
    lia -filterFacts +splitMatch
  have h₂ : P ^ (n - k) < 2 * (d / P ^ k) + 2 := Nat.lt_of_mul_lt_mul_right h₁
  -- `P ^ (n - k)` is even, and so is `2 (d / P ^ k)`.
  have hev : P ^ (n - k) % 2 = 0 := by
    rw [show n - k = (n - k - 1) + 1 by lia -filterFacts +splitMatch, Nat.pow_succ, Nat.mul_mod, hP2, Nat.mul_zero]
  lia -filterFacts +splitMatch

/--
The a priori bound of the Newton step: when `μₕ` is good for the top `h` limbs `d / Bᵏ` of `d`,
the error term `B^(n+h) - d μₕ` is less than `Bⁿ⁺¹` either way.
-/
private theorem newton_apriori {P n k h d μh : Nat} (hP : 8 ≤ P) (hkh : k + h = n)
    (hd : d < P ^ n) (hnormh : P ^ h ≤ 2 * (d / P ^ k)) (hA : d / P ^ k * μh ≤ P ^ (2 * h))
    (hB : P ^ (2 * h) < d / P ^ k * (μh + 5)) :
    d * μh < P ^ (n + h) + P ^ (n + 1) ∧ P ^ (n + h) < d * μh + P ^ (n + 1) := by
  have hK : 0 < P ^ k := Nat.pow_pos (by lia -filterFacts +splitMatch)
  have hDP : d / P ^ k < P ^ h := by
    have hn : P ^ n = P ^ h * P ^ k := by rw [← Nat.pow_add]; congr 1; lia -filterFacts +splitMatch
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hn]; exact hd)
  have hdm := Nat.div_add_mod d (P ^ k)
  have hlo := Nat.mod_lt d hK
  generalize d / P ^ k = D at *
  generalize d % P ^ k = l at *
  subst hdm
  have hQ : P ^ (n + h) = P ^ (2 * h) * P ^ k := by rw [← Nat.pow_add]; congr 1; lia -filterFacts +splitMatch
  have hn : P ^ n = P ^ h * P ^ k := by rw [← Nat.pow_add]; congr 1; lia -filterFacts +splitMatch
  have hn1 : P ^ (n + 1) = P ^ n * P := by rw [Nat.pow_succ]
  -- `μₕ ≤ 2 Bʰ`, from `D μₕ ≤ B²ʰ` and `Bʰ ≤ 2 D`.
  have hμ : μh ≤ 2 * P ^ h := by
    have h₁ : P ^ h * μh ≤ 2 * P ^ (2 * h) := by
      have := Nat.mul_le_mul_right μh hnormh
      lia -filterFacts +splitMatch
    have h₂ : P ^ (2 * h) = P ^ h * P ^ h := by rw [← Nat.pow_add]; congr 1; lia -filterFacts +splitMatch
    rw [h₂] at h₁
    have h₃ : P ^ h * μh ≤ P ^ h * (2 * P ^ h) := by lia -filterFacts +splitMatch
    exact Nat.le_of_mul_le_mul_left h₃ (Nat.pow_pos (by lia -filterFacts +splitMatch))
  rw [hQ, hn1, hn]
  constructor
  · -- `(D Bᵏ + l) μₕ < B²ʰ Bᵏ + Bʰ Bᵏ P`.
    have h₁ : D * μh * P ^ k ≤ P ^ (2 * h) * P ^ k := Nat.mul_le_mul_right _ hA
    have h₂ : l * μh < P ^ k * (2 * P ^ h) + 1 := by
      have := Nat.mul_le_mul (Nat.le_of_lt hlo) hμ; lia -filterFacts +splitMatch
    have h₃ : l * μh ≤ P ^ k * (2 * P ^ h) := by
      rcases Nat.eq_zero_or_pos μh with h0 | h0
      · rw [h0]; simp
      · have := Nat.mul_lt_mul_of_pos_right hlo h0
        have := Nat.mul_le_mul_left (P ^ k) hμ
        lia -filterFacts +splitMatch
    have h₄ : P ^ k * (2 * P ^ h) < P ^ h * P ^ k * P := by
      have := Nat.mul_le_mul_left (P ^ h * P ^ k) (show 3 ≤ P by lia -filterFacts +splitMatch)
      have hp : 0 < P ^ h * P ^ k := Nat.mul_pos (Nat.pow_pos (by lia -filterFacts +splitMatch)) hK
      lia -filterFacts +splitMatch
    have e : (P ^ k * D + l) * μh = D * μh * P ^ k + l * μh := by grind
    rw [e]
    lia -filterFacts +splitMatch
  · -- `B²ʰ Bᵏ < D μₕ Bᵏ + 5 D Bᵏ ≤ (D Bᵏ + l) μₕ + Bⁿ⁺¹`.
    have h₁ : P ^ (2 * h) * P ^ k < (D * μh + 5 * D) * P ^ k := by
      have := Nat.mul_lt_mul_of_pos_right hB hK
      rw [show D * (μh + 5) = D * μh + 5 * D by grind] at this
      exact this
    have h₂ : 5 * D * P ^ k < P ^ h * P ^ k * P := by
      have := Nat.mul_lt_mul_of_pos_right hDP hK
      have := Nat.mul_le_mul_left (P ^ h * P ^ k) (show 5 ≤ P by lia -filterFacts +splitMatch)
      lia -filterFacts +splitMatch
    have e : (D * μh + 5 * D) * P ^ k = D * μh * P ^ k + 5 * D * P ^ k := by grind
    have e₂ : (P ^ k * D + l) * μh = D * μh * P ^ k + l * μh := by grind
    rw [e₂]
    lia -filterFacts +splitMatch

/--
A difference from residues modulo `M`, when it is less than `M` either way: `a - b` when `b ≤ a`,
and the complement of `b - a` to `M` otherwise.
-/
private theorem sub_res {a b M : Nat} (hM : 0 < M) (h₁ : a < b + M) (h₂ : b < a + M) :
    (b ≤ a → (if b % M ≤ a % M then a % M - b % M else a % M + M - b % M) = a - b) ∧
      (a < b → (if b % M ≤ a % M then a % M - b % M else a % M + M - b % M) + (b - a) = M) := by
  have ha := Nat.div_add_mod a M
  have hb := Nat.div_add_mod b M
  have hra := Nat.mod_lt a hM
  have hrb := Nat.mod_lt b hM
  generalize a / M = qa at *
  generalize b / M = qb at *
  generalize a % M = ra at *
  generalize b % M = rb at *
  subst ha hb
  -- The quotients differ by at most one.
  have hq₁ : qa ≤ qb + 1 := by
    rcases Nat.lt_or_ge (qb + 1) qa with h | h
    · have := Nat.mul_le_mul_left M (show qb + 2 ≤ qa by lia -filterFacts +splitMatch)
      rw [Nat.mul_add] at this; lia -filterFacts +splitMatch
    · exact h
  have hq₂ : qb ≤ qa + 1 := by
    rcases Nat.lt_or_ge (qa + 1) qb with h | h
    · have := Nat.mul_le_mul_left M (show qa + 2 ≤ qb by lia -filterFacts +splitMatch)
      rw [Nat.mul_add] at this; lia -filterFacts +splitMatch
    · exact h
  rcases Nat.lt_trichotomy qa qb with hq | hq | hq
  · have : qb = qa + 1 := by lia -filterFacts +splitMatch
    subst this
    rw [Nat.mul_add, Nat.mul_one] at *
    constructor <;> intro <;> split <;> lia -filterFacts +splitMatch
  · subst hq
    constructor <;> intro <;> split <;> lia -filterFacts +splitMatch
  · have : qa = qb + 1 := by lia -filterFacts +splitMatch
    subst this
    rw [Nat.mul_add, Nat.mul_one] at *
    constructor <;> intro <;> split <;> lia -filterFacts +splitMatch

namespace NatOps

variable {α : Type} (o : NatOps α)

/-! ## Correcting a quotient -/

/--
The quotient and remainder of `x` by `d` from a quotient `q` and the remainder `r = x - q d`
when `q` may be too small: `q` goes up by one while `r ≥ d`, at most `fuel` times before the
slow division.
-/
def fixUp (x d q r : α) : Nat → α × α
  | 0 => if o.le d r then o.divRem x d else (q, r)
  | fuel + 1 => if o.le d r then fixUp x d (o.add q o.one) (o.sub r d) fuel else (q, r)

/--
The quotient and remainder of `x` by `d` from a quotient `q` that is too large, with
`q d = x + t` and `t > 0`: `q` goes down by one while `t > d`, at most `fuel` times before the
slow division.
-/
def fixDown (x d q t : α) : Nat → α × α
  | 0 => if o.le t d then (o.sub q o.one, o.sub d t) else o.divRem x d
  | fuel + 1 => if o.le t d then (o.sub q o.one, o.sub d t)
      else fixDown x d (o.sub q o.one) (o.sub t d) fuel

/--
The quotient and remainder of `x` by `d`, from an estimate `q` of the quotient: one product
`q d`, then `fixUp` or `fixDown`.
-/
public def fixQuot (x d q : α) (fuel : Nat) : α × α :=
  let p := o.mul q d
  if o.le p x then o.fixUp x d q (o.sub x p) fuel else o.fixDown x d q (o.sub p x) fuel

/-- The specification of a quotient and remainder: `x = q d + r` with `r < d`. -/
@[expose] public def IsDivRem (x d : Nat) (qr : α × α) : Prop :=
  x = o.val qr.1 * d + o.val qr.2 ∧ o.val qr.2 < d

theorem isDivRem_divRem (x d : α) (hd : 0 < o.val d) :
    o.IsDivRem (o.val x) (o.val d) (o.divRem x d) := by
  obtain ⟨h₁, h₂⟩ := o.val_divRem x d (by lia -filterFacts +splitMatch)
  refine ⟨?_, ?_⟩
  · rw [h₁, h₂]; exact (Nat.div_add_mod' _ _).symm
  · rw [h₂]; exact Nat.mod_lt _ hd

theorem fixUp_spec (x d : α) (hd : 0 < o.val d) :
    ∀ fuel (q r : α), o.val x = o.val q * o.val d + o.val r →
      o.IsDivRem (o.val x) (o.val d) (o.fixUp x d q r fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro q r h
    simp only [fixUp]
    split
    · exact o.isDivRem_divRem x d hd
    · rename_i hn
      rw [o.le_iff] at hn
      exact ⟨h, by lia -filterFacts +splitMatch⟩
  | succ fuel ih =>
    intro q r h
    simp only [fixUp]
    split
    · rename_i hle
      rw [o.le_iff] at hle
      apply ih
      rw [o.val_add, o.val_one, o.val_sub _ _ hle, Nat.add_mul, Nat.one_mul]
      lia -filterFacts +splitMatch
    · rename_i hn
      rw [o.le_iff] at hn
      exact ⟨h, by lia -filterFacts +splitMatch⟩

theorem fixDown_spec (x d : α) (hd : 0 < o.val d) :
    ∀ fuel (q t : α), o.val q * o.val d = o.val x + o.val t → 0 < o.val t →
      o.IsDivRem (o.val x) (o.val d) (o.fixDown x d q t fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro q t h ht
    simp only [fixDown]
    split
    · rename_i hle
      rw [o.le_iff] at hle
      have hq : 1 ≤ o.val q := by
        rcases Nat.eq_zero_or_pos (o.val q) with h0 | h0
        · rw [h0, Nat.zero_mul] at h; lia -filterFacts +splitMatch
        · exact h0
      refine ⟨?_, ?_⟩
      · rw [o.val_sub _ _ (by rw [o.val_one]; exact hq), o.val_one, o.val_sub _ _ hle,
          Nat.sub_mul, Nat.one_mul]
        have : o.val d ≤ o.val q * o.val d := Nat.le_mul_of_pos_left _ hq
        lia -filterFacts +splitMatch
      · rw [o.val_sub _ _ hle]; lia -filterFacts +splitMatch
    · exact o.isDivRem_divRem x d hd
  | succ fuel ih =>
    intro q t h ht
    simp only [fixDown]
    have hq : 1 ≤ o.val q := by
      rcases Nat.eq_zero_or_pos (o.val q) with h0 | h0
      · rw [h0, Nat.zero_mul] at h; lia -filterFacts +splitMatch
      · exact h0
    split
    · rename_i hle
      rw [o.le_iff] at hle
      refine ⟨?_, ?_⟩
      · rw [o.val_sub _ _ (by rw [o.val_one]; exact hq), o.val_one, o.val_sub _ _ hle,
          Nat.sub_mul, Nat.one_mul]
        have : o.val d ≤ o.val q * o.val d := Nat.le_mul_of_pos_left _ hq
        lia -filterFacts +splitMatch
      · rw [o.val_sub _ _ hle]; lia -filterFacts +splitMatch
    · rename_i hn
      rw [o.le_iff] at hn
      apply ih
      · rw [o.val_sub _ _ (by rw [o.val_one]; exact hq), o.val_one, o.val_sub _ _ (by lia -filterFacts +splitMatch),
          Nat.sub_mul, Nat.one_mul]
        have : o.val d ≤ o.val q * o.val d := Nat.le_mul_of_pos_left _ hq
        lia -filterFacts +splitMatch
      · rw [o.val_sub _ _ (by lia -filterFacts +splitMatch)]; lia -filterFacts +splitMatch

public theorem fixQuot_spec (x d q : α) (fuel : Nat) (hd : 0 < o.val d) :
    o.IsDivRem (o.val x) (o.val d) (o.fixQuot x d q fuel) := by
  unfold fixQuot
  dsimp only
  split
  · rename_i hle
    rw [o.le_iff, o.val_mul] at hle
    apply o.fixUp_spec x d hd
    rw [o.val_sub _ _ (by rw [o.val_mul]; exact hle), o.val_mul]
    lia -filterFacts +splitMatch
  · rename_i hn
    rw [o.le_iff, o.val_mul] at hn
    apply o.fixDown_spec x d hd
    · rw [o.val_sub _ _ (by rw [o.val_mul]; lia -filterFacts +splitMatch), o.val_mul]; lia -filterFacts +splitMatch
    · rw [o.val_sub _ _ (by rw [o.val_mul]; lia -filterFacts +splitMatch), o.val_mul]; lia -filterFacts +splitMatch

/-! ## Barrett's division -/

/--
`x` by the `n`-limb `d` with the reciprocal `μ ≈ B²ⁿ / d`, for `x < B²ⁿ`: the estimate
`⌊⌊x / Bⁿ⁻¹⌋ μ / Bⁿ⁺¹⌋`, corrected by `fixQuot`.
-/
public def barrettStep (x d μ : α) (n : Nat) : α × α :=
  o.fixQuot x d (o.hi (n + 1) (o.mul (o.hi (n - 1) x) μ)) 2

public theorem barrettStep_spec (x d μ : α) (n : Nat) (hd : 0 < o.val d) :
    o.IsDivRem (o.val x) (o.val d) (o.barrettStep x d μ n) :=
  o.fixQuot_spec _ _ _ _ hd

/--
`a` by the `n`-limb `d` with the reciprocal `μ`, `n` limbs of quotient at a time from the top:
the quotient of the part above the low `n` limbs, then one `barrettStep` on its remainder
followed by those limbs.
-/
public def divBlocks (d μ : α) (n : Nat) (hn : 0 < n) (a : α) : α × α :=
  if o.size a ≤ 2 * n then o.barrettStep a d μ n
  else
    let t := divBlocks d μ n hn (o.hi n a)
    let s := o.barrettStep (o.add (o.shl n t.2) (o.lo n a)) d μ n
    (o.add (o.shl n t.1) s.1, s.2)
termination_by o.size a
decreasing_by rw [o.size_hi]; lia -filterFacts +splitMatch

public theorem divBlocks_spec (d μ : α) (n : Nat) (hn : 0 < n) (hd : 0 < o.val d) (a : α) :
    o.IsDivRem (o.val a) (o.val d) (o.divBlocks d μ n hn a) := by
  induction a using WellFounded.induction (InvImage.wf o.size Nat.lt_wfRel.wf) with
  | h a ih =>
    unfold divBlocks
    split
    · exact o.barrettStep_spec _ _ _ _ hd
    · rename_i hsz
      dsimp only
      obtain ⟨ht₁, ht₂⟩ := ih (o.hi n a) (by
        show o.size (o.hi n a) < o.size a
        rw [o.size_hi]; lia -filterFacts +splitMatch)
      generalize o.divBlocks d μ n hn (o.hi n a) = t at ht₁ ht₂
      obtain ⟨hs₁, hs₂⟩ := o.barrettStep_spec (o.add (o.shl n t.2) (o.lo n a)) d μ n hd
      generalize o.barrettStep (o.add (o.shl n t.2) (o.lo n a)) d μ n = s at hs₁ hs₂
      refine ⟨?_, hs₂⟩
      rw [o.val_add, o.val_lo] at hs₁
      rw [o.val_shl] at hs₁
      rw [o.val_hi] at ht₁
      show o.val a = o.val (o.add (o.shl n t.1) s.1) * o.val d + o.val s.2
      rw [o.val_add, o.val_shl]
      have hsplit := Nat.div_add_mod (o.val a) (o.B ^ n)
      generalize o.val a / o.B ^ n = A at hsplit ht₁
      generalize o.val a % o.B ^ n = L at hsplit hs₁
      generalize o.B ^ n = P at *
      rw [← hsplit, ht₁]
      generalize o.val t.1 = T₁ at *
      generalize o.val t.2 = T₂ at *
      generalize o.val s.1 = S₁ at *
      generalize o.val s.2 = S₂ at *
      generalize o.val d = D at *
      grind

/-! ## The reciprocal -/

/--
An approximation of `B²ⁿ / d` for the `n`-limb `d`, by Newton's iteration: the reciprocal
`μₕ` of the top `h = ⌈n / 2⌉ + 1` limbs, then one step from `μ₀ = μₕ Bᵏ`, `k = n - h`:
`μ₀ + μ₀ (B²ⁿ - d μ₀) / B²ⁿ = μₕ Bᵏ + μₕ e / B²ⁿ⁻²ᵏ` with `e = B²ⁿ⁻ᵏ - d μₕ`, an `n` by `h`
product. `e` is about `B²ⁿ⁻ᵏ⁻ʰ`, and only its limbs from `t = 2n - 2k - h - 2` on enter the
correction, an `h` by `k` product. The step squares the relative error of `μ₀`, about `B⁻ʰ`, so
the error of the result is about `Bⁿ⁻²ʰ ≤ B⁻²` units: the extra limb of `h` keeps errors from
growing from one level to the next. Four limbs and fewer by the slow division.
-/
public def recip (d : α) : α :=
  let n := o.size d
  if hn : n ≤ 4 then (o.divRem (o.pow (2 * n)) d).1
  else
    let k := n - ((n + 1) / 2 + 1)
    let μₕ := recip (o.hi k d)
    let t := 2 * n - 2 * k - ((n + 1) / 2 + 1) - 2
    let Q := o.pow (2 * n - k)
    let p := o.mul d μₕ
    if o.le p Q then
      o.add (o.shl k μₕ) (o.hi (2 * n - 2 * k - t) (o.mul μₕ (o.hi t (o.sub Q p))))
    else
      o.sub (o.shl k μₕ)
        (o.add (o.hi (2 * n - 2 * k - t) (o.mul μₕ (o.hi t (o.sub p Q)))) o.one)
termination_by o.size d
decreasing_by rw [o.size_hi]; lia -filterFacts +splitMatch

/-- `(a / d, a % d)` by Barrett's division with Newton's reciprocal, for `d ≠ 0`. -/
public def divMu (a d : α) : α × α :=
  if hn : 0 < o.size d then o.divBlocks d (o.recip d) (o.size d) hn a else o.divRem a d

public theorem divMu_spec (a d : α) (hd : 0 < o.val d) :
    o.val (o.divMu a d).1 = o.val a / o.val d ∧ o.val (o.divMu a d).2 = o.val a % o.val d := by
  have h : o.IsDivRem (o.val a) (o.val d) (o.divMu a d) := by
    unfold divMu
    split
    · exact o.divBlocks_spec _ _ _ _ hd a
    · exact o.isDivRem_divRem a d hd
  obtain ⟨h₁, h₂⟩ := h
  have hq : o.val a / o.val d = o.val (o.divMu a d).1 := by
    rw [h₁, Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt h₂, Nat.zero_add]
  have hr : o.val a % o.val d = o.val (o.divMu a d).2 := by
    rw [h₁, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₂]
  exact ⟨hq.symm, hr.symm⟩

/-! ## Barrett's division with wrapped remainders

When the reciprocal is good, `d μ ≤ B²ⁿ < d (μ + 5)` for a normalized `d`, Barrett's estimate is at
most 6 below the quotient, so that the remainder `x - q d` is less than `7 d`: it is then its
residue modulo `B^N - 1` for `N > n`, and `mulMod` computes `q d` modulo `B^N - 1` faster than the
product. Whether the reciprocal is good is checked rather than proved: each Newton step of
`recipG`, whose error term `e = B^(n+h) - d μₕ` shows how good its result is, gives
`d μ ≤ B²ⁿ < d (μ + 5)` when `|e| < Bⁿ⁺¹`, and it checks that bound. Otherwise `divMuW` falls back
on `divMu`.
-/

/-- `x mod (B^N - 1)`: folds while `x ≥ Bᴺ`, at most `fuel` times before the slow division. -/
def foldM (N : Nat) : Nat → α → α
  | 0, x => (o.divRem x (o.sub (o.pow N) o.one)).2
  | fuel + 1, x =>
    if o.le (o.pow N) x then foldM N fuel (o.add (o.lo N x) (o.hi N x))
    else if o.le (o.sub (o.pow N) o.one) x then o.lo 0 x else x

theorem val_pow_sub_one (N : Nat) : o.val (o.sub (o.pow N) o.one) = o.B ^ N - 1 := by
  have := o.one_lt_B
  rw [o.val_sub _ _ (by rw [o.val_pow, o.val_one]; exact Nat.one_le_pow _ _ (by lia -filterFacts +splitMatch)), o.val_pow,
    o.val_one]

theorem val_foldM (N : Nat) (hN : 1 ≤ N) :
    ∀ fuel x, o.val (o.foldM N fuel x) = o.val x % (o.B ^ N - 1) := by
  have hB := o.one_lt_B
  have hP : 2 ≤ o.B ^ N := by
    have := Nat.pow_le_pow_left (show 2 ≤ o.B by lia -filterFacts +splitMatch) N
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hN
    simp at this; lia -filterFacts +splitMatch
  intro fuel
  induction fuel with
  | zero =>
    intro x
    rw [foldM, (o.val_divRem _ _ (by rw [o.val_pow_sub_one]; lia -filterFacts +splitMatch)).2, o.val_pow_sub_one]
  | succ fuel ih =>
    intro x
    rw [foldM]
    split
    · rw [ih, o.val_add, o.val_lo, o.val_hi]
      exact fold_mod hP
    · rename_i hlt
      rw [o.le_iff, o.val_pow] at hlt
      split
      · rename_i hge
        rw [o.le_iff, o.val_pow_sub_one] at hge
        rw [o.val_lo, Nat.pow_zero, Nat.mod_one, show o.val x = o.B ^ N - 1 by lia -filterFacts +splitMatch, Nat.mod_self]
      · rename_i hlt'
        rw [o.le_iff, o.val_pow_sub_one] at hlt'
        rw [Nat.mod_eq_of_lt (by lia -filterFacts +splitMatch)]

theorem le_false {x y : α} (h : o.le x y = false) : o.val y < o.val x := by
  have := o.le_iff x y
  rw [h] at this
  lia -filterFacts +splitMatch

/--
The reciprocal of the `n`-limb `d`, less one, by Newton's iteration as in `recip`, with every
step checked with its error term, and whether all the checks hold. Since the steps
below are good, the error term `e = B^(n+h) - d μₕ` of each step is less than `Bⁿ⁺¹` either way
(`newton_apriori`), so it is the residue of `B^(n+h) - d μₕ` modulo `B^N - 1` for
`N = mulModSize (n + 2)`, read from either side: `d μₕ` is a wrapped product, `mulMod`, about the
cost of an `n`-limb product instead of an `n` by `h` one.
-/
public def recipG (d : α) : α × Bool :=
  let n := o.size d
  if n ≤ 4 then ((o.divRem (o.pow (2 * n)) d).1, true)
  else
    let h := (n + 1) / 2 + 1
    let k := n - h
    let r := recipG (o.hi k d)
    let μₕ := r.1
    let N := o.mulModSize (n + 2)
    let M := o.sub (o.pow N) o.one
    let pw := o.foldM N 4 (o.mulMod (n + 2) d μₕ)
    let qw := o.foldM N 4 (o.pow (n + h))
    let s := if o.le pw qw then o.sub qw pw else o.sub (o.add qw M) pw
    if o.le (o.pow (n + 1)) s then
      -- `d μₕ > B^(n+h)`, by `M - s`.
      let e := o.sub M s
      let c := o.add (o.hi (h + 2) (o.mul μₕ (o.hi (h - 2) e))) o.one
      (o.sub (o.sub (o.shl k μₕ) c) o.one, r.2 && o.le (o.add c o.one) (o.shl k μₕ))
    else
      -- `d μₕ ≤ B^(n+h)`, by `s`.
      let μ := o.add (o.shl k μₕ) (o.hi (h + 2) (o.mul μₕ (o.hi (h - 2) s)))
      (o.sub μ o.one, r.2 && o.le o.one μ)
termination_by o.size d
decreasing_by rw [o.size_hi]; lia -filterFacts +splitMatch

public theorem recipG_spec (hB : 8 ≤ o.B) (hB2 : o.B % 2 = 0) :
    ∀ N (d : α), o.size d = N → o.B ^ o.size d ≤ 2 * o.val d → (o.recipG d).2 = true →
      o.val d * o.val (o.recipG d).1 ≤ o.B ^ (2 * o.size d) ∧
        o.B ^ (2 * o.size d) < o.val d * (o.val (o.recipG d).1 + 5) := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
  intro d hN hnorm hok
  have hB1 : 2 ≤ o.B := by lia -filterFacts +splitMatch
  unfold recipG at hok ⊢
  generalize hsz : o.size d = n at *
  subst hN
  dsimp only at hok ⊢
  split
  · -- The slow division.
    have hd0 : 0 < o.val d := by
      have : 1 ≤ o.B ^ n := Nat.one_le_pow _ _ (by lia -filterFacts +splitMatch)
      lia -filterFacts +splitMatch
    obtain ⟨h₁, -⟩ := o.val_divRem (o.pow (2 * n)) d (by lia -filterFacts +splitMatch)
    rw [h₁, o.val_pow]
    exact ⟨Nat.mul_div_le _ _, Nat.lt_of_lt_of_le (Nat.lt_mul_div_succ _ hd0)
      (Nat.mul_le_mul_left _ (by lia -filterFacts +splitMatch))⟩
  · rename_i hn4
    simp only [hn4, ↓reduceIte] at hok
    have hkh : n - ((n + 1) / 2 + 1) + ((n + 1) / 2 + 1) = n := by lia -filterFacts +splitMatch
    generalize hh : (n + 1) / 2 + 1 = h at hkh hok ⊢
    generalize hk : n - h = k at hkh hok ⊢
    have h2 : n + 2 ≤ 2 * h := by lia -filterFacts +splitMatch
    have hh2 : 2 ≤ h := by lia -filterFacts +splitMatch
    have hk1 : 1 ≤ k := by lia -filterFacts +splitMatch
    -- The step below is good.
    have hsh : o.size (o.hi k d) = h := by rw [o.size_hi]; lia -filterFacts +splitMatch
    have hok₀ : (o.recipG (o.hi k d)).2 = true := by
      cases hr : (o.recipG (o.hi k d)).2
      · simp [apply_ite Prod.snd, hr] at hok
      · rfl
    have hnormh : o.B ^ h ≤ 2 * (o.val d / o.B ^ k) := by
      have := norm_hi hB2 hB1 (show k < n by lia -filterFacts +splitMatch) hnorm
      rwa [show n - k = h by lia -filterFacts +splitMatch] at this
    obtain ⟨gA, gB⟩ := ih h (by lia -filterFacts +splitMatch) (o.hi k d) hsh (by rw [hsh, o.val_hi]; exact hnormh) hok₀
    rw [hsh, o.val_hi] at gA gB
    generalize o.recipG (o.hi k d) = r at hok hok₀ gA gB ⊢
    generalize hμ : r.1 = μₕ at hok ⊢
    rw [hμ] at gA gB
    obtain ⟨a₁, a₂⟩ := newton_apriori (d := o.val d) (μh := o.val μₕ) hB hkh
      (by have := o.val_lt d; rwa [hsz] at this) hnormh gA gB
    -- The residues.
    have hN := o.le_mulModSize (n + 2)
    generalize hNs : o.mulModSize (n + 2) = Nm at *
    have hMv := o.val_pow_sub_one Nm
    generalize hM : o.sub (o.pow Nm) o.one = M at *
    have hM8 : 2 * o.B ^ (n + 1) < o.val M := by
      have h₁ : o.B ^ (n + 1) * 8 ≤ o.B ^ (n + 2) := by
        rw [show n + 2 = n + 1 + 1 by lia -filterFacts +splitMatch, Nat.pow_succ]; exact Nat.mul_le_mul_left _ hB
      have h₂ : o.B ^ (n + 2) ≤ o.B ^ Nm := Nat.pow_le_pow_right (by lia -filterFacts +splitMatch) hN
      have : o.B ^ (n + 1) > 0 := Nat.pow_pos (by lia -filterFacts +splitMatch)
      lia -filterFacts +splitMatch
    have hpw : o.val (o.foldM Nm 4 (o.mulMod (n + 2) d μₕ)) = o.val d * o.val μₕ % o.val M := by
      rw [o.val_foldM _ (by lia -filterFacts +splitMatch), ← hNs, o.val_mulMod, hNs, hMv]
    have hqw : o.val (o.foldM Nm 4 (o.pow (n + h))) = o.B ^ (n + h) % o.val M := by
      rw [o.val_foldM _ (by lia -filterFacts +splitMatch), o.val_pow, hMv]
    generalize o.foldM Nm 4 (o.mulMod (n + 2) d μₕ) = pw at *
    generalize o.foldM Nm 4 (o.pow (n + h)) = qw at *
    have hM0 : 0 < o.val M := by have : 0 < o.B ^ (n + 1) := Nat.pow_pos (by lia -filterFacts +splitMatch); lia -filterFacts +splitMatch
    obtain ⟨r₁, r₂⟩ := sub_res (a := o.B ^ (n + h)) (b := o.val d * o.val μₕ) hM0 (by lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch)
    have hs : o.val (if o.le pw qw then o.sub qw pw else o.sub (o.add qw M) pw) =
        if o.val d * o.val μₕ % o.val M ≤ o.B ^ (n + h) % o.val M then
          o.B ^ (n + h) % o.val M - o.val d * o.val μₕ % o.val M
        else o.B ^ (n + h) % o.val M + o.val M - o.val d * o.val μₕ % o.val M := by
      split
      · rename_i hle
        rw [o.le_iff, hpw, hqw] at hle
        rw [o.val_sub _ _ (by rw [hpw, hqw]; exact hle), hpw, hqw, ite_eq_left_iff.2 (by
          intro h; exact absurd hle h)]
      · rename_i hle
        have hlt := o.le_false (by simpa using hle)
        rw [hpw, hqw] at hlt
        have hmod := Nat.mod_lt (o.val d * o.val μₕ) hM0
        rw [o.val_sub _ _ (by rw [o.val_add, hpw, hqw]; lia -filterFacts +splitMatch), o.val_add, hpw, hqw,
          ite_eq_right_iff.2 (by intro h; lia -filterFacts +splitMatch)]
    generalize hsv : (if o.le pw qw then o.sub qw pw else o.sub (o.add qw M) pw) = s at *
    generalize (if o.val d * o.val μₕ % o.val M ≤ o.B ^ (n + h) % o.val M then
          o.B ^ (n + h) % o.val M - o.val d * o.val μₕ % o.val M
        else o.B ^ (n + h) % o.val M + o.val M - o.val d * o.val μₕ % o.val M) = S at r₁ r₂ hs
    split
    · -- `d μₕ > B^(n+h)`.
      rename_i hge
      simp only [hge, ↓reduceIte] at hok
      rw [o.le_iff, o.val_pow] at hge
      have hgt : o.B ^ (n + h) < o.val d * o.val μₕ := by
        rcases Nat.lt_or_ge (o.B ^ (n + h)) (o.val d * o.val μₕ) with h' | h'
        · exact h'
        · have := r₁ h'; lia -filterFacts +splitMatch
      have hS := r₂ hgt
      simp only [Bool.and_eq_true] at hok
      obtain ⟨-, hok₂⟩ := hok
      have hev : o.val (o.sub M s) = o.val d * o.val μₕ - o.B ^ (n + h) := by
        rw [o.val_sub _ _ (by lia -filterFacts +splitMatch)]; lia -filterFacts +splitMatch
      rw [o.le_iff] at hok₂
      simp only [o.val_add, o.val_one, o.val_shl, o.val_hi, o.val_mul, hev] at hok₂
      have hc : o.val (o.add (o.hi (h + 2) (o.mul μₕ (o.hi (h - 2) (o.sub M s)))) o.one) ≤
          o.val (o.shl k μₕ) := by
        simp only [o.val_add, o.val_one, o.val_shl, o.val_hi, o.val_mul, hev]; lia -filterFacts +splitMatch
      rw [o.val_sub _ _ (by
        rw [o.val_sub _ _ hc]
        simp only [o.val_add, o.val_one, o.val_shl, o.val_hi, o.val_mul, hev]; lia -filterFacts +splitMatch)]
      rw [o.val_sub _ _ hc]
      simp only [o.val_add, o.val_one, o.val_shl, o.val_hi, o.val_mul, hev]
      exact newton_neg (d := o.val d) (μh := o.val μₕ)
        (e := o.val d * o.val μₕ - o.B ^ (n + h)) hB1 hkh h2 hh2 hnorm (by lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch)
    · -- `d μₕ ≤ B^(n+h)`.
      rename_i hlt
      simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hok
      have hlt' := o.le_false (by simpa using hlt)
      rw [o.val_pow] at hlt'
      have hle : o.val d * o.val μₕ ≤ o.B ^ (n + h) := by
        rcases Nat.lt_or_ge (o.B ^ (n + h)) (o.val d * o.val μₕ) with h' | h'
        · have := r₂ h'; lia -filterFacts +splitMatch
        · exact h'
      have hS := r₁ hle
      simp only [Bool.and_eq_true] at hok
      obtain ⟨-, hok₂⟩ := hok
      rw [o.le_iff, o.val_one] at hok₂
      rw [o.val_sub _ _ (by rw [o.val_one]; exact hok₂), o.val_one]
      simp only [o.val_add, o.val_shl, o.val_hi, o.val_mul, hs, hS] at hok₂ ⊢
      obtain ⟨p₁, p₂⟩ := newton_pos (d := o.val d) (μh := o.val μₕ)
        (e := o.B ^ (n + h) - o.val d * o.val μₕ) hB1 hkh h2 hh2 hnorm (by lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch)
      generalize o.val μₕ * o.B ^ k + o.val μₕ * ((o.B ^ (n + h) - o.val d * o.val μₕ) /
        o.B ^ (h - 2)) / o.B ^ (h + 2) = μ at p₁ p₂ hok₂
      refine ⟨Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) p₁, ?_⟩
      rw [show μ - 1 + 5 = μ + 4 by lia -filterFacts +splitMatch]
      exact p₂

/--
Barrett's step for `x < B²ⁿ` by the `n`-limb `d` with the reciprocal `μ`, like `barrettStep`, but
with the remainder `x - q d` from residues modulo `B^N - 1`, `N = mulModSize (n + 1)`, and `q d`
by `mulMod`. It is exact when `d μ ≤ B²ⁿ < d (μ + 5)` and `Bⁿ ≤ 2 d`, where `x - q d < 7 d`.
-/
public def barrettW (x d μ : α) (n : Nat) : α × α :=
  let q := o.hi (n + 1) (o.mul (o.hi (n - 1) x) μ)
  let N := o.mulModSize (n + 1)
  let w := o.foldM N 4 (o.mulMod (n + 1) q d)
  let xm := o.foldM N 4 x
  let r := if o.le w xm then o.sub xm w else o.sub (o.add xm (o.sub (o.pow N) o.one)) w
  o.fixUp x d q r 7

public theorem barrettW_spec (x d μ : α) (n : Nat) (hB : 8 ≤ o.B) (hn : 1 ≤ n)
    (hd : o.val d < o.B ^ n) (hnorm : o.B ^ n ≤ 2 * o.val d)
    (hA : o.val d * o.val μ ≤ o.B ^ (2 * n)) (hμ : o.B ^ (2 * n) < o.val d * (o.val μ + 5))
    (hx : o.val x < o.B ^ (2 * n)) :
    o.IsDivRem (o.val x) (o.val d) (o.barrettW x d μ n) := by
  have hd0 : 0 < o.val d := by have := Nat.pow_pos (n := n) (show 0 < o.B by lia -filterFacts +splitMatch); lia -filterFacts +splitMatch
  obtain ⟨b₁, b₂⟩ := barrett_bound (show 2 ≤ o.B by lia -filterFacts +splitMatch) hn hnorm hA hμ hx
  unfold barrettW
  dsimp only
  have hN := o.le_mulModSize (n + 1)
  have hwN : ∀ q : α, o.val (o.foldM (o.mulModSize (n + 1)) 4 (o.mulMod (n + 1) q d)) =
      o.val q * o.val d % (o.B ^ o.mulModSize (n + 1) - 1) := fun q => by
    rw [o.val_foldM _ (by lia -filterFacts +splitMatch), o.val_mulMod]
  generalize o.mulModSize (n + 1) = N at *
  have hq : o.val (o.hi (n + 1) (o.mul (o.hi (n - 1) x) μ)) =
      o.val x / o.B ^ (n - 1) * o.val μ / o.B ^ (n + 1) := by
    rw [o.val_hi, o.val_mul, o.val_hi]
  generalize o.hi (n + 1) (o.mul (o.hi (n - 1) x) μ) = q at *
  rw [← hq] at b₁ b₂
  -- The modulus exceeds `7 d`.
  have hM : 7 * o.val d < o.B ^ N - 1 := by
    have h₁ : o.B ^ n * 8 ≤ o.B ^ (n + 1) := by rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ hB
    have h₂ : o.B ^ (n + 1) ≤ o.B ^ N := Nat.pow_le_pow_right (by lia -filterFacts +splitMatch) hN
    have h₃ : 0 < o.B ^ n := Nat.pow_pos (by lia -filterFacts +splitMatch)
    lia -filterFacts +splitMatch
  have hw := hwN q
  have hxm : o.val (o.foldM N 4 x) = o.val x % (o.B ^ N - 1) := o.val_foldM N (by lia -filterFacts +splitMatch) 4 x
  have hr := sub_of_mod (a := o.val x) (b := o.val q * o.val d) (M := o.B ^ N - 1) b₁ (by lia -filterFacts +splitMatch)
  apply o.fixUp_spec x d hd0
  split
  · rename_i hle
    rw [o.le_iff, hw, hxm] at hle
    rw [o.val_sub _ _ (by rw [hw, hxm]; exact hle), hw, hxm]
    rw [ite_eq_left hle] at hr
    lia -filterFacts +splitMatch
  · rename_i hle
    have hlt := o.le_false (by simpa using hle)
    rw [hw, hxm] at hlt
    have hmod := Nat.mod_lt (o.val q * o.val d) (show 0 < o.B ^ N - 1 by lia -filterFacts +splitMatch)
    rw [o.val_sub _ _ (by rw [o.val_add, o.val_pow_sub_one, hw, hxm]; lia -filterFacts +splitMatch), o.val_add,
      o.val_pow_sub_one, hw, hxm]
    rw [ite_eq_right (by lia -filterFacts +splitMatch)] at hr
    lia -filterFacts +splitMatch

/--
`a` by the `n`-limb `d`, `n` limbs of quotient at a time from the top as in `divBlocks`, by
`barrettW`.
-/
public def divBlocksW (d μ : α) (n : Nat) (hn : 0 < n) (a : α) : α × α :=
  if o.size a ≤ 2 * n then o.barrettW a d μ n
  else
    let t := divBlocksW d μ n hn (o.hi n a)
    let s := o.barrettW (o.add (o.shl n t.2) (o.lo n a)) d μ n
    (o.add (o.shl n t.1) s.1, s.2)
termination_by o.size a
decreasing_by rw [o.size_hi]; lia -filterFacts +splitMatch

public theorem divBlocksW_spec (d μ : α) (n : Nat) (hn : 0 < n) (hB : 8 ≤ o.B)
    (hd : o.val d < o.B ^ n) (hnorm : o.B ^ n ≤ 2 * o.val d)
    (hA : o.val d * o.val μ ≤ o.B ^ (2 * n)) (hμ : o.B ^ (2 * n) < o.val d * (o.val μ + 5))
    (a : α) : o.IsDivRem (o.val a) (o.val d) (o.divBlocksW d μ n hn a) := by
  have hBn : 0 < o.B ^ n := Nat.pow_pos (by lia -filterFacts +splitMatch)
  induction a using WellFounded.induction (InvImage.wf o.size Nat.lt_wfRel.wf) with
  | h a ih =>
    unfold divBlocksW
    split
    · rename_i hsz
      refine o.barrettW_spec _ _ _ _ hB hn hd hnorm hA hμ ?_
      exact Nat.lt_of_lt_of_le (o.val_lt a) (Nat.pow_le_pow_right (by lia -filterFacts +splitMatch) hsz)
    · rename_i hsz
      dsimp only
      obtain ⟨ht₁, ht₂⟩ := ih (o.hi n a) (by
        show o.size (o.hi n a) < o.size a
        rw [o.size_hi]; lia -filterFacts +splitMatch)
      generalize o.divBlocksW d μ n hn (o.hi n a) = t at ht₁ ht₂
      have hblk : o.val (o.add (o.shl n t.2) (o.lo n a)) < o.B ^ (2 * n) := by
        rw [o.val_add, o.val_shl, o.val_lo]
        have h₁ := Nat.mod_lt (o.val a) hBn
        have h₂ : (o.val t.2 + 1) * o.B ^ n ≤ o.val d * o.B ^ n := Nat.mul_le_mul_right _ ht₂
        have h₃ : o.val d * o.B ^ n ≤ o.B ^ n * o.B ^ n := Nat.mul_le_mul_right _ (Nat.le_of_lt hd)
        rw [show 2 * n = n + n by lia -filterFacts +splitMatch, Nat.pow_add]
        rw [Nat.add_mul, Nat.one_mul] at h₂
        lia -filterFacts +splitMatch
      obtain ⟨hs₁, hs₂⟩ := o.barrettW_spec (o.add (o.shl n t.2) (o.lo n a)) d μ n hB hn hd hnorm
        hA hμ hblk
      generalize o.barrettW (o.add (o.shl n t.2) (o.lo n a)) d μ n = s at hs₁ hs₂
      refine ⟨?_, hs₂⟩
      rw [o.val_add, o.val_lo] at hs₁
      rw [o.val_shl] at hs₁
      rw [o.val_hi] at ht₁
      show o.val a = o.val (o.add (o.shl n t.1) s.1) * o.val d + o.val s.2
      rw [o.val_add, o.val_shl]
      have hsplit := Nat.div_add_mod (o.val a) (o.B ^ n)
      generalize o.val a / o.B ^ n = A at hsplit ht₁
      generalize o.val a % o.B ^ n = L at hsplit hs₁
      generalize o.B ^ n = P at *
      rw [← hsplit, ht₁]
      generalize o.val t.1 = T₁ at *
      generalize o.val t.2 = T₂ at *
      generalize o.val s.1 = S₁ at *
      generalize o.val s.2 = S₂ at *
      generalize o.val d = D at *
      grind

/-! ## The quotient alone

Barrett's estimate of the quotient of `a B` is at most 6 below it, so its last limb decides the
quotient of `a` unless it is within 6 of `B`: then the estimate and the quotient of `a B` have the
same limbs above the last. The quotient of `a` comes without the remainder of the last block, and
its product, except in that rare case.
-/

/-- `7` as a number. -/
def seven : α := o.add (o.add (o.add o.one o.one) (o.add o.one o.one)) (o.add (o.add o.one o.one) o.one)

theorem val_seven : o.val o.seven = 7 := by simp only [seven, o.val_add, o.val_one]

/-- Dropping the last limb of an estimate at most 6 below, when its last limb is not near `B`. -/
private theorem div_stable {q y P : Nat} (h₁ : q ≤ y) (h₂ : y ≤ q + 6) (h₃ : q % P + 6 < P) :
    y / P = q / P := by
  have hP : 0 < P := by lia -filterFacts +splitMatch
  have hq := Nat.div_add_mod q P
  have hy : y = P * (q / P) + (q % P + (y - q)) := by lia -filterFacts +splitMatch
  rw [hy, Nat.add_comm, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (by lia -filterFacts +splitMatch), Nat.zero_add]

/--
The quotient of `a` by the `n`-limb `d` with the reciprocal `μ`, from Barrett's estimate of the
quotient of `a B`, the blocks above the last by `divBlocksW`, and whether the estimate's last limb
decides it.
-/
public def divQBlocksW (d μ : α) (n : Nat) (hn : 0 < n) (a : α) : α × Bool :=
  let a' := o.shl 1 a
  let qt := if o.size a' ≤ 2 * n then o.hi (n + 1) (o.mul (o.hi (n - 1) a') μ)
    else
      let t := o.divBlocksW d μ n hn (o.hi n a')
      let x := o.add (o.shl n t.2) (o.lo n a')
      o.add (o.shl n t.1) (o.hi (n + 1) (o.mul (o.hi (n - 1) x) μ))
  (o.hi 1 qt, o.le (o.add (o.lo 1 qt) o.seven) (o.pow 1))

public theorem divQBlocksW_spec (d μ : α) (n : Nat) (hn : 0 < n) (hB : 8 ≤ o.B)
    (hd : o.val d < o.B ^ n) (hnorm : o.B ^ n ≤ 2 * o.val d)
    (hA : o.val d * o.val μ ≤ o.B ^ (2 * n)) (hμ : o.B ^ (2 * n) < o.val d * (o.val μ + 5))
    (a : α) (hok : (o.divQBlocksW d μ n hn a).2 = true) :
    o.val (o.divQBlocksW d μ n hn a).1 = o.val a / o.val d := by
  have hBn : 0 < o.B ^ n := Nat.pow_pos (by lia -filterFacts +splitMatch)
  have hd0 : 0 < o.val d := by lia -filterFacts +splitMatch
  unfold divQBlocksW at hok ⊢
  dsimp only at hok ⊢
  -- The estimate is at most 6 below the quotient of `a B`.
  have hY : ∀ qt : α, (o.val qt ≤ o.val a * o.B / o.val d ∧ o.val a * o.B / o.val d ≤ o.val qt + 6) →
      o.le (o.add (o.lo 1 qt) o.seven) (o.pow 1) = true →
      o.val (o.hi 1 qt) = o.val a / o.val d := by
    intro qt ⟨y₁, y₂⟩ hc
    rw [o.le_iff, o.val_add, o.val_lo, o.val_seven, o.val_pow, Nat.pow_one] at hc
    rw [o.val_hi, Nat.pow_one, ← div_stable y₁ y₂ (by lia -filterFacts +splitMatch), Nat.div_div_eq_div_mul,
      Nat.mul_div_mul_right _ _ (by lia -filterFacts +splitMatch)]
  apply hY _ ?_ hok
  have hval : o.val (o.shl 1 a) = o.val a * o.B := by rw [o.val_shl, Nat.pow_one]
  -- The quotient of `x` from its estimate.
  have hq : ∀ x : α, o.val x < o.B ^ (2 * n) →
      o.val (o.hi (n + 1) (o.mul (o.hi (n - 1) x) μ)) ≤ o.val x / o.val d ∧
        o.val x / o.val d ≤ o.val (o.hi (n + 1) (o.mul (o.hi (n - 1) x) μ)) + 6 := by
    intro x hx
    obtain ⟨b₁, b₂⟩ := barrett_bound (show 2 ≤ o.B by lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch) hnorm hA hμ hx
    rw [o.val_hi, o.val_mul, o.val_hi]
    generalize o.val x / o.B ^ (n - 1) * o.val μ / o.B ^ (n + 1) = q at *
    refine ⟨(Nat.le_div_iff_mul_le hd0).2 b₁, ?_⟩
    have := (Nat.div_lt_iff_lt_mul hd0).2 b₂
    lia -filterFacts +splitMatch
  split
  · rename_i hsz
    rw [← hval]
    exact hq _ (Nat.lt_of_lt_of_le (o.val_lt _) (Nat.pow_le_pow_right (by lia -filterFacts +splitMatch) hsz))
  · rename_i hsz
    obtain ⟨ht₁, ht₂⟩ := o.divBlocksW_spec d μ n hn hB hd hnorm hA hμ (o.hi n (o.shl 1 a))
    generalize o.divBlocksW d μ n hn (o.hi n (o.shl 1 a)) = t at ht₁ ht₂
    have hblk : o.val (o.add (o.shl n t.2) (o.lo n (o.shl 1 a))) < o.B ^ (2 * n) := by
      rw [o.val_add, o.val_shl, o.val_lo]
      have h₁ := Nat.mod_lt (o.val (o.shl 1 a)) hBn
      have h₂ : (o.val t.2 + 1) * o.B ^ n ≤ o.val d * o.B ^ n := Nat.mul_le_mul_right _ ht₂
      have h₃ : o.val d * o.B ^ n ≤ o.B ^ n * o.B ^ n := Nat.mul_le_mul_right _ (Nat.le_of_lt hd)
      rw [show 2 * n = n + n by lia -filterFacts +splitMatch, Nat.pow_add]
      rw [Nat.add_mul, Nat.one_mul] at h₂
      lia -filterFacts +splitMatch
    obtain ⟨q₁, q₂⟩ := hq _ hblk
    rw [o.val_add, o.val_shl, o.val_lo] at q₁ q₂
    rw [o.val_add, o.val_shl]
    rw [o.val_hi] at ht₁
    -- `a B = Bⁿ (T₁ d + T₂) + L`, and its quotient is `Bⁿ T₁` plus that of `T₂ Bⁿ + L`.
    have hsplit := Nat.div_add_mod (o.val (o.shl 1 a)) (o.B ^ n)
    rw [hval] at hsplit ht₁ q₁ q₂
    generalize o.val a * o.B / o.B ^ n = A at hsplit ht₁
    generalize o.val a * o.B % o.B ^ n = Lw at hsplit q₁ q₂
    generalize hX : o.val a * o.B = X at *
    have hX' : X = o.val t.1 * o.B ^ n * o.val d + (o.val t.2 * o.B ^ n + Lw) := by
      rw [← hsplit, ht₁]; grind
    have hdiv : X / o.val d = o.val t.1 * o.B ^ n + (o.val t.2 * o.B ^ n + Lw) / o.val d := by
      rw [hX', Nat.add_comm, Nat.add_mul_div_right _ _ hd0, Nat.add_comm]
    rw [hdiv]
    generalize (o.val t.2 * o.B ^ n + Lw) / o.val d = Y at *
    generalize o.val (o.hi (n + 1) (o.mul (o.hi (n - 1) (o.add (o.shl n t.2) (o.lo n (o.shl 1 a))))
      μ)) = Q at *
    constructor <;> lia -filterFacts +splitMatch

/--
`(a / d, a % d)` by Barrett's division with wrapped remainders (`divBlocksW`) when `d` is
normalized, `Bⁿ ≤ 2 d`, at an even base, and the checks of `recipG` hold; otherwise by `divMu`.
-/
public def divMuW (a d : α) : α × α :=
  let n := o.size d
  if hn : 2 ≤ n then
    let m := o.recipG d
    if 8 ≤ o.B ∧ o.B % 2 = 0 ∧ o.le (o.pow n) (o.add d d) = true ∧ m.2 = true then
      o.divBlocksW d m.1 n (by lia -filterFacts +splitMatch) a
    else o.divMu a d
  else o.divMu a d

public theorem divMuW_spec (a d : α) (hd : 0 < o.val d) :
    o.val (o.divMuW a d).1 = o.val a / o.val d ∧ o.val (o.divMuW a d).2 = o.val a % o.val d := by
  unfold divMuW
  dsimp only
  split
  · rename_i hn
    split
    · rename_i hc
      obtain ⟨hB, hB2, hnorm, hok⟩ := hc
      rw [o.le_iff, o.val_pow, o.val_add] at hnorm
      obtain ⟨hA, hμ⟩ := o.recipG_spec hB hB2 _ d rfl (by lia -filterFacts +splitMatch) hok
      obtain ⟨h₁, h₂⟩ := o.divBlocksW_spec d (o.recipG d).1 (o.size d) (by lia -filterFacts +splitMatch) hB (o.val_lt d)
        (by lia -filterFacts +splitMatch) hA hμ a
      generalize o.divBlocksW d (o.recipG d).1 (o.size d) _ a = r at h₁ h₂
      refine ⟨?_, ?_⟩
      · rw [h₁, Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt h₂, Nat.zero_add]
      · rw [h₁, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₂]
    · exact o.divMu_spec a d hd
  · exact o.divMu_spec a d hd

/--
`a / d` by Barrett's division as in `divMuW`, without the remainder of the last block when the
estimate decides the quotient (`divQBlocksW`), and otherwise by `divMuW`'s blocks.
-/
public def divQMuW (a d : α) : α :=
  let n := o.size d
  if hn : 2 ≤ n then
    let m := o.recipG d
    if 8 ≤ o.B ∧ o.B % 2 = 0 ∧ o.le (o.pow n) (o.add d d) = true ∧ m.2 = true then
      let r := o.divQBlocksW d m.1 n (by lia -filterFacts +splitMatch) a
      if r.2 then r.1 else (o.divBlocksW d m.1 n (by lia -filterFacts +splitMatch) a).1
    else (o.divMu a d).1
  else (o.divMu a d).1

public theorem divQMuW_spec (a d : α) (hd : 0 < o.val d) :
    o.val (o.divQMuW a d) = o.val a / o.val d := by
  unfold divQMuW
  dsimp only
  split
  · rename_i hn
    split
    · rename_i hc
      obtain ⟨hB, hB2, hnorm, hok⟩ := hc
      rw [o.le_iff, o.val_pow, o.val_add] at hnorm
      obtain ⟨hA, hμ⟩ := o.recipG_spec hB hB2 _ d rfl (by lia -filterFacts +splitMatch) hok
      split
      · rename_i hr
        exact o.divQBlocksW_spec d _ _ _ hB (o.val_lt d) (by lia -filterFacts +splitMatch) hA hμ a hr
      · obtain ⟨h₁, h₂⟩ := o.divBlocksW_spec d (o.recipG d).1 (o.size d) (by lia -filterFacts +splitMatch) hB (o.val_lt d)
          (by lia -filterFacts +splitMatch) hA hμ a
        rw [h₁, Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt h₂, Nat.zero_add]
    · exact (o.divMu_spec a d hd).1
  · exact (o.divMu_spec a d hd).1

/-! ## A reciprocal of the top limbs

GMP's `mpn_mu_div_qr` and `mpn_mu_divappr_q` divide by a reciprocal shorter than the divisor: for
a quotient of `n` limbs by `n` limbs, one of about `n / 2` limbs, of the top limbs of the divisor,
with the quotient in two blocks of that size. Newton's iteration on half the limbs costs half as
much, and the products of the blocks are half as long.

`D = ⌊d / Bⁿ⁻ᵏ⁻¹⌋ + 1` (`topD`) is the top `k + 1` limbs of the `n`-limb `d`, plus one, so that
`d < D Bⁿ⁻ᵏ⁻¹`, and `μ` its reciprocal from `recipG`. For `x < 2 Bᵏ d`, the estimate
`⌊⌊x / Bⁿ⁻¹⌋ μ / Bᵏ⁺²⌋` is at most 7 below `⌊x / d⌋` (`trunc_bound`): the remainder is less than
`8 d`, its residue modulo `B^N - 1` for `N > n` (`barrettT`).
-/

/-- The top `k + 1` limbs of the `n`-limb `d`, plus one. -/
@[expose] public def topD (d : α) (n k : Nat) : α := o.add (o.hi (n - k - 1) d) o.one

theorem val_topD (d : α) (n k : Nat) : o.val (o.topD d n k) = o.val d / o.B ^ (n - k - 1) + 1 := by
  rw [topD, o.val_add, o.val_hi, o.val_one]

/--
Barrett's step for `x < 2 Bᵏ d` by the `n`-limb `d`, with `μ` the reciprocal of `topD d n k`: a
quotient of `k + 1` limbs at most, and the remainder from residues modulo `B^N - 1`, `q d` by
`mulMod`, as in `barrettW`.
-/
public def barrettT (x d μ : α) (n k : Nat) : α × α :=
  let q := o.hi (k + 2) (o.mul (o.hi (n - 1) x) μ)
  let N := o.mulModSize (n + 1)
  let w := o.foldM N 4 (o.mulMod (n + 1) q d)
  let xm := o.foldM N 4 x
  let r := if o.le w xm then o.sub xm w else o.sub (o.add xm (o.sub (o.pow N) o.one)) w
  o.fixUp x d q r 8

/-- The conditions on `d` and `μ` of the steps by the reciprocal of the top limbs. -/
public structure TruncOK (d μ : α) (n k : Nat) : Prop where
  hB : 8 ≤ o.B
  hk : 1 ≤ k
  hkn : k + 1 ≤ n
  hd : o.val d < o.B ^ n
  hnorm : o.B ^ n ≤ 2 * o.val d
  hA : (o.val d / o.B ^ (n - k - 1) + 1) * o.val μ ≤ o.B ^ (2 * (k + 1))
  hμ : o.B ^ (2 * (k + 1)) < (o.val d / o.B ^ (n - k - 1) + 1) * (o.val μ + 5)

theorem trunc_est {d μ : α} {n k : Nat} (h : o.TruncOK d μ n k) (x : α)
    (hx : o.val x < 2 * o.B ^ k * o.val d) :
    o.val (o.hi (k + 2) (o.mul (o.hi (n - 1) x) μ)) * o.val d ≤ o.val x ∧
      o.val x < (o.val (o.hi (k + 2) (o.mul (o.hi (n - 1) x) μ)) + 8) * o.val d := by
  rw [o.val_hi, o.val_mul, o.val_hi]
  exact trunc_bound h.hB h.hk h.hkn h.hd h.hnorm h.hA h.hμ hx

/-- The estimate of `barrettT` and the quotient. -/
theorem trunc_est_div {d μ : α} {n k : Nat} (h : o.TruncOK d μ n k) (x : α)
    (hx : o.val x < 2 * o.B ^ k * o.val d) :
    o.val (o.hi (k + 2) (o.mul (o.hi (n - 1) x) μ)) ≤ o.val x / o.val d ∧
      o.val x / o.val d ≤ o.val (o.hi (k + 2) (o.mul (o.hi (n - 1) x) μ)) + 7 := by
  have hd0 : 0 < o.val d := by have := Nat.pow_pos (n := n) (show 0 < o.B by have := h.hB; lia -filterFacts +splitMatch); have := h.hnorm; lia -filterFacts +splitMatch
  obtain ⟨b₁, b₂⟩ := o.trunc_est h x hx
  generalize o.val (o.hi (k + 2) (o.mul (o.hi (n - 1) x) μ)) = q at *
  refine ⟨(Nat.le_div_iff_mul_le hd0).2 b₁, ?_⟩
  have := (Nat.div_lt_iff_lt_mul hd0).2 b₂
  lia -filterFacts +splitMatch

public theorem barrettT_spec (x d μ : α) (n k : Nat) (h : o.TruncOK d μ n k)
    (hx : o.val x < 2 * o.B ^ k * o.val d) :
    o.IsDivRem (o.val x) (o.val d) (o.barrettT x d μ n k) := by
  have hB := h.hB
  have hd := h.hd
  have hd0 : 0 < o.val d := by have := Nat.pow_pos (n := n) (show 0 < o.B by lia -filterFacts +splitMatch); have := h.hnorm; lia -filterFacts +splitMatch
  obtain ⟨b₁, b₂⟩ := o.trunc_est h x hx
  unfold barrettT
  dsimp only
  have hN := o.le_mulModSize (n + 1)
  have hwN : ∀ q : α, o.val (o.foldM (o.mulModSize (n + 1)) 4 (o.mulMod (n + 1) q d)) =
      o.val q * o.val d % (o.B ^ o.mulModSize (n + 1) - 1) := fun q => by
    rw [o.val_foldM _ (by lia -filterFacts +splitMatch), o.val_mulMod]
  generalize o.mulModSize (n + 1) = N at *
  generalize o.hi (k + 2) (o.mul (o.hi (n - 1) x) μ) = q at *
  -- The modulus exceeds `8 d`.
  have hM : 8 * o.val d < o.B ^ N - 1 := by
    have h₁ : o.B ^ n * 8 ≤ o.B ^ (n + 1) := by rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ hB
    have h₂ : o.B ^ (n + 1) ≤ o.B ^ N := Nat.pow_le_pow_right (by lia -filterFacts +splitMatch) hN
    lia -filterFacts +splitMatch
  have hw := hwN q
  have hxm : o.val (o.foldM N 4 x) = o.val x % (o.B ^ N - 1) := o.val_foldM N (by lia -filterFacts +splitMatch) 4 x
  have hr := sub_of_mod (a := o.val x) (b := o.val q * o.val d) (M := o.B ^ N - 1) b₁ (by lia -filterFacts +splitMatch)
  apply o.fixUp_spec x d hd0
  split
  · rename_i hle
    rw [o.le_iff, hw, hxm] at hle
    rw [o.val_sub _ _ (by rw [hw, hxm]; exact hle), hw, hxm]
    rw [ite_eq_left hle] at hr
    lia -filterFacts +splitMatch
  · rename_i hle
    have hlt := o.le_false (by simpa using hle)
    rw [hw, hxm] at hlt
    have hmod := Nat.mod_lt (o.val q * o.val d) (show 0 < o.B ^ N - 1 by lia -filterFacts +splitMatch)
    rw [o.val_sub _ _ (by rw [o.val_add, o.val_pow_sub_one, hw, hxm]; lia -filterFacts +splitMatch), o.val_add,
      o.val_pow_sub_one, hw, hxm]
    rw [ite_eq_right (by lia -filterFacts +splitMatch)] at hr
    lia -filterFacts +splitMatch

/-- `a` by the `n`-limb `d`, `k` limbs of quotient at a time from the top, by `barrettT`. -/
public def divBlocksT (d μ : α) (n k : Nat) (hk : 0 < k) (a : α) : α × α :=
  if o.size a ≤ n + k then o.barrettT a d μ n k
  else
    let t := divBlocksT d μ n k hk (o.hi k a)
    let s := o.barrettT (o.add (o.shl k t.2) (o.lo k a)) d μ n k
    (o.add (o.shl k t.1) s.1, s.2)
termination_by o.size a
decreasing_by rw [o.size_hi]; lia -filterFacts +splitMatch

/-- A block below `d Bᵏ` is below `2 Bᵏ d`. -/
theorem block_lt {k : Nat} {t d L : Nat} (ht : t < d) (hL : L < o.B ^ k) :
    t * o.B ^ k + L < 2 * o.B ^ k * d := by
  have h₂ : (t + 1) * o.B ^ k ≤ d * o.B ^ k := Nat.mul_le_mul_right _ ht
  have h₃ : d * o.B ^ k ≤ o.B ^ k * d := Nat.le_of_eq (Nat.mul_comm _ _)
  rw [Nat.add_mul, Nat.one_mul] at h₂
  have : 0 < o.B ^ k * d := by
    have : 0 < d := by lia -filterFacts +splitMatch
    exact Nat.mul_pos (Nat.pow_pos (by have := o.one_lt_B; lia -filterFacts +splitMatch)) this
  lia -filterFacts +splitMatch

/-- A dividend of `n + k` limbs at most is below `2 Bᵏ d`. -/
theorem first_lt {d μ : α} {n k : Nat} (h : o.TruncOK d μ n k) (a : α) (hsz : o.size a ≤ n + k) :
    o.val a < 2 * o.B ^ k * o.val d := by
  have h₁ := Nat.lt_of_lt_of_le (o.val_lt a) (Nat.pow_le_pow_right (by have := h.hB; lia -filterFacts +splitMatch) hsz)
  rw [Nat.pow_add] at h₁
  have h₂ : o.B ^ n * o.B ^ k ≤ 2 * o.val d * o.B ^ k := Nat.mul_le_mul_right _ h.hnorm
  have e : 2 * o.val d * o.B ^ k = 2 * o.B ^ k * o.val d := by grind
  lia -filterFacts +splitMatch

public theorem divBlocksT_spec (d μ : α) (n k : Nat) (hk : 0 < k) (h : o.TruncOK d μ n k)
    (a : α) : o.IsDivRem (o.val a) (o.val d) (o.divBlocksT d μ n k hk a) := by
  have hBk : 0 < o.B ^ k := Nat.pow_pos (by have := h.hB; lia -filterFacts +splitMatch)
  induction a using WellFounded.induction (InvImage.wf o.size Nat.lt_wfRel.wf) with
  | h a ih =>
    unfold divBlocksT
    split
    · rename_i hsz
      exact o.barrettT_spec _ _ _ _ _ h (o.first_lt h a hsz)
    · rename_i hsz
      dsimp only
      obtain ⟨ht₁, ht₂⟩ := ih (o.hi k a) (by
        show o.size (o.hi k a) < o.size a
        rw [o.size_hi]; lia -filterFacts +splitMatch)
      generalize o.divBlocksT d μ n k hk (o.hi k a) = t at ht₁ ht₂
      have hblk : o.val (o.add (o.shl k t.2) (o.lo k a)) < 2 * o.B ^ k * o.val d := by
        rw [o.val_add, o.val_shl, o.val_lo]
        exact o.block_lt ht₂ (Nat.mod_lt _ hBk)
      obtain ⟨hs₁, hs₂⟩ := o.barrettT_spec (o.add (o.shl k t.2) (o.lo k a)) d μ n k h hblk
      generalize o.barrettT (o.add (o.shl k t.2) (o.lo k a)) d μ n k = s at hs₁ hs₂
      refine ⟨?_, hs₂⟩
      rw [o.val_add, o.val_lo] at hs₁
      rw [o.val_shl] at hs₁
      rw [o.val_hi] at ht₁
      show o.val a = o.val (o.add (o.shl k t.1) s.1) * o.val d + o.val s.2
      rw [o.val_add, o.val_shl]
      have hsplit := Nat.div_add_mod (o.val a) (o.B ^ k)
      generalize o.val a / o.B ^ k = A at hsplit ht₁
      generalize o.val a % o.B ^ k = L at hsplit hs₁
      generalize o.B ^ k = P at *
      rw [← hsplit, ht₁]
      generalize o.val t.1 = T₁ at *
      generalize o.val t.2 = T₂ at *
      generalize o.val s.1 = S₁ at *
      generalize o.val s.2 = S₂ at *
      generalize o.val d = D at *
      grind

/-- Dropping the last limb of an estimate at most 7 below, when its last limb is not near `B`. -/
private theorem div_stable7 {q y P : Nat} (h₁ : q ≤ y) (h₂ : y ≤ q + 7) (h₃ : q % P + 7 < P) :
    y / P = q / P := by
  have hP : 0 < P := by lia -filterFacts +splitMatch
  have hq := Nat.div_add_mod q P
  have hy : y = P * (q / P) + (q % P + (y - q)) := by lia -filterFacts +splitMatch
  rw [hy, Nat.add_comm, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (by lia -filterFacts +splitMatch), Nat.zero_add]

/--
The quotient of `a` by the `n`-limb `d` as in `divQBlocksW`, with blocks of `k` limbs by the
reciprocal `μ` of `topD d n k`, and whether the estimate's last limb decides it.
-/
public def divQBlocksT (d μ : α) (n k : Nat) (hk : 0 < k) (a : α) : α × Bool :=
  let a' := o.shl 1 a
  let qt := if o.size a' ≤ n + k then o.hi (k + 2) (o.mul (o.hi (n - 1) a') μ)
    else
      let t := o.divBlocksT d μ n k hk (o.hi k a')
      let x := o.add (o.shl k t.2) (o.lo k a')
      o.add (o.shl k t.1) (o.hi (k + 2) (o.mul (o.hi (n - 1) x) μ))
  (o.hi 1 qt, o.le (o.add (o.add (o.lo 1 qt) o.seven) o.one) (o.pow 1))

public theorem divQBlocksT_spec (d μ : α) (n k : Nat) (hk : 0 < k) (h : o.TruncOK d μ n k)
    (a : α) (hok : (o.divQBlocksT d μ n k hk a).2 = true) :
    o.val (o.divQBlocksT d μ n k hk a).1 = o.val a / o.val d := by
  have hB := h.hB
  have hBk : 0 < o.B ^ k := Nat.pow_pos (by lia -filterFacts +splitMatch)
  have hd0 : 0 < o.val d := by have := Nat.pow_pos (n := n) (show 0 < o.B by lia -filterFacts +splitMatch); have := h.hnorm; lia -filterFacts +splitMatch
  unfold divQBlocksT at hok ⊢
  dsimp only at hok ⊢
  -- The estimate is at most 7 below the quotient of `a B`.
  have hY : ∀ qt : α, (o.val qt ≤ o.val a * o.B / o.val d ∧ o.val a * o.B / o.val d ≤ o.val qt + 7) →
      o.le (o.add (o.add (o.lo 1 qt) o.seven) o.one) (o.pow 1) = true →
      o.val (o.hi 1 qt) = o.val a / o.val d := by
    intro qt ⟨y₁, y₂⟩ hc
    rw [o.le_iff, o.val_add, o.val_add, o.val_lo, o.val_seven, o.val_one, o.val_pow,
      Nat.pow_one] at hc
    rw [o.val_hi, Nat.pow_one, ← div_stable7 y₁ y₂ (by lia -filterFacts +splitMatch), Nat.div_div_eq_div_mul,
      Nat.mul_div_mul_right _ _ (by lia -filterFacts +splitMatch)]
  apply hY _ ?_ hok
  have hval : o.val (o.shl 1 a) = o.val a * o.B := by rw [o.val_shl, Nat.pow_one]
  split
  · rename_i hsz
    rw [← hval]
    exact o.trunc_est_div h _ (o.first_lt h _ hsz)
  · rename_i hsz
    obtain ⟨ht₁, ht₂⟩ := o.divBlocksT_spec d μ n k hk h (o.hi k (o.shl 1 a))
    generalize o.divBlocksT d μ n k hk (o.hi k (o.shl 1 a)) = t at ht₁ ht₂
    have hblk : o.val (o.add (o.shl k t.2) (o.lo k (o.shl 1 a))) < 2 * o.B ^ k * o.val d := by
      rw [o.val_add, o.val_shl, o.val_lo]
      exact o.block_lt ht₂ (Nat.mod_lt _ hBk)
    obtain ⟨q₁, q₂⟩ := o.trunc_est_div h _ hblk
    rw [o.val_add, o.val_shl, o.val_lo] at q₁ q₂
    rw [o.val_add, o.val_shl]
    rw [o.val_hi] at ht₁
    -- `a B = Bᵏ (T₁ d + T₂) + L`, and its quotient is `Bᵏ T₁` plus that of `T₂ Bᵏ + L`.
    have hsplit := Nat.div_add_mod (o.val (o.shl 1 a)) (o.B ^ k)
    rw [hval] at hsplit ht₁ q₁ q₂
    generalize o.val a * o.B / o.B ^ k = A at hsplit ht₁
    generalize o.val a * o.B % o.B ^ k = Lw at hsplit q₁ q₂
    generalize hX : o.val a * o.B = X at *
    have hX' : X = o.val t.1 * o.B ^ k * o.val d + (o.val t.2 * o.B ^ k + Lw) := by
      rw [← hsplit, ht₁]; grind
    have hdiv : X / o.val d = o.val t.1 * o.B ^ k + (o.val t.2 * o.B ^ k + Lw) / o.val d := by
      rw [hX', Nat.add_comm, Nat.add_mul_div_right _ _ hd0, Nat.add_comm]
    rw [hdiv]
    generalize (o.val t.2 * o.B ^ k + Lw) / o.val d = Y at *
    generalize o.val (o.hi (k + 2) (o.mul (o.hi (n - 1) (o.add (o.shl k t.2) (o.lo k (o.shl 1 a))))
      μ)) = Q at *
    constructor <;> lia -filterFacts +splitMatch

/--
The size of the reciprocal for a quotient of `qn` limbs by `n` limbs, as GMP's
`mpn_mu_divappr_q_choose_in`: a partition of the quotient into blocks of at most `n` limbs, two
blocks of half the quotient when it has more than a third of the divisor's limbs, and one block
below that.
-/
@[expose] public def chooseIn (qn n : Nat) : Nat :=
  if n < qn then (qn - 1) / ((qn - 1) / n + 1) + 1
  else if n < 3 * qn then (qn - 1) / 2 + 1
  else qn

/--
Whether Barrett's division by the reciprocal of the top `k + 1` limbs applies: at an even base,
`k + 1 ≤ n`, a normalized `d`, a normalized `topD d n k` of `k + 1` limbs and the checks of
`recipG`.
-/
@[expose] public def truncOK (d : α) (n k : Nat) (m : α × Bool) : Bool :=
  decide (8 ≤ o.B ∧ o.B % 2 = 0 ∧ 1 ≤ k ∧ k + 1 ≤ n) && o.le (o.pow n) (o.add d d) &&
    decide (o.size (o.topD d n k) = k + 1) &&
    o.le (o.pow (k + 1)) (o.add (o.topD d n k) (o.topD d n k)) && m.2

theorem truncOK_spec (d : α) (n k : Nat) (hn : o.size d = n)
    (h : o.truncOK d n k (o.recipG (o.topD d n k)) = true) :
    o.TruncOK d (o.recipG (o.topD d n k)).1 n k := by
  simp only [truncOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hB, hB2, hk, hkn⟩, hnorm⟩, hsz⟩, hnormD⟩, hok⟩ := h
  rw [o.le_iff, o.val_pow, o.val_add] at hnorm hnormD
  rw [← hsz] at hnormD
  obtain ⟨hA, hμ⟩ := o.recipG_spec hB hB2 _ _ rfl (by lia -filterFacts +splitMatch) hok
  rw [hsz, o.val_topD] at hA hμ
  have hd := o.val_lt d
  rw [hn] at hd
  exact ⟨hB, hk, hkn, hd, by lia -filterFacts +splitMatch, hA, hμ⟩

/--
`(a / d, a % d)` by Barrett's division with the reciprocal of the top `k + 1` limbs of `d`, `k`
from `chooseIn` (`divBlocksT`), when `truncOK` holds; otherwise by `divMuW`.
-/
public def divMuT (a d : α) : α × α :=
  let n := o.size d
  let k := chooseIn (o.size a - n) n
  let m := o.recipG (o.topD d n k)
  if h : o.truncOK d n k m = true then
    o.divBlocksT d m.1 n k (by simp only [truncOK, Bool.and_eq_true, decide_eq_true_eq] at h; lia -filterFacts +splitMatch) a
  else o.divMuW a d

public theorem divMuT_spec (a d : α) (hd : 0 < o.val d) :
    o.val (o.divMuT a d).1 = o.val a / o.val d ∧ o.val (o.divMuT a d).2 = o.val a % o.val d := by
  unfold divMuT
  dsimp only
  split
  · rename_i h
    obtain ⟨h₁, h₂⟩ := o.divBlocksT_spec d _ _ _ _ (o.truncOK_spec d _ _ rfl h) a
    generalize o.divBlocksT d _ _ _ _ a = r at h₁ h₂
    refine ⟨?_, ?_⟩
    · rw [h₁, Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt h₂, Nat.zero_add]
    · rw [h₁, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₂]
  · exact o.divMuW_spec a d hd

/--
`a / d` as in `divMuT`, without the remainder of the last block when the estimate decides the
quotient (`divQBlocksT`); otherwise by `divQMuW`.
-/
public def divQMuT (a d : α) : α :=
  let n := o.size d
  let k := chooseIn (o.size a - n) n
  let m := o.recipG (o.topD d n k)
  if h : o.truncOK d n k m = true then
    have hk : 0 < k := by simp only [truncOK, Bool.and_eq_true, decide_eq_true_eq] at h; lia -filterFacts +splitMatch
    let r := o.divQBlocksT d m.1 n k hk a
    if r.2 then r.1 else (o.divBlocksT d m.1 n k hk a).1
  else o.divQMuW a d

public theorem divQMuT_spec (a d : α) (hd : 0 < o.val d) :
    o.val (o.divQMuT a d) = o.val a / o.val d := by
  unfold divQMuT
  dsimp only
  split
  · rename_i h
    have hT := o.truncOK_spec d _ _ rfl h
    split
    · rename_i hr
      exact o.divQBlocksT_spec d _ _ _ _ hT a hr
    · obtain ⟨h₁, h₂⟩ := o.divBlocksT_spec d _ _ _ _ hT a
      rw [h₁, Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt h₂, Nat.zero_add]
  · exact o.divQMuW_spec a d hd

end NatOps

end MPN
