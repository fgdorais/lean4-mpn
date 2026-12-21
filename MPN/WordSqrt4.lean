/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais, Kim Morrison
-/
module

public import MPN.WordSqrt
public import MPN.Shift

/-!
# The square root of four limbs

`sqrtRem4 n₃ n₂ n₁ n₀` is `⌊√N⌋` and `N - ⌊√N⌋²` for a normalized `N` of four limbs, in limbs only:
Zimmermann's step on the root `t` of the top two limbs (`sqrt2W`) gives a root that is exact or
one too big from the top three limbs (`rootCand`), with the quotient by `2 t` as the quotient by
`t` halved, and `fixRoot` takes the low three limbs of `N - S²` (`subSq3`), whose top limb tells
whether `S² > N`, in which case it takes them again for `S - 1`. This replaces the comparison of
`q²` with the remainder of Zimmermann's step by one more square in the rare case.

`sqrtRemShifted` is the same for any `a` of at most four limbs: the candidate of `a 4ᵏ`, normalized,
shifted back by `k` bits is a candidate for `a`, which `fixRoot` corrects on the limbs of `a`
themselves, so that the remainder needs no shift back.
-/
namespace MPN.WordArray
variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L]

variable (A) in
/-- The low three limbs of `N - S²`, modulo `β³`, for `N = n₂ β² + n₁ β + n₀` and `S = s₁ β + s₀`. -/
@[inline, expose] public def subSq3 (n₂ n₁ n₀ s₁ s₀ : L) : L × L × L :=
  let a₀ := R.mul s₀ s₀
  let a₁ := R.mulh s₀ s₀
  let m₀ := R.mul s₀ s₁
  let m₁ := R.mulh s₀ s₁
  let x := R.addC a₁ m₀ R.zero
  let y := R.addC x.1 m₀ R.zero
  let x₂ := R.add (R.add (R.add m₁ m₁) (R.mul s₁ s₁)) (R.add x.2 y.2)
  let r₀ := R.subC n₀ a₀ R.zero
  let r₁ := R.subC n₁ y.1 r₀.2
  (r₀.1, r₁.1, R.sub (R.sub n₂ x₂) r₁.2)

public theorem val_subSq3 (n₂ n₁ n₀ s₁ s₀ : L) :
    ∃ K : Int, ((LA.val (subSq3 A n₂ n₁ n₀ s₁ s₀).1 + 2 ^ LA.w * LA.val (subSq3 A n₂ n₁ n₀ s₁ s₀).2.1 +
      2 ^ LA.w * 2 ^ LA.w * LA.val (subSq3 A n₂ n₁ n₀ s₁ s₀).2.2 : Nat) : Int) +
      ((LA.val s₁ * 2 ^ LA.w + LA.val s₀) * (LA.val s₁ * 2 ^ LA.w + LA.val s₀) : Nat) =
      ((LA.val n₀ + 2 ^ LA.w * LA.val n₁ + 2 ^ LA.w * 2 ^ LA.w * LA.val n₂ : Nat) : Int) +
        (2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w : Nat) * K := by
  simp only [subSq3]
  have e₁ := R.val_mul s₀ s₀
  have e₁' := R.val_mulh s₀ s₀
  have e₂ := R.val_mul s₀ s₁
  have e₂' := R.val_mulh s₀ s₁
  have e₃ := R.val_addC (R.mulh s₀ s₀) (R.mul s₀ s₁) R.zero
  have e₄ := R.val_addC (R.addC (R.mulh s₀ s₀) (R.mul s₀ s₁) R.zero).1 (R.mul s₀ s₁) R.zero
  generalize R.addC (R.mulh s₀ s₀) (R.mul s₀ s₁) R.zero = x at *
  generalize R.addC x.1 (R.mul s₀ s₁) R.zero = y at *
  have e₅ := R.val_add (R.mulh s₀ s₁) (R.mulh s₀ s₁)
  have e₆ := R.val_mul s₁ s₁
  have e₇ := R.val_add (R.add (R.mulh s₀ s₁) (R.mulh s₀ s₁)) (R.mul s₁ s₁)
  have e₈ := R.val_add x.2 y.2
  have e₉ := R.val_add (R.add (R.add (R.mulh s₀ s₁) (R.mulh s₀ s₁)) (R.mul s₁ s₁)) (R.add x.2 y.2)
  generalize R.add (R.add (R.add (R.mulh s₀ s₁) (R.mulh s₀ s₁)) (R.mul s₁ s₁)) (R.add x.2 y.2) = x₂ at *
  have f₁ := R.val_subC n₀ (R.mul s₀ s₀) R.zero
  have f₂ := R.val_subC n₁ y.1 (R.subC n₀ (R.mul s₀ s₀) R.zero).2
  generalize R.subC n₀ (R.mul s₀ s₀) R.zero = r₀ at *
  generalize R.subC n₁ y.1 r₀.2 = r₁ at *
  have f₃ := R.val_sub n₂ x₂
  have f₄ := R.val_sub (R.sub n₂ x₂) r₁.2
  rw [R.val_zero] at e₃ e₄ f₁
  have := LA.val_lt x₂; have := LA.val_lt r₁.2; have := LA.val_lt n₂
  generalize 2 ^ LA.w = B at *
  have d₁ := Nat.div_add_mod (LA.val s₀ * LA.val s₀) B
  have d₂ := Nat.div_add_mod (LA.val s₀ * LA.val s₁) B
  have d₅ := Nat.div_add_mod (LA.val (R.mulh s₀ s₁) + LA.val (R.mulh s₀ s₁)) B
  have d₆ := Nat.div_add_mod (LA.val s₁ * LA.val s₁) B
  have d₇ := Nat.div_add_mod (LA.val (R.add (R.mulh s₀ s₁) (R.mulh s₀ s₁)) + LA.val (R.mul s₁ s₁)) B
  have d₈ := Nat.div_add_mod (LA.val x.2 + LA.val y.2) B
  have d₉ := Nat.div_add_mod (LA.val (R.add (R.add (R.mulh s₀ s₁) (R.mulh s₀ s₁)) (R.mul s₁ s₁)) +
    LA.val (R.add x.2 y.2)) B
  have d₃ := Nat.div_add_mod (LA.val n₂ + (B - LA.val x₂)) B
  have d₄ := Nat.div_add_mod (LA.val (R.sub n₂ x₂) + (B - LA.val r₁.2)) B
  rw [← e₁, ← e₁'] at d₁
  rw [← e₂, ← e₂'] at d₂
  rw [← e₅] at d₅
  rw [← e₆] at d₆
  rw [← e₇] at d₇
  rw [← e₈] at d₈
  rw [← e₉] at d₉
  rw [← f₃] at d₃
  rw [← f₄] at d₄
  generalize (LA.val n₂ + (B - LA.val x₂)) / B = q₆ at *
  generalize (LA.val (R.sub n₂ x₂) + (B - LA.val r₁.2)) / B = q₇ at *
  generalize (LA.val (R.mulh s₀ s₁) + LA.val (R.mulh s₀ s₁)) / B = q₁ at *
  generalize LA.val s₁ * LA.val s₁ / B = q₂ at *
  generalize (LA.val (R.add (R.mulh s₀ s₁) (R.mulh s₀ s₁)) + LA.val (R.mul s₁ s₁)) / B = q₃ at *
  generalize (LA.val x.2 + LA.val y.2) / B = q₄ at *
  generalize (LA.val (R.add (R.add (R.mulh s₀ s₁) (R.mulh s₀ s₁)) (R.mul s₁ s₁)) + LA.val (R.add x.2 y.2)) / B = q₅ at *
  refine ⟨2 - (q₆ : Int) - q₇ + q₁ + q₂ + q₃ + q₄ + q₅, ?_⟩
  generalize LA.val (R.sub (R.sub n₂ x₂) r₁.2) = r₂ at *
  generalize LA.val (R.sub n₂ x₂) = t at *
  generalize LA.val (R.add (R.add (R.mulh s₀ s₁) (R.mulh s₀ s₁)) (R.mul s₁ s₁)) = p₂ at *
  generalize LA.val (R.add (R.mulh s₀ s₁) (R.mulh s₀ s₁)) = p at *
  generalize LA.val (R.add x.2 y.2) = cc at *
  generalize LA.val (R.mul s₁ s₁) = sq at *
  generalize LA.val (R.mulh s₀ s₁) = m₁ at *
  generalize LA.val (R.mul s₀ s₁) = m₀ at *
  generalize LA.val (R.mulh s₀ s₀) = a₁ at *
  generalize LA.val (R.mul s₀ s₀) = a₀ at *
  generalize LA.val x₂ = X₂ at *
  generalize LA.val r₁.2 = b₁ at *
  generalize LA.val r₁.1 = R₁ at *
  generalize LA.val r₀.2 = b₀ at *
  generalize LA.val r₀.1 = R₀ at *
  generalize LA.val x.1 = x₁ at *
  generalize LA.val x.2 = c₁ at *
  generalize LA.val y.1 = y₁ at *
  generalize LA.val y.2 = c₂ at *
  generalize LA.val s₀ = S₀ at *
  generalize LA.val s₁ = S₁ at *
  generalize LA.val n₀ = N₀ at *
  generalize LA.val n₁ = N₁ at *
  generalize LA.val n₂ = N₂ at *
  have g₃ : ((N₂ + (B - X₂) : Nat) : Int) = N₂ - X₂ + B := by lia
  have g₄ : ((t + (B - b₁) : Nat) : Int) = t - b₁ + B := by lia
  have h₃ : (t : Int) = N₂ - X₂ + B - B * q₆ := by lia
  have h₄ : (r₂ : Int) = t - b₁ + B - B * q₇ := by lia
  have h₀ : (R₀ : Int) = N₀ + B * b₀ - a₀ := by lia
  have h₁ : (R₁ : Int) = N₁ + B * b₁ - y₁ - b₀ := by lia
  have hx₁ : (x₁ : Int) = a₁ + m₀ - B * c₁ := by lia
  have hy₁ : (y₁ : Int) = x₁ + m₀ - B * c₂ := by lia
  have hX₂ : (X₂ : Int) = p₂ + cc - B * q₅ := by lia
  have hp₂ : (p₂ : Int) = p + sq - B * q₃ := by lia
  have hcc : (cc : Int) = c₁ + c₂ - B * q₄ := by lia
  have hp : (p : Int) = m₁ + m₁ - B * q₁ := by lia
  have hsq : (sq : Int) = S₁ * S₁ - B * q₂ := by
    have : ((S₁ * S₁ : Nat) : Int) = B * q₂ + sq := by exact_mod_cast d₆.symm
    push_cast at this; lia
  have ha₀ : (a₀ : Int) = S₀ * S₀ - B * a₁ := by
    have : ((S₀ * S₀ : Nat) : Int) = B * a₁ + a₀ := by exact_mod_cast d₁.symm
    push_cast at this; lia
  have hm₀ : (m₀ : Int) = S₀ * S₁ - B * m₁ := by
    have : ((S₀ * S₁ : Nat) : Int) = B * m₁ + m₀ := by exact_mod_cast d₂.symm
    push_cast at this; lia
  push_cast
  rw [h₄, h₃, h₀, h₁, hy₁, hx₁, hX₂, hp₂, hcc, hp, hsq, ha₀, hm₀]
  grind


private theorem quot_split {rv t B n : Nat} (ht : 0 < t) :
    (rv * B + n) / t = rv / t * B + (rv % t * B + n) / t := by
  have := Nat.div_add_mod rv t
  conv => lhs; rw [← this]
  rw [show (t * (rv / t) + rv % t) * B + n = (rv % t * B + n) + t * (rv / t * B) by grind,
    Nat.add_mul_div_left _ _ ht]
  lia

private theorem q_le {rv t B n : Nat} (hr : rv ≤ 2 * t) (hn : n < B) (hB : B ≤ 2 * t) :
    (rv * B + n) / (2 * t) ≤ B := by
  have h0 : 0 < 2 * t := by
    rcases Nat.eq_zero_or_pos B with e | e
    · lia
    · lia
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul h0]
  have := Nat.mul_le_mul_right B hr
  have : (B + 1) * (2 * t) = B * (2 * t) + 2 * t := by grind
  have : 2 * t * B = B * (2 * t) := Nat.mul_comm _ _
  lia

private theorem root_lt {N N' B n t : Nat} (hN : N / B = N' * B + n) (hn : n < B)
    (ht : N' < (t + 1) * (t + 1)) : N < (t + 1) * B * ((t + 1) * B) := by
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with e | e
    · lia
    · exact e
  have h1 : N / B < (N' + 1) * B := by rw [hN]; grind
  have h2 : N < (N' + 1) * B * B := by
    rw [Nat.div_lt_iff_lt_mul hB] at h1; exact h1
  have h3 := Nat.mul_le_mul_right (B * B) (Nat.succ_le_of_lt ht)
  have e : (t + 1) * B * ((t + 1) * B) = (t + 1) * (t + 1) * (B * B) := by grind
  have e' : (N' + 1) * B * B = (N' + 1) * (B * B) := by grind
  lia

private theorem halve {d q B H : Nat} (hd : d ≤ 1) (hq : q < B) (hB : B = 2 * H) :
    (d * H % B + q / 2) % B = (d * B + q) / 2 := by
  subst hB
  rcases (show d = 0 ∨ d = 1 by lia) with e | e <;> subst e
  · simp only [Nat.zero_mul, Nat.zero_mod, Nat.zero_add]; exact Nat.mod_eq_of_lt (by lia)
  · simp only [Nat.one_mul]
    rw [Nat.mod_eq_of_lt (show H < 2 * H by lia), Nat.mod_eq_of_lt (by lia)]
    lia

variable (A) in
/--
A root of `N = n₃ β³ + n₂ β² + n₁ β + n₀` that is `⌊√N⌋` or one above it, for `4 n₃ ≥ β` and any
`n₀`: Zimmermann's step with the root `t` of `n₃ β + n₂` by `sqrt2W` and the quotient
`q = ⌊((n₃ β + n₂ - t²) β + n₁) / (2 t)⌋`, as the quotient by `t` halved; `β - 1` when `q = β`.
-/
@[inline, expose] public def rootCand (n₃ n₂ n₁ : L) : L × L :=
  let t := sqrt2W A n₃ n₂
  let r := R.subC n₂ (R.mul t t) R.zero
  let d := R.div2Rem (R.subC n₃ (R.mulh t t) r.2).1 r.1 t
  let q₀ := R.div2 d.2 n₁ t
  if R.ltB R.one d.1 then (t, R.sub R.zero R.one)
  else (t, R.add (R.shl d.1 (R.sub (R.ofUSize R.wU) R.one)) (R.shr q₀ R.one))

public theorem rootCand_spec (n₃ n₂ n₁ : L) (N : Nat) (hn : 2 ^ LA.w ≤ 4 * LA.val n₃)
    (hN : N / 2 ^ LA.w = (LA.val n₃ * 2 ^ LA.w + LA.val n₂) * 2 ^ LA.w + LA.val n₁) :
    Nat.sqrt N = LA.val (rootCand A n₃ n₂ n₁).1 * 2 ^ LA.w + LA.val (rootCand A n₃ n₂ n₁).2 ∨
      Nat.sqrt N + 1 = LA.val (rootCand A n₃ n₂ n₁).1 * 2 ^ LA.w + LA.val (rootCand A n₃ n₂ n₁).2 := by
  have hB4 := four_le (R := R)
  have hw := R.w_ge
  simp only [rootCand]
  -- the root `t` of the top two limbs and its remainder `r = rlo + β rhi`
  have ht := val_sqrt2W (A := A) n₃ n₂
  generalize hN' : LA.val n₃ * 2 ^ LA.w + LA.val n₂ = N' at ht hN
  generalize sqrt2W A n₃ n₂ = t at *
  have hsq := Nat.sqrt_le N'
  have hsq' := Nat.lt_succ_sqrt N'
  have hr2 := sqrt_rem_le N'
  rw [← ht] at hsq hsq' hr2
  have hN'lt : N' < 2 ^ LA.w * 2 ^ LA.w := by
    have := LA.val_lt n₃; have := LA.val_lt n₂
    have := Nat.mul_le_mul_right (2 ^ LA.w) (show LA.val n₃ + 1 ≤ 2 ^ LA.w by lia); lia
  have htB : LA.val t < 2 ^ LA.w := by rw [ht]; exact sqrt_lt_of hN'lt
  -- `β ≤ 2 t`, since `β² ≤ 4 N'`
  have hBt : 2 ^ LA.w ≤ 2 * LA.val t := by
    have he : 2 ^ LA.w = 2 * 2 ^ (LA.w - 1) := by
      rw [← Nat.pow_succ']; congr 1; lia
    have : 2 ^ (LA.w - 1) ≤ LA.val t := by
      rw [ht]; apply le_sqrt_of
      have := Nat.mul_le_mul_right (2 ^ LA.w) hn
      have e : 2 ^ (LA.w - 1) * 2 ^ (LA.w - 1) * 4 = 2 ^ LA.w * 2 ^ LA.w := by rw [he]; grind
      lia
    lia
  -- the remainder `N' - t² = rlo + β rhi`, at most `2 t`, so `rhi ≤ 1 < t`
  have hrr : LA.val (R.subC n₂ (R.mul t t) R.zero).1 +
      2 ^ LA.w * LA.val (R.subC n₃ (R.mulh t t) (R.subC n₂ (R.mul t t) R.zero).2).1 =
      N' - LA.val t * LA.val t := by
    have e₁ := R.val_subC n₂ (R.mul t t) R.zero
    have e₂ := R.val_subC n₃ (R.mulh t t) (R.subC n₂ (R.mul t t) R.zero).2
    rw [R.val_mul, R.val_zero] at e₁
    rw [R.val_mulh] at e₂
    have hd := Nat.div_add_mod (LA.val t * LA.val t) (2 ^ LA.w)
    have hl₂ := LA.val_lt (R.subC n₃ (R.mulh t t) (R.subC n₂ (R.mul t t) R.zero).2).1
    have hl₁ := LA.val_lt (R.subC n₂ (R.mul t t) R.zero).1
    have hn3 := LA.val_lt n₃
    have hb₁ : LA.val (R.subC n₂ (R.mul t t) R.zero).2 ≤ 1 := by
      have := LA.val_lt n₂; have := Nat.mod_lt (LA.val t * LA.val t) (Nat.two_pow_pos LA.w)
      rcases Nat.lt_or_ge (LA.val (R.subC n₂ (R.mul t t) R.zero).2) 2 with h | h
      · lia
      · have := Nat.mul_le_mul_left (2 ^ LA.w) h; lia
    generalize LA.val (R.subC n₂ (R.mul t t) R.zero).1 = x₁ at *
    generalize LA.val (R.subC n₃ (R.mulh t t) (R.subC n₂ (R.mul t t) R.zero).2).1 = x₂ at *
    generalize LA.val (R.subC n₂ (R.mul t t) R.zero).2 = b₁ at *
    generalize LA.val (R.subC n₃ (R.mulh t t) (R.subC n₂ (R.mul t t) R.zero).2).2 = b₂ at *
    generalize LA.val t * LA.val t / 2 ^ LA.w = m at *
    generalize LA.val t * LA.val t % 2 ^ LA.w = r at *
    generalize LA.val t * LA.val t = P at *
    subst hN'
    generalize 2 ^ LA.w = B at *
    generalize LA.val n₃ = a₃ at *
    generalize LA.val n₂ = a₂ at *
    -- `b₂ = 0`, since `x₁ + B x₂ ≤ N' - P < B²`
    have e₂' : B * x₂ + B * m + B * b₁ = B * a₃ + B * (B * b₂) := by
      rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, e₂]
    have h₂ : B * x₂ + B ≤ B * B := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left B hl₂
    rcases Nat.eq_zero_or_pos b₂ with hb | hb
    · rw [hb, Nat.mul_zero, Nat.mul_zero, Nat.add_zero] at e₂'
      have : B * a₃ = a₃ * B := Nat.mul_comm _ _
      lia
    · have := Nat.mul_le_mul_left B (Nat.le_mul_of_pos_right B hb)
      have : B * a₃ + B ≤ B * B := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left B hn3
      lia
  generalize R.subC n₂ (R.mul t t) R.zero = r at *
  generalize R.subC n₃ (R.mulh t t) r.2 = r' at *
  have htpos : 0 < LA.val t := by lia
  have hrhi : LA.val r'.1 < LA.val t := by
    rcases Nat.lt_or_ge (LA.val r'.1) 2 with h | h
    · lia
    · have := Nat.mul_le_mul_left (2 ^ LA.w) h; lia
  obtain ⟨d₁, d₂⟩ := R.val_div2Rem r'.1 r.1 t hrhi
  have hd₂lt : LA.val (R.div2Rem r'.1 r.1 t).2 < LA.val t := by rw [d₂]; exact Nat.mod_lt _ htpos
  have hq₀ := R.val_div2 (R.div2Rem r'.1 r.1 t).2 n₁ t hd₂lt
  generalize R.div2Rem r'.1 r.1 t = d at *
  generalize R.div2 d.2 n₁ t = q₀ at *
  -- `Q = ⌊(r β + n₁) / t⌋ = d₁ β + q₀` and `q = ⌊Q / 2⌋`
  generalize hrv : N' - LA.val t * LA.val t = rv at hrr hr2
  have hrv' : LA.val r'.1 * 2 ^ LA.w + LA.val r.1 = rv := by lia
  rw [hrv'] at d₁ d₂
  have hQ : (rv * 2 ^ LA.w + LA.val n₁) / LA.val t = LA.val d.1 * 2 ^ LA.w + LA.val q₀ := by
    rw [hq₀, d₁, d₂]; exact quot_split htpos
  -- Zimmermann's step on `N = N' β² + n₁ β + n₀`
  have hNsplit : N = N' * 2 ^ LA.w * 2 ^ LA.w + LA.val n₁ * 2 ^ LA.w + N % 2 ^ LA.w := by
    have := Nat.div_add_mod N (2 ^ LA.w); rw [hN] at this; grind
  have kz := karatsuba_sqrt (B := 2 ^ LA.w) (N' := N') (a₁ := LA.val n₁) (a₀ := N % 2 ^ LA.w)
    (t := LA.val t) ht (LA.val_lt n₁) (Nat.mod_lt _ (Nat.two_pow_pos _)) hBt rfl rfl
  rw [← hNsplit, hrv] at kz
  have hqB := q_le (B := 2 ^ LA.w) (n := LA.val n₁) hr2 (LA.val_lt n₁) hBt
  generalize hq : (rv * 2 ^ LA.w + LA.val n₁) / (2 * LA.val t) = q at kz hqB
  have hqQ : q = (LA.val d.1 * 2 ^ LA.w + LA.val q₀) / 2 := by
    rw [← hq, ← hQ, Nat.div_div_eq_div_mul, Nat.mul_comm (LA.val t) 2]
  have hroot : Nat.sqrt N = LA.val t * 2 ^ LA.w + q ∨ Nat.sqrt N + 1 = LA.val t * 2 ^ LA.w + q := by
    by_cases hc : q * q ≤ (rv * 2 ^ LA.w + LA.val n₁) % (2 * LA.val t) * 2 ^ LA.w + N % 2 ^ LA.w
    · exact .inl (kz.1 hc).1
    · have := kz.2 (Nat.lt_of_not_le hc); lia
  have hNlt : Nat.sqrt N < (LA.val t + 1) * 2 ^ LA.w :=
    sqrt_lt_of (root_lt hN (LA.val_lt n₁) hsq')
  have hw1 : 2 ^ LA.w = 2 * 2 ^ (LA.w - 1) := by rw [← Nat.pow_succ']; congr 1; lia
  by_cases h : LA.val R.one < LA.val d.1
  · rw [ite_eq_left ((R.ltB_iff ..).2 h)]
    rw [R.val_one] at h
    have hqe : q = 2 ^ LA.w := by
      refine Nat.le_antisymm hqB ?_
      rw [hqQ, Nat.le_div_iff_mul_le (by decide)]
      have := Nat.mul_le_mul_right (2 ^ LA.w) (show 2 ≤ LA.val d.1 by lia); lia
    rw [R.val_sub, R.val_zero, R.val_one, Nat.zero_add, Nat.mod_eq_of_lt (by lia)]
    left
    rw [hqe] at hroot
    have : (LA.val t + 1) * 2 ^ LA.w = LA.val t * 2 ^ LA.w + 2 ^ LA.w := by grind
    lia
  · rw [ite_eq_right (fun e => h ((R.ltB_iff ..).1 e))]
    rw [R.val_one] at h
    have hv1 : LA.val (R.sub (R.ofUSize R.wU) R.one) = LA.w - 1 := by
      have hwB : LA.w < 2 ^ LA.w := Nat.lt_two_pow_self
      rw [R.val_sub, R.val_ofUSize, R.toNat_wU, R.val_one, Nat.mod_eq_of_lt hwB,
        show LA.w + (2 ^ LA.w - 1) = (LA.w - 1) + 2 ^ LA.w * 1 by lia,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by lia)]
    rw [R.val_add, R.val_shl, R.val_shr, hv1, R.val_one, Nat.mod_eq_of_lt (show LA.w - 1 < LA.w by lia),
      Nat.mod_eq_of_lt (show 1 < LA.w by lia), Nat.pow_one,
      halve (by lia) (LA.val_lt q₀) hw1, ← hqQ]
    exact hroot

private theorem int_zero_of_mul {P x : Int} (hP : 0 < P) (h₁ : -P < P * x) (h₂ : P * x < P) :
    x = 0 := by
  rcases Int.lt_trichotomy x 0 with h | h | h
  · have : P * x ≤ P * (-1) := Int.mul_le_mul_of_nonneg_left (by lia) (by lia)
    lia
  · exact h
  · have : P * 1 ≤ P * x := Int.mul_le_mul_of_nonneg_left (by lia) (by lia)
    lia

private theorem int_one_of_mul {P x : Int} (hP : 0 < P) (h₁ : 0 < P * x) (h₂ : P * x < 2 * P) :
    x = 1 := by
  have := int_zero_of_mul (x := x - 1) hP (by rw [Int.mul_sub]; lia) (by rw [Int.mul_sub]; lia)
  lia

/-- `subSq3` is `N - S²` when `S² ≤ N ≤ S² + 2 S` for `S < β²`, and its top limb is then at most
`1`; when `N < S² ≤ N + 2 S - 1`, its top limb is at least `2`. -/
public theorem subSq3_cases (n₂ n₁ n₀ s₁ s₀ : L) (N : Nat)
    (hN : N % (2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w) =
      LA.val n₀ + 2 ^ LA.w * LA.val n₁ + 2 ^ LA.w * 2 ^ LA.w * LA.val n₂) :
    let S := LA.val s₁ * 2 ^ LA.w + LA.val s₀
    let r := subSq3 A n₂ n₁ n₀ s₁ s₀
    (S * S ≤ N → N ≤ S * S + 2 * S →
      LA.val r.1 + 2 ^ LA.w * LA.val r.2.1 + 2 ^ LA.w * 2 ^ LA.w * LA.val r.2.2 = N - S * S ∧
        LA.val r.2.2 ≤ 1) ∧
    (N < S * S → S * S ≤ N + 2 * S - 1 → 2 ≤ LA.val r.2.2) := by
  intro S r
  obtain ⟨K, hK⟩ := val_subSq3 (A := A) n₂ n₁ n₀ s₁ s₀
  have hB4 := four_le (R := R)
  have hl₀ := LA.val_lt r.1; have hl₁ := LA.val_lt r.2.1; have hl₂ := LA.val_lt r.2.2
  have hs₀ := LA.val_lt s₀; have hs₁ := LA.val_lt s₁
  have hdm := Nat.div_add_mod N (2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w)
  rw [hN] at hdm
  change ((LA.val r.1 + 2 ^ LA.w * LA.val r.2.1 + 2 ^ LA.w * 2 ^ LA.w * LA.val r.2.2 : Nat) : Int) +
    ((S * S : Nat) : Int) = _ at hK
  generalize LA.val r.1 = r₀ at *
  generalize LA.val r.2.1 = r₁ at *
  generalize LA.val r.2.2 = r₂ at *
  generalize N / (2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w) = m at *
  have hSB : S + 1 ≤ 2 ^ LA.w * 2 ^ LA.w := by
    have := Nat.mul_le_mul_right (2 ^ LA.w) (show LA.val s₁ + 1 ≤ 2 ^ LA.w by lia)
    simp only [S]; lia
  generalize LA.val n₀ + 2 ^ LA.w * LA.val n₁ + 2 ^ LA.w * 2 ^ LA.w * LA.val n₂ = N₃ at *
  generalize S = S' at *
  generalize 2 ^ LA.w = B at *
  -- `R = r₀ + B r₁ + B² r₂` with `r₀ + B r₁ < B²`
  have hlow : r₀ + B * r₁ < B * B := by
    have := Nat.mul_le_mul_left B (show r₁ + 1 ≤ B by lia); lia
  have hB2 : 2 * (B * B) ≤ B * B * B :=
    calc 2 * (B * B) ≤ B * (B * B) := Nat.mul_le_mul_right _ (by lia)
      _ = B * B * B := (Nat.mul_assoc ..).symm
  have hPpos : (0 : Int) < ((B * B * B : Nat) : Int) := by
    have : 0 < B * B * B := Nat.mul_pos (Nat.mul_pos (by lia) (by lia)) (by lia); lia
  have hR : r₀ + B * r₁ + B * B * r₂ < B * B * B := by
    have := Nat.mul_le_mul_left (B * B) (show r₂ + 1 ≤ B by lia)
    have : B * B * B = B * B * B := rfl
    lia
  constructor
  · intro h₁ h₂
    -- the multiple of `B³` is zero
    have hx := int_zero_of_mul (x := K - m) hPpos (by push_cast at hK hdm ⊢; rw [Int.mul_sub]; lia)
      (by push_cast at hK hdm ⊢; rw [Int.mul_sub]; lia)
    refine ⟨by push_cast at hK hdm; rw [show K = m by lia] at hK; lia, ?_⟩
    refine Nat.le_of_lt_succ (Nat.lt_of_not_le fun h => ?_)
    have := Nat.mul_le_mul_left (B * B) h
    push_cast at hK hdm; rw [show K = m by lia] at hK; lia
  · intro h₁ h₂
    have hx := int_one_of_mul (x := K - m) hPpos (by push_cast at hK hdm ⊢; rw [Int.mul_sub]; lia)
      (by push_cast at hK hdm ⊢; rw [Int.mul_sub]; lia)
    push_cast at hK hdm; rw [show K = m + 1 by lia] at hK
    -- `B² r₂ > B³ - 3 B²`
    refine Nat.lt_of_not_le fun h => ?_
    have h' := Nat.mul_le_mul_left (B * B) (show r₂ + 3 ≤ B by
      refine Nat.le_of_not_lt fun h3 => ?_
      lia)
    lia

variable (A) in
/--
`(⌊√N⌋, N - ⌊√N⌋²)` from a root `S = c₁ β + c₀` that is `⌊√N⌋` or one above it, and the low three
limbs of `N`: `subSq3` with `S`, and with `S - 1` when its top limb shows that `S² > N`.
-/
@[inline, expose] public def fixRoot (n₂ n₁ n₀ c₁ c₀ : L) : L × L × L × L × L :=
  let r := subSq3 A n₂ n₁ n₀ c₁ c₀
  if R.ltB R.one r.2.2 then
    let s₁ := if R.isZero c₀ then R.sub c₁ R.one else c₁
    let s₀ := R.sub c₀ R.one
    let r := subSq3 A n₂ n₁ n₀ s₁ s₀
    (s₁, s₀, r.1, r.2.1, r.2.2)
  else (c₁, c₀, r.1, r.2.1, r.2.2)

public theorem fixRoot_spec (n₂ n₁ n₀ c₁ c₀ : L) (N : Nat)
    (hN : N % (2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w) =
      LA.val n₀ + 2 ^ LA.w * LA.val n₁ + 2 ^ LA.w * 2 ^ LA.w * LA.val n₂)
    (hc : Nat.sqrt N = LA.val c₁ * 2 ^ LA.w + LA.val c₀ ∨
      Nat.sqrt N + 1 = LA.val c₁ * 2 ^ LA.w + LA.val c₀) :
    let p := fixRoot A n₂ n₁ n₀ c₁ c₀
    LA.val p.1 * 2 ^ LA.w + LA.val p.2.1 = Nat.sqrt N ∧
      LA.val p.2.2.1 + 2 ^ LA.w * LA.val p.2.2.2.1 + 2 ^ LA.w * 2 ^ LA.w * LA.val p.2.2.2.2 =
        N - Nat.sqrt N * Nat.sqrt N := by
  intro p
  have h₁ := Nat.sqrt_le N
  have h₂ := Nat.lt_succ_sqrt N
  have h₃ := sqrt_rem_le N
  simp only [Nat.succ_eq_add_one] at h₂
  have hsq : (Nat.sqrt N + 1) * (Nat.sqrt N + 1) = Nat.sqrt N * Nat.sqrt N + 2 * Nat.sqrt N + 1 := by
    grind
  have hc₀ := LA.val_lt c₀
  have hB4 := four_le (R := R)
  simp only [p, fixRoot]
  have cs := subSq3_cases (A := A) n₂ n₁ n₀ c₁ c₀ N hN
  simp only at cs
  rcases hc with e | e
  · obtain ⟨v, t⟩ := cs.1 (by rw [← e]; exact h₁) (by rw [← e]; lia)
    rw [ite_eq_right (fun h => by have := (R.ltB_iff ..).1 h; rw [R.val_one] at this; lia)]
    exact ⟨e.symm, by rw [v, e]⟩
  · have t := cs.2 (by rw [← e]; lia) (by rw [← e]; lia)
    rw [ite_eq_left ((R.ltB_iff ..).2 (by rw [R.val_one]; lia))]
    -- `S - 1` in limbs
    have hS : LA.val (if R.isZero c₀ then R.sub c₁ R.one else c₁) * 2 ^ LA.w +
        LA.val (R.sub c₀ R.one) = Nat.sqrt N := by
      rw [R.val_sub c₀, R.val_one]
      split
      · rename_i hz
        have hz := (R.isZero_iff _).1 hz
        rw [R.val_sub, R.val_one, hz]
        rw [hz] at e
        have hc₁ : 1 ≤ LA.val c₁ := by
          rcases Nat.eq_zero_or_pos (LA.val c₁) with h | h
          · rw [h] at e; lia
          · exact h
        have hc₁' := LA.val_lt c₁
        rw [show LA.val c₁ + (2 ^ LA.w - 1) = (LA.val c₁ - 1) + 2 ^ LA.w * 1 by lia,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by lia), Nat.zero_add,
          Nat.mod_eq_of_lt (by lia), Nat.sub_one_mul]
        have : 2 ^ LA.w ≤ LA.val c₁ * 2 ^ LA.w := Nat.le_mul_of_pos_left _ hc₁
        lia
      · rename_i hz
        have hz : LA.val c₀ ≠ 0 := fun h => hz ((R.isZero_iff _).2 h)
        rw [show LA.val c₀ + (2 ^ LA.w - 1) = (LA.val c₀ - 1) + 2 ^ LA.w * 1 by lia,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by lia)]
        lia
    have cs' := subSq3_cases (A := A) n₂ n₁ n₀ (if R.isZero c₀ then R.sub c₁ R.one else c₁)
      (R.sub c₀ R.one) N hN
    simp only at cs'
    rw [hS] at cs'
    obtain ⟨v, -⟩ := cs'.1 h₁ (by lia)
    exact ⟨hS, v⟩

variable (A) in
/-- The top three limbs of `X 2ᵇ` for the four limbs `X` of `x₃ x₂ x₁ x₀`, `0 < b < w`. -/
@[inline, expose] public def shlTop3 (x₃ x₂ x₁ x₀ b : L) : L × L × L :=
  let ws := R.sub (R.ofUSize R.wU) b
  (R.add (R.shl x₃ b) (R.shr x₂ ws), R.add (R.shl x₂ b) (R.shr x₁ ws),
    R.add (R.shl x₁ b) (R.shr x₀ ws))

public theorem shlTop3_spec (x₃ x₂ x₁ x₀ b : L) (hb₀ : 0 < LA.val b) (hb : LA.val b < LA.w)
    (hX : (((LA.val x₃ * 2 ^ LA.w + LA.val x₂) * 2 ^ LA.w + LA.val x₁) * 2 ^ LA.w + LA.val x₀) *
      2 ^ LA.val b < 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w) :
    (((LA.val x₃ * 2 ^ LA.w + LA.val x₂) * 2 ^ LA.w + LA.val x₁) * 2 ^ LA.w + LA.val x₀) *
      2 ^ LA.val b / 2 ^ LA.w =
      (LA.val (shlTop3 A x₃ x₂ x₁ x₀ b).1 * 2 ^ LA.w + LA.val (shlTop3 A x₃ x₂ x₁ x₀ b).2.1) *
        2 ^ LA.w + LA.val (shlTop3 A x₃ x₂ x₁ x₀ b).2.2 := by
  simp only [shlTop3]
  obtain ⟨e₀, l₀⟩ := shl_step (R := R) x₀ R.zero b hb₀ hb (by rw [R.val_zero]; exact Nat.two_pow_pos _)
  obtain ⟨e₁, l₁⟩ := shl_step (R := R) x₁ (R.shr x₀ (R.sub (R.ofUSize R.wU) b)) b hb₀ hb l₀
  obtain ⟨e₂, l₂⟩ := shl_step (R := R) x₂ (R.shr x₁ (R.sub (R.ofUSize R.wU) b)) b hb₀ hb l₁
  obtain ⟨e₃, -⟩ := shl_step (R := R) x₃ (R.shr x₂ (R.sub (R.ofUSize R.wU) b)) b hb₀ hb l₂
  rw [R.val_zero, Nat.add_zero] at e₀
  have hlo := LA.val_lt (R.add (R.shl x₀ b) R.zero)
  have h₁ := LA.val_lt (R.add (R.shl x₁ b) (R.shr x₀ (R.sub (R.ofUSize R.wU) b)))
  have h₂ := LA.val_lt (R.add (R.shl x₂ b) (R.shr x₁ (R.sub (R.ofUSize R.wU) b)))
  have h₃ := LA.val_lt (R.add (R.shl x₃ b) (R.shr x₂ (R.sub (R.ofUSize R.wU) b)))
  generalize LA.val (R.add (R.shl x₀ b) R.zero) = y₀ at *
  generalize LA.val (R.add (R.shl x₁ b) (R.shr x₀ (R.sub (R.ofUSize R.wU) b))) = y₁ at *
  generalize LA.val (R.add (R.shl x₂ b) (R.shr x₁ (R.sub (R.ofUSize R.wU) b))) = y₂ at *
  generalize LA.val (R.add (R.shl x₃ b) (R.shr x₂ (R.sub (R.ofUSize R.wU) b))) = y₃ at *
  generalize LA.val (R.shr x₀ (R.sub (R.ofUSize R.wU) b)) = c₀ at *
  generalize LA.val (R.shr x₁ (R.sub (R.ofUSize R.wU) b)) = c₁ at *
  generalize LA.val (R.shr x₂ (R.sub (R.ofUSize R.wU) b)) = c₂ at *
  generalize LA.val (R.shr x₃ (R.sub (R.ofUSize R.wU) b)) = c₃ at *
  generalize 2 ^ LA.val b = P at *
  generalize LA.val x₀ = X₀ at *
  generalize LA.val x₁ = X₁ at *
  generalize LA.val x₂ = X₂ at *
  generalize LA.val x₃ = X₃ at *
  generalize 2 ^ LA.w = B at *
  have hB : 0 < B := by lia
  have key : (((X₃ * B + X₂) * B + X₁) * B + X₀) * P =
      y₀ + B * (y₁ + B * (y₂ + B * (y₃ + B * c₃))) := by grind
  rw [key] at hX ⊢
  have hc₃ : c₃ = 0 := by
    rcases Nat.eq_zero_or_pos c₃ with h | h
    · exact h
    · have : B * B * B * B ≤ B * (B * (B * (B * c₃))) := by
        have := Nat.le_mul_of_pos_right B h
        have e : B * (B * (B * (B * c₃))) = B * B * B * (B * c₃) := by grind
        rw [e]; exact Nat.mul_le_mul_left _ this
      lia
  subst hc₃
  rw [show y₀ + B * (y₁ + B * (y₂ + B * (y₃ + B * 0))) = y₀ + B * ((y₃ * B + y₂) * B + y₁) by grind,
    Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (by lia), Nat.zero_add]

variable (A) in
/-- `⌊S / 2ᵏ⌋` for the two limbs `S` of `s₁ s₀`, `0 < k < w`, as `(hi, lo)`. -/
@[inline, expose] public def shr2 (s₁ s₀ k : L) : L × L :=
  (R.shr s₁ k, R.add (R.shr s₀ k) (R.shl s₁ (R.sub (R.ofUSize R.wU) k)))

public theorem shr2_spec (s₁ s₀ k : L) (hk₀ : 0 < LA.val k) (hk : LA.val k < LA.w) :
    LA.val (shr2 A s₁ s₀ k).1 * 2 ^ LA.w + LA.val (shr2 A s₁ s₀ k).2 =
      (LA.val s₁ * 2 ^ LA.w + LA.val s₀) / 2 ^ LA.val k := by
  simp only [shr2]
  rw [shr_step (R := R) s₀ s₁ k hk₀ hk, R.val_shr, Nat.mod_eq_of_lt hk]
  have hPQ : 2 ^ LA.val k * 2 ^ (LA.w - LA.val k) = 2 ^ LA.w := by
    rw [← Nat.pow_add]; congr 1; lia
  have hP : 0 < 2 ^ LA.val k := Nat.two_pow_pos _
  rw [← hPQ]
  have hd := Nat.div_add_mod (LA.val s₁) (2 ^ LA.val k)
  generalize LA.val s₁ / 2 ^ LA.val k = h at *
  generalize LA.val s₁ % 2 ^ LA.val k = r at *
  generalize 2 ^ LA.val k = P at *
  generalize 2 ^ (LA.w - LA.val k) = Q at *
  rw [← hd]
  rw [show (P * h + r) * (P * Q) + LA.val s₀ = LA.val s₀ + P * (h * (P * Q) + r * Q) by grind,
    Nat.add_mul_div_left _ _ hP]
  lia

variable (A) in
/--
`(⌊√N⌋, N - ⌊√N⌋²)` for `N = n₃ β³ + n₂ β² + n₁ β + n₀` with `4 n₃ ≥ β`: the root as `(s₁, s₀)` and
the remainder as three limbs, low first, by `rootCand` and `fixRoot`.
-/
@[inline, expose] public def sqrtRem4 (n₃ n₂ n₁ n₀ : L) : L × L × L × L × L :=
  let c := rootCand A n₃ n₂ n₁
  fixRoot A n₂ n₁ n₀ c.1 c.2

omit R in
/-- The value of four limbs. -/
private theorem val4_split (n₃ n₂ n₁ n₀ : L) :
    let N := ((LA.val n₃ * 2 ^ LA.w + LA.val n₂) * 2 ^ LA.w + LA.val n₁) * 2 ^ LA.w + LA.val n₀
    N / 2 ^ LA.w = (LA.val n₃ * 2 ^ LA.w + LA.val n₂) * 2 ^ LA.w + LA.val n₁ ∧
      N % (2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w) =
        LA.val n₀ + 2 ^ LA.w * LA.val n₁ + 2 ^ LA.w * 2 ^ LA.w * LA.val n₂ := by
  intro N
  have hB : 0 < 2 ^ LA.w := Nat.two_pow_pos _
  have h₀ := LA.val_lt n₀; have h₁ := LA.val_lt n₁; have h₂ := LA.val_lt n₂
  simp only [N]
  generalize LA.val n₀ = a₀ at *
  generalize LA.val n₁ = a₁ at *
  generalize LA.val n₂ = a₂ at *
  generalize LA.val n₃ = a₃ at *
  generalize 2 ^ LA.w = B at *
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt h₀, Nat.zero_add]
  · rw [show ((a₃ * B + a₂) * B + a₁) * B + a₀ = (a₀ + B * a₁ + B * B * a₂) + B * B * B * a₃ by grind,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    have := Nat.mul_le_mul_left B (show a₁ + 1 ≤ B by lia)
    have := Nat.mul_le_mul_left (B * B) (show a₂ + 1 ≤ B by lia)
    lia

public theorem sqrtRem4_spec (n₃ n₂ n₁ n₀ : L) (hn : 2 ^ LA.w ≤ 4 * LA.val n₃) :
    let N := ((LA.val n₃ * 2 ^ LA.w + LA.val n₂) * 2 ^ LA.w + LA.val n₁) * 2 ^ LA.w + LA.val n₀
    let p := sqrtRem4 A n₃ n₂ n₁ n₀
    LA.val p.1 * 2 ^ LA.w + LA.val p.2.1 = Nat.sqrt N ∧
      LA.val p.2.2.1 + 2 ^ LA.w * LA.val p.2.2.2.1 + 2 ^ LA.w * 2 ^ LA.w * LA.val p.2.2.2.2 =
        N - Nat.sqrt N * Nat.sqrt N := by
  intro N p
  obtain ⟨h₁, h₂⟩ := val4_split (A := A) n₃ n₂ n₁ n₀
  exact fixRoot_spec n₂ n₁ n₀ _ _ N h₂ (rootCand_spec n₃ n₂ n₁ N hn h₁)

variable (A) in
/--
`(⌊√a⌋, a - ⌊√a⌋²)` for `a` of at most four limbs, low three `a₂ a₁ a₀`, given the four limbs
`X = x₃ x₂ x₁ x₀` with `a 4ᵏ = X 4ᶜ` normalized: the root candidate of `X 4ᶜ` by `rootCand` on its
top three limbs (`shlTop3`), shifted back by `k` bits (`shr2`), then `fixRoot` on `a`.
-/
@[inline, expose] public def sqrtRemShifted (x₃ x₂ x₁ x₀ : L) (c k : Nat) (a₂ a₁ a₀ : L) :
    L × L × L × L × L :=
  let n := if c = 0 then (x₃, x₂, x₁) else shlTop3 A x₃ x₂ x₁ x₀ (R.ofUSize (2 * c).toUSize)
  let s := rootCand A n.1 n.2.1 n.2.2
  let s := if k = 0 then s else shr2 A s.1 s.2 (R.ofUSize k.toUSize)
  fixRoot A a₂ a₁ a₀ s.1 s.2

private theorem val_ofUSize_small (j : Nat) (hj : j < LA.w) :
    LA.val (R.ofUSize j.toUSize) = j := by
  have hwU : LA.w < USize.size := by rw [← R.toNat_wU]; exact USize.toNat_lt_size _
  have hwB : LA.w < 2 ^ LA.w := Nat.lt_two_pow_self
  rw [R.val_ofUSize, Nat.toUSize_eq, USize.toNat_ofNat_of_lt' (by lia), Nat.mod_eq_of_lt (by lia)]

public theorem sqrtRemShifted_spec (x₃ x₂ x₁ x₀ : L) (c k : Nat) (a₂ a₁ a₀ : L) (a : Nat)
    (hc : 2 * c < LA.w) (hk : k < LA.w)
    (hup : (((LA.val x₃ * 2 ^ LA.w + LA.val x₂) * 2 ^ LA.w + LA.val x₁) * 2 ^ LA.w + LA.val x₀) *
      2 ^ (2 * c) < 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w)
    (hlo : 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w ≤
      4 * ((((LA.val x₃ * 2 ^ LA.w + LA.val x₂) * 2 ^ LA.w + LA.val x₁) * 2 ^ LA.w + LA.val x₀) *
        2 ^ (2 * c)))
    (ha : a * 2 ^ (2 * k) =
      (((LA.val x₃ * 2 ^ LA.w + LA.val x₂) * 2 ^ LA.w + LA.val x₁) * 2 ^ LA.w + LA.val x₀) *
        2 ^ (2 * c))
    (ha₃ : a % (2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w) =
      LA.val a₀ + 2 ^ LA.w * LA.val a₁ + 2 ^ LA.w * 2 ^ LA.w * LA.val a₂) :
    let p := sqrtRemShifted A x₃ x₂ x₁ x₀ c k a₂ a₁ a₀
    LA.val p.1 * 2 ^ LA.w + LA.val p.2.1 = Nat.sqrt a ∧
      LA.val p.2.2.1 + 2 ^ LA.w * LA.val p.2.2.2.1 + 2 ^ LA.w * 2 ^ LA.w * LA.val p.2.2.2.2 =
        a - Nat.sqrt a * Nat.sqrt a := by
  intro p
  simp only [p, sqrtRemShifted]
  have hB4 := four_le (R := R)
  generalize hXd : (((LA.val x₃ * 2 ^ LA.w + LA.val x₂) * 2 ^ LA.w + LA.val x₁) * 2 ^ LA.w +
    LA.val x₀) = X at hup hlo ha
  -- the top three limbs of `N = X 4ᶜ`
  have htop : X * 2 ^ (2 * c) / 2 ^ LA.w =
      (LA.val (if c = 0 then (x₃, x₂, x₁) else shlTop3 A x₃ x₂ x₁ x₀ (R.ofUSize (2 * c).toUSize)).1 *
        2 ^ LA.w + LA.val (if c = 0 then (x₃, x₂, x₁) else
          shlTop3 A x₃ x₂ x₁ x₀ (R.ofUSize (2 * c).toUSize)).2.1) * 2 ^ LA.w +
        LA.val (if c = 0 then (x₃, x₂, x₁) else
          shlTop3 A x₃ x₂ x₁ x₀ (R.ofUSize (2 * c).toUSize)).2.2 := by
    split
    · rename_i h; subst h; rw [Nat.mul_zero, Nat.pow_zero, Nat.mul_one, ← hXd]
      exact (val4_split (A := A) x₃ x₂ x₁ x₀).1
    · rename_i h
      have hv := val_ofUSize_small (R := R) (2 * c) hc
      have := shlTop3_spec (R := R) x₃ x₂ x₁ x₀ (R.ofUSize (2 * c).toUSize) (by rw [hv]; lia)
        (by rw [hv]; exact hc) (by rw [hv, hXd]; exact hup)
      rw [hv, hXd] at this
      exact this
  generalize (if c = 0 then (x₃, x₂, x₁) else
    shlTop3 A x₃ x₂ x₁ x₀ (R.ofUSize (2 * c).toUSize)) = n at htop ⊢
  generalize hN : X * 2 ^ (2 * c) = N at htop hup hlo ha
  -- normalized: `β ≤ 4 n₃`
  have hn : 2 ^ LA.w ≤ 4 * LA.val n.1 := by
    have hB0 : 0 < 2 ^ LA.w := Nat.two_pow_pos _
    have h4 : 2 ^ LA.w = 4 * 2 ^ (LA.w - 2) := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; have := R.w_ge; lia
    have hN1 : N < (N / 2 ^ LA.w + 1) * 2 ^ LA.w := by
      have := Nat.div_add_mod N (2 ^ LA.w); have := Nat.mod_lt N hB0; grind
    rw [htop] at hN1
    have h₁ := LA.val_lt n.2.1; have h₂ := LA.val_lt n.2.2
    have hlt : N < (LA.val n.1 + 1) * 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w := by
      have : ((LA.val n.1 * 2 ^ LA.w + LA.val n.2.1) * 2 ^ LA.w + LA.val n.2.2 + 1) ≤
          (LA.val n.1 + 1) * 2 ^ LA.w * 2 ^ LA.w := by
        have := Nat.mul_le_mul_right (2 ^ LA.w) (show LA.val n.2.1 + 1 ≤ 2 ^ LA.w by lia)
        grind
      have := Nat.mul_le_mul_right (2 ^ LA.w) this
      grind
    refine Nat.le_of_not_lt fun hlt' => ?_
    have h5 : LA.val n.1 + 1 ≤ 2 ^ (LA.w - 2) := by lia
    have := Nat.mul_le_mul_right (2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w) h5
    have e : 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w =
        4 * (2 ^ (LA.w - 2) * (2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w)) := by rw [h4]; grind
    have e' : (LA.val n.1 + 1) * 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w =
        (LA.val n.1 + 1) * (2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w) := by grind
    lia
  have hr := rootCand_spec (A := A) n.1 n.2.1 n.2.2 N hn htop
  -- shifted back by `k` bits
  have hsa : Nat.sqrt N / 2 ^ k = Nat.sqrt a := by
    rw [← ha]; exact sqrt_mul_four_pow a k
  generalize rootCand A n.1 n.2.1 n.2.2 = s at hr ⊢
  have hC : Nat.sqrt a = LA.val (if k = 0 then s else shr2 A s.1 s.2 (R.ofUSize k.toUSize)).1 *
        2 ^ LA.w + LA.val (if k = 0 then s else shr2 A s.1 s.2 (R.ofUSize k.toUSize)).2 ∨
      Nat.sqrt a + 1 = LA.val (if k = 0 then s else shr2 A s.1 s.2 (R.ofUSize k.toUSize)).1 *
        2 ^ LA.w + LA.val (if k = 0 then s else shr2 A s.1 s.2 (R.ofUSize k.toUSize)).2 := by
    split
    · rename_i h; subst h
      rw [Nat.pow_zero, Nat.div_one] at hsa
      rw [← hsa]; exact hr
    · rename_i h
      have hv := val_ofUSize_small (R := R) k hk
      rw [shr2_spec (R := R) _ _ _ (by rw [hv]; lia) (by rw [hv]; exact hk), hv, ← hsa]
      have hP : 0 < 2 ^ k := Nat.two_pow_pos _
      generalize LA.val s.1 * 2 ^ LA.w + LA.val s.2 = S at hr
      rcases hr with e | e
      · exact .inl (by rw [e])
      · -- `⌊(S - 1) / 2ᵏ⌋` is `⌊S / 2ᵏ⌋` or one less
        rw [show Nat.sqrt N = S - 1 by lia]
        have h1 : (S - 1) / 2 ^ k ≤ S / 2 ^ k := Nat.div_le_div_right (by lia)
        have h2 : S / 2 ^ k ≤ (S - 1) / 2 ^ k + 1 := by
          rw [Nat.le_iff_lt_add_one, Nat.div_lt_iff_lt_mul hP]
          have := Nat.lt_mul_div_succ (S - 1) hP
          grind
        lia
  exact fixRoot_spec a₂ a₁ a₀ _ _ a ha₃ hC

end MPN.WordArray
