/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Toom.Ops
public import MPN.Trim
public import MPN.WordSqrt
public import MPN.WordSqrt4

/-!
# The square root of one to four limbs, in words

`sqrtRemSmall a` is `(⌊√X⌋, X - ⌊√X⌋²)` for the one to four limbs `X` of `a`, with a nonzero top
limb and an even width, on words only (`MPN.WordArray.WordSqrt4`, from the draft of Lean's own
big numbers): `sqrt2W` up to two limbs, else the root of the top two limbs of the normalized
number, one division by it, and a correction on the limbs of `a` (`fixRoot`).
-/

namespace MPN.SqrtSmall

open WordArray LimbArray Toom

variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L]

/-! ## Limbs -/

private theorem toNat_toUSize {n : Nat} (h : n < USize.size) : n.toUSize.toNat = n := by
  rw [Nat.toUSize_eq, USize.toNat_ofNat_of_lt' h]

/-- `a` with limb `i` set to `x`, in place when `a` is not shared. -/
@[inline, expose] public def setW (a : A) (i : Nat) (x : L) : A :=
  if h : i < LA.size a ∧ i < 4294967295 then
    R.uset a i.toUSize x (by rw [toNat_toUSize (by have := USize.size_eq; omega)]; exact h.1)
  else LA.set a i (LA.val x)

public theorem setW_spec (a : A) (i : Nat) (x : L) (h : i < LA.size a) :
    Writes (setW a i x) a i 1 ∧ valAt (setW a i x) i 1 = LA.val x := by
  unfold setW
  split
  · rename_i hc
    have e : i.toUSize.toNat = i := toNat_toUSize (by have := USize.size_eq; omega)
    refine ⟨⟨R.size_uset .., fun j hj => ?_⟩, ?_⟩
    · rw [R.get_uset, ite_eq_right (by rw [e]; lia)]
    · rw [valAt_one, R.get_uset, ite_eq_left e]
  · refine ⟨⟨LA.size_set .., fun j hj => LA.get_set_ne _ _ _ _ (by lia)⟩, ?_⟩
    rw [valAt_one, LA.val_get_set_self _ _ _ h, Nat.mod_eq_of_lt (LA.val_lt x)]

/-! ## Up to four limbs -/

variable (A) in
/-- Limb `i` of `a`, or zero past its end, without reading past it. -/
@[inline, expose] public def getZ (a : A) (i : Nat) : L :=
  if i < LA.size a then LA.get a i else R.zero

public theorem val_getZ (a : A) (i : Nat) : LA.val (getZ A a i) = LA.val (LA.get a i) := by
  unfold getZ; split
  · rfl
  · rw [R.val_zero, R.val_get_ge _ _ (by lia)]

-- `R.zeros 2` must not become a shared constant, which `setW` would copy.
set_option compiler.extract_closed false in
variable (A) in
/-- The array of the two limbs `x₀ x₁`, low first, trimmed to at least one limb. -/
@[inline, expose] public def arr2 (x₀ x₁ : L) : A :=
  trimTo 1 (setW (setW (R.zeros 2) 0 x₀) 1 x₁)

public theorem valAt_arr2 (x₀ x₁ : L) :
    valAt (arr2 A x₀ x₁) 0 (LA.size (arr2 A x₀ x₁)) = LA.val x₀ + 2 ^ LA.w * LA.val x₁ := by
  rw [arr2, valAt_trimTo]
  obtain ⟨w₁, v₁⟩ := setW_spec (R.zeros 2) 0 x₀ (by rw [R.size_zeros]; lia)
  obtain ⟨w₂, v₂⟩ := setW_spec (setW (R.zeros 2) 0 x₀) 1 x₁ (by rw [w₁.1, R.size_zeros]; lia)
  rw [w₂.1, w₁.1, R.size_zeros, valAt_succ, ← valAt_one, w₂.valAt_eq (.inl (by lia)), v₁, v₂]

set_option compiler.extract_closed false in
variable (A) in
/-- The array of the three limbs `x₀ x₁ x₂`, low first, trimmed to at least one limb. -/
@[inline, expose] public def arr3 (x₀ x₁ x₂ : L) : A :=
  trimTo 1 (setW (setW (setW (R.zeros 3) 0 x₀) 1 x₁) 2 x₂)

public theorem valAt_arr3 (x₀ x₁ x₂ : L) :
    valAt (arr3 A x₀ x₁ x₂) 0 (LA.size (arr3 A x₀ x₁ x₂)) =
      LA.val x₀ + 2 ^ LA.w * LA.val x₁ + 2 ^ LA.w * 2 ^ LA.w * LA.val x₂ := by
  rw [arr3, valAt_trimTo]
  obtain ⟨w₁, v₁⟩ := setW_spec (R.zeros 3) 0 x₀ (by rw [R.size_zeros]; lia)
  obtain ⟨w₂, v₂⟩ := setW_spec (setW (R.zeros 3) 0 x₀) 1 x₁ (by rw [w₁.1, R.size_zeros]; lia)
  obtain ⟨w₃, v₃⟩ := setW_spec (setW (setW (R.zeros 3) 0 x₀) 1 x₁) 2 x₂
    (by rw [w₂.1, w₁.1, R.size_zeros]; lia)
  rw [w₃.1, w₂.1, w₁.1, R.size_zeros, valAt_succ, valAt_succ, ← valAt_one, ← valAt_one,
    w₃.valAt_eq (.inl (by lia)), w₃.valAt_eq (.inl (by lia)), w₂.valAt_eq (.inl (by lia)), v₁, v₂,
    show 1 + 1 = 2 from rfl, v₃]
  grind

private theorem top_bounds {x P g : Nat} (h : x < P) :
    g * P ≤ x + P * g ∧ x + P * g < (g + 1) * P := by
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P g]; lia

omit R in
/-- A top limb `g` of a four-limb `X`, shifted by `2 c = 2 ⌊(w - 1 - log₂ g) / 2⌋` bits, normalizes
`X`: `β⁴ ≤ 4 X 4ᶜ < 4 β⁴`. -/
private theorem norm4 (X g : Nat) (hg : g ≠ 0) (hgB : g < 2 ^ LA.w)
    (hX₁ : g * (2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w) ≤ X) (hX₂ : X < (g + 1) * (2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w)) :
    X * 2 ^ (2 * ((LA.w - 1 - g.log2) / 2)) < 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w ∧
      2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w ≤ 4 * (X * 2 ^ (2 * ((LA.w - 1 - g.log2) / 2))) := by
  have hgL := Nat.log2_self_le hg
  have hgL' := Nat.lt_log2_self (n := g)
  generalize g.log2 = Lg at *
  have hLw : Lg < LA.w := (Nat.pow_lt_pow_iff_right (by lia)).1 (Nat.lt_of_le_of_lt hgL hgB)
  obtain ⟨hc₁, hc₂⟩ : 2 * ((LA.w - 1 - Lg) / 2) + Lg + 1 ≤ LA.w ∧
      LA.w ≤ 2 * ((LA.w - 1 - Lg) / 2) + Lg + 2 := by lia
  generalize (LA.w - 1 - Lg) / 2 = c at *
  have hE₁ : 2 ^ (Lg + 1) * 2 ^ (2 * c) ≤ 2 ^ LA.w := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by lia) (by lia)
  have hE₂ : 2 ^ LA.w ≤ 4 * (2 ^ Lg * 2 ^ (2 * c)) := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by lia) (by lia)
  generalize 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w = P at *
  have hP : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h | h
    · rw [h] at hX₂; lia
    · exact h
  constructor
  · have h₁ : X < 2 ^ (Lg + 1) * P := by
      have := Nat.mul_le_mul_right P (show g + 1 ≤ 2 ^ (Lg + 1) from hgL'); lia
    have h₂ := Nat.mul_lt_mul_of_pos_right h₁ (Nat.two_pow_pos (2 * c))
    have h₃ := Nat.mul_le_mul_right P hE₁
    have e : 2 ^ (Lg + 1) * P * 2 ^ (2 * c) = 2 ^ (Lg + 1) * 2 ^ (2 * c) * P := by grind
    have e' : P * 2 ^ LA.w = 2 ^ LA.w * P := Nat.mul_comm _ _
    lia
  · have h₁ := Nat.mul_le_mul_right P hgL
    have h₂ := Nat.mul_le_mul_right P hE₂
    have h₃ := Nat.mul_le_mul_right (2 ^ (2 * c)) (show 2 ^ Lg * P ≤ X by lia)
    have e : 4 * (2 ^ Lg * 2 ^ (2 * c)) * P = 4 * (2 ^ Lg * P * 2 ^ (2 * c)) := by grind
    have e' : P * 2 ^ LA.w = 2 ^ LA.w * P := Nat.mul_comm _ _
    lia

variable (A) in
/--
`(⌊√a⌋, a - ⌊√a⌋²)` for `a` of one to four limbs with a nonzero top limb and an even width, in
limbs (`MPN.WordArray.WordSqrt4`): `sqrt2W` up to two limbs, else the candidate of
`X 4ᶜ` for `X = a β^(4 - m)`, normalized, shifted back by `k = c + (4 - m) w / 2` bits
(`sqrtRemShifted`). Both are corrected and the remainder taken on the limbs of `a` (`fixRoot`).
-/
@[inline, expose] public def sqrtRemSmall (a : A) : A × A :=
  let m := LA.size a
  let a₀ := getZ A a 0
  let a₁ := getZ A a 1
  let a₂ := getZ A a 2
  let p := if m ≤ 2 then fixRoot A a₂ a₁ a₀ R.zero (sqrt2W A a₁ a₀)
    else
      let c := (LA.w - 1 - R.log2 (LA.get a (m - 1))) / 2
      if m = 4 then sqrtRemShifted A (LA.get a 3) a₂ a₁ a₀ c c a₂ a₁ a₀
      else sqrtRemShifted A a₂ a₁ a₀ R.zero c (c + LA.w / 2) a₂ a₁ a₀
  (arr2 A p.2.1 p.1, arr3 A p.2.2.1 p.2.2.2.1 p.2.2.2.2)

public theorem sqrtRemSmall_spec (a : A) (_hm : 1 ≤ LA.size a) (hm4 : LA.size a ≤ 4)
    (htop : LA.val (LA.get a (LA.size a - 1)) ≠ 0) (hwe : LA.w % 2 = 0) :
    valAt (sqrtRemSmall A a).1 0 (LA.size (sqrtRemSmall A a).1) =
        Nat.sqrt (valAt a 0 (LA.size a)) ∧
      valAt (sqrtRemSmall A a).2 0 (LA.size (sqrtRemSmall A a).2) =
        valAt a 0 (LA.size a) - Nat.sqrt (valAt a 0 (LA.size a)) * Nat.sqrt (valAt a 0 (LA.size a)) := by
  have hB4 := four_le (R := R)
  -- `a` as four limbs, zero past its end
  have hva : valAt a 0 (LA.size a) = LA.val (LA.get a 0) + 2 ^ LA.w * LA.val (LA.get a 1) +
      2 ^ LA.w * 2 ^ LA.w * LA.val (LA.get a 2) + 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * LA.val (LA.get a 3) := by
    have e : valAt a 0 (LA.size a) = valAt a 0 4 := by
      rw [show 4 = LA.size a + (4 - LA.size a) by lia, valAt_add,
        valAt_eq_zero (4 - LA.size a) (fun i h _ => R.val_get_ge _ _ (by lia))]
      simp
    rw [e, valAt_succ, valAt_succ, valAt_succ, valAt_one]
    grind
  have ha₃ : valAt a 0 (LA.size a) % (2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w) =
      LA.val (getZ A a 0) + 2 ^ LA.w * LA.val (getZ A a 1) + 2 ^ LA.w * 2 ^ LA.w * LA.val (getZ A a 2) := by
    rw [val_getZ, val_getZ, val_getZ, hva, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    have := LA.val_lt (LA.get a 0); have := LA.val_lt (LA.get a 1); have := LA.val_lt (LA.get a 2)
    have := Nat.mul_le_mul_left (2 ^ LA.w) (show LA.val (LA.get a 1) + 1 ≤ 2 ^ LA.w by lia)
    have := Nat.mul_le_mul_left (2 ^ LA.w * 2 ^ LA.w) (show LA.val (LA.get a 2) + 1 ≤ 2 ^ LA.w by lia)
    lia
  have hlow : LA.val (LA.get a 0) + 2 ^ LA.w * LA.val (LA.get a 1) +
      2 ^ LA.w * 2 ^ LA.w * LA.val (LA.get a 2) < 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w := by
    have := LA.val_lt (LA.get a 0); have := LA.val_lt (LA.get a 1); have := LA.val_lt (LA.get a 2)
    have := Nat.mul_le_mul_left (2 ^ LA.w) (show LA.val (LA.get a 1) + 1 ≤ 2 ^ LA.w by lia)
    have := Nat.mul_le_mul_left (2 ^ LA.w * 2 ^ LA.w) (show LA.val (LA.get a 2) + 1 ≤ 2 ^ LA.w by lia)
    lia
  have hp : let p := (if LA.size a ≤ 2 then fixRoot A (getZ A a 2) (getZ A a 1) (getZ A a 0) R.zero
        (sqrt2W A (getZ A a 1) (getZ A a 0))
      else if LA.size a = 4 then sqrtRemShifted A (LA.get a 3) (getZ A a 2) (getZ A a 1) (getZ A a 0)
          ((LA.w - 1 - R.log2 (LA.get a (LA.size a - 1))) / 2)
          ((LA.w - 1 - R.log2 (LA.get a (LA.size a - 1))) / 2) (getZ A a 2) (getZ A a 1) (getZ A a 0)
        else sqrtRemShifted A (getZ A a 2) (getZ A a 1) (getZ A a 0) R.zero
          ((LA.w - 1 - R.log2 (LA.get a (LA.size a - 1))) / 2)
          ((LA.w - 1 - R.log2 (LA.get a (LA.size a - 1))) / 2 + LA.w / 2)
          (getZ A a 2) (getZ A a 1) (getZ A a 0))
      LA.val p.1 * 2 ^ LA.w + LA.val p.2.1 = Nat.sqrt (valAt a 0 (LA.size a)) ∧
        LA.val p.2.2.1 + 2 ^ LA.w * LA.val p.2.2.2.1 + 2 ^ LA.w * 2 ^ LA.w * LA.val p.2.2.2.2 =
          valAt a 0 (LA.size a) - Nat.sqrt (valAt a 0 (LA.size a)) * Nat.sqrt (valAt a 0 (LA.size a)) := by
    intro p
    simp only [p]
    have hg := LA.val_lt (LA.get a (LA.size a - 1))
    have h₀ := LA.val_lt (LA.get a 0); have h₁ := LA.val_lt (LA.get a 1)
    have h₂ := LA.val_lt (LA.get a 2); have h₃ := LA.val_lt (LA.get a 3)
    split
    · rename_i hm2
      have e₂ : LA.val (LA.get a 2) = 0 := R.val_get_ge _ _ (by lia)
      have e₃ : LA.val (LA.get a 3) = 0 := R.val_get_ge _ _ (by lia)
      refine fixRoot_spec _ _ _ _ _ _ ha₃ (.inl ?_)
      rw [R.val_zero, Nat.zero_mul, Nat.zero_add, val_sqrt2W, val_getZ, val_getZ, hva, e₂, e₃]
      congr 1; lia
    · rename_i hm2
      rw [R.log2_eq]
      split
      · rename_i hm4
        have hgt : LA.get a (LA.size a - 1) = LA.get a 3 := by rw [hm4]
        rw [hgt] at htop ⊢
        have hX : ((LA.val (LA.get a 3) * 2 ^ LA.w + LA.val (getZ A a 2)) * 2 ^ LA.w +
            LA.val (getZ A a 1)) * 2 ^ LA.w + LA.val (getZ A a 0) = valAt a 0 (LA.size a) := by
          rw [val_getZ, val_getZ, val_getZ, hva]; grind
        obtain ⟨b₁, b₂⟩ := top_bounds (g := LA.val (LA.get a 3)) hlow
        obtain ⟨n₁, n₂⟩ := norm4 (A := A) (valAt a 0 (LA.size a)) (LA.val (LA.get a 3)) htop (LA.val_lt _)
          (by rw [hva]; exact b₁) (by rw [hva]; exact b₂)
        refine sqrtRemShifted_spec _ _ _ _ _ _ _ _ _ _ (by lia) (by lia) (by rw [hX]; exact n₁)
          (by rw [hX]; exact n₂) (by rw [hX]) ha₃
      · rename_i hm4
        have hm3 : LA.size a = 3 := by lia
        have e₃ : LA.val (LA.get a 3) = 0 := R.val_get_ge _ _ (by lia)
        have hgt : LA.get a (LA.size a - 1) = LA.get a 2 := by rw [hm3]
        rw [hgt] at htop ⊢
        have hX : ((LA.val (getZ A a 2) * 2 ^ LA.w + LA.val (getZ A a 1)) * 2 ^ LA.w +
            LA.val (getZ A a 0)) * 2 ^ LA.w + LA.val (R.zero) = valAt a 0 (LA.size a) * 2 ^ LA.w := by
          rw [val_getZ, val_getZ, val_getZ, hva, R.val_zero, e₃]; grind
        have hlow' : LA.val (LA.get a 0) * 2 ^ LA.w + 2 ^ LA.w * LA.val (LA.get a 1) * 2 ^ LA.w <
            2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w := by
          have := LA.val_lt (LA.get a 0); have := LA.val_lt (LA.get a 1)
          have := Nat.mul_le_mul_left (2 ^ LA.w) (show LA.val (LA.get a 1) + 1 ≤ 2 ^ LA.w by lia)
          have := Nat.mul_le_mul_right (2 ^ LA.w)
            (show LA.val (LA.get a 0) + 2 ^ LA.w * LA.val (LA.get a 1) + 1 ≤ 2 ^ LA.w * 2 ^ LA.w by lia)
          grind
        obtain ⟨b₁, b₂⟩ := top_bounds (g := LA.val (LA.get a 2)) hlow'
        have hva' : valAt a 0 (LA.size a) * 2 ^ LA.w = LA.val (LA.get a 0) * 2 ^ LA.w +
            2 ^ LA.w * LA.val (LA.get a 1) * 2 ^ LA.w +
            2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * LA.val (LA.get a 2) := by rw [hva, e₃]; grind
        obtain ⟨n₁, n₂⟩ := norm4 (A := A) (valAt a 0 (LA.size a) * 2 ^ LA.w) (LA.val (LA.get a 2)) htop
          (LA.val_lt _) (by rw [hva']; exact b₁) (by rw [hva']; exact b₂)
        refine sqrtRemShifted_spec _ _ _ _ _ _ _ _ _ _ (by lia) (by lia) (by rw [hX]; exact n₁)
          (by rw [hX]; exact n₂) ?_ ha₃
        rw [hX, show 2 * ((LA.w - 1 - (LA.val (LA.get a 2)).log2) / 2 + LA.w / 2) =
          2 * ((LA.w - 1 - (LA.val (LA.get a 2)).log2) / 2) + LA.w by lia, Nat.pow_add]
        grind
  simp only [sqrtRemSmall]
  generalize (if LA.size a ≤ 2 then _ else _) = p at hp ⊢
  obtain ⟨h₁, h₂⟩ := hp
  rw [valAt_arr2, valAt_arr3, ← h₂, ← h₁]
  exact ⟨by lia, rfl⟩


variable (A) in
/--
`sqrtRemSmall` when it applies (one to four limbs, a nonzero top limb, an even width), else `f`.
-/
@[inline, expose] public def sqrtRemSmallOr (f : A → A × A) (a : A) : A × A :=
  let m := LA.size a
  if 1 ≤ m ∧ m ≤ 4 ∧ !R.isZero (LA.get a (m - 1)) ∧ LA.w % 2 = 0 then sqrtRemSmall A a else f a

public theorem sqrtRemSmallOr_spec (f : A → A × A) (a : A)
    (hf : valAt (f a).1 0 (LA.size (f a).1) = Nat.sqrt (valAt a 0 (LA.size a)) ∧
      valAt (f a).2 0 (LA.size (f a).2) =
        valAt a 0 (LA.size a) - Nat.sqrt (valAt a 0 (LA.size a)) * Nat.sqrt (valAt a 0 (LA.size a))) :
    valAt (sqrtRemSmallOr A f a).1 0 (LA.size (sqrtRemSmallOr A f a).1) =
        Nat.sqrt (valAt a 0 (LA.size a)) ∧
      valAt (sqrtRemSmallOr A f a).2 0 (LA.size (sqrtRemSmallOr A f a).2) =
        valAt a 0 (LA.size a) - Nat.sqrt (valAt a 0 (LA.size a)) * Nat.sqrt (valAt a 0 (LA.size a)) := by
  unfold sqrtRemSmallOr
  dsimp only
  split
  · rename_i h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    exact sqrtRemSmall_spec a h₁ h₂ (fun e => by rw [(R.isZero_iff _).2 e] at h₃; cases h₃) h₄
  · exact hf

end MPN.SqrtSmall
