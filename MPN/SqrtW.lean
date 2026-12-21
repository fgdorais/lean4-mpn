/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Toom.Kernels
public import MPN.Div.Basecase
public import MPN.WordSqrt
public import MPN.WordSqrt4

/-!
# The square root in place, for limbs of any width

`dcW t t₂ W o S so D n` is GMP's `mpn_dc_sqrtrem`: Zimmermann's Karatsuba square root of the `2 n`
limbs of `W` from `o`, normalized (`β^(2n) ≤ 4 N`), in place. The root goes to the `n` limbs of `S`
from `so` and the remainder, at most twice the root, to the `n + 1` limbs of `W` from `o`; `D` is
scratch of `n + 1` limbs at least. With `l = ⌊n / 2⌋` and `h = n - l`, a level takes the root `t`
of the top `2 h` limbs and its remainder recursively, divides the remainder and the next `l` limbs
by `t` (`divW`, the schoolbook division in place of `MPN.Div.Basecase`, or `divTop` by a limb when
`h = 1`), halves the quotient into the low limbs of the root, and subtracts its square from the
remainder (`fixW`), with the correction of `karatsuba_sqrt` when it is negative. One limb is the
base case (`base1`, by `sqrt2W`).

`sqrtRemDC t t₂ a` is `mpn_sqrtrem` on the limbs of `a`: it shifts `a` left by the even number of
bits that normalizes it, by half a limb more for an odd number of limbs, runs `dcW`, and shifts the
root back and the remainder by GMP's identity `x - s² = (R + 2 S s₀ - s₀²) / 4ᵏ`, linear passes
instead of a square. Every operation is on windows of the three arrays, with no other allocation.

`sqrtRemW t t₂ a` is the entry point: for one to four limbs (with even `w`) it uses `sqrtRemSmall`,
which works on words only (`MPN.WordArray.sqrtRemShifted`: the root of the top two limbs, one
division by it, and a three-limb correction), like the `n = 2` case of GMP's `mpn_sqrtrem`;
otherwise `sqrtRemDC`.
-/

namespace MPN.SqrtW

open WordArray LimbArray Toom

variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L] [F : WordFolds A L]

/-! ## Limbs and windows -/

private theorem toNat_toUSize {n : Nat} (h : n < USize.size) : n.toUSize.toNat = n := by
  rw [Nat.toUSize_eq, USize.toNat_ofNat_of_lt' h]

/-- `a` with limb `i` set to `x`, in place when `a` is not shared. -/
@[inline, expose] public def setW (a : A) (i : Nat) (x : L) : A :=
  if h : i < LA.size a ∧ i < 4294967295 then
    R.uset a i.toUSize x (by rw [toNat_toUSize (by have := USize.size_eq; omega)]; exact h.1)
  else LA.set a i (LA.val x)

omit F in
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

omit R F in
/-- Two windows with the same limbs have the same value. -/
public theorem valAt_shift {a b : A} {lo lo' : Nat} :
    (n : Nat) → (∀ i, i < n → LA.get a (lo + i) = LA.get b (lo' + i)) →
      valAt a lo n = valAt b lo' n
  | 0, _ => by simp
  | n + 1, h => by
    have h0 := h 0 (by lia)
    simp only [Nat.add_zero] at h0
    rw [valAt_succ, valAt_succ, h0, valAt_shift (lo := lo + 1) (lo' := lo' + 1) n fun i hi => by
      have := h (i + 1) (by lia)
      rwa [show lo + (i + 1) = lo + 1 + i by lia, show lo' + (i + 1) = lo' + 1 + i by lia] at this]

omit F in
/-- `copyIn` writes its window, with the value of the window read. -/
public theorem copyIn_spec (d : A) (o : Nat) (s : A) (so n : Nat) (hd : o + n ≤ LA.size d)
    (hs : so + n ≤ LA.size s) :
    Writes (R.copyIn d o s so n) d o n ∧ valAt (R.copyIn d o s so n) o n = valAt s so n := by
  refine ⟨⟨R.size_copyIn _ _ _ _ _ hd, fun i hi => ?_⟩, ?_⟩
  · rw [R.get_copyIn _ _ _ _ _ _ hd hs, ite_eq_right (by lia)]
  · refine valAt_shift _ fun i hi => ?_
    rw [R.get_copyIn _ _ _ _ _ _ hd hs, ite_eq_left (by lia)]
    congr 1; lia

/-- One more in the window `[o, o + len)`, by `FFT.incrAt`. -/
@[inline, expose] public def incrW (d : A) (o len : Nat) : A :=
  if h : winOK d o len = true then
    (FFT.incrAt d o.toUSize len.toUSize (winOK_spec h).2.2.2 0 R.one).1
  else writeNat d o len (valAt d o len + 1)

/-- One less in the window `[o, o + len)`, modulo `2^(w len)`, by `FFT.decrAt`. -/
@[inline, expose] public def decrW (d : A) (o len : Nat) : A :=
  if h : winOK d o len = true then
    (FFT.decrAt d o.toUSize len.toUSize (winOK_spec h).2.2.2 0 R.one).1
  else writeNat d o len ((valAt d o len + 2 ^ (LA.w * len) - 1) % 2 ^ (LA.w * len))

omit F in
public theorem incrW_spec (d : A) (o len : Nat) (hw : o + len ≤ LA.size d)
    (hv : valAt d o len + 1 < 2 ^ (LA.w * len)) :
    Writes (incrW d o len) d o len ∧ valAt (incrW d o len) o len = valAt d o len + 1 := by
  unfold incrW
  split
  · rename_i h
    obtain ⟨-, e₁, e₂, hd⟩ := winOK_spec h
    obtain ⟨i₁, i₂, i₃⟩ := FFT.incrAt_spec d o.toUSize len.toUSize hd 0 R.one
    simp only [USize.toNat_zero, Nat.add_zero, Nat.sub_zero, e₁, e₂, R.val_one] at i₁ i₂ i₃
    refine ⟨⟨i₁, fun i hi => i₂ i hi⟩, ?_⟩
    generalize LA.val (FFT.incrAt d o.toUSize len.toUSize hd 0 R.one).2 = c at i₃
    rcases Nat.eq_zero_or_pos c with hc | hc
    · rw [hc, Nat.mul_zero, Nat.add_zero] at i₃; exact i₃
    · have := Nat.le_mul_of_pos_right (2 ^ (LA.w * len)) hc
      lia
  · refine ⟨writes_writeNat .., ?_⟩
    rw [valAt_writeNat _ _ _ _ hw, Nat.mod_eq_of_lt hv]

omit F in
public theorem decrW_spec (d : A) (o len : Nat) (hw : o + len ≤ LA.size d) :
    Writes (decrW d o len) d o len ∧
      valAt (decrW d o len) o len = (valAt d o len + 2 ^ (LA.w * len) - 1) % 2 ^ (LA.w * len) := by
  unfold decrW
  split
  · rename_i h
    obtain ⟨-, e₁, e₂, hd⟩ := winOK_spec h
    obtain ⟨i₁, i₂, i₃⟩ := FFT.decrAt_spec d o.toUSize len.toUSize hd 0 R.one
    simp only [USize.toNat_zero, Nat.add_zero, Nat.sub_zero, e₁, e₂, R.val_one] at i₁ i₂ i₃
    refine ⟨⟨i₁, fun i hi => i₂ i hi⟩, ?_⟩
    have hlt := valAt_lt (FFT.decrAt d o.toUSize len.toUSize hd 0 R.one).1 o len
    have hlt' := valAt_lt d o len
    generalize valAt (FFT.decrAt d o.toUSize len.toUSize hd 0 R.one).1 o len = x at i₃ hlt ⊢
    generalize LA.val (FFT.decrAt d o.toUSize len.toUSize hd 0 R.one).2 = c at i₃
    generalize valAt d o len = v at i₃ hlt' ⊢
    generalize 2 ^ (LA.w * len) = M at i₃ hlt hlt' ⊢
    rcases Nat.lt_or_ge c 1 with hc | hc
    · rw [show c = 0 by lia, Nat.mul_zero, Nat.add_zero] at i₃
      rw [show v + M - 1 = x + M * 1 by lia, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    · rcases Nat.lt_or_ge c 2 with hc' | hc'
      · rw [show c = 1 by lia, Nat.mul_one] at i₃
        rw [show v + M - 1 = x by lia, Nat.mod_eq_of_lt hlt]
      · have := Nat.mul_le_mul_left M hc'
        lia
  · refine ⟨writes_writeNat .., ?_⟩
    rw [valAt_writeNat _ _ _ _ hw, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _)]

/-! ## The base case -/

/--
`⌊√N⌋` and `N - ⌊√N⌋²` for the two limbs `N` of `W` from `o`: the root, by `sqrt2W`, to limb `so`
of `S`, and the remainder to the two limbs of `N`, by one double product and a borrow.
-/
@[inline, expose] public def base1 (W : A) (o : Nat) (S : A) (so : Nat) : A × A :=
  let lo := LA.get W o
  let hi := LA.get W (o + 1)
  let s := sqrt2W A hi lo
  let p := R.subC lo (R.mul s s) R.zero
  (setW (setW W o p.1) (o + 1) (R.subC hi (R.mulh s s) p.2).1, setW S so s)

omit F in
public theorem base1_spec (W : A) (o : Nat) (S : A) (so : Nat) (hW : o + 2 ≤ LA.size W)
    (hS : so + 1 ≤ LA.size S) :
    Writes (base1 W o S so).1 W o 2 ∧ Writes (base1 W o S so).2 S so 1 ∧
      valAt (base1 W o S so).2 so 1 = Nat.sqrt (valAt W o 2) ∧
      valAt (base1 W o S so).1 o 2 = valAt W o 2 - Nat.sqrt (valAt W o 2) * Nat.sqrt (valAt W o 2) := by
  have hN : valAt W o 2 = LA.val (LA.get W o) + 2 ^ LA.w * LA.val (LA.get W (o + 1)) := by
    rw [valAt_succ, valAt_one]
  have hs : LA.val (sqrt2W A (LA.get W (o + 1)) (LA.get W o)) = Nat.sqrt (valAt W o 2) := by
    rw [val_sqrt2W, hN]; congr 1; lia
  simp only [base1]
  generalize sqrt2W A (LA.get W (o + 1)) (LA.get W o) = s at hs
  obtain ⟨w₁, v₁⟩ := setW_spec W o (R.subC (LA.get W o) (R.mul s s) R.zero).1 (by lia)
  obtain ⟨w₂, v₂⟩ := setW_spec (setW W o (R.subC (LA.get W o) (R.mul s s) R.zero).1) (o + 1)
    (R.subC (LA.get W (o + 1)) (R.mulh s s) (R.subC (LA.get W o) (R.mul s s) R.zero).2).1
    (by rw [w₁.1]; lia)
  obtain ⟨w₃, v₃⟩ := setW_spec S so s (by lia)
  refine ⟨(w₂.mono (by lia) (by lia)).trans (w₁.mono (by lia) (by lia)), w₃, by rw [v₃, hs], ?_⟩
  rw [valAt_one] at v₁ v₂
  rw [valAt_succ, valAt_one, w₂.2 o (.inl (by lia)), v₁, v₂]
  -- The double product, subtracted with a borrow.
  have e₁ := R.val_subC (LA.get W o) (R.mul s s) R.zero
  have e₂ := R.val_subC (LA.get W (o + 1)) (R.mulh s s) (R.subC (LA.get W o) (R.mul s s) R.zero).2
  rw [R.val_mul, R.val_zero, Nat.add_zero, hs] at e₁
  rw [R.val_mulh, hs] at e₂
  have hl₁ := LA.val_lt (R.subC (LA.get W o) (R.mul s s) R.zero).1
  have hl₂ := LA.val_lt (R.subC (LA.get W (o + 1)) (R.mulh s s)
    (R.subC (LA.get W o) (R.mul s s) R.zero).2).1
  have hlo := LA.val_lt (LA.get W o)
  have hhi := LA.val_lt (LA.get W (o + 1))
  have hle := Nat.sqrt_le (valAt W o 2)
  have hd := Nat.div_add_mod (Nat.sqrt (valAt W o 2) * Nat.sqrt (valAt W o 2)) (2 ^ LA.w)
  rw [hN] at hle hd e₁ e₂ ⊢
  generalize LA.val (R.subC (LA.get W o) (R.mul s s) R.zero).1 = x₁ at *
  generalize LA.val (R.subC (LA.get W (o + 1)) (R.mulh s s)
    (R.subC (LA.get W o) (R.mul s s) R.zero).2).1 = x₂ at *
  generalize LA.val (R.subC (LA.get W o) (R.mul s s) R.zero).2 = b₁ at *
  generalize LA.val (R.subC (LA.get W (o + 1)) (R.mulh s s)
    (R.subC (LA.get W o) (R.mul s s) R.zero).2).2 = b₂ at *
  generalize LA.val (LA.get W o) = lo at *
  generalize LA.val (LA.get W (o + 1)) = hi at *
  generalize Nat.sqrt (lo + 2 ^ LA.w * hi) * Nat.sqrt (lo + 2 ^ LA.w * hi) / 2 ^ LA.w = m at *
  generalize Nat.sqrt (lo + 2 ^ LA.w * hi) * Nat.sqrt (lo + 2 ^ LA.w * hi) % 2 ^ LA.w = r at *
  generalize Nat.sqrt (lo + 2 ^ LA.w * hi) * Nat.sqrt (lo + 2 ^ LA.w * hi) = P at *
  generalize 2 ^ LA.w = B at *
  -- `x₁ + B x₂ = N - P + B² b₂`, and `b₂ = 0` since `x₁ + B x₂ < B²`.
  have e₂' : B * x₂ + B * m + B * b₁ = B * hi + B * (B * b₂) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, e₂]
  have h₂ : B * x₂ + B ≤ B * B := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left B hl₂
  have h₃ : B * hi + B ≤ B * B := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left B hhi
  rcases Nat.eq_zero_or_pos b₂ with hb | hb
  · rw [hb, Nat.mul_zero, Nat.mul_zero, Nat.add_zero] at e₂'
    lia
  · have := Nat.mul_le_mul_left B (Nat.le_mul_of_pos_right B hb)
    lia

/-! ## The division -/

variable (A) in
/--
The `i + h` limbs `X` of `D` from `0` by the `h ≥ 2` limbs `T` of `S` from `so`, for `X < T βⁱ`, in
place by `Schoolbook.loopN`: `X % T` in the limbs `0` to `h - 1` and `X / T` in the `i` limbs above.
-/
@[inline, expose] public def divW (t t₂ : USize) (D S : A) (so h i : Nat) : A :=
  if hc : winOK S so h = true ∧ 2 ≤ h ∧ i + h ≤ LA.size D ∧ LA.size D < 4294967295 then
    Schoolbook.loopN A t t₂ D S so.toUSize h.toUSize (winOK_spec hc.1).2.2.2
      (by rw [(winOK_spec hc.1).2.2.1]; exact hc.2.1) i.toUSize
  else
    writeNat (writeNat D 0 h (valAt D 0 (i + h) % valAt S so h)) h i
      (valAt D 0 (i + h) / valAt S so h)

public theorem divW_spec (t t₂ : USize) (D S : A) (so h i : Nat) (hD : i + h ≤ LA.size D)
    (hT : 0 < valAt S so h) (hX : valAt D 0 (i + h) < valAt S so h * 2 ^ (LA.w * i)) :
    LA.size (divW A t t₂ D S so h i) = LA.size D ∧
      valAt (divW A t t₂ D S so h i) 0 h = valAt D 0 (i + h) % valAt S so h ∧
      valAt (divW A t t₂ D S so h i) h i = valAt D 0 (i + h) / valAt S so h := by
  unfold divW
  split
  · rename_i hc
    obtain ⟨-, e₁, e₂, hS⟩ := winOK_spec hc.1
    have hU : LA.size D < USize.size := by have := USize.size_eq; omega
    have e₃ : i.toUSize.toNat = i := toNat_toUSize (by lia)
    obtain ⟨l₁, l₂, l₃⟩ := Schoolbook.loopN_spec t t₂ D S so.toUSize h.toUSize hS
      (by rw [e₂]; exact hc.2.1) i.toUSize (by rw [e₂, e₃]; exact hD) hU (by rw [e₁, e₂]; exact hT)
      (by rw [e₁, e₂, e₃]; exact hX)
    simp only [e₁, e₂, e₃] at l₂ l₃
    refine ⟨l₁, ?_⟩
    generalize valAt (Schoolbook.loopN A t t₂ D S so.toUSize h.toUSize hS _ i.toUSize) h i = Q
      at l₂ ⊢
    generalize valAt (Schoolbook.loopN A t t₂ D S so.toUSize h.toUSize hS _ i.toUSize) 0 h = Rm
      at l₂ l₃ ⊢
    obtain ⟨d₁, d₂⟩ := (Nat.div_mod_unique hT (a := valAt D 0 (i + h)) (d := Q) (c := Rm)).2
      ⟨by rw [← l₂]; lia, l₃⟩
    exact ⟨d₂.symm, d₁.symm⟩
  · have hr := Nat.mod_lt (valAt D 0 (i + h)) hT
    have hTlt := valAt_lt S so h
    have hq : valAt D 0 (i + h) / valAt S so h < 2 ^ (LA.w * i) :=
      (Nat.div_lt_iff_lt_mul hT).2 (by rw [Nat.mul_comm]; exact hX)
    have w₁ := writes_writeNat D 0 h (valAt D 0 (i + h) % valAt S so h)
    have w₂ := writes_writeNat (writeNat D 0 h (valAt D 0 (i + h) % valAt S so h)) h i
      (valAt D 0 (i + h) / valAt S so h)
    refine ⟨by rw [w₂.1, w₁.1], ?_, ?_⟩
    · rw [w₂.valAt_eq (.inl (by lia)), valAt_writeNat _ _ _ _ (by lia), Nat.mod_eq_of_lt (by lia)]
    · rw [valAt_writeNat _ _ _ _ (by rw [w₁.1]; lia), Nat.mod_eq_of_lt hq]

/--
The three limbs `X` of `W` from `o` by the limb `d` of `S` at `so`, for a top limb below `d`, by two
`div2Rem`: `X % d` to limb `0` of `D` and `X / d` to limbs `1` and `2`.
-/
@[inline, expose] public def divTop (W : A) (o : Nat) (S : A) (so : Nat) (D : A) : A :=
  let d := LA.get S so
  let p := R.div2Rem (LA.get W (o + 2)) (LA.get W (o + 1)) d
  let p' := R.div2Rem p.2 (LA.get W o) d
  setW (setW (setW D 0 p'.2) 1 p'.1) 2 p.1

omit F in
public theorem divTop_spec (W : A) (o : Nat) (S : A) (so : Nat) (D : A) (hD : 3 ≤ LA.size D)
    (hd : LA.val (LA.get W (o + 2)) < LA.val (LA.get S so)) :
    LA.size (divTop W o S so D) = LA.size D ∧
      valAt (divTop W o S so D) 0 1 = valAt W o 3 % valAt S so 1 ∧
      valAt (divTop W o S so D) 1 2 = valAt W o 3 / valAt S so 1 := by
  simp only [divTop]
  have hdpos : 0 < LA.val (LA.get S so) := by lia
  obtain ⟨p₁, p₂⟩ := R.val_div2Rem (LA.get W (o + 2)) (LA.get W (o + 1)) (LA.get S so) hd
  have hr₁ := Nat.mod_lt (LA.val (LA.get W (o + 2)) * 2 ^ LA.w + LA.val (LA.get W (o + 1))) hdpos
  rw [← p₂] at hr₁
  obtain ⟨p₃, p₄⟩ := R.val_div2Rem (R.div2Rem (LA.get W (o + 2)) (LA.get W (o + 1)) (LA.get S so)).2
    (LA.get W o) (LA.get S so) hr₁
  generalize R.div2Rem (LA.get W (o + 2)) (LA.get W (o + 1)) (LA.get S so) = p at *
  generalize R.div2Rem p.2 (LA.get W o) (LA.get S so) = p' at *
  obtain ⟨w₁, v₁⟩ := setW_spec D 0 p'.2 (by lia)
  obtain ⟨w₂, v₂⟩ := setW_spec (setW D 0 p'.2) 1 p'.1 (by rw [w₁.1]; lia)
  obtain ⟨w₃, v₃⟩ := setW_spec (setW (setW D 0 p'.2) 1 p'.1) 2 p.1 (by rw [w₂.1, w₁.1]; lia)
  have hX : valAt W o 3 = LA.val (LA.get W o) +
      2 ^ LA.w * (LA.val (LA.get W (o + 1)) + 2 ^ LA.w * LA.val (LA.get W (o + 2))) := by
    rw [valAt_succ, valAt_succ, valAt_one]
  have hQ : valAt (setW (setW (setW D 0 p'.2) 1 p'.1) 2 p.1) 1 2 =
      LA.val p'.1 + 2 ^ LA.w * LA.val p.1 := by
    rw [valAt_succ, ← valAt_one, w₃.valAt_eq (.inl (by lia)), v₂, show 1 + 1 = 2 from rfl, v₃]
  rw [hQ, w₃.valAt_eq (.inl (by lia)), w₂.valAt_eq (.inl (by lia)), v₁, valAt_one, hX]
  refine ⟨by rw [w₃.1, w₂.1, w₁.1], ?_⟩
  have hd₁ := Nat.div_add_mod (LA.val (LA.get W (o + 2)) * 2 ^ LA.w + LA.val (LA.get W (o + 1)))
    (LA.val (LA.get S so))
  have hd₂ := Nat.div_add_mod (LA.val p.2 * 2 ^ LA.w + LA.val (LA.get W o)) (LA.val (LA.get S so))
  have hlt := Nat.mod_lt (LA.val p.2 * 2 ^ LA.w + LA.val (LA.get W o)) hdpos
  rw [← p₁, ← p₂] at hd₁
  rw [← p₃, ← p₄] at hd₂
  rw [← p₄] at hlt
  obtain ⟨d₁, d₂⟩ := (Nat.div_mod_unique hdpos (b := LA.val (LA.get S so))
    (a := LA.val (LA.get W o) +
      2 ^ LA.w * (LA.val (LA.get W (o + 1)) + 2 ^ LA.w * LA.val (LA.get W (o + 2))))
    (d := LA.val p'.1 + 2 ^ LA.w * LA.val p.1) (c := LA.val p'.2)).2 ⟨by
      generalize LA.val (LA.get S so) = dv at *
      generalize LA.val (LA.get W o) = x₀ at *
      generalize LA.val (LA.get W (o + 1)) = x₁ at *
      generalize LA.val (LA.get W (o + 2)) = x₂ at *
      generalize 2 ^ LA.w = B at *
      clear p₁ p₂ p₃ p₄
      grind, hlt⟩
  exact ⟨d₂.symm, d₁.symm⟩

/-! ## The square of the quotient -/

variable [TB : ToomBase A L]

/-- `X²` for the `l` limbs `X` of `S` from `so`, into the `2 l` limbs of `D` from `0`: two limbs
by `mul` and `mulh` when `l = 1`, else `sqrBase`. -/
@[inline, expose] public def sqrIn (D S : A) (so l : Nat) : A :=
  if l = 1 then
    let x := LA.get S so
    setW (setW D 0 (R.mul x x)) 1 (R.mulh x x)
  else TB.sqrBase D 0 S so l

omit F in
public theorem sqrIn_spec (D S : A) (so l : Nat) (hD : l + l ≤ LA.size D) :
    Writes (sqrIn D S so l) D 0 (l + l) ∧
      valAt (sqrIn D S so l) 0 (l + l) = valAt S so l * valAt S so l := by
  unfold sqrIn
  split
  · rename_i hl
    subst hl
    obtain ⟨w₁, v₁⟩ := setW_spec D 0 (R.mul (LA.get S so) (LA.get S so)) (by lia)
    obtain ⟨w₂, v₂⟩ := setW_spec (setW D 0 (R.mul (LA.get S so) (LA.get S so))) 1
      (R.mulh (LA.get S so) (LA.get S so)) (by rw [w₁.1]; lia)
    refine ⟨(w₂.mono (by lia) (by lia)).trans (w₁.mono (by lia) (by lia)), ?_⟩
    rw [valAt_one] at v₁ v₂
    rw [valAt_succ, valAt_one, w₂.2 0 (.inl (by lia)), v₁, show 0 + 1 = 1 from rfl, v₂,
      R.val_mul, R.val_mulh, valAt_one, Nat.add_comm, Nat.mul_comm (2 ^ LA.w)]
    exact Nat.div_add_mod' _ _
  · exact TB.sqrBase_spec D 0 S so l (by lia)

/-- `W + S` in the `h + 1` limbs of `W` from `o`, for the `h` limbs of `S` from `so`, when `odd`. -/
@[inline, expose] public def addOdd (W : A) (o : Nat) (S : A) (so h : Nat) (odd : Bool) : A :=
  if odd then addIntoK W o (h + 1) S so h else W

omit TB in
public theorem addOdd_spec (W : A) (o : Nat) (S : A) (so h : Nat) (odd : Bool)
    (hW : o + (h + 1) ≤ LA.size W)
    (hv : valAt W o (h + 1) + valAt S so h < 2 ^ (LA.w * (h + 1))) :
    Writes (addOdd W o S so h odd) W o (h + 1) ∧
      valAt (addOdd W o S so h odd) o (h + 1) =
        valAt W o (h + 1) + (if odd then valAt S so h else 0) := by
  unfold addOdd
  cases odd
  · exact ⟨Writes.refl .., by simp⟩
  · simpa using addIntoK_spec W o (h + 1) S so h hW hv

/--
The correction of a level: one less in the `l` limbs of `S` from `so`, then `W + 2 S + 1` in the
`n + 1` limbs of `W` from `o`, for the new `n` limbs of `S` from `so`.
-/
@[inline, expose] public def corrW (W : A) (o : Nat) (S : A) (so l n : Nat) : A × A :=
  let S := decrW S so l
  (incrW (addMulIntoL W o (n + 1) S so n (R.add R.one R.one)) o (n + 1), S)

omit TB in
public theorem corrW_spec (W : A) (o : Nat) (S : A) (so l n : Nat) (hW : o + (n + 1) ≤ LA.size W)
    (hS : so + n ≤ LA.size S) (hln : l ≤ n)
    (hv : valAt W o (n + 1) + 2 * valAt (decrW S so l) so n + 1 < 2 ^ (LA.w * (n + 1))) :
    Writes (corrW W o S so l n).1 W o (n + 1) ∧ Writes (corrW W o S so l n).2 S so l ∧
      (corrW W o S so l n).2 = decrW S so l ∧
      valAt (corrW W o S so l n).1 o (n + 1) =
        valAt W o (n + 1) + 2 * valAt (decrW S so l) so n + 1 := by
  have h2 : LA.val (R.add R.one R.one) = 2 := by
    rw [R.val_add, R.val_one, Nat.mod_eq_of_lt (by have := four_le (R := R); lia)]
  obtain ⟨e₁, -⟩ := decrW_spec S so l (by lia)
  obtain ⟨a₁, a₂⟩ := addMulIntoL_spec W o (n + 1) (decrW S so l) so n (R.add R.one R.one)
    (by lia) (by rw [h2]; lia)
  rw [h2] at a₂
  obtain ⟨i₁, i₂⟩ := incrW_spec (addMulIntoL W o (n + 1) (decrW S so l) so n (R.add R.one R.one))
    o (n + 1) (by rw [a₁.1]; lia) (by rw [a₂]; lia)
  refine ⟨i₁.trans a₁, e₁, rfl, ?_⟩
  simp only [corrW]
  rw [i₂, a₂]; lia

/--
The end of a level of `dcW`, from the remainder `r` of `X` by `T` in the `h` limbs of `D` from `0`
and the quotient `Q` in the `l + 1` limbs above, with `T` in the `h` limbs of `S` from `so + l` and
`a₀` in the `l` limbs of `W` from `o`: `q = ⌊Q / 2⌋` to the `l` limbs of `S` from `so`, and
`u = r + T (Q mod 2)`, the remainder of `X` by `2 T`, to the `h + 1` limbs of `W` from `o + l`,
then `u βˡ + a₀ - q²` in the `l + h + 1` limbs from `o`, with the correction when it is negative:
`q - 1` and `u βˡ + a₀ + 2 (T βˡ + q) - 1 - q²`. The square is `β^(2l)` when `q = βˡ`, which always
needs the correction.
-/
@[expose] public def fixW (W : A) (o : Nat) (S : A) (so : Nat) (D : A) (l h : Nat) : A × A × A :=
  let n := l + h
  let odd := !R.isZero (R.land (LA.get D h) R.one)
  let D := shrK D h (l + 1) 1
  let S := R.copyIn S so D h l
  let W := addOdd (setW (R.copyIn W (o + l) D 0 h) (o + n) R.zero) (o + l) S (so + l) h odd
  if R.isZero (LA.get D (h + l)) then
    let D := sqrIn D S so l
    if ltWin W o (n + 1) D 0 (l + l) then
      let p := corrW W o S so l n
      (subIntoK p.1 o (n + 1) D 0 (l + l), p.2, D)
    else (subIntoK W o (n + 1) D 0 (l + l), S, D)
  else
    let p := corrW W o S so l n
    (decrW p.1 (o + (l + l)) (n + 1 - (l + l)), p.2, D)

public theorem fixW_spec (W : A) (o : Nat) (S : A) (so : Nat) (D : A) (l h : Nat) (hl : 1 ≤ l)
    (hlh : l ≤ h) (hW : o + (l + h) + 1 ≤ LA.size W) (hS : so + (l + h) ≤ LA.size S)
    (hD : l + h + 1 ≤ LA.size D) {T Q r a₀ : Nat} (hT : valAt S (so + l) h = T)
    (hQ : valAt D h (l + 1) = Q) (hr : valAt D 0 h = r) (ha₀ : valAt W o l = a₀) (hrT : r < T)
    (hq : Q / 2 ≤ 2 ^ (LA.w * l))
    (hqP : Q / 2 = 2 ^ (LA.w * l) → (r + Q % 2 * T) * 2 ^ (LA.w * l) + a₀ < Q / 2 * (Q / 2))
    (hfix : (r + Q % 2 * T) * 2 ^ (LA.w * l) + a₀ < Q / 2 * (Q / 2) →
      1 ≤ Q / 2 ∧ Q / 2 * (Q / 2) ≤
        (r + Q % 2 * T) * 2 ^ (LA.w * l) + a₀ + (2 * (T * 2 ^ (LA.w * l) + Q / 2) - 1)) :
    Writes (fixW W o S so D l h).1 W o (l + h + 1) ∧ Writes (fixW W o S so D l h).2.1 S so l ∧
      LA.size (fixW W o S so D l h).2.2 = LA.size D ∧
      (Q / 2 * (Q / 2) ≤ (r + Q % 2 * T) * 2 ^ (LA.w * l) + a₀ →
        valAt (fixW W o S so D l h).2.1 so l = Q / 2 ∧
        valAt (fixW W o S so D l h).1 o (l + h + 1) =
          (r + Q % 2 * T) * 2 ^ (LA.w * l) + a₀ - Q / 2 * (Q / 2)) ∧
      ((r + Q % 2 * T) * 2 ^ (LA.w * l) + a₀ < Q / 2 * (Q / 2) →
        valAt (fixW W o S so D l h).2.1 so l = Q / 2 - 1 ∧
        valAt (fixW W o S so D l h).1 o (l + h + 1) =
          (r + Q % 2 * T) * 2 ^ (LA.w * l) + a₀ + (2 * (T * 2 ^ (LA.w * l) + Q / 2) - 1) -
            Q / 2 * (Q / 2)) := by
  have hB4 := four_le (R := R)
  have hw1 : 1 ≤ LA.w := by have := R.w_ge; lia
  have hTlt : T < 2 ^ (LA.w * h) := hT ▸ valAt_lt ..
  simp only [Nat.mul_comm T (2 ^ (LA.w * l))] at hfix ⊢
  -- The parity of `Q`, from its low limb.
  have hpar : (!R.isZero (R.land (LA.get D h) R.one)) = decide (Q % 2 = 1) := by
    have e : LA.val (R.land (LA.get D h) R.one) = Q % 2 := by
      rw [R.val_land, R.val_one, Nat.and_one_is_mod, ← hQ, valAt_succ,
        show 2 ^ LA.w = 2 * 2 ^ (LA.w - 1) by rw [← Nat.pow_succ']; congr 1; lia, Nat.mul_assoc,
        Nat.add_mul_mod_self_left]
    rcases Nat.mod_two_eq_zero_or_one Q with hq0 | hq1
    · have : R.isZero (R.land (LA.get D h) R.one) = true := (R.isZero_iff _).2 (by rw [e, hq0])
      rw [this, hq0]; rfl
    · have : R.isZero (R.land (LA.get D h) R.one) = false := by
        cases hz : R.isZero (R.land (LA.get D h) R.one)
        · rfl
        · rw [R.isZero_iff, e, hq1] at hz; cases hz
      rw [this, hq1]; rfl
  unfold fixW
  dsimp only
  rw [hpar]
  -- `q = ⌊Q / 2⌋` in the `l + 1` limbs of `D₁` from `h`.
  obtain ⟨d₁, d₂⟩ := shrK_spec D h (l + 1) 1 (by lia) (by lia) (by lia)
  rw [hQ, Nat.pow_one] at d₂
  generalize shrK D h (l + 1) 1 = D₁ at d₁ d₂ ⊢
  have hr₁ : valAt D₁ 0 h = r := by rw [d₁.valAt_eq (.inl (by lia)), hr]
  have hsplit : Q / 2 = valAt D₁ h l + 2 ^ (LA.w * l) * LA.val (LA.get D₁ (h + l)) := by
    rw [← d₂, valAt_add, valAt_one]
  have hqlo := valAt_lt D₁ h l
  -- `S₁`: the low limbs of the root.
  obtain ⟨s₁, s₂⟩ := copyIn_spec S so D₁ h l (by lia) (by rw [d₁.1]; lia)
  generalize R.copyIn S so D₁ h l = S₁ at s₁ s₂ ⊢
  have hT₁ : valAt S₁ (so + l) h = T := by rw [s₁.valAt_eq (.inr (by lia)), hT]
  -- `W₃`: `u βˡ + a₀` in the `l + h + 1` limbs from `o`.
  obtain ⟨c₁, c₂⟩ := copyIn_spec W (o + l) D₁ 0 h (by lia) (by rw [d₁.1]; lia)
  generalize R.copyIn W (o + l) D₁ 0 h = W₁ at c₁ c₂ ⊢
  obtain ⟨z₁, z₂⟩ := setW_spec W₁ (o + (l + h)) R.zero (by rw [c₁.1]; lia)
  rw [valAt_one, R.val_zero] at z₂
  generalize setW W₁ (o + (l + h)) R.zero = W₂ at z₁ z₂ ⊢
  have hW₂ : valAt W₂ (o + l) (h + 1) = r := by
    rw [valAt_add, valAt_one, z₁.valAt_eq (.inl (by lia)), c₂, hr₁,
      show o + l + h = o + (l + h) by lia, z₂, Nat.mul_zero, Nat.add_zero]
  have hu2 : r + T < 2 ^ (LA.w * (h + 1)) := by
    rw [Nat.mul_succ, Nat.pow_add]
    have := Nat.mul_le_mul_left (2 ^ (LA.w * h)) (show 2 ≤ 2 ^ LA.w by lia)
    lia
  obtain ⟨o₁, o₂⟩ := addOdd_spec W₂ (o + l) S₁ (so + l) h (decide (Q % 2 = 1))
    (by rw [z₁.1, c₁.1]; lia) (by rw [hW₂, hT₁]; exact hu2)
  rw [hW₂, hT₁] at o₂
  generalize addOdd W₂ (o + l) S₁ (so + l) h (decide (Q % 2 = 1)) = W₃ at o₁ o₂ ⊢
  have hu : (if decide (Q % 2 = 1) = true then T else 0) = Q % 2 * T := by
    rcases Nat.mod_two_eq_zero_or_one Q with hq0 | hq0 <;> simp [hq0]
  rw [hu] at o₂
  have hW₃u : Writes W₃ W (o + l) (h + 1) :=
    o₁.trans ((z₁.mono (by lia) (by lia)).trans (c₁.mono (by lia) (by lia)))
  have hW₃w : Writes W₃ W o (l + h + 1) := hW₃u.mono (by lia) (by lia)
  have hU : valAt W₃ o (l + h + 1) = (r + Q % 2 * T) * 2 ^ (LA.w * l) + a₀ := by
    rw [show l + h + 1 = l + (h + 1) by lia, valAt_add, o₂, hW₃u.valAt_eq (.inl (by lia)), ha₀,
      Nat.mul_comm (2 ^ (LA.w * l)), Nat.add_comm]
  generalize (r + Q % 2 * T) * 2 ^ (LA.w * l) + a₀ = U at hU hqP hfix ⊢
  -- Sizes and bounds.
  have hsW₃ : LA.size W₃ = LA.size W := hW₃w.1
  have hP2 : 2 ^ (LA.w * (l + l)) = 2 ^ (LA.w * l) * 2 ^ (LA.w * l) := by
    rw [Nat.mul_add, Nat.pow_add]
  have hPn : 2 ^ (LA.w * l) * 2 ^ (LA.w * l) ≤ 2 ^ (LA.w * (l + h)) := by
    rw [← hP2]; exact Nat.pow_le_pow_right (by lia) (Nat.mul_le_mul_left _ (by lia))
  have hn3 : 3 * 2 ^ (LA.w * (l + h)) < 2 ^ (LA.w * (l + h + 1)) := by
    rw [Nat.mul_succ, Nat.pow_add]
    have := Nat.mul_le_mul_left (2 ^ (LA.w * (l + h))) hB4
    have := Nat.two_pow_pos (LA.w * (l + h))
    lia
  have hqq : Q / 2 * (Q / 2) ≤ 2 ^ (LA.w * l) * 2 ^ (LA.w * l) := Nat.mul_le_mul hq hq
  have hdS : ∀ v, valAt S₁ so l = v → 1 ≤ v → valAt (decrW S₁ so l) so l = v - 1 := by
    intro v hv hv1
    rw [(decrW_spec S₁ so l (by rw [s₁.1]; lia)).2, hv,
      show v + 2 ^ (LA.w * l) - 1 = (v - 1) + 2 ^ (LA.w * l) * 1 by rw [Nat.mul_one]; lia,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := valAt_lt S₁ so l; lia)]
  have hdSn : valAt (decrW S₁ so l) so (l + h) =
      valAt (decrW S₁ so l) so l + 2 ^ (LA.w * l) * T := by
    rw [valAt_add, (decrW_spec S₁ so l (by rw [s₁.1]; lia)).1.valAt_eq (lo := so + l) (n := h) (.inr (by lia)),
      hT₁]
  have hdecw : Writes (decrW S₁ so l) S so l := (decrW_spec S₁ so l (by rw [s₁.1]; lia)).1.trans s₁
  split
  · -- `q < βˡ`: the square of `q` from its `l` limbs.
    rename_i htop
    rw [R.isZero_iff] at htop
    rw [htop, Nat.mul_zero, Nat.add_zero] at hsplit
    obtain ⟨q₁, q₂⟩ := sqrIn_spec D₁ S₁ so l (by rw [d₁.1]; lia)
    rw [s₂, ← hsplit] at q₂
    generalize sqrIn D₁ S₁ so l = D₂ at q₁ q₂ ⊢
    have hsD₂ : LA.size D₂ = LA.size D := by rw [q₁.1, d₁.1]
    split
    · rename_i hlt
      rw [ltWin_iff, hU, q₂] at hlt
      obtain ⟨hq1, hfx⟩ := hfix hlt
      have hd := hdS (Q / 2) (by rw [s₂, ← hsplit]) hq1
      rw [hd] at hdSn
      obtain ⟨k₁, k₂, k₃, k₄⟩ := corrW_spec W₃ o S₁ so l (l + h) (by rw [hsW₃]; lia)
        (by rw [s₁.1]; lia) (by lia) (by
          rw [hU, hdSn]
          have := valAt_lt (decrW S₁ so l) so (l + h)
          rw [hdSn] at this
          lia)
      rw [hU, hdSn] at k₄
      generalize corrW W₃ o S₁ so l (l + h) = p at k₁ k₂ k₃ k₄ ⊢
      obtain ⟨b₁, b₂⟩ := subIntoK_spec p.1 o (l + h + 1) D₂ 0 (l + l)
        (by rw [k₁.1, hsW₃]; lia) (by rw [q₂, k₄]; lia)
      refine ⟨b₁.trans (k₁.trans hW₃w), k₂.trans s₁, hsD₂, fun h' => absurd h' (by lia),
        fun _ => ⟨by rw [k₃, hd], by rw [b₂, k₄, q₂]; lia⟩⟩
    · rename_i hlt
      rw [ltWin_iff, hU, q₂] at hlt
      obtain ⟨b₁, b₂⟩ := subIntoK_spec W₃ o (l + h + 1) D₂ 0 (l + l)
        (by rw [hsW₃]; lia) (by rw [q₂, hU]; lia)
      refine ⟨b₁.trans hW₃w, s₁, hsD₂, fun _ => ⟨by rw [s₂, ← hsplit], by rw [b₂, hU, q₂]⟩,
        fun h' => absurd h' (by lia)⟩
  · -- `q = βˡ`: always the correction, and the square is `β^(2l)`.
    rename_i htop
    have htop' : LA.val (LA.get D₁ (h + l)) ≠ 0 := fun e => htop ((R.isZero_iff _).2 e)
    have hqv : Q / 2 = 2 ^ (LA.w * l) := by
      have := Nat.mul_le_mul_left (2 ^ (LA.w * l)) (Nat.one_le_iff_ne_zero.2 htop')
      lia
    have hlo0 : valAt D₁ h l = 0 := by
      have := Nat.mul_le_mul_left (2 ^ (LA.w * l)) (Nat.one_le_iff_ne_zero.2 htop')
      lia
    have hlt := hqP hqv
    obtain ⟨hq1, hfx⟩ := hfix hlt
    have hd : valAt (decrW S₁ so l) so l = Q / 2 - 1 := by
      rw [(decrW_spec S₁ so l (by rw [s₁.1]; lia)).2, s₂, hlo0, hqv, Nat.zero_add,
        Nat.mod_eq_of_lt (by lia)]
    rw [hd] at hdSn
    obtain ⟨k₁, k₂, k₃, k₄⟩ := corrW_spec W₃ o S₁ so l (l + h) (by rw [hsW₃]; lia)
      (by rw [s₁.1]; lia) (by lia) (by
        rw [hU, hdSn]
        have := valAt_lt (decrW S₁ so l) so (l + h)
        rw [hdSn] at this
        rw [hqv] at hlt
        lia)
    rw [hU, hdSn] at k₄
    generalize corrW W₃ o S₁ so l (l + h) = p at k₁ k₂ k₃ k₄ ⊢
    -- `V - β^(2l)`: one less in the limbs from `2 l`.
    have hsplitV := valAt_add p.1 o (l + l) (l + h + 1 - (l + l))
    rw [show l + l + (l + h + 1 - (l + l)) = l + h + 1 by lia, k₄] at hsplitV
    have hlowV := valAt_lt p.1 o (l + l)
    obtain ⟨e₁, e₂⟩ := decrW_spec p.1 (o + (l + l)) (l + h + 1 - (l + l)) (by rw [k₁.1, hsW₃]; lia)
    have hhiV := valAt_lt p.1 (o + (l + l)) (l + h + 1 - (l + l))
    refine ⟨(e₁.mono (by lia) (by lia)).trans (k₁.trans hW₃w), k₂.trans s₁, d₁.1,
      fun h' => absurd h' (by lia), fun _ => ⟨by rw [k₃, hd], ?_⟩⟩
    have hsplitE := valAt_add (decrW p.1 (o + (l + l)) (l + h + 1 - (l + l))) o (l + l)
      (l + h + 1 - (l + l))
    rw [show l + l + (l + h + 1 - (l + l)) = l + h + 1 by lia,
      e₁.valAt_eq (lo := o) (n := l + l) (.inl (by lia)), e₂] at hsplitE
    dsimp only
    rw [hsplitE]
    rw [hP2] at hlowV hsplitV ⊢
    rw [hqv] at hfx ⊢
    generalize valAt p.1 o (l + l) = lo at *
    generalize valAt p.1 (o + (l + l)) (l + h + 1 - (l + l)) = hi at *
    generalize 2 ^ (LA.w * (l + h + 1 - (l + l))) = M at *
    generalize 2 ^ (LA.w * l) = P at *
    -- `hi ≥ 1`, since `V ≥ P²` and `lo < P²`.
    have hhi1 : 1 ≤ hi := by
      rcases Nat.eq_zero_or_pos hi with e | e
      · rw [e, Nat.mul_zero, Nat.add_zero] at hsplitV; lia
      · exact e
    rw [show hi + M - 1 = (hi - 1) + M * 1 by lia, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by lia), Nat.mul_sub_one]
    have := Nat.le_mul_of_pos_right (P * P) hhi1
    lia

/-! ## The recursion -/

/--
GMP's `mpn_dc_sqrtrem` in place: `⌊√N⌋` of the `2 n` limbs `N` of `W` from `o`, for `n ≥ 1` and
`β^(2n) ≤ 4 N`, to the `n` limbs of `S` from `so`, and `N - ⌊√N⌋²` to the `n + 1` limbs of `W` from
`o`, with the scratch `D` of `n + 1` limbs at least.
-/
@[expose, specialize] public def dcW (t t₂ : USize) (W : A) (o : Nat) (S : A) (so : Nat) (D : A)
    (n : Nat) : A × A × A :=
  if n ≤ 1 then
    let p := base1 W o S so
    (p.1, p.2, D)
  else
    let l := n / 2
    let h := n - l
    match dcW t t₂ W (o + 2 * l) S (so + l) D h with
    | (W, S, D) =>
      let D := if h = 1 then divTop W (o + 1) S (so + 1) D
        else divW A t t₂ (R.copyIn D 0 W (o + l) (n + 1)) S (so + l) h (l + 1)
      fixW W o S so D l h
termination_by n
decreasing_by lia

set_option maxHeartbeats 400000 in
public theorem dcW_spec (t t₂ : USize) (n : Nat) : ∀ (W : A) (o : Nat) (S : A) (so : Nat) (D : A),
    1 ≤ n → o + 2 * n ≤ LA.size W → so + n ≤ LA.size S → n + 1 ≤ LA.size D →
    2 ^ (LA.w * (2 * n)) ≤ 4 * valAt W o (2 * n) →
    Writes (dcW t t₂ W o S so D n).1 W o (2 * n) ∧ Writes (dcW t t₂ W o S so D n).2.1 S so n ∧
      LA.size (dcW t t₂ W o S so D n).2.2 = LA.size D ∧
      valAt (dcW t t₂ W o S so D n).2.1 so n = Nat.sqrt (valAt W o (2 * n)) ∧
      valAt (dcW t t₂ W o S so D n).1 o (n + 1) =
        valAt W o (2 * n) - Nat.sqrt (valAt W o (2 * n)) * Nat.sqrt (valAt W o (2 * n)) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro W o S so D hn hW hS hD hN
  have hB4 := four_le (R := R)
  have hw1 : 1 ≤ LA.w := by have := R.w_ge; lia
  rw [dcW]
  split
  · -- One limb of root.
    have e : n = 1 := by lia
    subst e
    obtain ⟨b₁, b₂, b₃, b₄⟩ := base1_spec W o S so (by lia) (by lia)
    exact ⟨b₁, b₂, rfl, b₃, b₄⟩
  · dsimp only
    obtain ⟨hlo, hhi⟩ : 2 * (n / 2) ≤ n ∧ n ≤ 2 * (n / 2) + 1 := by lia
    have hl : 1 ≤ n / 2 := by lia
    generalize n / 2 = l at *
    generalize hh : n - l = h at *
    have hlh : l ≤ h := by lia
    have hhn : h < n := by lia
    have hnl : n = l + h := by lia
    subst hnl
    -- The pieces `N = N' B² + a₁ B + a₀`.
    have e₁ := valAt_add W o l (l + 2 * h)
    have e₂ := valAt_add W (o + l) l (2 * h)
    rw [show l + (l + 2 * h) = 2 * (l + h) by lia] at e₁
    rw [show o + l + l = o + 2 * l by lia] at e₂
    have ha₀ := valAt_lt W o l
    have ha₁ := valAt_lt W (o + l) l
    have hw2 : ∀ k, 2 ^ (LA.w * (2 * k)) = 2 ^ (LA.w * k) * 2 ^ (LA.w * k) := by
      intro k; rw [Nat.two_mul, Nat.mul_add, Nat.pow_add]
    have hHh : 2 ^ (LA.w * h) = 2 * 2 ^ (LA.w * h - 1) := by
      rw [← Nat.pow_succ']; congr 1; have := Nat.mul_le_mul hw1 (show 1 ≤ h by lia); lia
    have hBH : 2 ^ (LA.w * l) ≤ 2 ^ (LA.w * h) :=
      Nat.pow_le_pow_right (by lia) (Nat.mul_le_mul_left _ hlh)
    rw [show 2 * (l + h) = 2 * l + 2 * h by lia, Nat.mul_add, Nat.pow_add, hw2 l, hw2 h,
      show 2 * l + 2 * h = 2 * (l + h) by lia] at hN
    -- The recursion on the top `2 h` limbs.
    have hN' : 2 ^ (LA.w * (2 * h)) ≤ 4 * valAt W (o + 2 * l) (2 * h) := by
      rw [hw2 h, hHh]
      rw [e₁, e₂, hHh] at hN
      generalize valAt W (o + 2 * l) (2 * h) = N' at *
      generalize valAt W (o + l) l = a₁ at *
      generalize valAt W o l = a₀ at *
      generalize 2 ^ (LA.w * l) = B at *
      generalize 2 ^ (LA.w * h - 1) = H at *
      have hlow : a₀ + B * a₁ < B * B := by
        have := Nat.mul_le_mul_left B (show a₁ + 1 ≤ B from ha₁); lia
      have : B * B * (H * H) < B * B * (N' + 1) := by
        have : B * B * (2 * H * (2 * H)) = 4 * (B * B * (H * H)) := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        lia
      have := Nat.lt_of_mul_lt_mul_left this
      have : 2 * H * (2 * H) = 4 * (H * H) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      lia
    obtain ⟨r₁, r₂, r₃, r₄, r₅⟩ := ih h hhn W (o + 2 * l) S (so + l) D (by lia) (by lia) (by lia)
      (by lia) hN'
    generalize dcW t t₂ W (o + 2 * l) S (so + l) D h = p at r₁ r₂ r₃ r₄ r₅ ⊢
    obtain ⟨W₁, S₁, D₁⟩ := p
    dsimp only at r₁ r₂ r₃ r₄ r₅ ⊢
    -- The root `t` of `N'`, with `B ≤ 2 t`.
    have hHt : 2 ^ (LA.w * h - 1) ≤ Nat.sqrt (valAt W (o + 2 * l) (2 * h)) := by
      refine le_sqrt_of ?_
      rw [hw2 h, hHh] at hN'
      have : 2 * 2 ^ (LA.w * h - 1) * (2 * 2 ^ (LA.w * h - 1)) =
          4 * (2 ^ (LA.w * h - 1) * 2 ^ (LA.w * h - 1)) := by
        rw [Nat.mul_mul_mul_comm]
      lia
    have hrem := sqrt_rem_le (valAt W (o + 2 * l) (2 * h))
    have hsq := Nat.sqrt_le (valAt W (o + 2 * l) (2 * h))
    have hH1 := Nat.one_le_two_pow (n := LA.w * h - 1)
    generalize hte : Nat.sqrt (valAt W (o + 2 * l) (2 * h)) = s at *
    have hBt : 2 ^ (LA.w * l) ≤ 2 * s := by lia
    have ht1 : 0 < s := by lia
    -- `X = (N' - t²) B + a₁` in the `n + 1` limbs of `W₁` from `o + l`.
    have hX : valAt W₁ (o + l) (l + h + 1) =
        (valAt W (o + 2 * l) (2 * h) - s * s) * 2 ^ (LA.w * l) + valAt W (o + l) l := by
      have := valAt_add W₁ (o + l) l (h + 1)
      rw [show l + (h + 1) = l + h + 1 by lia, show o + l + l = o + 2 * l by lia, r₅,
        r₁.valAt_eq (lo := o + l) (n := l) (.inl (by lia))] at this
      rw [this, Nat.mul_comm (2 ^ (LA.w * l)), Nat.add_comm]
    have ha₀W : valAt W₁ o l = valAt W o l := r₁.valAt_eq (.inl (by lia))
    -- The division of `X` by `s`.
    have hdiv : ∃ D₂, (if h = 1 then divTop W₁ (o + 1) S₁ (so + 1) D₁
        else divW A t t₂ (R.copyIn D₁ 0 W₁ (o + l) (l + h + 1)) S₁ (so + l) h (l + 1)) = D₂ ∧
        LA.size D₂ = LA.size D ∧ valAt D₂ 0 h = valAt W₁ (o + l) (l + h + 1) % s ∧
        valAt D₂ h (l + 1) = valAt W₁ (o + l) (l + h + 1) / s := by
      split
      · rename_i h1
        subst h1
        have l1 : l = 1 := by lia
        subst l1
        have hd : LA.val (LA.get W₁ (o + 1 + 2)) < LA.val (LA.get S₁ (so + 1)) := by
          have e₃ := r₅
          rw [valAt_succ, valAt_one, show o + 2 * 1 + 1 = o + 1 + 2 by lia] at e₃
          have e₄ := r₄
          rw [valAt_one] at e₄
          rw [e₄]
          refine Nat.lt_of_not_le fun hge => ?_
          have := Nat.mul_le_mul_left (2 ^ LA.w) hge
          have := Nat.mul_le_mul_right s hB4
          lia
        obtain ⟨v₁, v₂, v₃⟩ := divTop_spec W₁ (o + 1) S₁ (so + 1) D₁ (by rw [r₃]; lia) hd
        rw [r₄] at v₂ v₃
        exact ⟨_, rfl, v₁.trans r₃, v₂, v₃⟩
      · obtain ⟨c₁, c₂⟩ := copyIn_spec D₁ 0 W₁ (o + l) (l + h + 1) (by rw [r₃]; lia)
          (by rw [r₁.1]; lia)
        have hXb : valAt (R.copyIn D₁ 0 W₁ (o + l) (l + h + 1)) 0 (l + 1 + h) <
            valAt S₁ (so + l) h * 2 ^ (LA.w * (l + 1)) := by
          rw [show l + 1 + h = l + h + 1 by lia, c₂, hX, r₄, Nat.mul_succ, Nat.pow_add]
          generalize valAt W (o + 2 * l) (2 * h) - s * s = u at *
          generalize 2 ^ (LA.w * l) = B at *
          have := Nat.mul_le_mul_right B hrem
          have := Nat.mul_le_mul_left s hB4
          have := Nat.mul_le_mul_right B (show 2 * s + 1 ≤ s * 2 ^ LA.w by lia)
          have : s * (B * 2 ^ LA.w) = s * 2 ^ LA.w * B := by
            simp only [Nat.mul_comm, Nat.mul_left_comm]
          lia
        obtain ⟨v₁, v₂, v₃⟩ := divW_spec t t₂ (R.copyIn D₁ 0 W₁ (o + l) (l + h + 1)) S₁ (so + l)
          h (l + 1) (by rw [c₁.1, r₃]; lia) (by rw [r₄]; exact ht1) hXb
        rw [show l + 1 + h = l + h + 1 by lia, c₂, r₄] at v₂ v₃
        exact ⟨_, rfl, v₁.trans (c₁.1.trans r₃), v₂, v₃⟩
    obtain ⟨D₂, hD₂, d₁, d₂, d₃⟩ := hdiv
    rw [hD₂]
    generalize valAt W₁ (o + l) (l + h + 1) = X at hX d₂ d₃
    -- The step, from `karatsuba_sqrt`.
    have hq2 : X / s / 2 = ((valAt W (o + 2 * l) (2 * h) - s * s) * 2 ^ (LA.w * l) +
        valAt W (o + l) l) / (2 * s) := by
      rw [← hX, Nat.div_div_eq_div_mul, Nat.mul_comm]
    have hu2 : X % s + X / s % 2 * s = ((valAt W (o + 2 * l) (2 * h) - s * s) * 2 ^ (LA.w * l) +
        valAt W (o + l) l) % (2 * s) := by
      rw [← hX, Nat.mul_comm 2 s, Nat.mod_mul, Nat.mul_comm s]
    obtain ⟨k₁, k₂⟩ := karatsuba_sqrt hte.symm ha₁ ha₀ hBt hq2 hu2
    -- `q ≤ B`, and `u B + a₀ < q²` when `q = B`.
    have hXle : X ≤ 2 * s * 2 ^ (LA.w * l) + valAt W (o + l) l := by
      rw [hX]; have := Nat.mul_le_mul_right (2 ^ (LA.w * l)) hrem; lia
    have hdm := Nat.div_add_mod X (2 * s)
    rw [Nat.mul_comm 2 s, Nat.mod_mul, ← Nat.div_div_eq_div_mul, Nat.mul_comm s 2] at hdm
    have hq : X / s / 2 ≤ 2 ^ (LA.w * l) := by
      refine Nat.le_of_not_lt fun hlt => ?_
      have := Nat.mul_le_mul_left (2 * s) (show 2 ^ (LA.w * l) + 1 ≤ X / s / 2 from hlt)
      lia
    have hqP : X / s / 2 = 2 ^ (LA.w * l) →
        (X % s + X / s % 2 * s) * 2 ^ (LA.w * l) + valAt W o l < X / s / 2 * (X / s / 2) := by
      intro e
      rw [e] at hdm ⊢
      have hu : X % s + X / s % 2 * s + 1 ≤ 2 ^ (LA.w * l) := by
        have : X % s + s * (X / s % 2) = X % s + X / s % 2 * s := by rw [Nat.mul_comm]
        lia
      have := Nat.mul_le_mul_right (2 ^ (LA.w * l)) hu
      lia
    obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := fixW_spec W₁ o S₁ so D₂ l h hl hlh (by rw [r₁.1]; lia)
      (by rw [r₂.1]; lia) (by rw [d₁]; lia) r₄ d₃ d₂ ha₀W (Nat.mod_lt _ ht1) hq hqP
      (fun hlt => (k₂ hlt).2.2)
    refine ⟨(f₁.mono (by lia) (by lia)).trans (r₁.mono (by lia) (by lia)),
      (f₂.mono (by lia) (by lia)).trans (r₂.mono (by lia) (by lia)), f₃.trans d₁, ?_⟩
    have hS₂ := valAt_add (fixW W₁ o S₁ so D₂ l h).2.1 so l h
    rw [f₂.valAt_eq (lo := so + l) (n := h) (.inr (by lia)), r₄] at hS₂
    have hNe : valAt W o (2 * (l + h)) = valAt W (o + 2 * l) (2 * h) * 2 ^ (LA.w * l) *
        2 ^ (LA.w * l) + valAt W (o + l) l * 2 ^ (LA.w * l) + valAt W o l := by
      rw [e₁, e₂]
      simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm]
    rw [hNe]
    by_cases hc : X / s / 2 * (X / s / 2) ≤
        (X % s + X / s % 2 * s) * 2 ^ (LA.w * l) + valAt W o l
    · obtain ⟨g₁, g₂⟩ := f₄ hc
      obtain ⟨m₁, m₂⟩ := k₁ hc
      rw [m₁, m₂, hS₂, g₁, g₂, Nat.mul_comm (2 ^ (LA.w * l)) s, Nat.add_comm]
      exact ⟨rfl, rfl⟩
    · have hc' := Nat.lt_of_not_le hc
      obtain ⟨g₁, g₂⟩ := f₅ hc'
      obtain ⟨m₁, m₂, m₃, -⟩ := k₂ hc'
      rw [m₁, m₂, hS₂, g₁, g₂, Nat.mul_comm (2 ^ (LA.w * l)) s]
      constructor
      · generalize X / s / 2 = q at m₃ ⊢
        generalize s * 2 ^ (LA.w * l) = y
        lia
      · rfl

/-! ## The square root of an array -/

/--
The `m` limbs `X` of `a` times `2ˢ`, for `s < w`, into the `m + 1` limbs of `W` from `o`: copied when
`s = 0`, else by `lshiftW`, with the bits out of the top limb above.
-/
@[inline, expose] public def shlIn (W : A) (o : Nat) (a : A) (m s : Nat) : A :=
  if s = 0 then R.copyIn W o a 0 m
  else if h : winOK W o m = true ∧ winOK a 0 m = true ∧ s < LA.w then
    let p := lshiftW W o.toUSize a (0 : Nat).toUSize m.toUSize (R.ofUSize s.toUSize)
      (winOK_spec h.1).2.2.2 (winOK_spec h.2.1).2.2.2
    setW p.1 (o + m) p.2
  else writeNat W o (m + 1) (valAt a 0 m * 2 ^ s)

omit R F TB in
/-- The value of a window whose limbs are all zero. -/
public theorem valAt_of_vals_zero (x : A) (hz : ∀ i, LA.val (LA.get x i) = 0) :
    ∀ lo n, valAt x lo n = 0
  | _, 0 => valAt_zero ..
  | lo, n + 1 => by rw [valAt_succ, hz, valAt_of_vals_zero x hz (lo + 1) n]; rfl

omit R F TB in
/-- A window whose value fits in its `j` low limbs has that value there. -/
public theorem valAt_low_of_lt (x : A) (lo j i : Nat) (h : valAt x lo (j + i) < 2 ^ (LA.w * j)) :
    valAt x lo j = valAt x lo (j + i) := by
  have e := valAt_add x lo j i
  rcases Nat.eq_zero_or_pos (valAt x (lo + j) i) with h0 | h0
  · rw [h0, Nat.mul_zero, Nat.add_zero] at e; exact e.symm
  · have := Nat.le_mul_of_pos_right (2 ^ (LA.w * j)) h0
    lia

omit TB in
public theorem shlIn_spec (W : A) (o : Nat) (a : A) (m s : Nat) (hW : o + (m + 1) ≤ LA.size W)
    (ha : m ≤ LA.size a) (hs : s < LA.w) (hz : LA.val (LA.get W (o + m)) = 0) :
    Writes (shlIn W o a m s) W o (m + 1) ∧
      valAt (shlIn W o a m s) o (m + 1) = valAt a 0 m * 2 ^ s := by
  have hX := valAt_lt a 0 m
  have hlt : valAt a 0 m * 2 ^ s < 2 ^ (LA.w * (m + 1)) := by
    have : 2 ^ s < 2 ^ LA.w := Nat.pow_lt_pow_right (by lia) hs
    rw [Nat.mul_succ, Nat.pow_add]
    exact Nat.mul_lt_mul'' hX this
  unfold shlIn
  split
  · rename_i h0
    subst h0
    obtain ⟨c₁, c₂⟩ := copyIn_spec W o a 0 m (by lia) (by lia)
    refine ⟨c₁.mono (by lia) (by lia), ?_⟩
    rw [valAt_add, c₂, valAt_one, c₁.2 (o + m) (.inr (by lia)), hz, Nat.pow_zero, Nat.mul_one,
      Nat.mul_zero, Nat.add_zero]
  · split
    · rename_i hs0 h
      obtain ⟨-, e₁, e₂, hd⟩ := winOK_spec h.1
      obtain ⟨-, e₃, -, ha'⟩ := winOK_spec h.2.1
      have hsv := val_ofUSize_w (R := R) h.2.2
      obtain ⟨l₁, l₂, l₃⟩ := lshiftW_spec W o.toUSize a (0 : Nat).toUSize m.toUSize
        (R.ofUSize s.toUSize) hd ha' (by rw [hsv]; lia) (by rw [hsv]; exact h.2.2)
      simp only [e₁, e₂, e₃, hsv] at l₂ l₃
      generalize lshiftW W o.toUSize a (0 : Nat).toUSize m.toUSize (R.ofUSize s.toUSize) hd ha' = p
        at l₁ l₂ l₃ ⊢
      have hp : Writes p.1 W o m := ⟨l₁, l₂⟩
      obtain ⟨z₁, z₂⟩ := setW_spec p.1 (o + m) p.2 (by rw [l₁]; lia)
      refine ⟨(z₁.mono (by lia) (by lia)).trans (hp.mono (by lia) (by lia)), ?_⟩
      rw [valAt_add, z₁.valAt_eq (.inl (by lia)), z₂, ← l₃]
    · refine ⟨writes_writeNat .., ?_⟩
      rw [valAt_writeNat _ _ _ _ hW, Nat.mod_eq_of_lt hlt]

omit F TB in
/-- The remainder of a root, renormalized: `(R + 2 S s₀ - s₀²) / 4ᵏ = x - ⌊S / 2ᵏ⌋²`. -/
public theorem rem_renorm (x k S : Nat) (hS : S * S ≤ x * 2 ^ (2 * k)) :
    (x * 2 ^ (2 * k) - S * S + S * (2 * (S % 2 ^ k)) - S % 2 ^ k * (S % 2 ^ k)) / 2 ^ (2 * k) =
      x - S / 2 ^ k * (S / 2 ^ k) := by
  have hd := Nat.div_add_mod S (2 ^ k)
  have hP : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [← Nat.pow_add]; congr 1; lia
  rw [hP]
  rw [hP] at hS
  have hP0 : 0 < 2 ^ k := Nat.two_pow_pos k
  generalize S / 2 ^ k = s at *
  generalize S % 2 ^ k = s₀ at *
  generalize 2 ^ k = P at *
  subst hd
  have h1 : (P * s + s₀) * (P * s + s₀) = s * s * (P * P) + (P * s + s₀) * (2 * s₀) - s₀ * s₀ := by
    have : (P * s + s₀) * (2 * s₀) = s * s₀ * (2 * P) + 2 * (s₀ * s₀) := by grind
    have : (P * s + s₀) * (P * s + s₀) = s * s * (P * P) + s * s₀ * (2 * P) + s₀ * s₀ := by grind
    lia
  have e : x * (P * P) - (P * s + s₀) * (P * s + s₀) + (P * s + s₀) * (2 * s₀) - s₀ * s₀ =
      (x - s * s) * (P * P) := by
    have h2 : (x - s * s) * (P * P) = x * (P * P) - s * s * (P * P) := Nat.sub_mul ..
    have : (P * s + s₀) * (2 * s₀) ≥ s₀ * s₀ := by
      have := Nat.mul_le_mul (Nat.le_add_left s₀ (P * s)) (show s₀ ≤ 2 * s₀ by lia); lia
    rw [h1] at hS ⊢
    lia
  rw [e]
  exact Nat.mul_div_cancel _ (Nat.mul_pos hP0 hP0)

variable (A) in
/--
`(⌊√X⌋, X - ⌊√X⌋²)` for the limbs `X` of `a`, with a nonzero top limb, like GMP's `mpn_sqrtrem`:
`N = X 4ᵏ` in `2 n` limbs, `n = ⌈m / 2⌉`, with `β^(2n) ≤ 4 N`, by `dcW`, then the root `S` of `N`
shifted back by `k` bits and the remainder `(R + 2 S s₀ - s₀²) / 4ᵏ` for `s₀ = S mod 2ᵏ`, both
trimmed. Fewer limbs, a zero top limb or an odd width fall back to `Nat`.
-/
@[expose] public def sqrtRemDC (t t₂ : USize) (a : A) : A × A :=
  let m := LA.size a
  let top := LA.get a (m - 1)
  if 1 ≤ m ∧ !R.isZero top ∧ LA.w % 2 = 0 then
    let n := (m + 1) / 2
    let c := (LA.w - 1 - R.log2 top) / 2
    let k := c + (m % 2) * (LA.w / 2)
    match dcW t t₂ (shlIn (R.zeros (2 * n + 1)) (m % 2) a m (2 * c)) 0 (R.zeros n) 0
      (R.zeros (n + 1)) n with
    | (W, S, D) =>
      if k = 0 then (trimTo 1 S, trimTo 1 (Schoolbook.popTo (n + 1) W))
      else
        -- `s₀ = S mod 2ᵏ` above the remainder, `R + 2 S s₀ - s₀²` in `n + 2` limbs.
        let s₀ := R.land (LA.get S 0) (R.sub (R.shl R.one (R.ofUSize k.toUSize)) R.one)
        let W := addMulIntoL (setW W (n + 1) R.zero) 0 (n + 2) S 0 n (R.add s₀ s₀)
        let W := subIntoK W 0 (n + 2) (setW (setW D 0 (R.mul s₀ s₀)) 1 (R.mulh s₀ s₀)) 0 2
        let Rm := if 2 * k < LA.w then Schoolbook.popTo (n + 1) (shrK W 0 (n + 2) (2 * k))
          else if 2 * k = LA.w then R.extract W 1 (n + 2)
          else shrK (R.extract W 1 (n + 2)) 0 (n + 1) (2 * k - LA.w)
        (trimTo 1 (shrK S 0 n k), trimTo 1 Rm)
  else
    let X := valAt a 0 m
    (writeNat (R.zeros m) 0 m (Nat.sqrt X), writeNat (R.zeros m) 0 m (X - Nat.sqrt X * Nat.sqrt X))

public theorem sqrtRemDC_spec (t t₂ : USize) (a : A) :
    valAt (sqrtRemDC A t t₂ a).1 0 (LA.size (sqrtRemDC A t t₂ a).1) =
        Nat.sqrt (valAt a 0 (LA.size a)) ∧
      valAt (sqrtRemDC A t t₂ a).2 0 (LA.size (sqrtRemDC A t t₂ a).2) =
        valAt a 0 (LA.size a) - Nat.sqrt (valAt a 0 (LA.size a)) * Nat.sqrt (valAt a 0 (LA.size a)) := by
  have hB4 := four_le (R := R)
  have hw1 : 1 ≤ LA.w := by have := R.w_ge; lia
  have hsqX : ∀ x, Nat.sqrt x ≤ x := fun x =>
    Nat.le_trans (Nat.le_mul_self _) (Nat.sqrt_le x)
  unfold sqrtRemDC
  dsimp only
  split
  · rename_i hc
    obtain ⟨hm, htop, hwe⟩ := hc
    have hg : LA.val (LA.get a (LA.size a - 1)) ≠ 0 := fun e => by
      rw [(R.isZero_iff _).2 e] at htop; cases htop
    rw [R.log2_eq]
    have hXs := valAt_add a 0 (LA.size a - 1) 1
    rw [Nat.sub_add_cancel hm, valAt_one, Nat.zero_add] at hXs
    have hglt : LA.val (LA.get a (LA.size a - 1)) < 2 ^ LA.w := by
      have := valAt_lt a (LA.size a - 1) 1; rwa [valAt_one, Nat.mul_one] at this
    have hlow := valAt_lt a 0 (LA.size a - 1)
    generalize hmd : LA.size a = m at *
    generalize LA.val (LA.get a (m - 1)) = g at *
    have hgL := Nat.log2_self_le hg
    have hgL' := Nat.lt_log2_self (n := g)
    generalize g.log2 = Lg at *
    have hLw : Lg < LA.w := (Nat.pow_lt_pow_iff_right (by lia)).1 (Nat.lt_of_le_of_lt hgL hglt)
    obtain ⟨hc₁, hc₂⟩ : 2 * ((LA.w - 1 - Lg) / 2) + Lg + 1 ≤ LA.w ∧
        LA.w ≤ 2 * ((LA.w - 1 - Lg) / 2) + Lg + 2 := by lia
    generalize (LA.w - 1 - Lg) / 2 = c at *
    generalize hXd : valAt a 0 m = X at *
    -- `X 4ᶜ` fits in `m` limbs, with `β^m ≤ 4 X 4ᶜ`.
    have hP : 2 ^ (LA.w * m) = 2 ^ (LA.w * (m - 1)) * 2 ^ LA.w := by
      rw [← Nat.pow_add]; congr 1
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
    have hE₁ : 2 ^ (Lg + 1) * 2 ^ (2 * c) ≤ 2 ^ LA.w := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by lia) (by lia)
    have hE₂ : 2 ^ LA.w ≤ 4 * (2 ^ Lg * 2 ^ (2 * c)) := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by lia) (by lia)
    have hup : X * 2 ^ (2 * c) < 2 ^ (LA.w * m) := by
      rw [hP]
      have h₁ : X < 2 ^ (LA.w * (m - 1)) * 2 ^ (Lg + 1) := by
        have := Nat.mul_le_mul_left (2 ^ (LA.w * (m - 1))) (show g + 1 ≤ 2 ^ (Lg + 1) from hgL')
        rw [Nat.mul_succ] at this; lia
      have h₂ := Nat.mul_lt_mul_of_pos_right h₁ (Nat.two_pow_pos (2 * c))
      have h₃ := Nat.mul_le_mul_left (2 ^ (LA.w * (m - 1))) hE₁
      rw [Nat.mul_assoc] at h₂
      lia
    have hlo : 2 ^ (LA.w * m) ≤ 4 * (X * 2 ^ (2 * c)) := by
      rw [hP]
      have h₁ := Nat.mul_le_mul_left (2 ^ (LA.w * (m - 1))) hgL
      have h₂ := Nat.mul_le_mul_left (2 ^ (LA.w * (m - 1))) hE₂
      have h₃ := Nat.mul_le_mul_right (2 ^ (2 * c)) (show 2 ^ (LA.w * (m - 1)) * 2 ^ Lg ≤ X by lia)
      have : 2 ^ (LA.w * (m - 1)) * (4 * (2 ^ Lg * 2 ^ (2 * c))) =
          4 * (2 ^ (LA.w * (m - 1)) * 2 ^ Lg * 2 ^ (2 * c)) := by
        ac_rfl
      lia
    -- `N = X 4ᵏ` in the `2 n` limbs from `0`.
    obtain ⟨ho, h2n⟩ : (m % 2 = 0 ∨ m % 2 = 1) ∧ 2 * ((m + 1) / 2) = m % 2 + m := by lia
    have hn1 : 1 ≤ (m + 1) / 2 := by lia
    generalize (m + 1) / 2 = n at *
    generalize m % 2 = o at *
    have h2k : 2 * (c + o * (LA.w / 2)) = 2 * c + LA.w * o := by
      rcases ho with rfl | rfl <;> lia
    generalize c + o * (LA.w / 2) = k at *
    obtain ⟨w₁, w₂⟩ := shlIn_spec (R.zeros (2 * n + 1)) o a m (2 * c) (by rw [R.size_zeros]; lia)
      (by lia) (by lia) (R.val_get_zeros ..)
    rw [hXd] at w₂
    have hWo : valAt (shlIn (R.zeros (2 * n + 1)) o a m (2 * c)) o m = X * 2 ^ (2 * c) := by
      rw [valAt_low_of_lt _ o m 1 (by rw [w₂]; exact hup), w₂]
    have hN : valAt (shlIn (R.zeros (2 * n + 1)) o a m (2 * c)) 0 (2 * n) = X * 2 ^ (2 * k) := by
      have e := valAt_add (shlIn (R.zeros (2 * n + 1)) o a m (2 * c)) 0 o m
      rw [← h2n] at e
      rw [e, w₁.valAt_eq (lo := 0) (n := o) (.inl (by lia)),
        valAt_of_vals_zero _ (R.val_get_zeros _)]
      simp only [Nat.zero_add]
      rw [hWo, h2k, Nat.pow_add]
      ac_rfl
    have hsW : LA.size (shlIn (R.zeros (2 * n + 1)) o a m (2 * c)) = 2 * n + 1 := by
      rw [w₁.1, R.size_zeros]
    have hnorm : 2 ^ (LA.w * (2 * n)) ≤
        4 * valAt (shlIn (R.zeros (2 * n + 1)) o a m (2 * c)) 0 (2 * n) := by
      rw [hN, h2k, Nat.pow_add, h2n, Nat.mul_add, Nat.pow_add]
      have := Nat.mul_le_mul_left (2 ^ (LA.w * o)) hlo
      have e : 2 ^ (LA.w * o) * (4 * (X * 2 ^ (2 * c))) = 4 * (X * (2 ^ (2 * c) * 2 ^ (LA.w * o))) := by
        ac_rfl
      lia
    obtain ⟨r₁, r₂, r₃, r₄, r₅⟩ := dcW_spec t t₂ n (shlIn (R.zeros (2 * n + 1)) o a m (2 * c)) 0
      (R.zeros n) 0 (R.zeros (n + 1)) hn1 (by rw [hsW]; lia) (by rw [R.size_zeros]; lia)
      (by rw [R.size_zeros]; lia) hnorm
    rw [hN] at r₄ r₅
    rw [R.size_zeros] at r₃
    have hsS : LA.size (dcW t t₂ (shlIn (R.zeros (2 * n + 1)) o a m (2 * c)) 0 (R.zeros n) 0
        (R.zeros (n + 1)) n).2.1 = n := by rw [r₂.1, R.size_zeros]
    generalize dcW t t₂ (shlIn (R.zeros (2 * n + 1)) o a m (2 * c)) 0 (R.zeros n) 0
      (R.zeros (n + 1)) n = p at r₁ r₂ r₃ r₄ r₅ hsS ⊢
    obtain ⟨W₁, S₁, D₁⟩ := p
    dsimp only at r₁ r₂ r₃ r₄ r₅ hsS ⊢
    have hsW₁ : LA.size W₁ = 2 * n + 1 := r₁.1.trans hsW
    have hroot := sqrt_mul_four_pow X k
    have hren := rem_renorm X k (Nat.sqrt (X * 2 ^ (2 * k))) (Nat.sqrt_le _)
    have hSlt := valAt_lt S₁ 0 n
    have hrem := sqrt_rem_le (X * 2 ^ (2 * k))
    rw [r₄] at hSlt
    generalize Nat.sqrt (X * 2 ^ (2 * k)) = Sq at *
    split
    · -- `k = 0`: no renormalization.
      rename_i hk
      subst hk
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.div_one] at r₅ hroot
      subst hroot
      obtain ⟨p₁, p₂⟩ := Schoolbook.popTo_spec (n + 1) W₁
      dsimp only
      rw [(trimTo_spec 1 S₁).1, (trimTo_spec 1 _).1, hsS, r₄, p₁, hsW₁,
        Nat.min_eq_left (by lia), valAt_congr (n + 1) fun i _ hi => p₂ i (by lia), r₅]
      exact ⟨rfl, rfl⟩
    · rename_i hk
      have hkw : k < LA.w := by rcases ho with rfl | rfl <;> lia
      have hk2 : 2 ^ k ≤ 2 ^ LA.w := Nat.pow_le_pow_right (by lia) (by lia)
      have hk1 : 2 ^ (k + 1) ≤ 2 ^ LA.w := Nat.pow_le_pow_right (by lia) (by lia)
      have hk0 := Nat.two_pow_pos k
      -- `s₀ = S mod 2ᵏ`.
      have hs0 : LA.val (R.land (LA.get S₁ 0) (R.sub (R.shl R.one (R.ofUSize k.toUSize)) R.one)) =
          Sq % 2 ^ k := by
        have e₁ : LA.val (R.shl R.one (R.ofUSize k.toUSize) : L) = 2 ^ k := by
          rw [R.val_shl, R.val_one, val_ofUSize_w hkw, Nat.mod_eq_of_lt hkw, Nat.one_mul,
            Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by lia) hkw)]
        have e₂ : LA.val (R.sub (R.shl R.one (R.ofUSize k.toUSize)) R.one : L) = 2 ^ k - 1 := by
          rw [R.val_sub, e₁, R.val_one,
            show 2 ^ k + (2 ^ LA.w - 1) = (2 ^ k - 1) + 2 ^ LA.w * 1 by lia,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by lia)]
        rw [R.val_land, e₂, Nat.and_two_pow_sub_one_eq_mod, ← r₄,
          show n = (n - 1) + 1 by lia, valAt_succ,
          show 2 ^ LA.w = 2 ^ k * 2 ^ (LA.w - k) by rw [← Nat.pow_add]; congr 1; lia,
          Nat.mul_assoc, Nat.add_mul_mod_self_left]
      generalize R.land (LA.get S₁ 0) (R.sub (R.shl R.one (R.ofUSize k.toUSize)) R.one) = s₀
        at hs0 ⊢
      have hs0lt := Nat.mod_lt Sq hk0
      have hs0le := Nat.mod_le Sq (2 ^ k)
      generalize Sq % 2 ^ k = v₀ at *
      have h2s : LA.val (R.add s₀ s₀) = 2 * v₀ := by
        rw [R.val_add, hs0, Nat.mod_eq_of_lt (by rw [Nat.pow_succ] at hk1; lia)]; lia
      -- `R + 2 S s₀ - s₀²` in the `n + 2` limbs from `0`.
      obtain ⟨z₁, z₂⟩ := setW_spec W₁ (n + 1) R.zero (by lia)
      rw [valAt_one, R.val_zero] at z₂
      have hR₂ : valAt (setW W₁ (n + 1) R.zero) 0 (n + 2) = X * 2 ^ (2 * k) - Sq * Sq := by
        rw [show n + 2 = (n + 1) + 1 by lia, valAt_add, z₁.valAt_eq (.inl (by lia)), r₅,
          valAt_one, Nat.zero_add, z₂, Nat.mul_zero, Nat.add_zero]
      generalize X * 2 ^ (2 * k) - Sq * Sq = Rr at *
      have hbig : Rr + Sq * (2 * v₀) < 2 ^ (LA.w * (n + 2)) := by
        have h₁ : Rr + Sq * (2 * v₀) ≤ Sq * 2 ^ (k + 1) := by
          have := Nat.mul_le_mul_left Sq (show 2 + 2 * v₀ ≤ 2 ^ (k + 1) by rw [Nat.pow_succ]; lia)
          rw [Nat.mul_add] at this; lia
        have h₂ := Nat.mul_le_mul_left Sq hk1
        have h₃ : Sq * 2 ^ LA.w < 2 ^ (LA.w * n) * 2 ^ LA.w :=
          Nat.mul_lt_mul_of_pos_right hSlt (Nat.two_pow_pos _)
        have h₄ : 2 ^ (LA.w * n) * 2 ^ LA.w ≤ 2 ^ (LA.w * (n + 2)) := by
          rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by lia) (by rw [Nat.mul_add]; lia)
        lia
      obtain ⟨m₁, m₂⟩ := addMulIntoL_spec (setW W₁ (n + 1) R.zero) 0 (n + 2) S₁ 0 n (R.add s₀ s₀)
        (by rw [z₁.1]; lia) (by rw [hR₂, r₄, h2s]; exact hbig)
      rw [hR₂, r₄, h2s] at m₂
      generalize addMulIntoL (setW W₁ (n + 1) R.zero) 0 (n + 2) S₁ 0 n (R.add s₀ s₀) = W₃
        at m₁ m₂ ⊢
      obtain ⟨y₁, y₂⟩ := setW_spec D₁ 0 (R.mul s₀ s₀) (by lia)
      obtain ⟨y₃, y₄⟩ := setW_spec (setW D₁ 0 (R.mul s₀ s₀)) 1 (R.mulh s₀ s₀) (by rw [y₁.1]; lia)
      have hD₂ : valAt (setW (setW D₁ 0 (R.mul s₀ s₀)) 1 (R.mulh s₀ s₀)) 0 2 = v₀ * v₀ := by
        rw [valAt_succ, ← valAt_one, y₃.valAt_eq (.inl (by lia)), y₂, show 0 + 1 = 1 from rfl, y₄,
          R.val_mul, R.val_mulh, hs0]
        have := Nat.mod_add_div (v₀ * v₀) (2 ^ LA.w); lia
      have hsq0 : v₀ * v₀ ≤ Sq * (2 * v₀) :=
        Nat.mul_le_mul hs0le (by lia)
      obtain ⟨u₁, u₂⟩ := subIntoK_spec W₃ 0 (n + 2) (setW (setW D₁ 0 (R.mul s₀ s₀)) 1 (R.mulh s₀ s₀))
        0 2 (by rw [m₁.1, z₁.1]; lia) (by rw [hD₂, m₂]; lia)
      rw [hD₂, m₂] at u₂
      generalize subIntoK W₃ 0 (n + 2) (setW (setW D₁ 0 (R.mul s₀ s₀)) 1 (R.mulh s₀ s₀)) 0 2 = W₄
        at u₁ u₂ ⊢
      have hsW₄ : LA.size W₄ = 2 * n + 1 := by rw [u₁.1, m₁.1, z₁.1, hsW₁]
      rw [hroot] at hren
      -- The remainder `V / 4ᵏ`, by shifts.
      have hVlt : (Rr + Sq * (2 * v₀) - v₀ * v₀) / 2 ^ (2 * k) < 2 ^ (LA.w * (n + 1)) := by
        rw [hren]
        have h₁ := sqrt_rem_le X
        have h₂ : Nat.sqrt X < 2 ^ (LA.w * n) := by
          rw [← hroot]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hSlt
        have h₃ : 2 ^ (LA.w * n) * 2 ≤ 2 ^ (LA.w * (n + 1)) := by
          rw [show LA.w * (n + 1) = LA.w * n + LA.w by rw [Nat.mul_add, Nat.mul_one], Nat.pow_add]
          exact Nat.mul_le_mul_left _ (by lia)
        lia
      have hext : ∀ x : A, LA.size x = 2 * n + 1 →
          LA.size (R.extract x 1 (n + 2)) = n + 1 ∧
            valAt (R.extract x 1 (n + 2)) 0 (n + 1) = valAt x 0 (n + 2) / 2 ^ LA.w := by
        intro x hx
        have hs : LA.size (R.extract x 1 (n + 2)) = n + 1 := by
          rw [R.size_extract, hx, Nat.min_eq_left (by lia)]; lia
        refine ⟨hs, ?_⟩
        rw [valAt_shift (b := x) (lo' := 1) (n + 1) fun i hi => by
            rw [R.get_extract _ _ _ _ (by rw [hs]; lia)]; lia -filterFacts,
          show n + 2 = n + 1 + 1 by lia, valAt_succ x 0 (n + 1), Nat.zero_add,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt (by have := valAt_lt x 0 1; rwa [valAt_one, Nat.mul_one] at this),
          Nat.zero_add]
      have hRm : ∃ Rm, (if 2 * k < LA.w then Schoolbook.popTo (n + 1) (shrK W₄ 0 (n + 2) (2 * k))
          else if 2 * k = LA.w then R.extract W₄ 1 (n + 2)
          else shrK (R.extract W₄ 1 (n + 2)) 0 (n + 1) (2 * k - LA.w)) = Rm ∧
          valAt Rm 0 (LA.size Rm) = (Rr + Sq * (2 * v₀) - v₀ * v₀) / 2 ^ (2 * k) := by
        split
        · rename_i h2
          obtain ⟨q₁, q₂⟩ := shrK_spec W₄ 0 (n + 2) (2 * k) (by lia) (by lia) h2
          rw [u₂] at q₂
          obtain ⟨p₁, p₂⟩ := Schoolbook.popTo_spec (n + 1) (shrK W₄ 0 (n + 2) (2 * k))
          refine ⟨_, rfl, ?_⟩
          rw [p₁, q₁.1, hsW₄, Nat.min_eq_left (by lia), valAt_congr (n + 1) fun i _ hi => p₂ i (by lia),
            valAt_low_of_lt _ 0 (n + 1) 1 (by rw [q₂]; exact hVlt), q₂]
        · split
          · rename_i _ h2
            obtain ⟨e₁, e₂⟩ := hext W₄ hsW₄
            refine ⟨_, rfl, ?_⟩
            rw [e₁, e₂, u₂, ← h2]
          · rename_i h2 h3
            obtain ⟨e₁, e₂⟩ := hext W₄ hsW₄
            obtain ⟨q₁, q₂⟩ := shrK_spec (R.extract W₄ 1 (n + 2)) 0 (n + 1) (2 * k - LA.w)
              (by lia) (by lia) (by lia)
            refine ⟨_, rfl, ?_⟩
            rw [q₁.1, e₁, q₂, e₂, u₂, Nat.div_div_eq_div_mul, ← Nat.pow_add,
              show LA.w + (2 * k - LA.w) = 2 * k by lia]
      obtain ⟨Rm, hRm₁, hRm₂⟩ := hRm
      rw [hRm₁]
      obtain ⟨q₁, q₂⟩ := shrK_spec S₁ 0 n k (by lia) (by lia) hkw
      rw [(trimTo_spec 1 _).1, (trimTo_spec 1 _).1, q₁.1, hsS, q₂, r₄, hroot, hRm₂, hren]
      exact ⟨rfl, rfl⟩
  · -- The fallback.
    have hX := valAt_lt a 0 (LA.size a)
    have hr := Nat.sub_le (valAt a 0 (LA.size a))
      (Nat.sqrt (valAt a 0 (LA.size a)) * Nat.sqrt (valAt a 0 (LA.size a)))
    have hs := hsqX (valAt a 0 (LA.size a))
    simp only [size_writeNat, R.size_zeros]
    rw [valAt_writeNat _ _ _ _ (by rw [R.size_zeros]; lia),
      valAt_writeNat _ _ _ _ (by rw [R.size_zeros]; lia), Nat.mod_eq_of_lt (by lia),
      Nat.mod_eq_of_lt (by lia)]
    exact ⟨rfl, rfl⟩

/-! ## Up to four limbs -/

variable (A) in
/-- Limb `i` of `a`, or zero past its end, without reading past it. -/
@[inline, expose] public def getZ (a : A) (i : Nat) : L :=
  if i < LA.size a then LA.get a i else R.zero

omit F TB in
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

omit F TB in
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

omit F TB in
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

omit R F TB in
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

omit F TB in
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
`(⌊√X⌋, X - ⌊√X⌋²)` for the limbs `X` of `a`, like GMP's `mpn_sqrtrem`: in limbs (`sqrtRemSmall`)
up to four limbs, else by `sqrtRemDC`.
-/
@[expose] public def sqrtRemW (t t₂ : USize) (a : A) : A × A :=
  let m := LA.size a
  if 1 ≤ m ∧ m ≤ 4 ∧ !R.isZero (LA.get a (m - 1)) ∧ LA.w % 2 = 0 then sqrtRemSmall A a
  else sqrtRemDC A t t₂ a

public theorem sqrtRemW_spec (t t₂ : USize) (a : A) :
    valAt (sqrtRemW A t t₂ a).1 0 (LA.size (sqrtRemW A t t₂ a).1) =
        Nat.sqrt (valAt a 0 (LA.size a)) ∧
      valAt (sqrtRemW A t t₂ a).2 0 (LA.size (sqrtRemW A t t₂ a).2) =
        valAt a 0 (LA.size a) - Nat.sqrt (valAt a 0 (LA.size a)) * Nat.sqrt (valAt a 0 (LA.size a)) := by
  unfold sqrtRemW
  dsimp only
  split
  · rename_i h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    exact sqrtRemSmall_spec a h₁ h₂ (fun e => by rw [(R.isZero_iff _).2 e] at h₃; cases h₃) h₄
  · exact sqrtRemDC_spec t t₂ a

end MPN.SqrtW
