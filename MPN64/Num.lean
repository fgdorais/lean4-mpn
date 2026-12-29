/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN64.FFT.Mul
public import MPN64.Div.Basecase
public import MPN.Bitwise
public import MPN.Trim
public import MPN.Generic.OpsArray
public import MPN.WordOps

/-!
# Whole arrays as numbers

Each function of `MPN.Num` returns a new array whose value, `UInt64Array.toNat`, is the result of
an operation on the values of its arguments: `add`, `sub`, `mul`, `sqr`, `shl`, `shr`, `low`,
`lt` and `divModBase`, on top of the `mpn` functions. The arrays may have zero limbs on top.
Algorithms with few allocations per call, like the square root and the divide-and-conquer
division (`MPN.Div.DC`), are written with them and proved on `Nat`.
-/

open ScalarArray UInt64Array

namespace MPN.W64.Num

/-! ## Fresh arrays -/

private theorem zeros_spec (n : Nat) (h : n < USize.size) :
    (UInt64Array.replicate n 0).toUSlice.start.toNat = 0 ∧
      (UInt64Array.replicate n 0).toUSlice.size.toNat = n ∧
      (UInt64Array.replicate n 0).toUSlice.array = UInt64Array.replicate n 0 := by
  refine ⟨by simp, ?_, rfl⟩
  have := size_toUSlice (UInt64Array.replicate n 0) (by simp; exact h)
  simpa using this

private theorem toUSlice_spec (a : UInt64Array) (h : a.size < USize.size) :
    a.toUSlice.start.toNat = 0 ∧ a.toUSlice.size.toNat = a.size ∧
      a.toUSlice.toNat = a.toNat :=
  ⟨by simp, size_toUSlice a h, toUSlice_toNat a h⟩

/-! ## Addition and subtraction -/

/-- `a + b`, in `max a.size b.size + 1` limbs, by `main`'s `addN`. -/
public def add (a b : UInt64Array) : UInt64Array := WordArray.addN a 0 a.size b 0 b.size

public theorem size_add (a b : UInt64Array) : (add a b).size = max a.size b.size + 1 := by
  rw [add]; exact WordArray.size_addN a 0 a.size b 0 b.size

public theorem toNat_add (a b : UInt64Array) :
    (add a b).toNat = a.toNat + b.toNat := by
  rw [toNat_eq_valAt, size_add, toNat_eq_valAt, toNat_eq_valAt]
  exact WordArray.valAt_addN ..

/-- `a - b`, in `a.size` limbs, for `b ≤ a`, by `main`'s `subN`. -/
public def sub (a b : UInt64Array) : UInt64Array := WordArray.subN a 0 a.size b 0 b.size

public theorem size_sub (a b : UInt64Array) : (sub a b).size = a.size := by
  rw [sub]; exact WordArray.size_subN a 0 a.size b 0 b.size

public theorem toNat_sub (a b : UInt64Array) (hle : b.toNat ≤ a.toNat) :
    (sub a b).toNat = a.toNat - b.toNat := by
  rw [toNat_eq_valAt, toNat_eq_valAt] at hle
  rw [toNat_eq_valAt, size_sub, toNat_eq_valAt, toNat_eq_valAt]
  exact WordArray.valAt_subN _ _ _ _ _ _ hle

/-! ## Products -/

/--
The most limbs of a product that `mul` computes by `main`'s `WordArray.mulSchoolA`, a row per limb
of the shorter factor: up to here the rows cost less than the dispatch of `W64.mul` (slices,
windows, the thresholds of every method), and on x86 about as much per limb product as
`mulBasecase`.
-/
public def mulSchoolMax : Nat := 32

/-- The most limbs of a square that `sqr` computes by `WordArray.mulSchoolA`, below those of
`mul` since `W64.sqr` computes each cross product once. -/
public def sqrSchoolMax : Nat := 24

/-- `a b`, in `a.size + b.size` limbs: by rows on a few limbs, by `W64.mul` above. -/
public def mul (a b : UInt64Array) : UInt64Array :=
  if a.size + b.size ≤ mulSchoolMax then
    if b.size ≤ a.size then WordArray.mulSchoolA a b else WordArray.mulSchoolA b a
  else if a.size = 0 ∨ b.size = 0 then UInt64Array.replicate 0 0
  else MPN.W64.mul config (UInt64Array.replicate (a.size + b.size) 0).toUSlice a.toUSlice b.toUSlice

/-- `mulSchoolA` on a few limbs: its value, and its size. -/
private theorem mulSchool_spec (a b : UInt64Array) (h : a.size + b.size ≤ mulSchoolMax) :
    (WordArray.mulSchoolA a b).toNat = a.toNat * b.toNat ∧
      (WordArray.mulSchoolA a b).size = a.size + b.size := by
  have hf : WordArray.fitsU (a.size + b.size) = true :=
    WordArray.fitsU_of_lt (by simp only [mulSchoolMax] at h; lia)
  have e := WordArray.size_mulSchoolA a b hf
  refine ⟨?_, e⟩
  rw [toNat_eq_valAt, toNat_eq_valAt, toNat_eq_valAt]
  exact WordArray.mulSchoolA_spec a b

public theorem toNat_mul (a b : UInt64Array) (hU : a.size + b.size < USize.size) :
    (mul a b).toNat = a.toNat * b.toNat := by
  rw [mul]
  split
  · rename_i hs
    split
    · exact (mulSchool_spec a b hs).1
    · rw [(mulSchool_spec b a (by lia)).1, Nat.mul_comm]
  split
  · rename_i h
    have : a.toNat = 0 ∨ b.toNat = 0 := by
      rcases h with h | h
      · left; rw [toNat_eq_valAt, h, valAt_zero]
      · right; rw [toNat_eq_valAt, h, valAt_zero]
    rcases this with h | h <;> simp [h, toNat_eq_valAt]
  · rename_i h
    obtain ⟨z₁, z₂, -⟩ := zeros_spec (a.size + b.size) hU
    obtain ⟨a₁, a₂, a₃⟩ := toUSlice_spec a (by lia)
    obtain ⟨b₁, b₂, b₃⟩ := toUSlice_spec b (by lia)
    have hm := valAt_mul config (UInt64Array.replicate (a.size + b.size) 0).toUSlice a.toUSlice
      b.toUSlice (USize.lt_iff_toNat_lt.2 (by rw [a₂]; simp; lia))
      (USize.lt_iff_toNat_lt.2 (by rw [b₂]; simp; lia)) (by rw [a₂, b₂, z₂]; exact Nat.le_refl _)
    rw [z₁, a₂, b₂, a₃, b₃] at hm
    rw [toNat_eq_valAt]
    simpa using hm

public theorem size_mul_le (a b : UInt64Array) : (mul a b).size ≤ a.size + b.size := by
  rw [mul]
  split
  · rename_i hs
    split
    · exact Nat.le_of_eq (mulSchool_spec a b hs).2
    · rw [(mulSchool_spec b a (by lia)).2]; lia
  split <;> simp

/-! ## Over the memory of a dead array

`add`, `sub` and `mul` with their result in `zerosIn64 d`, the memory of `d` when it is not shared
and has room (`MPN.WordArray.zerosIn`): the same arrays. `mul` reuses it on a few limbs only.
-/

/-- `add a b`, in the memory of `d`. -/
public def addIn (d a b : UInt64Array) : UInt64Array := WordArray.addFullIn d a b

public theorem addIn_eq (d a b : UInt64Array) : addIn d a b = add a b :=
  WordArray.addFullIn_eq ..

/-- `sub a b`, in the memory of `d`. -/
public def subIn (d a b : UInt64Array) : UInt64Array := WordArray.subFullIn d a b

public theorem subIn_eq (d a b : UInt64Array) : subIn d a b = sub a b :=
  WordArray.subFullIn_eq ..

/-- `a - w` in `a.size` limbs, for `w ≤ a`, in the memory of `d`. -/
public def subWIn (d a : UInt64Array) (w : UInt64) : UInt64Array :=
  WordArray.subWordIn (WordArray.zerosIn d a.size) a w

public theorem toNat_subWIn (d a : UInt64Array) (w : UInt64) (hw : w.toNat ≤ a.toNat) :
    (subWIn d a w).toNat = a.toNat - w.toNat := by
  rw [toNat_eq_valAt] at hw
  have hs : (WordArray.zerosIn d a.size).size = a.size := by
    rw [WordArray.zerosIn_eq]; exact WordArray.size_zeros (A := UInt64Array) _
  obtain ⟨s₁, s₂⟩ := WordArray.subWordIn_spec (WordArray.zerosIn d a.size) a w
    (Nat.le_of_eq hs.symm) hw
  have s₃ : (subWIn d a w).size = a.size := s₁.trans hs
  rw [toNat_eq_valAt, toNat_eq_valAt, s₃]
  exact s₂

/-- `mul a b`, in the memory of `d` by rows on a few limbs. -/
public def mulIn (d a b : UInt64Array) : UInt64Array :=
  if a.size + b.size ≤ mulSchoolMax then
    if b.size ≤ a.size then WordArray.mulSchoolAIn d a b else WordArray.mulSchoolAIn d b a
  else mul a b

public theorem mulIn_eq (d a b : UInt64Array) : mulIn d a b = mul a b := by
  unfold mulIn mul
  split <;> simp only [WordArray.mulSchoolAIn_eq, *]

/-! ## Products modulo `β^N - 1` -/

/--
`a b` modulo `2^(64 N) - 1` for `N = m 2ᵏ`, up to a multiple: by `fftMulModAt` with `2ᵏ` pieces of
`m` limbs, or by `mul` when the parameters do not suit the sizes.
-/
public def mulModB (a b : UInt64Array) (k m : Nat) : UInt64Array :=
  let n := FFT.fftModN k m
  let r := UInt64Array.replicate (m * 2 ^ k + n + 1) 0
  if FFT.FFTOps.FFTModCheck r 0 (m * 2 ^ k + n + 1) a 0 a.size b 0 b.size k m n then
    FFT.FFTOps.fftMulModAt (Dispatch.mulP config.toom) r 0 a 0 a.size b 0 b.size k m n
  else mul a b

public theorem toNat_mulModB (a b : UInt64Array) (k m : Nat)
    (hU : a.size + b.size < USize.size) :
    (mulModB a b k m).toNat % (2 ^ (64 * (m * 2 ^ k)) - 1) =
      a.toNat * b.toNat % (2 ^ (64 * (m * 2 ^ k)) - 1) := by
  unfold mulModB
  dsimp only
  split
  · rename_i h
    obtain ⟨s₁, -, e⟩ := FFT.FFTOps.fftMulModAt_spec (Dispatch.mulP config.toom) _ _ _ _ _ _ _ _ k
      m _
      (FFT.FFTOps.FFTModCheck.params h) (Dispatch.isMulP config.toom _)
    rw [toNat_eq_valAt, toNat_eq_valAt a, toNat_eq_valAt b]
    change UInt64Array.size _ = UInt64Array.size _ at s₁
    rw [s₁, size_replicate]
    exact e
  · rw [toNat_mul _ _ hU]

/-- `a²`, in `2 a.size` limbs: by rows on a few limbs, by `W64.sqr` above. -/
public def sqr (a : UInt64Array) : UInt64Array :=
  if a.size + a.size ≤ sqrSchoolMax then WordArray.mulSchoolA a a
  else if a.size = 0 then UInt64Array.replicate 0 0
  else MPN.W64.sqr config (UInt64Array.replicate (2 * a.size) 0).toUSlice a.toUSlice

public theorem toNat_sqr (a : UInt64Array) (hU : 2 * a.size < USize.size) :
    (sqr a).toNat = a.toNat * a.toNat := by
  rw [sqr]
  split
  · exact (mulSchool_spec a a (by simp only [sqrSchoolMax, mulSchoolMax] at *; lia)).1
  split
  · rename_i h
    have : a.toNat = 0 := by rw [toNat_eq_valAt, h, valAt_zero]
    simp [this, toNat_eq_valAt]
  · rename_i h
    obtain ⟨z₁, z₂, -⟩ := zeros_spec (2 * a.size) hU
    obtain ⟨a₁, a₂, a₃⟩ := toUSlice_spec a (by lia)
    have hm := valAt_sqr config (UInt64Array.replicate (2 * a.size) 0).toUSlice a.toUSlice
      (USize.lt_iff_toNat_lt.2 (by rw [a₂]; simp; lia)) (by rw [a₂, z₂]; exact Nat.le_refl _)
    rw [z₁, a₂, a₃] at hm
    rw [toNat_eq_valAt]
    simpa using hm

public theorem size_sqr_le (a : UInt64Array) : (sqr a).size ≤ 2 * a.size := by
  rw [sqr]
  split
  · rw [(mulSchool_spec a a (by simp only [sqrSchoolMax, mulSchoolMax] at *; lia)).2]; lia
  split <;> simp

/-! ## Shifts -/

/-- `a 2ᵏ`, in `k / 64 + a.size + 1` limbs, by `main`'s `WordArray.shlBits`. -/
public def shl (a : UInt64Array) (k : Nat) : UInt64Array := WordArray.shlBits a 0 a.size k

public theorem size_shl (a : UInt64Array) (k : Nat) : (shl a k).size = k / 64 + a.size + 1 :=
  WordArray.size_shlBits a 0 a.size k

public theorem toNat_shl (a : UInt64Array) (k : Nat) (_hU : k / 64 + a.size + 1 < USize.size) :
    (shl a k).toNat = a.toNat * 2 ^ k := by
  rw [toNat_eq_valAt, toNat_eq_valAt, size_shl]
  exact WordArray.valAt_shlBits a 0 a.size k

/-- `a / 2ᵏ`, in `a.size - k / 64` limbs, by `main`'s `WordArray.shrBits`. -/
public def shr (a : UInt64Array) (k : Nat) : UInt64Array := WordArray.shrBits a 0 a.size k

public theorem size_shr (a : UInt64Array) (k : Nat) : (shr a k).size = a.size - k / 64 :=
  WordArray.size_shrBits a 0 a.size k

public theorem toNat_shr (a : UInt64Array) (k : Nat) (_hU : a.size < USize.size) :
    (shr a k).toNat = a.toNat / 2 ^ k := by
  rw [toNat_eq_valAt, toNat_eq_valAt, size_shr]
  exact WordArray.valAt_shrBits a 0 a.size k

/-! ## Comparison -/

/-- Limb `i` of `a`, or `0` past its end. -/
@[inline] public def limbAt (a : UInt64Array) (i : Nat) : UInt64 :=
  if h : i < a.size then a[i] else 0

public theorem limbAt_eq (a : UInt64Array) (i : Nat) : limbAt a i = a[i]! := by
  unfold limbAt
  split
  · rw [getElem!_eq_getElem]
  · rename_i h; rw [getElem!_neg a i h]; rfl

public theorem valAt_ge (a : UInt64Array) (m : Nat) (h : a.size ≤ m) :
    a.valAt 0 m = a.toNat := by
  rw [toNat_eq_valAt]
  exact WordArray.valAt_of_size_le a h

/--
Whether `a < b`, comparing limbs from the top down: `main`'s `WordArray.ltA`, by `WordArray.ltW`
with `uget` below `2³¹` limbs.
-/
public def lt (a b : UInt64Array) : Bool := WordArray.ltA a b

public theorem lt_iff (a b : UInt64Array) :
    lt a b = true ↔ a.toNat < b.toNat := by
  rw [lt, WordArray.ltA_iff, toNat_eq_valAt, toNat_eq_valAt]; rfl

/-! ## Division -/

/--
`(a / b, a % b)`, for `0 < b`, by `divRem` on the limbs of `b` up to its top nonzero limb, which
`log2` finds.
-/
public def divModBase (a b : UInt64Array) : UInt64Array × UInt64Array :=
  let nb := MPN.W64.log2 b.toUSlice / 64 + 1
  if a.size < nb then (UInt64Array.replicate 0 0, a)
  else divRem a.toUSlice (b.toUSlice.slice 0 nb.toUSize)

/-- `divModBase` divides, in at most `a.size + 1` and `max a.size b.size` limbs. -/
public theorem divModBase_spec (a b : UInt64Array) (hb : 0 < b.toNat)
    (hU : a.size + b.size + 1 < USize.size) :
    (divModBase a b).1.toNat = a.toNat / b.toNat ∧
      (divModBase a b).2.toNat = a.toNat % b.toNat ∧
      (divModBase a b).1.size ≤ a.size + 1 ∧ (divModBase a b).2.size ≤ max a.size b.size := by
  obtain ⟨b₁, b₂, b₃⟩ := toUSlice_spec b (by lia)
  obtain ⟨a₁, a₂, a₃⟩ := toUSlice_spec a (by lia)
  have hL : MPN.W64.log2 b.toUSlice = _root_.Nat.log2 b.toNat := by rw [log2_eq, b₃]
  generalize hl : _root_.Nat.log2 b.toNat = L at hL
  have hb₀ : b.toNat ≠ 0 := by lia
  have hlo : 2 ^ L ≤ b.toNat := by rw [← hl]; exact Nat.log2_self_le hb₀
  have hhi : b.toNat < 2 ^ (L + 1) := by rw [← hl]; exact Nat.lt_log2_self
  have hB : b.toNat < 2 ^ (64 * b.size) := by rw [toNat_eq_valAt]; exact valAt_lt ..
  have hA : a.toNat < 2 ^ (64 * a.size) := by rw [toNat_eq_valAt]; exact valAt_lt ..
  have hlow : 2 ^ (64 * (L / 64)) ≤ b.toNat :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by lia)) hlo
  have hup : b.toNat < 2 ^ (64 * (L / 64 + 1)) :=
    Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) (by lia))
  have hnb : L / 64 + 1 ≤ b.size := by
    refine Nat.le_of_not_lt fun h => ?_
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 64 * b.size ≤ 64 * (L / 64) by lia)
    lia
  unfold divModBase
  dsimp only
  rw [hL]
  split
  · rename_i h
    have hlt : a.toNat < b.toNat :=
      Nat.lt_of_lt_of_le hA (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by lia)) hlow)
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, toNat_eq_valAt]
    simp; lia
  · rename_i h
    -- The divisor without its zero limbs on top.
    have hq : (L / 64 + 1).toUSize.toNat = L / 64 + 1 := USize.toNat_ofNat_of_lt' (by lia)
    have hs : (b.toUSlice.slice 0 (L / 64 + 1).toUSize).size.toNat = L / 64 + 1 := by
      rw [USlice.size_slice _ (by simp) (by rw [hq, b₂]; exact hnb), hq]; rfl
    have hst : (b.toUSlice.slice 0 (L / 64 + 1).toUSize).start.toNat = 0 := by
      rw [USlice.start_slice _ (by simp) (by rw [hq, b₂]; exact hnb), b₁]; rfl
    have hv : (b.toUSlice.slice 0 (L / 64 + 1).toUSize).toNat = b.toNat := by
      rw [USlice.toNat_slice _ (by simp) (by rw [hq, b₂]; exact hnb), b₁, hq]
      simp only [USize.toNat_zero, Nat.add_zero, Nat.sub_zero, array_toUSlice]
      rw [valAt_mod _ _ hnb, ← toNat_eq_valAt, Nat.mod_eq_of_lt hup]
    have ht : (b.toUSlice.slice 0 (L / 64 + 1).toUSize).array[
        (b.toUSlice.slice 0 (L / 64 + 1).toUSize).start.toNat +
          (b.toUSlice.slice 0 (L / 64 + 1).toUSize).size.toNat - 1]! ≠ 0 := by
      rw [hst, hs, USlice.array_slice, array_toUSlice, Nat.zero_add, Nat.add_sub_cancel]
      intro h0
      have e := UInt64Array.valAt_add b 0 (L / 64) 1
      rw [valAt_one, Nat.zero_add, h0, valAt_mod _ _ hnb, ← toNat_eq_valAt,
        Nat.mod_eq_of_lt hup] at e
      have := valAt_lt b 0 (L / 64)
      simp at e
      lia
    have hpos : 0 < (b.toUSlice.slice 0 (L / 64 + 1).toUSize).size.toNat := by rw [hs]; lia
    have hab : (b.toUSlice.slice 0 (L / 64 + 1).toUSize).size ≤ a.toUSlice.size :=
      USize.le_iff_toNat_le.2 (by rw [hs, a₂]; lia)
    have hU' : a.toUSlice.size.toNat + 1 < USize.size := by rw [a₂]; lia
    obtain ⟨e₁, e₂, e₃, e₄⟩ := divRem_spec _ _ hpos hab ht hU'
    rw [a₂, hs] at e₁
    rw [hs] at e₃
    rw [a₃, hv] at e₂ e₄
    exact ⟨e₂, e₄, by rw [e₁]; lia, by rw [e₃]; lia⟩

public theorem size_divModBase (a b : UInt64Array) (hb : 0 < b.toNat)
    (hU : a.size + b.size + 1 < USize.size) :
    (divModBase a b).1.size ≤ a.size + 1 ∧ (divModBase a b).2.size ≤ max a.size b.size :=
  ⟨(divModBase_spec a b hb hU).2.2.1, (divModBase_spec a b hb hU).2.2.2⟩

public theorem toNat_divModBase (a b : UInt64Array) (hb : 0 < b.toNat)
    (hU : a.size + b.size + 1 < USize.size) :
    (divModBase a b).1.toNat = a.toNat / b.toNat ∧
      (divModBase a b).2.toNat = a.toNat % b.toNat :=
  ⟨(divModBase_spec a b hb hU).1, (divModBase_spec a b hb hU).2.1⟩

/-! ## Truncation -/

/-- `a % β^k`, in `min k a.size` limbs: `main`'s `WordArray.loA`. -/
public def low (a : UInt64Array) (k : Nat) : UInt64Array := WordArray.loA k a

public theorem size_low (a : UInt64Array) (k : Nat) (_hU : a.size < USize.size) :
    (low a k).size = min k a.size := by
  show LimbArray.size (WordArray.loA k a) = _
  rw [WordArray.loA, WordArray.size_extract]
  show min (min k a.size) a.size - 0 = _
  lia

public theorem toNat_low (a : UInt64Array) (k : Nat) (_hU : a.size < USize.size) :
    (low a k).toNat = a.toNat % 2 ^ (64 * k) := by
  rw [toNat_eq_valAt, toNat_eq_valAt]
  exact WordArray.vA_loA k a

end MPN.W64.Num
