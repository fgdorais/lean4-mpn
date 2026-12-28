/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Natural
public import MPN.NatGcd
public import MPN64.Gcd
public import MPN64.GcdExt
public import MPN64.Decimal
public import MPN64.Sqrt
public import MPN.Bridge
public import MPN.Redc
public import MPN64.Div.DC
public import MPN.WordOps
public import MPN.SqrtIn
import Std.Data.String.ToNat

/-!
# Natural numbers

`MPN.Nat` is `main`'s `GNat` on arrays of 64-bit limbs: a natural number as a machine word below
`2⁶⁴` and as trimmed limbs above, with every operation proved correct against `Nat`. The instance
`natLimbs64` of `NatLimbs` gives it the operations of `MPN.Num`, whose results it trims (`norm`),
and limb-wise bitwise operations (`main`'s `WordArray.landA`, `lorA`, `xorA`). Since `MPN.Num`
leaves at least one limb, the trimmed form here is one limb or a nonzero top limb (`isTrim`). The
operations guard the bounds that the specifications of `MPN.Num` need, and otherwise compute on
`Nat`, which never happens.

The square root above `2⁶⁴` is Zimmermann's recursion over the bridge `bridge64` to `ops64`
(`Bridge.sqrtZ`), and `sqrtRem` is it on arrays. The greatest common divisor is `main`'s `GNat.gcd`
on the instance `gcdLimbs64` of `GcdLimbs`, with Lehmer's step and half-gcd over the bridge
(`Bridge.lehmer`, `Bridge.hgcd`); `MPN.gcdWith` and `Num.gcd` are it on arrays.
-/

open ScalarArray UInt64Array

namespace MPN.W64

namespace Limbs64

/-! ## Trimmed limbs -/

/-- The limb `0`, as one limb. -/
public def zero : UInt64Array := UInt64Array.replicate 1 0

/-- `x` trimmed, with one limb at least: `trimA`, or `[0]` for the empty array. -/
@[inline] public def norm (x : UInt64Array) : UInt64Array :=
  if x.size = 0 then zero else trimA x

/-- Whether `x` is trimmed: one limb, or a nonzero top limb. -/
public def isTrim (x : UInt64Array) : Bool :=
  x.size == 1 || (decide (1 < x.size) && x[x.size - 1]! != 0)

public theorem toNat_norm (x : UInt64Array) : (norm x).toNat = x.toNat := by
  unfold norm
  split
  · rename_i h
    rw [toNat_eq_valAt, toNat_eq_valAt, h]
    simp [zero, valAt_succ]
  · exact toNat_trimA x

private theorem isTrim_trimA (x : UInt64Array) (h : 1 ≤ x.size) : isTrim (trimA x) = true := by
  simp only [isTrim, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq]
  exact trimA_top x h

public theorem isTrim_norm (x : UInt64Array) : isTrim (norm x) = true := by
  unfold norm
  split
  · simp [isTrim, zero]
  · exact isTrim_trimA x (by lia)

/-- A trimmed array of more than one limb is at least `2^(64 (n - 1))`. -/
public theorem pow_le_of_isTrim {x : UInt64Array} (h : isTrim x = true) (hs : 2 ≤ x.size) :
    2 ^ (64 * (x.size - 1)) ≤ x.toNat := by
  simp only [isTrim, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h
  have ht : x[x.size - 1]! ≠ 0 := by
    rcases h with h | h
    · lia
    · exact h.2
  have ht' : 1 ≤ x[x.size - 1]!.toNat :=
    Nat.pos_of_ne_zero fun e => ht (UInt64.toNat_inj.1 (by rw [e]; rfl))
  rw [toNat_eq_valAt, show x.size = (x.size - 1) + 1 by lia, UInt64Array.valAt_add, valAt_one,
    Nat.zero_add, show x.size - 1 + 1 - 1 = x.size - 1 by lia]
  have := Nat.mul_le_mul_left (2 ^ (64 * (x.size - 1))) ht'
  lia

/-- A trimmed array is below `2⁶⁴` exactly when it has one limb. -/
public theorem size_one_iff {x : UInt64Array} (h : isTrim x = true) :
    x.size = 1 ↔ x.toNat < 2 ^ 64 := by
  have hs : 1 ≤ x.size := by
    simp only [isTrim, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    lia
  constructor
  · intro e
    have := valAt_lt x 0 x.size
    rw [e] at this
    rw [toNat_eq_valAt, e]
    simpa using this
  · intro hv
    refine Nat.le_antisymm (Nat.le_of_not_lt fun h₂ => ?_) hs
    have := pow_le_of_isTrim h (by lia)
    have : 2 ^ 64 ≤ 2 ^ (64 * (x.size - 1)) := Nat.pow_le_pow_right (by decide) (by lia)
    lia

/-- Two trimmed arrays of the same value are the same. -/
public theorem eq_of_toNat {a b : UInt64Array} (ha : isTrim a = true) (hb : isTrim b = true)
    (h : a.toNat = b.toNat) : a = b := by
  have hsa : 1 ≤ a.size := by
    simp only [isTrim, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at ha
    lia
  have hsb : 1 ≤ b.size := by
    simp only [isTrim, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hb
    lia
  -- The sizes: one limb, or the number of limbs of the value.
  have hs : a.size = b.size := by
    by_cases h1 : a.toNat < 2 ^ 64
    · rw [(size_one_iff ha).2 h1, (size_one_iff hb).2 (by rw [← h]; exact h1)]
    · have ha2 : 2 ≤ a.size := by
        have : a.size ≠ 1 := fun e => h1 ((size_one_iff ha).1 e)
        lia
      have hb2 : 2 ≤ b.size := by
        have : b.size ≠ 1 := fun e => h1 (h ▸ (size_one_iff hb).1 e)
        lia
      have la := pow_le_of_isTrim ha ha2
      have lb := pow_le_of_isTrim hb hb2
      have ua : a.toNat < 2 ^ (64 * a.size) := by rw [toNat_eq_valAt]; exact valAt_lt ..
      have ub : b.toNat < 2 ^ (64 * b.size) := by rw [toNat_eq_valAt]; exact valAt_lt ..
      have e₁ : 64 * (a.size - 1) < 64 * b.size :=
        (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by lia)
      have e₂ : 64 * (b.size - 1) < 64 * a.size :=
        (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by lia)
      lia
  -- The limbs, as the digits of the value.
  have hl : ∀ i, i < a.size → a[i]! = b[i]! := by
    intro i hi
    have e₁ := LimbArray.val_get_eq a hi
    have e₂ := LimbArray.val_get_eq b (show i < b.size by lia)
    change (a[i]!).toNat = UInt64Array.valAt a 0 a.size / _ % _ at e₁
    change (b[i]!).toNat = UInt64Array.valAt b 0 b.size / _ % _ at e₂
    rw [← toNat_eq_valAt] at e₁ e₂
    exact UInt64.toNat_inj.1 (by rw [e₁, e₂, h])
  apply UInt64Array.ext
  apply Array.ext (by simpa using hs)
  intro i h₁ h₂
  have := hl i (by simpa using h₁)
  rw [getElem!_eq_getElem!_toArray, getElem!_eq_getElem!_toArray, getElem!_pos a.toArray i h₁,
    getElem!_pos b.toArray i h₂] at this
  exact this

/-! ## Bitwise operations -/

/-- `a &&& b`, trimmed, by `main`'s `WordArray.landA`. -/
public def land (a b : UInt64Array) : UInt64Array := WordArray.landA 1 a b

/-- `a ||| b`, trimmed, by `main`'s `WordArray.lorA`. -/
public def lor (a b : UInt64Array) : UInt64Array := WordArray.lorA 1 a b

/-- `a ^^^ b`, trimmed, by `main`'s `WordArray.xorA`. -/
public def xor (a b : UInt64Array) : UInt64Array := WordArray.xorA 1 a b

/-- `main`'s `WordArray.isTrimmedTo 1` on at least one limb is `isTrim`. -/
private theorem isTrim_of {x : UInt64Array} (h : WordArray.isTrimmedTo 1 x = true)
    (h₁ : min 1 1 ≤ LimbArray.size x) : isTrim x = true := by
  rw [WordArray.isTrimmedTo_iff] at h
  replace h₁ : 1 ≤ x.size := h₁
  simp only [isTrim, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq]
  rcases h with h | h
  · exact .inl (by show x.size = 1; have : x.size ≤ 1 := h; lia)
  · by_cases h1 : x.size = 1
    · exact .inl h1
    · exact .inr ⟨by lia, fun e => h (by show x[x.size - 1]!.toNat = 0; rw [e]; rfl)⟩

public theorem isTrim_land (a b : UInt64Array) : isTrim (land a b) = true :=
  isTrim_of (WordArray.isTrimmedTo_landA ..) (WordArray.size_landA_ge ..)
public theorem isTrim_lor (a b : UInt64Array) : isTrim (lor a b) = true :=
  isTrim_of (WordArray.isTrimmedTo_bitA ..) (WordArray.size_bitA_ge ..)
public theorem isTrim_xor (a b : UInt64Array) : isTrim (xor a b) = true :=
  isTrim_of (WordArray.isTrimmedTo_bitA ..) (WordArray.size_bitA_ge ..)

public theorem toNat_land (a b : UInt64Array) : (land a b).toNat = a.toNat &&& b.toNat := by
  rw [land, toNat_eq_valAt, toNat_eq_valAt, toNat_eq_valAt]
  exact WordArray.valAt_landA 1 a b

public theorem toNat_lor (a b : UInt64Array) : (lor a b).toNat = a.toNat ||| b.toNat := by
  rw [lor, toNat_eq_valAt, toNat_eq_valAt, toNat_eq_valAt]
  exact WordArray.valAt_lorA 1 a b

public theorem toNat_xor (a b : UInt64Array) : (xor a b).toNat = a.toNat ^^^ b.toNat := by
  rw [xor, toNat_eq_valAt, toNat_eq_valAt, toNat_eq_valAt]
  exact WordArray.valAt_xorA 1 a b

/-! ## Words and guarded operations

The operations of `MPN.Num` with their results trimmed, where the bounds of their specifications
hold, and on `Nat` otherwise, which never happens.
-/

/-- The limb `0` of an array. -/
@[inline] public def toWord (x : UInt64Array) : UInt64 := x[0]!

public theorem toNat_toWord (x : UInt64Array) (h : isTrim x = true) (hv : x.toNat < 2 ^ 64) :
    (toWord x).toNat = x.toNat := by
  rw [toNat_eq_valAt, (size_one_iff h).2 hv, valAt_one]
  rfl

/-- `a + b`. -/
public def add (a b : UInt64Array) : UInt64Array :=
  if fits (a.size + b.size + 1) then norm (Num.add a b) else norm (ofNat (a.toNat + b.toNat))

public theorem toNat_add (a b : UInt64Array) : (add a b).toNat = a.toNat + b.toNat := by
  unfold add
  split
  · rename_i h; rw [toNat_norm, Num.toNat_add _ _ (lt_of_fits h)]
  · rw [toNat_norm, toNat_ofNat]

/-- `a - b`, for `b ≤ a`. -/
public def sub (a b : UInt64Array) : UInt64Array :=
  if fits (a.size + b.size + 1) then norm (Num.sub a b) else norm (ofNat (a.toNat - b.toNat))

public theorem toNat_sub (a b : UInt64Array) (hle : b.toNat ≤ a.toNat) :
    (sub a b).toNat = a.toNat - b.toNat := by
  unfold sub
  split
  · rename_i h
    have := lt_of_fits h
    rw [toNat_norm, Num.toNat_sub _ _ hle (by lia) (by lia)]
  · rw [toNat_norm, toNat_ofNat]

/-- Whether `a < b`. -/
public def lt (a b : UInt64Array) : Bool :=
  if fits (a.size + b.size + 1) then Num.lt a b else decide (a.toNat < b.toNat)

public theorem lt_iff (a b : UInt64Array) : lt a b = true ↔ a.toNat < b.toNat := by
  unfold lt
  split
  · rename_i h; exact Num.lt_iff a b (by have := lt_of_fits h; lia)
  · exact decide_eq_true_iff

/-- `a b`. -/
public def mul (a b : UInt64Array) : UInt64Array :=
  if fits (a.size + b.size + 1) then norm (Num.mul a b) else norm (ofNat (a.toNat * b.toNat))

public theorem toNat_mul (a b : UInt64Array) : (mul a b).toNat = a.toNat * b.toNat := by
  unfold mul
  split
  · rename_i h; rw [toNat_norm, Num.toNat_mul _ _ (by have := lt_of_fits h; lia)]
  · rw [toNat_norm, toNat_ofNat]

/-- `add a b`, in the memory of `d` when it is not shared and has room. -/
public def addIn (d a b : UInt64Array) : UInt64Array :=
  if fits (a.size + b.size + 1) then norm (Num.addIn d a b) else norm (ofNat (a.toNat + b.toNat))

public theorem addIn_eq (d a b : UInt64Array) : addIn d a b = add a b := by
  simp only [addIn, add, Num.addIn_eq]

/-- `sub a b`, in the memory of `d` when it is not shared and has room. -/
public def subIn (d a b : UInt64Array) : UInt64Array :=
  if fits (a.size + b.size + 1) then norm (Num.subIn d a b) else norm (ofNat (a.toNat - b.toNat))

public theorem subIn_eq (d a b : UInt64Array) : subIn d a b = sub a b := by
  simp only [subIn, sub, Num.subIn_eq]

/-- `mul a b`, in the memory of `d` on a few limbs when it is not shared and has room. -/
public def mulIn (d a b : UInt64Array) : UInt64Array :=
  if fits (a.size + b.size + 1) then norm (Num.mulIn d a b) else norm (ofNat (a.toNat * b.toNat))

public theorem mulIn_eq (d a b : UInt64Array) : mulIn d a b = mul a b := by
  simp only [mulIn, mul, Num.mulIn_eq]

/-- `a²`. -/
public def sqr (a : UInt64Array) : UInt64Array :=
  if fits (2 * a.size + 1) then norm (Num.sqr a) else norm (ofNat (a.toNat * a.toNat))

public theorem toNat_sqr (a : UInt64Array) : (sqr a).toNat = a.toNat * a.toNat := by
  unfold sqr
  split
  · rename_i h; rw [toNat_norm, Num.toNat_sqr _ (by have := lt_of_fits h; lia)]
  · rw [toNat_norm, toNat_ofNat]

/-- `1`, as one limb. -/
private def one : UInt64Array := UInt64Array.replicate 1 1

private theorem toNat_one : one.toNat = 1 := by simp [one, toNat_eq_valAt]

/-- `a / b`, and `0` for `b = 0`: for a trimmed divisor of two limbs or more, without finding its
top limb (`Num.divT`). -/
public def div (a b : UInt64Array) : UInt64Array :=
  if 2 ≤ b.size ∧ b[b.size - 1]! ≠ 0 then norm (Num.divT a b)
  else if fits (a.size + b.size + 2) then
    if Num.lt b one then zero else norm (Num.div a b)
  else norm (ofNat (a.toNat / b.toNat))

public theorem toNat_div (a b : UInt64Array) : (div a b).toNat = a.toNat / b.toNat := by
  unfold div
  split
  · rename_i h
    rw [toNat_norm, Num.toNat_divT a b h.1 h.2]
  split
  · rename_i h
    have hU := lt_of_fits h
    split
    · rename_i h0
      rw [Num.lt_iff _ _ (by simp only [one, UInt64Array.size_replicate]; lia), toNat_one] at h0
      rw [show b.toNat = 0 by lia, Nat.div_zero]
      simp [zero, toNat_eq_valAt]
    · rename_i h0
      rw [Num.lt_iff _ _ (by simp only [one, UInt64Array.size_replicate]; lia), toNat_one] at h0
      rw [toNat_norm, Num.toNat_div _ _ (by lia) (by lia)]
  · rw [toNat_norm, toNat_ofNat]

/-- `a % b`, and `a` for `b = 0`: for a trimmed divisor of two limbs or more, without finding its
top limb (`Num.modT`). -/
public def mod (a b : UInt64Array) : UInt64Array :=
  if 2 ≤ b.size ∧ b[b.size - 1]! ≠ 0 then norm (Num.modT a b)
  else if fits (a.size + b.size + 2) then
    if Num.lt b one then norm a else norm (Num.mod a b)
  else norm (ofNat (a.toNat % b.toNat))

public theorem toNat_mod (a b : UInt64Array) : (mod a b).toNat = a.toNat % b.toNat := by
  unfold mod
  split
  · rename_i h
    rw [toNat_norm, Num.toNat_modT a b h.1 h.2]
  split
  · rename_i h
    have hU := lt_of_fits h
    split
    · rename_i h0
      rw [Num.lt_iff _ _ (by simp only [one, UInt64Array.size_replicate]; lia), toNat_one] at h0
      rw [show b.toNat = 0 by lia, Nat.mod_zero, toNat_norm]
    · rename_i h0
      rw [Num.lt_iff _ _ (by simp only [one, UInt64Array.size_replicate]; lia), toNat_one] at h0
      rw [toNat_norm, Num.toNat_mod _ _ (by lia) (by lia)]
  · rw [toNat_norm, toNat_ofNat]


/-- `div` and `mod` together: by one division (`Num.divModT`) for a trimmed divisor of two limbs or
more. -/
public def divMod (a b : UInt64Array) : UInt64Array × UInt64Array :=
  if 2 ≤ b.size ∧ b[b.size - 1]! ≠ 0 then
    let p := Num.divModT a b
    (norm p.1, norm p.2)
  else (norm (div a b), norm (mod a b))

public theorem toNat_divMod (a b : UInt64Array) :
    (divMod a b).1.toNat = a.toNat / b.toNat ∧ (divMod a b).2.toNat = a.toNat % b.toNat := by
  unfold divMod
  split
  · rename_i h
    have := Num.toNat_divModT a b h.1 h.2
    exact ⟨by rw [toNat_norm, this.1], by rw [toNat_norm, this.2]⟩
  · exact ⟨by rw [toNat_norm, toNat_div], by rw [toNat_norm, toNat_mod]⟩

public theorem isTrim_divMod (a b : UInt64Array) :
    isTrim (divMod a b).1 = true ∧ isTrim (divMod a b).2 = true := by
  unfold divMod
  split <;> exact ⟨isTrim_norm _, isTrim_norm _⟩

/-- `a 2ⁿ`. -/
public def shl (a : UInt64Array) (n : Nat) : UInt64Array :=
  if fits (n / 64 + a.size + 1) then norm (Num.shl a n) else norm (ofNat (a.toNat * 2 ^ n))

public theorem toNat_shl (a : UInt64Array) (n : Nat) : (shl a n).toNat = a.toNat * 2 ^ n := by
  unfold shl
  split
  · rename_i h; rw [toNat_norm, Num.toNat_shl _ _ (lt_of_fits h)]
  · rw [toNat_norm, toNat_ofNat]

/-- `⌊a / 2ⁿ⌋`. -/
public def shr (a : UInt64Array) (n : Nat) : UInt64Array :=
  if fits a.size then norm (Num.shr a n) else norm (ofNat (a.toNat / 2 ^ n))

public theorem toNat_shr (a : UInt64Array) (n : Nat) : (shr a n).toNat = a.toNat / 2 ^ n := by
  unfold shr
  split
  · rename_i h; rw [toNat_norm, Num.toNat_shr _ _ (lt_of_fits h)]
  · rw [toNat_norm, toNat_ofNat]

/-- `⌊log₂ a⌋`, by `main`'s `WordArray.log2A`. -/
public def log2 (a : UInt64Array) : Nat := WordArray.log2A a

public theorem log2_eq' (a : UInt64Array) : log2 a = a.toNat.log2 := by
  rw [log2, WordArray.log2A_eq, toNat_eq_valAt]; rfl

/-- The limbs of a string of decimal digits, `[0]` for one that `String.isNat` rejects. -/
public def ofDecimal (s : String) : UInt64Array := norm ((Num.ofDecimal? s).getD zero)

public theorem ofDecimal_spec (s : String) (h : s.isNat = true) :
    isTrim (ofDecimal s) = true ∧ s.toNat? = some (ofDecimal s).toNat := by
  refine ⟨isTrim_norm _, ?_⟩
  have e := Num.ofDecimal?_eq s
  rw [ofDecimal, toNat_norm]
  cases hr : Num.ofDecimal? s with
  | none =>
    rw [hr, Option.map_none] at e
    rw [String.toNat?_eq_some_ofDigitChars h] at e
    exact absurd e (by simp)
  | some r =>
    rw [hr, Option.map_some] at e
    rw [← e]
    rfl

end Limbs64

/-- `main`'s whole-number operations on trimmed arrays of 64-bit limbs: `MPN.Num`'s, trimmed. -/
public instance natLimbs64 : NatLimbs UInt64Array where
  val a := a.toNat
  trimmed := Limbs64.isTrim
  eq_of_val _ _ ha hb h := Limbs64.eq_of_toNat ha hb h
  decEq := inferInstance
  -- In constant time, like `Nat`'s, which is the low word: the size and the bottom and top limbs.
  hash a := mixHash (hash a.size) (mixHash (hash a[0]!) (hash a[a.size - 1]!))
  ofNat n := Limbs64.norm (ofNat n)
  trimmed_ofNat _ := Limbs64.isTrim_norm _
  val_ofNat n := by show (Limbs64.norm (ofNat n)).toNat = n; rw [Limbs64.toNat_norm, toNat_ofNat]
  ofWord w := UInt64Array.replicate 1 w
  trimmed_ofWord w := by simp [Limbs64.isTrim]
  val_ofWord w := by show (UInt64Array.replicate 1 w).toNat = w.toNat; simp [toNat_eq_valAt]
  wide lo hi := (UInt64Array.replicate 1 lo).push hi
  wide_spec lo hi h := by
    refine ⟨?_, ?_⟩
    · show Limbs64.isTrim ((UInt64Array.replicate 1 lo).push hi) = true
      simp [Limbs64.isTrim, h]
    · show ((UInt64Array.replicate 1 lo).push hi).toNat = _
      rw [toNat_eq_valAt]
      simp [valAt_succ]
  fits a := decide (a.size ≤ 1)
  fits_iff a h := by
    rw [decide_eq_true_iff]
    have := (Limbs64.size_one_iff h)
    have : 1 ≤ a.size := by
      simp only [Limbs64.isTrim, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
        decide_eq_true_eq] at h
      lia
    change a.size ≤ 1 ↔ a.toNat < 2 ^ 64
    constructor
    · intro hs; exact (Limbs64.size_one_iff h).1 (by lia)
    · intro hv; have := (Limbs64.size_one_iff h).2 hv; lia
  toWord := Limbs64.toWord
  val_toWord a h hv := Limbs64.toNat_toWord a h hv
  add := Limbs64.add
  trimmed_add a b := by unfold Limbs64.add; split <;> exact Limbs64.isTrim_norm _
  val_add := Limbs64.toNat_add
  sub := Limbs64.sub
  trimmed_sub a b := by unfold Limbs64.sub; split <;> exact Limbs64.isTrim_norm _
  val_sub a b h := Limbs64.toNat_sub a b h
  lt := Limbs64.lt
  lt_iff := Limbs64.lt_iff
  mul := Limbs64.mul
  trimmed_mul a b := by unfold Limbs64.mul; split <;> exact Limbs64.isTrim_norm _
  val_mul := Limbs64.toNat_mul
  sqr := Limbs64.sqr
  trimmed_sqr a := by unfold Limbs64.sqr; split <;> exact Limbs64.isTrim_norm _
  val_sqr := Limbs64.toNat_sqr
  div := Limbs64.div
  trimmed_div a b := by
    unfold Limbs64.div
    split
    · exact Limbs64.isTrim_norm _
    split
    · split
      · simp [Limbs64.isTrim, Limbs64.zero]
      · exact Limbs64.isTrim_norm _
    · exact Limbs64.isTrim_norm _
  val_div := Limbs64.toNat_div
  mod := Limbs64.mod
  trimmed_mod a b := by
    unfold Limbs64.mod
    split
    · exact Limbs64.isTrim_norm _
    split
    · split <;> exact Limbs64.isTrim_norm _
    · exact Limbs64.isTrim_norm _
  val_mod := Limbs64.toNat_mod
  divMod := Limbs64.divMod
  trimmed_divMod := Limbs64.isTrim_divMod
  val_divMod := Limbs64.toNat_divMod
  divW a b := Limbs64.norm (WordArray.divRem1A 1 div1RecipU div1UnnormU a b).1
  trimmed_divW _ _ := Limbs64.isTrim_norm _
  val_divW a b hb := by
    have hb' : 0 < b.toNat := Nat.pos_of_ne_zero fun e => hb (UInt64.toNat_inj.1 (by simpa using e))
    show (Limbs64.norm _).toNat = _
    rw [Limbs64.toNat_norm, ← decVA_eq, ← decVA_eq]
    exact (WordArray.divRem1A_spec 1 div1RecipU div1UnnormU a b hb').1
  modW a b := WordArray.mod1A div1RecipU div1UnnormU a b
  val_modW a b hb := by
    have hb' : 0 < b.toNat := Nat.pos_of_ne_zero fun e => hb (UInt64.toNat_inj.1 (by simpa using e))
    have := WordArray.val_mod1A div1RecipU div1UnnormU a b hb'
    rw [← decVA_eq]
    exact this
  mulAddW a m v := Limbs64.norm (WordArray.mulAddSetA 1 a m v)
  trimmed_mulAddW _ _ _ := Limbs64.isTrim_norm _
  val_mulAddW a m v := by
    show (Limbs64.norm _).toNat = _
    rw [Limbs64.toNat_norm, toNat_eq_valAt, toNat_eq_valAt]
    exact WordArray.mulAddSetA_spec 1 a m v
  addIn := Limbs64.addIn
  addIn_eq := Limbs64.addIn_eq
  subIn := Limbs64.subIn
  subIn_eq := Limbs64.subIn_eq
  mulIn := Limbs64.mulIn
  mulIn_eq := Limbs64.mulIn_eq
  mulAddWIn d a m v := Limbs64.norm (WordArray.mulAddSetAIn d 1 a m v)
  mulAddWIn_eq d a m v := by simp only [WordArray.mulAddSetAIn_eq]
  subW a w := Limbs64.norm (WordArray.subWordA a w)
  trimmed_subW _ _ := Limbs64.isTrim_norm _
  val_subW a w h := by
    show (Limbs64.norm _).toNat = _
    rw [Limbs64.toNat_norm, toNat_eq_valAt, toNat_eq_valAt]
    exact WordArray.subWordA_spec a w (by rw [toNat_eq_valAt] at h; exact h)
  shl := Limbs64.shl
  trimmed_shl a n := by unfold Limbs64.shl; split <;> exact Limbs64.isTrim_norm _
  val_shl := Limbs64.toNat_shl
  shr := Limbs64.shr
  trimmed_shr a n := by unfold Limbs64.shr; split <;> exact Limbs64.isTrim_norm _
  val_shr := Limbs64.toNat_shr
  land := Limbs64.land
  trimmed_land := Limbs64.isTrim_land
  val_land := Limbs64.toNat_land
  lor := Limbs64.lor
  trimmed_lor := Limbs64.isTrim_lor
  val_lor := Limbs64.toNat_lor
  xor := Limbs64.xor
  trimmed_xor := Limbs64.isTrim_xor
  val_xor := Limbs64.toNat_xor
  log2 := Limbs64.log2
  log2_eq a _ _ := Limbs64.log2_eq' a
  toDecimal := Num.toDecimal
  toDecimal_eq a _ := Num.toDecimal_eq a
  ofDecimal := Limbs64.ofDecimal
  ofDecimal_spec := Limbs64.ofDecimal_spec

namespace Limbs64

/-- The `GNat` of an array, trimmed. -/
@[inline] public def toGNat (x : UInt64Array) : GNat UInt64Array :=
  GNat.ofLimbs (norm x) (isTrim_norm x)

@[simp] public theorem toNat_toGNat (x : UInt64Array) : (toGNat x).toNat = x.toNat := by
  rw [toGNat, GNat.toNat_ofLimbs]; exact toNat_norm x

/-- The bridge from `GNat UInt64Array` to `ops64`: the limbs themselves, and back trimmed. -/
@[expose] public def bridge64 : Bridge UInt64Array UInt64Array where
  o := ops64
  w := 64
  B_eq := rfl
  one_le_w := by decide
  toO := id
  val_toO _ := rfl
  ofO := toGNat
  toNat_ofO x := by rw [toNat_toGNat, ops64_val]

/-- Lehmer's step (`LehmerStep.lehmerStep`) on the limbs of `x` and `y`. -/
public def lehmer (x y : GNat UInt64Array) : Option (GNat UInt64Array × GNat UInt64Array) :=
  Bridge.lehmer (fun a _ => toGNat a) x y

public theorem gcd_lehmer (x y : GNat UInt64Array) (p : GNat UInt64Array × GNat UInt64Array)
    (h : lehmer x y = some p) : Nat.gcd p.1.toNat p.2.toNat = Nat.gcd x.toNat y.toNat :=
  Bridge.gcd_lehmer _ (fun a _ => by rw [toNat_toGNat, vA_eq]) vA_eq x y p h

/-- Half-gcd on the limbs of `x` and `y`, with Lehmer's steps up to `hgcdBase` limbs. -/
public def hgcd (x y : GNat UInt64Array) : GNat UInt64Array × GNat UInt64Array :=
  bridge64.hgcd baseW hgcdBase x y

public theorem gcd_hgcd (x y : GNat UInt64Array) :
    Nat.gcd (hgcd x y).1.toNat (hgcd x y).2.toNat = Nat.gcd x.toNat y.toNat :=
  bridge64.gcd_hgcd baseW baseW_ok hgcdBase x y

/-- The high word of a number of at most two limbs. -/
public def hi : GNat UInt64Array → UInt64
  | .small _ => 0
  | .large a _ => Num.limbAt a 1

/-- The low word of a number. -/
public def lo : GNat UInt64Array → UInt64
  | .small w => w
  | .large a _ => Num.limbAt a 0

/-- Whether a number has at most two limbs. -/
public def fits2 : GNat UInt64Array → Bool
  | .small _ => true
  | .large a _ => decide (a.size ≤ 2)

public theorem val_two (x : GNat UInt64Array) (h : fits2 x = true) :
    (hi x).toNat * 2 ^ 64 + (lo x).toNat = x.toNat := by
  cases x with
  | small w => simp [hi, lo, GNat.toNat_small]
  | large a ha =>
    simp only [fits2, decide_eq_true_eq] at h
    show (Num.limbAt a 1).toNat * 2 ^ 64 + (Num.limbAt a 0).toNat = a.toNat
    rw [Num.limbAt_eq, Num.limbAt_eq]
    rcases Nat.lt_or_ge a.size 2 with h1 | h1
    · rw [getElem!_neg a 1 (by lia), toNat_eq_valAt]
      change 0 * 2 ^ 64 + _ = _
      rcases Nat.lt_or_ge a.size 1 with h0 | h0
      · rw [show a.size = 0 by lia, getElem!_neg a 0 (by lia), valAt_zero]; rfl
      · rw [show a.size = 1 by lia, valAt_one]; lia
    · rw [toNat_eq_valAt, show a.size = 2 by lia, valAt_succ, valAt_one]
      lia

/-! ## Extended greatest common divisor of short numbers -/

/--
`(a, b) = M (x, y)` for the matrix `M = [[p₁, p₂], [r₁, r₂]]` of natural numbers of determinant
`±1`, with the sign of `neg`.
-/
@[expose] public def ExtMat (a b x y p₁ p₂ r₁ r₂ : Nat) (neg : Bool) : Prop :=
  a = p₁ * x + p₂ * y ∧ b = r₁ * x + r₂ * y ∧ (p₁ * r₂ : Int) - p₂ * r₁ = if neg then -1 else 1

/-- The determinant of a product. -/
private theorem det_mul (p₁ p₂ r₁ r₂ p q r t : Nat) :
    (((p₁ * p + p₂ * r) * (r₁ * q + r₂ * t) : Nat) : Int) - ((p₁ * q + p₂ * t) * (r₁ * p + r₂ * r) : Nat) =
      ((p₁ * r₂ : Int) - p₂ * r₁) * ((p * t : Int) - q * r) := by
  push_cast; grind

/-- `M S` from `M`, for `(x, y) = S (x', y')` with `det S = ±1`. -/
public theorem ExtMat.step {a b x y p₁ p₂ r₁ r₂ : Nat} {neg : Bool}
    (h : ExtMat a b x y p₁ p₂ r₁ r₂ neg)
    {p q r t x' y' : Nat} {sneg : Bool} (hd : (p * t : Int) - q * r = if sneg then -1 else 1)
    (hx : x = p * x' + q * y') (hy : y = r * x' + t * y') :
    ExtMat a b x' y' (p₁ * p + p₂ * r) (p₁ * q + p₂ * t) (r₁ * p + r₂ * r) (r₁ * q + r₂ * t)
      (neg != sneg) := by
  obtain ⟨ha, hb, hm⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [ha, hx, hy]; grind
  · rw [hb, hx, hy]; grind
  · have e := det_mul p₁ p₂ r₁ r₂ p q r t
    push_cast at e ⊢
    rw [e, hm, hd]
    cases neg <;> cases sneg <;> simp

/-- A step of Euclid's algorithm: `(x, y) = (q, 1; 1, 0) (y, x - q y)`. -/
public theorem ExtMat.euclid {a b x y p₁ p₂ r₁ r₂ : Nat} {neg : Bool}
    (h : ExtMat a b x y p₁ p₂ r₁ r₂ neg) (q r : Nat) (hx : x = q * y + r) :
    ExtMat a b y r (p₁ * q + p₂) p₁ (r₁ * q + r₂) r₁ (!neg) := by
  have := h.step (p := q) (q := 1) (r := 1) (t := 0) (x' := y) (y' := r) (sneg := true)
    (by simp) (by rw [hx]; lia) (by lia)
  simpa using this

/-- The greatest common divisor `g` with the matrix `[[p₁, p₂], [r₁, r₂]]` that takes `(g, 0)` to
the two numbers, as arrays. -/
public structure ExtA where
  g : UInt64Array
  p₁ : UInt64Array
  p₂ : UInt64Array
  r₁ : UInt64Array
  r₂ : UInt64Array
  neg : Bool

/-- `(a, b) = M (g, 0)` with `det M = ±1`. -/
@[expose] public def ExtA.OK (a b : Nat) (r : ExtA) : Prop :=
  ExtMat a b r.g.toNat 0 r.p₁.toNat r.p₂.toNat r.r₁.toNat r.r₂.toNat r.neg

/-- At `y = 0`, the result. -/
private theorem ExtA.done {a b : Nat} {x p₁ p₂ r₁ r₂ : UInt64Array} {neg : Bool}
    (h : ExtMat a b x.toNat 0 p₁.toNat p₂.toNat r₁.toNat r₂.toNat neg) :
    ExtA.OK a b ⟨x, p₁, p₂, r₁, r₂, neg⟩ := h

/-- An array of at most one limb is its first limb. -/
public theorem toNat_limbAt_of_size_le {y : UInt64Array} (h : y.size ≤ 1) :
    (Num.limbAt y 0).toNat = y.toNat := by
  rw [Num.limbAt_eq, toNat_eq_valAt]
  rcases Nat.lt_or_ge y.size 1 with h0 | h0
  · rw [show y.size = 0 by lia, getElem!_neg y 0 (by lia), valAt_zero]; rfl
  · rw [show y.size = 1 by lia, valAt_one]

/-- An array whose top limb is not zero is positive. -/
public theorem pos_of_top {y : UInt64Array} (hs : ¬ y.size ≤ 1) (ht : ¬ y[y.size - 1]! = 0) :
    0 < y.toNat := by
  have h : isTrim y = true := by
    simp only [isTrim, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne, ne_eq]
    exact .inr ⟨by lia, ht⟩
  have := pow_le_of_isTrim h (by lia)
  have := Nat.one_le_two_pow (n := 64 * (y.size - 1))
  lia

/-- An array of at most two limbs is the pair of its first two limbs. -/
public theorem v_of_size_le_two {x : UInt64Array} (h : x.size ≤ 2) :
    Ext22.v (Num.limbAt x 1) (Num.limbAt x 0) = x.toNat := by
  unfold Ext22.v
  rw [Num.limbAt_eq, Num.limbAt_eq, toNat_eq_valAt]
  rcases Nat.lt_or_ge x.size 2 with h1 | h1
  · rw [getElem!_neg x 1 (by lia)]
    change 0 * 2 ^ 64 + _ = _
    rcases Nat.lt_or_ge x.size 1 with h0 | h0
    · rw [show x.size = 0 by lia, getElem!_neg x 0 (by lia), valAt_zero]; rfl
    · rw [show x.size = 1 by lia, valAt_one]; lia
  · rw [show x.size = 2 by lia, valAt_succ, valAt_one]
    lia

/-- `u s + v t`. -/
@[inline] public def comb (u v s t : UInt64Array) : UInt64Array := add (mul u s) (mul v t)

public theorem toNat_comb (u v s t : UInt64Array) :
    (comb u v s t).toNat = u.toNat * s.toNat + v.toNat * t.toNat := by
  rw [comb, toNat_add, toNat_mul, toNat_mul]

/--
The end of `gcdExtA` on numbers, by `natEuclid`, for arrays that are not trimmed, which never
happens.
-/
public def extTailN (x y p₁ p₂ r₁ r₂ : UInt64Array) (neg : Bool) : ExtA :=
  let w := NatOps.natEuclid x.toNat y.toNat 1 0 0 1 false
  ⟨ofNat w.1, ofNat (p₁.toNat * w.2.1 + p₂.toNat * w.2.2.2.1),
    ofNat (p₁.toNat * w.2.2.1 + p₂.toNat * w.2.2.2.2.1),
    ofNat (r₁.toNat * w.2.1 + r₂.toNat * w.2.2.2.1),
    ofNat (r₁.toNat * w.2.2.1 + r₂.toNat * w.2.2.2.2.1), neg != w.2.2.2.2.2⟩

public theorem extTailN_spec (a b : Nat) (x y p₁ p₂ r₁ r₂ : UInt64Array) (neg : Bool)
    (h : ExtMat a b x.toNat y.toNat p₁.toNat p₂.toNat r₁.toNat r₂.toNat neg) :
    (extTailN x y p₁ p₂ r₁ r₂ neg).OK a b := by
  have hw := NatOps.natEuclid_spec x.toNat y.toNat x.toNat y.toNat 1 0 0 1 false
    (by simp) (by simp) (by simp)
  unfold extTailN
  generalize NatOps.natEuclid x.toNat y.toNat 1 0 0 1 false = w at hw
  obtain ⟨hx, hy, hd⟩ := hw
  have h' := h.step hd (x' := w.1) (y' := 0) (by rw [hx]; lia) (by rw [hy]; lia)
  unfold ExtA.OK
  dsimp only
  simp only [toNat_ofNat]
  exact h'

/-- The array of the pair of words `h 2⁶⁴ + l`, trimmed. -/
@[inline] public def ofV (h l : UInt64) : UInt64Array :=
  norm ((UInt64Array.replicate 1 l).push h)

public theorem toNat_ofV (h l : UInt64) : (ofV h l).toNat = Ext22.v h l := by
  unfold ofV Ext22.v
  rw [toNat_norm, toNat_eq_valAt]
  simp [valAt_succ]
  lia

/-! The final combination `u * s + v * t` of cofactors with two-word multipliers, in place. -/

private theorem comb_step0 (d s : UInt64Array) (x : UInt64) (n : Nat) (hn : d.size = n)
    (hb : d.valAt 0 n + s.toNat * x.toNat < 2 ^ (64 * n)) :
    (WordArray.addMulIntoL d 0 n s 0 s.size x).size = n ∧
      (WordArray.addMulIntoL d 0 n s 0 s.size x).valAt 0 n = d.valAt 0 n + s.toNat * x.toNat := by
  rw [toNat_eq_valAt] at hb
  obtain ⟨hw, hv⟩ := WordArray.addMulIntoL_spec d 0 n s 0 s.size x (by show 0 + n ≤ d.size; lia) hb
  refine ⟨hw.1.trans hn, ?_⟩
  rw [toNat_eq_valAt]
  exact hv

private theorem comb_step1 (d s : UInt64Array) (x : UInt64) (n : Nat) (hn : d.size = n)
    (h1 : 1 ≤ n)
    (hb : d.valAt 0 n + s.toNat * x.toNat * 2 ^ 64 < 2 ^ (64 * n)) :
    (WordArray.addMulIntoL d 1 (n - 1) s 0 s.size x).size = n ∧
      (WordArray.addMulIntoL d 1 (n - 1) s 0 s.size x).valAt 0 n =
        d.valAt 0 n + s.toNat * x.toNat * 2 ^ 64 := by
  have e : n = (n - 1) + 1 := by lia
  have hd := valAt_succ d 0 (n - 1)
  rw [← e] at hd
  have hp : 2 ^ (64 * n) = 2 ^ 64 * 2 ^ (64 * (n - 1)) := by
    rw [← Nat.pow_add]; congr 1; lia
  have hb' : d.valAt 1 (n - 1) + s.valAt 0 s.size * x.toNat < 2 ^ (64 * (n - 1)) := by
    rw [← toNat_eq_valAt]
    have : 2 ^ 64 * (d.valAt 1 (n - 1) + s.toNat * x.toNat) < 2 ^ 64 * 2 ^ (64 * (n - 1)) := by
      rw [← hp, Nat.mul_add]
      have : s.toNat * x.toNat * 2 ^ 64 = 2 ^ 64 * (s.toNat * x.toNat) := Nat.mul_comm ..
      lia
    exact Nat.lt_of_mul_lt_mul_left this
  obtain ⟨hw, hv⟩ := WordArray.addMulIntoL_spec d 1 (n - 1) s 0 s.size x
    (by show 1 + (n - 1) ≤ d.size; lia) hb'
  generalize WordArray.addMulIntoL d 1 (n - 1) s 0 s.size x = d' at hw hv ⊢
  have hsz : d'.size = n := hw.1.trans hn
  have h0 : d'[0]! = d[0]! := hw.2 0 (Or.inl (by decide))
  refine ⟨hsz, ?_⟩
  have hd' := valAt_succ d' 0 (n - 1)
  rw [← e] at hd'
  have hv' : d'.valAt 1 (n - 1) = d.valAt 1 (n - 1) + s.toNat * x.toNat := by
    rw [toNat_eq_valAt]; exact hv
  rw [hd', hd, h0, hv', Nat.zero_add]
  have : s.toNat * x.toNat * 2 ^ 64 = 2 ^ 64 * (s.toNat * x.toNat) := Nat.mul_comm ..
  rw [this, Nat.mul_add]; lia

/-- `u * (sh, sl) + v * (th, tl)`, trimmed, by four multiply-adds into one array. -/
public def comb22 (u v : UInt64Array) (sh sl th tl : UInt64) : UInt64Array :=
  let n := max u.size v.size + 3
  let d := WordArray.addMulIntoL (UInt64Array.replicate n 0) 0 n u 0 u.size sl
  let d := WordArray.addMulIntoL d 1 (n - 1) u 0 u.size sh
  let d := WordArray.addMulIntoL d 0 n v 0 v.size tl
  let d := WordArray.addMulIntoL d 1 (n - 1) v 0 v.size th
  trimA d

public theorem toNat_comb22 (u v : UInt64Array) (sh sl th tl : UInt64) :
    (comb22 u v sh sl th tl).toNat = u.toNat * Ext22.v sh sl + v.toNat * Ext22.v th tl := by
  unfold comb22
  dsimp only
  generalize hn : max u.size v.size + 3 = n
  have hu : u.toNat < 2 ^ (64 * (n - 3)) := by
    rw [toNat_eq_valAt]
    exact Nat.lt_of_lt_of_le (valAt_lt ..) (Nat.pow_le_pow_right (by decide) (by lia))
  have hv : v.toNat < 2 ^ (64 * (n - 3)) := by
    rw [toNat_eq_valAt]
    exact Nat.lt_of_lt_of_le (valAt_lt ..) (Nat.pow_le_pow_right (by decide) (by lia))
  have hp : 2 ^ (64 * n) = 2 ^ (64 * (n - 3)) * 2 ^ 128 * 2 ^ 64 := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; lia
  have hs := Ext22.v_lt sh sl
  have ht := Ext22.v_lt th tl
  have h1 : u.toNat * Ext22.v sh sl < 2 ^ (64 * (n - 3)) * 2 ^ 128 :=
    Nat.mul_lt_mul_of_lt_of_lt hu hs
  have h2 : v.toNat * Ext22.v th tl < 2 ^ (64 * (n - 3)) * 2 ^ 128 :=
    Nat.mul_lt_mul_of_lt_of_lt hv ht
  have hB : u.toNat * Ext22.v sh sl + v.toNat * Ext22.v th tl < 2 ^ (64 * n) := by
    calc _ < 2 ^ (64 * (n - 3)) * 2 ^ 128 + 2 ^ (64 * (n - 3)) * 2 ^ 128 := Nat.add_lt_add h1 h2
      _ = 2 ^ (64 * (n - 3)) * 2 ^ 128 * 2 := (Nat.mul_two _).symm
      _ ≤ 2 ^ (64 * (n - 3)) * 2 ^ 128 * 2 ^ 64 :=
        Nat.mul_le_mul_left _ (Nat.one_lt_two_pow (n := 64) (by decide))
      _ = 2 ^ (64 * n) := hp.symm
  have es : u.toNat * Ext22.v sh sl = u.toNat * sl.toNat + u.toNat * sh.toNat * 2 ^ 64 := by
    unfold Ext22.v; rw [Nat.mul_add, Nat.mul_comm sh.toNat, ← Nat.mul_assoc]; lia
  have et : v.toNat * Ext22.v th tl = v.toNat * tl.toNat + v.toNat * th.toNat * 2 ^ 64 := by
    unfold Ext22.v; rw [Nat.mul_add, Nat.mul_comm th.toNat, ← Nat.mul_assoc]; lia
  rw [es, et] at hB
  have hz : (UInt64Array.replicate n 0).valAt 0 n = 0 :=
    MPN.LimbArray.valAt_eq_zero n fun i _ _ => WordArray.val_get_zeros (A := UInt64Array) n i
  have hzs : (UInt64Array.replicate n 0).size = n := by simp
  obtain ⟨s₁, v₁⟩ := comb_step0 _ u sl n hzs (by rw [hz]; lia)
  generalize WordArray.addMulIntoL (UInt64Array.replicate n 0) 0 n u 0 u.size sl = d₁ at s₁ v₁
  rw [hz] at v₁
  obtain ⟨s₂, v₂⟩ := comb_step1 d₁ u sh n s₁ (by lia) (by rw [v₁]; lia)
  generalize WordArray.addMulIntoL d₁ 1 (n - 1) u 0 u.size sh = d₂ at s₂ v₂
  obtain ⟨s₃, v₃⟩ := comb_step0 d₂ v tl n s₂ (by rw [v₂, v₁]; lia)
  generalize WordArray.addMulIntoL d₂ 0 n v 0 v.size tl = d₃ at s₃ v₃
  obtain ⟨s₄, v₄⟩ := comb_step1 d₃ v th n s₃ (by lia) (by rw [v₃, v₂, v₁]; lia)
  generalize WordArray.addMulIntoL d₃ 1 (n - 1) v 0 v.size th = d₄ at s₄ v₄
  rw [toNat_trimA, toNat_eq_valAt, s₄, v₄, v₃, v₂, v₁, es, et]
  lia

/-- Euclid's algorithm on pairs of words from the identity, with enough steps. -/
@[inline] public def ext22Id (xh xl yh yl : UInt64) : Ext22.R :=
  Ext22.ext22 1024 xh xl yh yl 0 1 0 0 0 0 0 1 false

public theorem ext22Id_spec (xh xl yh yl : UInt64) :
    let r := ext22Id xh xl yh yl
    r.ok = true → Ext22.v xh xl = Ext22.v r.ah r.al * Ext22.v r.gh r.gl ∧
      Ext22.v yh yl = Ext22.v r.ch r.cl * Ext22.v r.gh r.gl ∧
      (Ext22.v r.ah r.al * Ext22.v r.dh r.dl : Int) - Ext22.v r.bh r.bl * Ext22.v r.ch r.cl =
        (if r.neg then -1 else 1) :=
  Ext22.ext22_spec _ _ (Ext22.v_lt _ _) (Ext22.v_lt _ _) 1024 xh xl yh yl 0 1 0 0 0 0 0 1 false
    ⟨by simp [Ext22.v], by simp [Ext22.v], by simp [Ext22.v]⟩

/--
The end of `gcdExtA` on numbers `x` and `y` of two words: Euclid's algorithm on pairs of words
(`ext22`), whose matrix `W` takes `(g, 0)` to `(x, y)`, and `M W`.
-/
public def extTail22 (xh xl yh yl : UInt64) (p₁ p₂ r₁ r₂ : UInt64Array) (neg : Bool) : ExtA :=
  let w := ext22Id xh xl yh yl
  if w.ok then
    ⟨ofV w.gh w.gl, comb22 p₁ p₂ w.ah w.al w.ch w.cl, comb22 p₁ p₂ w.bh w.bl w.dh w.dl,
      comb22 r₁ r₂ w.ah w.al w.ch w.cl, comb22 r₁ r₂ w.bh w.bl w.dh w.dl, neg != w.neg⟩
  else extTailN (ofV xh xl) (ofV yh yl) p₁ p₂ r₁ r₂ neg

public theorem extTail22_spec (a b : Nat) (xh xl yh yl : UInt64) (p₁ p₂ r₁ r₂ : UInt64Array)
    (neg : Bool)
    (h : ExtMat a b (Ext22.v xh xl) (Ext22.v yh yl) p₁.toNat p₂.toNat r₁.toNat r₂.toNat neg) :
    (extTail22 xh xl yh yl p₁ p₂ r₁ r₂ neg).OK a b := by
  unfold extTail22
  have hw := ext22Id_spec xh xl yh yl
  generalize ext22Id xh xl yh yl = w at hw
  dsimp only at hw ⊢
  split
  · rename_i hok
    obtain ⟨hx, hy, hd⟩ := hw hok
    have h' := h.step hd (x' := Ext22.v w.gh w.gl) (y' := 0) (by rw [hx]; lia) (by rw [hy]; lia)
    unfold ExtA.OK
    simp only [toNat_comb22, toNat_ofV]
    exact h'
  · apply extTailN_spec
    rw [toNat_ofV, toNat_ofV]; exact h

/--
The extended greatest common divisor from `(x, y)` and the matrix `M = [[p₁, p₂], [r₁, r₂]]` of
`ExtMat` so far, like GMP's `mpn_gcdext_lehmer_n`: Lehmer's steps on the leading words
(`LehmerStep.stepW`), whose matrix `S` of words makes `M S` in one pass per entry
(`LinComb.mulAddMul`), while `y` has two limbs or more and they make it smaller, and otherwise a
step of Euclid's algorithm; then Euclid's algorithm on pairs of words (`extTail22`).
-/
public def extLoopA (x y p₁ p₂ r₁ r₂ : UInt64Array) (neg : Bool) : ExtA :=
  if x.size ≤ 2 ∧ y.size ≤ 2 then
    extTail22 (Num.limbAt x 1) (Num.limbAt x 0) (Num.limbAt y 1) (Num.limbAt y 0) p₁ p₂ r₁ r₂ neg
  else if y.size ≤ 1 then
    let v := Num.limbAt y 0
    if v = 0 then ⟨x, p₁, p₂, r₁, r₂, neg⟩
    else
      let q := natLimbs64.divW x v
      extTail22 0 v 0 (natLimbs64.modW x v) (add (mul p₁ q) p₂) p₁ (add (mul r₁ q) r₂) r₁ (!neg)
  else if y[y.size - 1]! = 0 then extTailN x y p₁ p₂ r₁ r₂ neg
  else
    match LehmerStep.stepW x y with
    | some (S, x', y') =>
      if _h : lt y' y then
        extLoopA x' y' (trimA (LinComb.mulAddMul p₁ p₂ S.s11 S.s21))
          (trimA (LinComb.mulAddMul p₁ p₂ S.s12 S.s22))
          (trimA (LinComb.mulAddMul r₁ r₂ S.s11 S.s21))
          (trimA (LinComb.mulAddMul r₁ r₂ S.s12 S.s22)) (neg != S.neg)
      else
        let qr := divMod x y
        extLoopA y qr.2 (add (mul p₁ qr.1) p₂) p₁ (add (mul r₁ qr.1) r₂) r₁ (!neg)
    | none =>
      let qr := divMod x y
      extLoopA y qr.2 (add (mul p₁ qr.1) p₂) p₁ (add (mul r₁ qr.1) r₂) r₁ (!neg)
termination_by y.toNat
decreasing_by
  · exact (lt_iff _ _).1 _h
  all_goals
    rw [(toNat_divMod x y).2]
    exact Nat.mod_lt _ (pos_of_top ‹_› ‹_›)

/-- The row update of a Lehmer step. -/
private theorem toNat_rowA (r₁ r₂ : UInt64Array) (a b : UInt64) (ha : a.toNat < 2 ^ 62)
    (hb : b.toNat < 2 ^ 62) :
    (trimA (LinComb.mulAddMul r₁ r₂ a b)).toNat = r₁.toNat * a.toNat + r₂.toNat * b.toNat := by
  obtain ⟨s₁, s₂⟩ := LinComb.mulAddMul_spec r₁ r₂ a b ha hb
  have e : LehmerStep.vA (LinComb.mulAddMul r₁ r₂ a b) =
      a.toNat * LehmerStep.vA r₁ + b.toNat * LehmerStep.vA r₂ := by
    unfold LehmerStep.vA; rw [s₁]; exact s₂
  rw [vA_eq, vA_eq, vA_eq] at e
  rw [toNat_trimA, e]
  ac_rfl

public theorem extLoopA_spec (a b : Nat) : ∀ (x y p₁ p₂ r₁ r₂ : UInt64Array) (neg : Bool),
    ExtMat a b x.toNat y.toNat p₁.toNat p₂.toNat r₁.toNat r₂.toNat neg →
    (extLoopA x y p₁ p₂ r₁ r₂ neg).OK a b := by
  intro x y p₁ p₂ r₁ r₂ neg h
  induction hn : y.toNat using Nat.strongRecOn generalizing x y p₁ p₂ r₁ r₂ neg with
  | ind n ih =>
    -- A step of Euclid's algorithm.
    have heu : 0 < y.toNat → let qr := divMod x y
        (extLoopA y qr.2 (add (mul p₁ qr.1) p₂) p₁ (add (mul r₁ qr.1) r₂) r₁ (!neg)).OK a b := by
      intro hy
      obtain ⟨hq, hr⟩ := toNat_divMod x y
      apply ih _ (by rw [← hn, hr]; exact Nat.mod_lt _ hy) _ _ _ _ _ _ _ _ rfl
      rw [toNat_add, toNat_mul, toNat_add, toNat_mul, hq, hr]
      exact h.euclid _ _ (by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm)
    rw [extLoopA]
    split
    · rename_i hs
      apply extTail22_spec
      rw [v_of_size_le_two hs.1, v_of_size_le_two hs.2]; exact h
    split
    · rename_i _ hs
      have hv := toNat_limbAt_of_size_le hs
      dsimp only
      split
      · rename_i h0
        rw [h0] at hv
        rw [← hv] at h
        exact h
      · rename_i h0
        apply extTail22_spec
        rw [toNat_add, toNat_mul, toNat_add, toNat_mul]
        have e₁ := natLimbs64.val_modW x _ h0
        have e₂ := natLimbs64.val_divW x _ h0
        change UInt64.toNat _ = _ at e₁
        change UInt64Array.toNat _ = _ at e₂
        rw [Ext22.v, Ext22.v, e₁, e₂, hv]
        simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add]
        exact h.euclid _ _ (by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm)
    split
    · exact extTailN_spec a b x y p₁ p₂ r₁ r₂ neg h
    rename_i hs ht
    have hy := pos_of_top hs ht
    split
    · rename_i S x' y' hst
      split
      · rename_i hlt
        obtain ⟨hok, hx, hy', -, -⟩ := LehmerStep.stepW_spec x y _ hst
        obtain ⟨h₁₁, h₁₂, h₂₁, h₂₂, hp, hm⟩ := hok
        replace h₁₁ : S.s11.toNat < 2 ^ 62 := h₁₁
        replace h₁₂ : S.s12.toNat < 2 ^ 62 := h₁₂
        replace h₂₁ : S.s21.toNat < 2 ^ 62 := h₂₁
        replace h₂₂ : S.s22.toNat < 2 ^ 62 := h₂₂
        replace hp : S.neg = false → S.s11.toNat * S.s22.toNat = S.s12.toNat * S.s21.toNat + 1 := hp
        replace hm : S.neg = true → S.s12.toNat * S.s21.toNat = S.s11.toNat * S.s22.toNat + 1 := hm
        simp only [vA_eq] at hx hy'
        replace hx : x.toNat = S.s11.toNat * x'.toNat + S.s12.toNat * y'.toNat := hx
        replace hy' : y.toNat = S.s21.toNat * x'.toNat + S.s22.toNat * y'.toNat := hy'
        apply ih _ (by rw [← hn]; exact (lt_iff _ _).1 hlt) _ _ _ _ _ _ _ _ rfl
        rw [toNat_rowA _ _ _ _ h₁₁ h₂₁, toNat_rowA _ _ _ _ h₁₂ h₂₂,
          toNat_rowA _ _ _ _ h₁₁ h₂₁, toNat_rowA _ _ _ _ h₁₂ h₂₂]
        refine h.step ?_ hx hy'
        cases hn' : S.neg
        · have := hp hn'
          simp only [Bool.false_eq_true, ↓reduceIte]
          lia
        · have := hm hn'
          simp only [↓reduceIte]
          lia
      · exact heu hy
    · exact heu hy

/--
The extended greatest common divisor of `a` and `b` with its matrix (`extLoopA` from the
identity), for short numbers.
-/
public def gcdExtA (a b : UInt64Array) : ExtA :=
  extLoopA a b one zero zero one false

public theorem gcdExtA_spec (a b : UInt64Array) : (gcdExtA a b).OK a.toNat b.toNat :=
  extLoopA_spec a.toNat b.toNat a b one zero zero one false
    ⟨by rw [toNat_one]; simp [zero, toNat_eq_valAt], by rw [toNat_one]; simp [zero, toNat_eq_valAt],
      by rw [toNat_one]; simp [zero, toNat_eq_valAt]⟩

/-- The size in limbs up to which `gcdExtM` takes `gcdExtA`. -/
public def gcdExtAMax : _root_.Nat := 128

/-- Whether a number is one word. -/
@[inline] def isSmall : GNat UInt64Array → Bool
  | .small _ => true
  | .large _ _ => false

/-- The size of a number, in limbs. -/
@[inline] def sizeG : GNat UInt64Array → _root_.Nat
  | .small _ => 1
  | .large a _ => a.size

/--
The extended greatest common divisor of `x` and `y` with the matrix of Euclid's algorithm
(`GcdMat`): on words by `wordEuclid`, on pairs of words by `ext22`, up to `gcdExtAMax` limbs by
`gcdExtA`, and none above.
-/
public def gcdExtM (x y : GNat UInt64Array) : Option (GcdMat UInt64Array) :=
  if isSmall x && isSmall y then
    let w := NatOps.wordEuclid (lo x) (lo y) 1 0 0 1 false
    some ⟨.small w.1, .small w.2.1, .small w.2.2.1, .small w.2.2.2.1, .small w.2.2.2.2.1,
      w.2.2.2.2.2⟩
  else if fits2 x && fits2 y then
    let w := ext22Id (hi x) (lo x) (hi y) (lo y)
    if w.ok then
      some ⟨GNat.wideOf w.gl w.gh, GNat.wideOf w.al w.ah, GNat.wideOf w.bl w.bh,
        GNat.wideOf w.cl w.ch, GNat.wideOf w.dl w.dh, w.neg⟩
    else none
  else if sizeG x ≤ gcdExtAMax && sizeG y ≤ gcdExtAMax then
    let r := gcdExtA x.limbs y.limbs
    some ⟨toGNat r.g, toGNat r.p₁, toGNat r.p₂, toGNat r.r₁, toGNat r.r₂, r.neg⟩
  else none

/-- A word is its low word. -/
private theorem toNat_lo_of_isSmall {x : GNat UInt64Array} (h : isSmall x = true) :
    (lo x).toNat = x.toNat := by
  cases x with
  | small w => rfl
  | large _ _ => simp [isSmall] at h

private theorem wideOf_v (h l : UInt64) : (GNat.wideOf l h : GNat UInt64Array).toNat = Ext22.v h l := by
  rw [GNat.toNat_wideOf, Ext22.v]; lia

public theorem gcdExtM_spec (x y : GNat UInt64Array) (r : GcdMat UInt64Array)
    (h : gcdExtM x y = some r) : r.OK x.toNat y.toNat := by
  unfold gcdExtM at h
  split at h
  · rename_i hs
    simp only [Bool.and_eq_true] at hs
    rw [Option.some.injEq] at h
    subst h
    have hw := NatOps.wordEuclid_spec (lo x).toNat (lo y).toNat (lo x).toNat_lt (lo y).toNat_lt
      (lo x) (lo y) 1 0 0 1 false (by simp) (by simp) (by simp)
    rw [toNat_lo_of_isSmall hs.1, toNat_lo_of_isSmall hs.2] at hw
    exact hw
  split at h
  · rename_i hf
    simp only [Bool.and_eq_true] at hf
    have hw := ext22Id_spec (hi x) (lo x) (hi y) (lo y)
    generalize ext22Id (hi x) (lo x) (hi y) (lo y) = w at hw h
    dsimp only at hw h
    split at h
    · rename_i hok
      rw [Option.some.injEq] at h
      subst h
      obtain ⟨hx, hy, hd⟩ := hw hok
      have ex : Ext22.v (hi x) (lo x) = x.toNat := by rw [Ext22.v, val_two x hf.1]
      have ey : Ext22.v (hi y) (lo y) = y.toNat := by rw [Ext22.v, val_two y hf.2]
      unfold GcdMat.OK
      simp only [wideOf_v]
      rw [← ex, ← ey]
      exact ⟨hx, hy, hd⟩
    · exact absurd h (by simp)
  split at h
  · rw [Option.some.injEq] at h
    subst h
    obtain ⟨ha, hb, hd⟩ := gcdExtA_spec x.limbs y.limbs
    have ex : x.limbs.toNat = x.toNat := GNat.val_limbs x
    have ey : y.limbs.toNat = y.toNat := GNat.val_limbs y
    rw [ex] at ha; rw [ey] at hb
    unfold GcdMat.OK
    simp only [toNat_toGNat]
    simp only [Nat.mul_zero, Nat.add_zero] at ha hb
    exact ⟨ha, hb, hd⟩
  · exact absurd h (by simp)

/--
The extended greatest common divisor on the limbs of `x` and `y`: from `gcdExtM`, and otherwise
`Bridge.gcdExt`.
-/
public def gcdExt (x y : GNat UInt64Array) : GNat UInt64Array × GNat UInt64Array × Bool :=
  match gcdExtM x y with
  | some r => (r.g, r.m22, r.neg)
  | none => bridge64.gcdExt baseW hgcdBase x y

public theorem gcdExt_spec (x y : GNat UInt64Array) :
    (gcdExt x y).1.toNat = Nat.gcd x.toNat y.toNat ∧
      ((y.toNat : Int) ∣ ((gcdExt x y).1.toNat : Int) -
        (if (gcdExt x y).2.2 then -1 else 1) * (gcdExt x y).2.1.toNat * x.toNat) := by
  unfold gcdExt
  split
  · rename_i r hr
    obtain ⟨hx, hy, hd⟩ := gcdExtM_spec x y r hr
    exact NatOps.gcdExt_of_mat _ _ _ _ _ _ _ r.neg hx hy hd
  · exact bridge64.gcdExt_spec baseW baseW_ok hgcdBase x y

/-- Montgomery's multiplication modulo an odd `m` (`WordArray.montA`). -/
public def mont64 (m : UInt64Array) : Option (ops64.MontMul m) :=
  WordArray.montA 1 numOps64 config.mul divRem64 _ 64 m

/-- `xᵉ mod m` on the limbs of `x` and `m` (`Bridge.powMod`), in Montgomery's form for odd `m`. -/
public def powMod (x : GNat UInt64Array) (e : Nat) (m : GNat UInt64Array) : GNat UInt64Array :=
  bridge64.powMod mont64 x e m

public theorem toNat_powMod (x : GNat UInt64Array) (e : Nat) (m : GNat UInt64Array)
    (hm : 0 < m.toNat) : (powMod x e m).toNat = x.toNat ^ e % m.toNat :=
  bridge64.toNat_powMod mont64 x e m hm

/-- The Lucas sequence `V` mod odd `n`, in Montgomery's form (`Bridge.lucasV`). -/
@[expose] public def lucasV (n : GNat UInt64Array) (Q : Int) (d : Nat) :
    Option (GNat UInt64Array × GNat UInt64Array × GNat UInt64Array) :=
  bridge64.lucasV mont64 n Q d

/-- The size of a number, in limbs. -/
public def size : GNat UInt64Array → Nat
  | .small _ => 1
  | .large a _ => a.size

end Limbs64

/-- The parts of `main`'s greatest common divisor that depend on 64-bit limbs. -/
public instance gcdLimbs64 : GcdLimbs UInt64Array where
  mulh := UInt64.mulh
  toNat_mulh := UInt64.toNat_mulh
  rem2 ah al bl := al - UInt64.div2 (ah % bl) al bl * bl
  toNat_rem2 ah al bl hb := by
    rw [(UInt64.toNat_div2_rem (ah % bl) al bl
      (by rw [UInt64.toNat_mod]; exact Nat.mod_lt _ hb)).1, UInt64.toNat_mod]
    simp [Nat.add_mod, Nat.mul_mod]
  fits2 := Limbs64.fits2
  hi := Limbs64.hi
  lo := Limbs64.lo
  val_two := Limbs64.val_two
  lehmer := Limbs64.lehmer
  gcd_lehmer := Limbs64.gcd_lehmer
  hgcd := Limbs64.hgcd
  gcd_hgcd := Limbs64.gcd_hgcd
  gcdExt := Limbs64.gcdExt
  gcdExt_spec := Limbs64.gcdExt_spec
  gcdExtM := Limbs64.gcdExtM
  gcdExtM_spec := Limbs64.gcdExtM_spec
  powMod := Limbs64.powMod
  toNat_powMod := Limbs64.toNat_powMod
  lucasV := Limbs64.lucasV
  lucasV_spec n Q d r h hn := Limbs64.bridge64.lucasV_spec Limbs64.mont64 n Q d r h hn
  size := Limbs64.size
  half := config.gcdHalf

/-- A natural number: `main`'s `GNat` on arrays of 64-bit limbs. -/
public protected abbrev Nat := GNat UInt64Array

namespace Nat

export GNat (small large ofLimbs wideOf toNat_wideOf add sub mul div mod blt decEq shiftLeft
  shiftRight land lor xor sqr pow sqrtNewton toNat_ofNat toNat_small toNat_inj ofNat_toNat
  trimmed_limbs toNat_add toNat_sub toNat_mul toNat_div toNat_mod blt_iff toNat_shiftLeft
  toNat_shiftRight toNat_land toNat_lor toNat_xor log2_eq toNat_sqr toNat_pow toNat_sqrtNewton
  repr_eq ofString?_eq toNat_hAdd toNat_hSub toNat_hMul toNat_hDiv toNat_hMod toNat_ofNat'
  lt_iff_toNat_lt le_iff_toNat_le gcd lcm toNat_gcd toNat_lcm)

/-- The `MPN.Nat` of a natural number. -/
public abbrev ofNat (n : _root_.Nat) : MPN.W64.Nat := GNat.ofNat n

/-- The number that a string of decimal digits denotes, like `String.toNat?`. -/
public abbrev ofString? (s : String) : Option MPN.W64.Nat := GNat.ofString? s

@[simp] public theorem toNat_ofLimbs (a : UInt64Array) (h : Limbs64.isTrim a = true) :
    (ofLimbs a h : MPN.W64.Nat).toNat = a.toNat := GNat.toNat_ofLimbs a h

/--
`(⌊√N⌋, N - ⌊√N⌋²)`, the base of Zimmermann's recursion in `sqrtWith`: by `sqrtBase` for two
limbs, and above by the same recursion in place (`SqrtIn.sqrtRemIn`).
-/
public def sqrtBaseN (N : UInt64Array) : UInt64Array × UInt64Array :=
  if N.size ≤ 2 then MPN.W64.sqrtBase N
  else SqrtIn.sqrtRemIn UInt64Array config.toom div32RecipU div2RowsU N

private theorem sqrtBaseN_spec (N : UInt64Array) :
    (sqrtBaseN N).1.toNat = _root_.Nat.sqrt N.toNat ∧
      (sqrtBaseN N).2.toNat = N.toNat - _root_.Nat.sqrt N.toNat * _root_.Nat.sqrt N.toNat := by
  unfold sqrtBaseN
  split
  · rename_i h
    apply MPN.W64.sqrtBase_spec
    have := valAt_lt N 0 N.size
    rw [toNat_eq_valAt, show ((2 : Nat) ^ 64) ^ (2 * 1) = 2 ^ (64 * 2) by rw [← Nat.pow_mul]]
    exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by lia : 64 * N.size ≤ 64 * 2))
  · have h := SqrtIn.sqrtRemIn_spec (A := UInt64Array) config.toom div32RecipU div2RowsU N
    simp only [UInt64Array.toNat_eq_valAt]
    exact h

/--
`⌊√n⌋`: on two words by `sqrt2`, by Newton's iteration (`sqrtNewton`) for roots below `Z` limbs,
and from there, and on two limbs, by Zimmermann's recursion (`Bridge.sqrtZ`), with Newton's
iteration for roots of up to `T` limbs (`sqrtBaseN`).
-/
public def sqrtWith (Z T : Nat) (n : MPN.W64.Nat) : MPN.W64.Nat :=
  if Limbs64.fits2 n then .small (sqrt2 (Limbs64.hi n) (Limbs64.lo n))
  else
    Dispatch.sqrtBy (fun a => a.size ≤ 2 ∨ 2 * Z ≤ a.size)
      (fun a h => Limbs64.bridge64.sqrtZ sqrtBaseN T (large a h)) n

@[simp] public theorem toNat_sqrtWith (Z T : Nat) (n : MPN.W64.Nat) :
    (sqrtWith Z T n).toNat = _root_.Nat.sqrt n.toNat := by
  unfold sqrtWith
  split
  · rename_i hf
    rw [GNat.toNat_small, toNat_sqrt2, Limbs64.val_two n hf]
  · exact Dispatch.toNat_sqrtBy _ _ (fun a h _ => Limbs64.bridge64.toNat_sqrtZ sqrtBaseN T
      (fun N _ _ _ _ _ => sqrtBaseN_spec N) _ (by
        show NatLimbs.val a ≠ 0; have := h.2; lia)) n

/-- `sqrtWith` from roots of `config.sqrtZimmermann` limbs, down to `config.sqrtBase`. -/
public def sqrt (n : MPN.W64.Nat) : MPN.W64.Nat := sqrtWith config.sqrtZimmermann config.sqrtBase n

@[simp] public theorem toNat_sqrt (n : MPN.W64.Nat) : (sqrt n).toNat = _root_.Nat.sqrt n.toNat :=
  toNat_sqrtWith ..

end Nat

/-- `Nat.gcd x.toNat y.toNat`, by `GNat.gcdWith`: half-gcd from `half` limbs of the smaller. -/
public def gcdWith (half : _root_.Nat) (x y : UInt64Array) : UInt64Array :=
  (GNat.gcdWith half (Limbs64.toGNat x) (Limbs64.toGNat y)).limbs

public theorem toNat_gcdWith (half : _root_.Nat) (x y : UInt64Array) :
    (gcdWith half x y).toNat = _root_.Nat.gcd x.toNat y.toNat := by
  rw [gcdWith]
  show natLimbs64.val _ = _
  rw [GNat.val_limbs, GNat.toNat_gcdWith, Limbs64.toNat_toGNat, Limbs64.toNat_toGNat]

/-- `Nat.gcd a.toNat b.toNat`. -/
public def Num.gcd (a b : UInt64Array) : UInt64Array := gcdWith config.gcdHalf a b

@[simp] public theorem Num.toNat_gcd (a b : UInt64Array) :
    (Num.gcd a b).toNat = _root_.Nat.gcd a.toNat b.toNat :=
  toNat_gcdWith ..

/--
`sqrtRem` on `MPN.Nat`: on two words by `sqrtRem2`, else by Zimmermann's recursion with the remainder
from the recursion's (`Bridge.sqrtRemZ`).
-/
def sqrtRemN (x : MPN.W64.Nat) : MPN.W64.Nat × MPN.W64.Nat :=
  if Limbs64.fits2 x then
    let p := sqrtRem2 (Limbs64.hi x) (Limbs64.lo x)
    (.small p.1, GNat.wideOf p.2.1 p.2.2)
  else
    match x with
    | .small w => Bridge.sqrtRem (Nat.sqrtWith 1 1) (.small w)
    | .large a h =>
      if a.size ≤ 2 * config.sqrtBase then
        let p := SqrtIn.sqrtRemIn UInt64Array config.toom div32RecipU div2RowsU a
        (Limbs64.toGNat p.1, Limbs64.toGNat p.2)
      else Limbs64.bridge64.sqrtRemZ Nat.sqrtBaseN config.sqrtBase config.sqrtRemRenorm (.large a h)

private theorem toNat_sqrtRemN (x : MPN.W64.Nat) :
    (sqrtRemN x).1.toNat = _root_.Nat.sqrt x.toNat ∧
      (sqrtRemN x).2.toNat = x.toNat - _root_.Nat.sqrt x.toNat * _root_.Nat.sqrt x.toNat := by
  unfold sqrtRemN
  split
  · rename_i hf
    obtain ⟨h₁, h₂⟩ := sqrtRem2_spec (Limbs64.hi x) (Limbs64.lo x)
    rw [Limbs64.val_two x hf] at h₁ h₂
    exact ⟨by dsimp only; rw [GNat.toNat_small, h₁], by dsimp only; rw [GNat.toNat_wideOf, h₂]⟩
  · cases x with
    | small w =>
      exact Bridge.toNat_sqrtRem (Nat.sqrtWith 1 1) (Nat.toNat_sqrtWith 1 1) _
    | large a h =>
      dsimp only
      split
      · have h := SqrtIn.sqrtRemIn_spec (A := UInt64Array) config.toom div32RecipU div2RowsU a
        rw [Limbs64.toNat_toGNat, Limbs64.toNat_toGNat]
        simp only [UInt64Array.toNat_eq_valAt]
        exact h
      exact Limbs64.bridge64.toNat_sqrtRemZ Nat.sqrtBaseN config.sqrtBase config.sqrtRemRenorm
        (fun N _ _ _ _ _ => Nat.sqrtBaseN_spec N)
        _ (by show NatLimbs.val a ≠ 0; have := h.2; lia)

/-- `sqrtRem` by Zimmermann's recursion down to roots of one limb (`sqrtRemN`). -/
def sqrtRemZ (a : UInt64Array) : UInt64Array × UInt64Array :=
  let p := sqrtRemN (Limbs64.toGNat a)
  (p.1.limbs, p.2.limbs)

private theorem toNat_sqrtRemZ (a : UInt64Array) :
    (sqrtRemZ a).1.toNat = _root_.Nat.sqrt a.toNat ∧
      (sqrtRemZ a).2.toNat = a.toNat - _root_.Nat.sqrt a.toNat * _root_.Nat.sqrt a.toNat := by
  have h := toNat_sqrtRemN (Limbs64.toGNat a)
  rw [Limbs64.toNat_toGNat] at h
  simp only [sqrtRemZ]
  rw [show ∀ x : MPN.W64.Nat, x.limbs.toNat = x.toNat from GNat.val_limbs]
  rw [show ∀ x : MPN.W64.Nat, x.limbs.toNat = x.toNat from GNat.val_limbs]
  exact h

/--
`(⌊√a⌋, a - ⌊√a⌋²)` on arrays, like GMP's `mpn_sqrtrem`: on words for three or four limbs with a
nonzero top limb (`SqrtSmall.sqrtRemSmall`), by Zimmermann's recursion in place
(`SqrtIn.sqrtRemIn`) up to `2 config.sqrtBase` limbs, else by the recursion on numbers, with the
remainder from the recursion's (`Bridge.sqrtRemZ`).
-/
public def sqrtRem (a : UInt64Array) : UInt64Array × UInt64Array :=
  if 3 ≤ a.size && a.size ≤ 4 then SqrtSmall.sqrtRemSmallOr UInt64Array sqrtRemZ a
  else if 4 < a.size && a.size ≤ 2 * config.sqrtBase then
    SqrtIn.sqrtRemIn UInt64Array config.toom div32RecipU div2RowsU a
  else sqrtRemZ a

public theorem toNat_sqrtRem (a : UInt64Array) :
    (sqrtRem a).1.toNat = _root_.Nat.sqrt a.toNat ∧
      (sqrtRem a).2.toNat = a.toNat - _root_.Nat.sqrt a.toNat * _root_.Nat.sqrt a.toNat := by
  unfold sqrtRem
  split
  · have h := toNat_sqrtRemZ a
    simp only [UInt64Array.toNat_eq_valAt] at h ⊢
    exact SqrtSmall.sqrtRemSmallOr_spec sqrtRemZ a h
  split
  · have h := SqrtIn.sqrtRemIn_spec (A := UInt64Array) config.toom div32RecipU div2RowsU a
    simp only [UInt64Array.toNat_eq_valAt]
    exact h
  · exact toNat_sqrtRemZ a

end MPN.W64
