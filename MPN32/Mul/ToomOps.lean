/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN32.Sub
public import MPN32.Mul.Basecase
public import MPN32.Arch.SqrBasecase
public import MPN.Toom.Ops
public import MPN.Toom.Kernels
public import MPN32.Arch.UIntArray
public import MPN32.Basic

/-!
# The operations of the Karatsuba and Toom methods

The instance of `MPN.Toom.ToomOps` on `UInt32Array`. The linear operations are `main`'s generic
kernels (`MPN.Toom.Kernels`), in place on the windows, and so is the middle term of Karatsuba's
method (`MPN.Toom.Mid`). The base cases are the kernels of this library on its slices, which return
new arrays: each applies its kernel and copies the result into the window (`put`). Each checks the
bounds its kernel needs; otherwise it writes the value of its specification with
`LimbArray.writeNat`, which never happens.
-/

open ScalarArray UInt32Array MPN.Toom

namespace MPN.W32

/-! ## Windows -/

/-- The window of `len` limbs of `a` from `o` on, as a library slice. -/
@[inline] public def winL (a : UInt32Array) (o len : Nat) : UInt32Array.Slice :=
  a.toSlice o (o + len)

private theorem winL_spec {a : UInt32Array} {o len : Nat} (h : o + len ≤ a.size) :
    (winL a o len).size = len ∧ MPN.W32.toNat (winL a o len) = a.valAt o len := by
  have hs : (winL a o len).size = len := by rw [winL, UInt32Array.size_toSlice]; lia -filterFacts +splitMatch
  refine ⟨hs, ?_⟩
  rw [toNat_eq_valAt, hs, winL, UInt32Array.array_toSlice, UInt32Array.start_toSlice,
    show min o (min (o + len) a.size) = o by lia -filterFacts +splitMatch]

/-- The value of an array of `n` limbs. -/
private theorem toNat_arr {r : UInt32Array} {n : Nat} (h : r.size = n) :
    MPN.W32.toNat r = r.valAt 0 n := by
  rw [toNat_array_eq_valAt, h]

/-- Writes the low `len` limbs of `r` into the limbs of `d` from `o` on. -/
@[inline] public def put (d : UInt32Array) (o len : Nat) (r : UInt32Array) : UInt32Array :=
  r.copySlice 0 d o len

private theorem getElem!_put {d r : UInt32Array} {o len : Nat} (h : o + len ≤ d.size)
    (hr : len ≤ r.size) (i : Nat) :
    (put d o len r)[i]! = if o ≤ i ∧ i < o + len then r[i - o]! else d[i]! := by
  unfold put
  have hsz : (r.copySlice 0 d o len).size = d.size := by
    rw [UInt32Array.size_copySlice]; lia -filterFacts +splitMatch
  by_cases hi : i < d.size
  · rw [getElem!_eq_getElem _ _ (by rw [hsz]; exact hi), UInt32Array.getElem_copySlice]
    have hmin : min o d.size = o := by lia -filterFacts +splitMatch
    have hmin2 : min len (r.size - 0) = len := by lia -filterFacts +splitMatch
    simp only [hmin, hmin2]
    split
    · rw [ite_eq_right_iff.2 (fun _ => by exfalso; lia -filterFacts +splitMatch), getElem!_eq_getElem _ _ hi]
    · split
      · rw [ite_eq_left_iff.2 (fun _ => by exfalso; lia -filterFacts +splitMatch), getElem!_eq_getElem _ _ (by lia -filterFacts +splitMatch)]
        simp
      · rw [ite_eq_right_iff.2 (fun _ => by exfalso; lia -filterFacts +splitMatch), getElem!_eq_getElem _ _ hi]
  · rw [getElem!_neg (r.copySlice 0 d o len) i (by rw [hsz]; exact hi), getElem!_neg d i hi,
      ite_eq_right_iff.2 (fun _ => by exfalso; lia -filterFacts +splitMatch)]

private theorem put_spec {d r : UInt32Array} {o len : Nat} (h : o + len ≤ d.size)
    (hr : len ≤ r.size) :
    Writes (put d o len r) d o len ∧ (put d o len r).valAt o len = r.valAt 0 len := by
  refine ⟨⟨by show (put d o len r).size = d.size; rw [put, UInt32Array.size_copySlice]; lia -filterFacts +splitMatch,
    fun i hi => ?_⟩, ?_⟩
  · show (put d o len r)[i]! = d[i]!
    rw [getElem!_put h hr]; simp only [show ¬(o ≤ i ∧ i < o + len) by lia -filterFacts +splitMatch, ↓reduceIte]
  · exact valAt_shift (j := o) (i := 0) len fun i hi => by
      rw [getElem!_put h hr, ite_eq_left_iff.2 (fun h' => by exfalso; exact h' (by lia -filterFacts +splitMatch)),
        Nat.add_sub_cancel_left, Nat.zero_add]

/-- The window in a new array of `len` limbs, copied with one `memcpy`. -/
@[inline] public def cut (a : UInt32Array) (o len : Nat) : UInt32Array := a.extract o (o + len)

private theorem cut_spec {a : UInt32Array} {o len : Nat} (h : o + len ≤ a.size) :
    (cut a o len).size = len ∧ MPN.W32.toNat (cut a o len) = a.valAt o len := by
  have hs : (cut a o len).size = len := by rw [cut, UInt32Array.size_extract]; lia -filterFacts +splitMatch
  refine ⟨hs, ?_⟩
  rw [cut, toNat_extract, show o + len - o = len by lia -filterFacts +splitMatch]

/-- The fallback: the value of the specification, when it fits. -/
private theorem fallback (d : UInt32Array) (o len v : Nat) (h : o + len ≤ d.size)
    (hv : v < 2 ^ (32 * len)) :
    Writes (LimbArray.writeNat d o len v) d o len ∧
      LimbArray.valAt (LimbArray.writeNat d o len v) o len = v :=
  ⟨writes_writeNat .., by rw [LimbArray.valAt_writeNat _ _ _ _ h]; exact Nat.mod_eq_of_lt hv⟩

/-! ## The operations -/

/-- `x y`, with the rows over the shorter operand. -/
public def mulBaseT (d : UInt32Array) (o : Nat) (x : UInt32Array) (xo xl : Nat) (y : UInt32Array)
    (yo yl : Nat) : UInt32Array :=
  if o + (xl + yl) ≤ d.size ∧ xo + xl ≤ x.size ∧ yo + yl ≤ y.size then
    put d o (xl + yl)
      (if yl ≤ xl then mulBasecase (winL y yo yl) (winL x xo xl)
       else mulBasecase (winL x xo xl) (winL y yo yl))
  else LimbArray.writeNat d o (xl + yl) (x.valAt xo xl * y.valAt yo yl)

/-- `x²`. -/
public def sqrBaseT (d : UInt32Array) (o : Nat) (x : UInt32Array) (xo xl : Nat) : UInt32Array :=
  if o + (xl + xl) ≤ d.size ∧ xo + xl ≤ x.size then
    put d o (xl + xl)
      (if 2 ≤ xl then sqrBasecase (winL x xo xl) else mulBasecase (winL x xo xl) (winL x xo xl))
  else LimbArray.writeNat d o (xl + xl) (x.valAt xo xl * x.valAt xo xl)

/-! ## Their specifications -/

private theorem toNat_toUInt32 {v : Nat} (h : v < 2 ^ 32) : v.toUInt32.toNat = v := by
  rw [Nat.toUInt32_eq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

/-- The result of a kernel of `len` limbs with value `V`, written into the window. -/
private theorem put_val {d r : UInt32Array} {o len V : Nat} (h : o + len ≤ d.size)
    (hr : r.size = len) (hv : MPN.W32.toNat r = V) :
    Writes (put d o len r) d o len ∧ (put d o len r).valAt o len = V := by
  obtain ⟨w, v⟩ := put_spec h (Nat.le_of_eq hr.symm)
  exact ⟨w, by rw [v, ← toNat_arr hr, hv]⟩

private theorem lt_mul (x y : UInt32Array) (xo xl yo yl : Nat) :
    x.valAt xo xl * y.valAt yo yl < 2 ^ (32 * (xl + yl)) := by
  rw [Nat.mul_add, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (valAt_lt ..) (valAt_lt ..)

public theorem mulBaseT_spec (d : UInt32Array) (o : Nat) (x : UInt32Array) (xo xl : Nat)
    (y : UInt32Array) (yo yl : Nat) (h : o + (xl + yl) ≤ d.size) :
    Writes (mulBaseT d o x xo xl y yo yl) d o (xl + yl) ∧
      (mulBaseT d o x xo xl y yo yl).valAt o (xl + yl) = x.valAt xo xl * y.valAt yo yl := by
  rw [mulBaseT]
  split
  · rename_i hg
    obtain ⟨x₁, x₂⟩ := winL_spec hg.2.1
    obtain ⟨y₁, y₂⟩ := winL_spec hg.2.2
    by_cases hyx : yl ≤ xl
    · simp only [hyx, ↓reduceIte]
      exact put_val h (by rw [size_mulBasecase, x₁, y₁]; lia -filterFacts +splitMatch)
        (by rw [toNat_mulBasecase, x₂, y₂, Nat.mul_comm])
    · simp only [hyx, ↓reduceIte]
      exact put_val h (by rw [size_mulBasecase, x₁, y₁]) (by rw [toNat_mulBasecase, x₂, y₂])
  · exact fallback _ _ _ _ h (lt_mul ..)

public theorem sqrBaseT_spec (d : UInt32Array) (o : Nat) (x : UInt32Array) (xo xl : Nat)
    (h : o + (xl + xl) ≤ d.size) :
    Writes (sqrBaseT d o x xo xl) d o (xl + xl) ∧
      (sqrBaseT d o x xo xl).valAt o (xl + xl) = x.valAt xo xl * x.valAt xo xl := by
  rw [sqrBaseT]
  split
  · rename_i hg
    obtain ⟨x₁, x₂⟩ := winL_spec hg.2
    by_cases h2 : 2 ≤ xl
    · simp only [h2, ↓reduceIte]
      exact put_val h (by rw [(sqrBasecase_spec _).1, x₁]) (by rw [(sqrBasecase_spec _).2, x₂])
    · simp only [h2, ↓reduceIte]
      exact put_val h (by rw [size_mulBasecase, x₁]) (by rw [toNat_mulBasecase, x₂])
  · exact fallback _ _ _ _ h (lt_mul ..)

/--
The operations of `ToomOps` on 32-bit limbs beyond `main`'s kernels: Karatsuba's middle term and
the products below the thresholds. `MPN.Toom.toomOpsW` gives the rest.
-/
public instance toomBase32 : ToomBase UInt32Array UInt32 where
  w_ge := by show 32 ≤ 32; decide
  mid := WordArray.midW
  mid_spec := WordArray.midW_spec
  mulBase := mulBaseT
  mulBase_spec := mulBaseT_spec
  sqrBase := sqrBaseT
  sqrBase_spec := sqrBaseT_spec

end MPN.W32
