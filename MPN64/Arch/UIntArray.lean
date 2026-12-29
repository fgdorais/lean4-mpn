/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ScalarArray.UInt32
public import ScalarArray.UInt64
public import MPN64.Arch.UInt
public import MPN.LimbArray
public import MPN.WordArray
public import ScalarArray.Notation
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2

/-!
# Limb arrays

-/

open ScalarArray

/-! ## `UInt32Array` -/

/-! ## `UInt64Array` -/

/-- Arrays of 64-bit limbs, for the limb-width-independent parts of `main`. -/
public instance limbArray64 : MPN.LimbArray UInt64Array UInt64 where
  w := 64
  w_pos := by decide
  size a := a.size
  get a i := a[i]!
  val x := x.toNat
  val_lt x := x.toNat_lt
  set a i v := a.set! i (UInt64.ofNat v)
  size_set a i v := UInt64Array.size_set! ..
  get_set_ne a i v j h := by
    show (a.set! i _)[j]! = a[j]!
    rw [UInt64Array.getElem!_eq_getElem!_toArray, UInt64Array.getElem!_eq_getElem!_toArray,
      UInt64Array.toArray_set!]
    have := a.size_toArray
    grind
  val_get_set_self a i v h := by
    show (a.set! i _)[i]!.toNat = _
    rw [UInt64Array.getElem!_eq_getElem!_toArray, UInt64Array.toArray_set!]
    have := a.size_toArray
    have : (a.toArray.set! i (UInt64.ofNat v))[i]! = UInt64.ofNat v := by grind
    rw [this, UInt64.toNat_ofNat']

namespace ScalarArray.UInt64Array

/--
The natural number whose little-endian base `2⁶⁴` limbs are `a[lo], …, a[lo + n - 1]`, where
the limbs past the end of `a` are zero.
-/
@[expose] public def valAt (a : UInt64Array) (lo n : Nat) : Nat := MPN.LimbArray.valAt a lo n

@[simp] public theorem valAt_zero (a : UInt64Array) (lo : Nat) : a.valAt lo 0 = 0 :=
  MPN.LimbArray.valAt_zero a lo

public theorem valAt_succ (a : UInt64Array) (lo n : Nat) :
    a.valAt lo (n + 1) = a[lo]!.toNat + 2 ^ 64 * a.valAt (lo + 1) n :=
  MPN.LimbArray.valAt_succ a lo n

@[simp] public theorem valAt_one (a : UInt64Array) (lo : Nat) : a.valAt lo 1 = a[lo]!.toNat := by
  simp [valAt_succ]

public theorem valAt_lt (a : UInt64Array) (lo n : Nat) : a.valAt lo n < 2 ^ (64 * n) :=
  MPN.LimbArray.valAt_lt a lo n

/-- `valAt` only depends on the limbs it reads. -/
public theorem valAt_congr {a b : UInt64Array} {lo : Nat} (n : Nat)
    (h : ∀ i, lo ≤ i → i < lo + n → a[i]! = b[i]!) : a.valAt lo n = b.valAt lo n :=
  MPN.LimbArray.valAt_congr n h

/-- Splits `valAt` into its low `m` limbs and the `k` limbs above them. -/
public theorem valAt_add (a : UInt64Array) (lo m k : Nat) :
    a.valAt lo (m + k) = a.valAt lo m + 2 ^ (64 * m) * a.valAt (lo + m) k :=
  MPN.LimbArray.valAt_add a lo m k

/-- The natural number whose little-endian base `2⁶⁴` limbs are the elements of `a`. -/
@[expose] public def toNat (a : UInt64Array) : Nat := a.valAt 0 a.size

public theorem toNat_eq_valAt (a : UInt64Array) : a.toNat = a.valAt 0 a.size := by
  rw [toNat]

public theorem getElem!_eq_getElem (a : UInt64Array) (i : Nat) (h : i < a.size) :
    a[i]! = a[i] := by
  rw [getElem!_eq_getElem!_toArray, getElem_eq_getElem_toArray]
  simp [h]

public theorem getElem!_set! (a : UInt64Array) (i j : Nat) (v : UInt64) :
    (a.set! i v)[j]! = if i = j ∧ i < a.size then v else a[j]! := by
  rw [getElem!_eq_getElem!_toArray, getElem!_eq_getElem!_toArray, toArray_set!]
  have := a.size_toArray
  grind

@[simp] public theorem getElem!_set!_self (a : UInt64Array) (i : Nat) (v : UInt64)
    (h : i < a.size) : (a.set! i v)[i]! = v := by
  rw [getElem!_set!]
  simp [h]

public theorem getElem!_set!_of_ne (a : UInt64Array) {i j : Nat} (v : UInt64) (h : i ≠ j) :
    (a.set! i v)[j]! = a[j]! := by
  rw [getElem!_set!]
  simp [h]

/-- The natural number whose little-endian base `2⁶⁴` limbs are the elements of `s`. -/
public def Slice.toNat (s : UInt64Array.Slice) : Nat := s.array.valAt s.start s.size

public theorem Slice.toNat_eq_valAt (s : UInt64Array.Slice) :
    s.toNat = s.array.valAt s.start s.size := by
  rw [Slice.toNat]

public theorem Slice.getElem_eq_getElem! (s : UInt64Array.Slice) (i : Nat) (h : i < s.size) :
    s[i] = s.array[s.start + i]! := by
  have := s.stop_le_array_size
  rw [Slice.getElem_eq, getElem!_eq_getElem _ _ (by rw [Slice.size_eq] at h; lia)]

/-! ### `USize` arithmetic -/

public theorem getElem!_uset (a : UInt64Array) (i : USize) (v : UInt64) (h : i.toNat < a.size)
    (j : Nat) : (a.uset i v h)[j]! = if i.toNat = j then v else a[j]! := by
  rw [getElem!_eq_getElem!_toArray, getElem!_eq_getElem!_toArray, toArray_uset]
  have := a.size_toArray
  grind

/-! ### Slices with `USize` bounds -/

/--
A region of a `UInt64Array` with `USize` bounds: the elements from index `start` up to, but not
including, `stop`. Since `stop` is a `USize`, so is every index of the region, and indexing it
needs no `Nat` arithmetic.
-/
public structure USlice where
  /-- The underlying array. -/
  array : UInt64Array
  /-- The starting index of the slice (inclusive). -/
  start : USize
  /-- The ending index of the slice (exclusive). -/
  stop : USize
  /-- The starting index is no later than the ending index. -/
  start_le_stop : start ≤ stop
  /-- The ending index is no later than the end of the array. -/
  stop_le_size : stop.toNat ≤ array.size

namespace USlice

/-- The number of elements of the slice. -/
@[inline, expose] public def size (s : USlice) : USize := s.stop - s.start

public theorem toNat_size (s : USlice) : s.size.toNat = s.stop.toNat - s.start.toNat :=
  USize.toNat_sub_of_le _ _ s.start_le_stop

/-- The index in the array of element `i` of the slice. -/
public theorem toNat_start_add (s : USlice) {i : USize} (h : i < s.size) :
    (s.start + i).toNat = s.start.toNat + i.toNat := by
  have := s.toNat_size
  have := USize.lt_iff_toNat_lt.1 h
  have := USize.le_iff_toNat_le.1 s.start_le_stop
  have := s.stop.toNat_lt_size
  exact USize.toNat_add_of_lt (by lia)

/-- The element at index `i` of the slice, counted from the start of the slice. -/
@[inline, expose] public def get (s : USlice) (i : USize) (h : i < s.size) : UInt64 :=
  s.array.uget (s.start + i) (by
    have := s.toNat_start_add h
    have := s.toNat_size
    have := USize.lt_iff_toNat_lt.1 h
    have := s.stop_le_size
    lia)

public instance : GetElem USlice USize UInt64 fun s i => i < s.size where
  getElem s i h := s.get i h

public theorem getElem_eq_getElem! (s : USlice) (i : USize) (h : i < s.size) :
    s[i] = s.array[s.start.toNat + i.toNat]! := by
  have := s.toNat_start_add h
  have := s.toNat_size
  have := USize.lt_iff_toNat_lt.1 h
  have := s.stop_le_size
  show s.array[s.start + i]'(by lia) = _
  rw [getElem_usize, getElem!_eq_getElem _ _ (by lia)]
  congr 1

/-- The natural number whose little-endian base `2⁶⁴` limbs are the elements of `s`. -/
public def toNat (s : USlice) : Nat := s.array.valAt s.start.toNat s.size.toNat

public theorem toNat_eq_valAt (s : USlice) : s.toNat = s.array.valAt s.start.toNat s.size.toNat :=
  by rw [toNat]

end USlice

/--
The whole of `a` as a `USlice`. An array has fewer than `USize.size` elements, since `USize` can
address all memory; were it not so, the slice would only have the first `a.size % USize.size`.
-/
@[inline, expose] public def toUSlice (a : UInt64Array) : USlice where
  array := a
  start := 0
  stop := a.usize
  start_le_stop := USize.le_iff_toNat_le.2 (by simp)
  stop_le_size := by simp [usize, Nat.mod_le]

/--
The elements of `a` from index `start` up to, but not including, `stop`, as a `USlice`. Bounds past
the end of `a` are clamped to it, and a `start` past `stop` to `stop`.
-/
@[inline, expose] public def uslice (a : UInt64Array) (start stop : USize) : USlice :=
  let stop' := if stop.toNat ≤ a.size then stop else a.usize
  { array := a
    start := min start stop'
    stop := stop'
    start_le_stop := USize.min_le_right ..
    stop_le_size := by
      simp only [stop']
      split
      · assumption
      · simp [usize, Nat.mod_le] }

public theorem uslice_start (a : UInt64Array) (start stop : USize) (h₁ : start ≤ stop)
    (h₂ : stop.toNat ≤ a.size) : (a.uslice start stop).start = start := by
  simp only [uslice, h₂, ↓reduceIte]
  apply USize.le_antisymm (USize.min_le_left ..)
  exact USize.le_iff_toNat_le.2 (by rw [USize.toNat_min]; have := USize.le_iff_toNat_le.1 h₁; lia)

public theorem uslice_stop (a : UInt64Array) (start stop : USize) (h : stop.toNat ≤ a.size) :
    (a.uslice start stop).stop = stop := by
  simp [uslice, h]

public theorem toUSlice_toNat (a : UInt64Array) (h : a.size < USize.size) :
    a.toUSlice.toNat = a.toNat := by
  rw [USlice.toNat_eq_valAt, toNat_eq_valAt]
  simp [toUSlice, USlice.size, usize, Nat.mod_eq_of_lt h]

/-! ### Loops over `USize` indices -/

/--
The bounds of a loop over limbs `rs` to `rs + n - 1` of `arr`: they are limbs of `arr`, and their
indices do not overflow.
-/
public abbrev LoopBound (arr : UInt64Array) (rs n : USize) : Prop :=
  rs.toNat + n.toNat ≤ arr.size ∧ rs.toNat + n.toNat < USize.size

public theorem LoopBound.of_uset {arr : UInt64Array} {rs n : USize} (hr : LoopBound arr rs n)
    (i : USize) (v : UInt64) (h) : LoopBound (arr.uset i v h) rs n := by
  simp only [LoopBound, size_uset] at hr ⊢
  exact hr

public theorem LoopBound.toNat_add {arr : UInt64Array} {rs n j : USize} (hr : LoopBound arr rs n)
    (h : j < n) : (rs + j).toNat = rs.toNat + j.toNat := by
  have := USize.lt_iff_toNat_lt.1 h
  exact USize.toNat_add_of_lt (by lia -filterFacts)

public theorem LoopBound.uset_bound {arr : UInt64Array} {rs n j : USize}
    (hr : LoopBound arr rs n) (h : j < n) : (rs + j).toNat < arr.size := by
  have := USize.lt_iff_toNat_lt.1 h
  rw [hr.toNat_add h]
  lia -filterFacts

public theorem uget_eq_getElem! (a : UInt64Array) (i : USize) (h : i.toNat < a.size) :
    a.uget i h = a[i.toNat]! := by
  show a[i] = _
  rw [getElem_usize, getElem!_eq_getElem]

/-- `valAt` does not see a `uset` outside the limbs it reads. -/
public theorem valAt_uset_of (a : UInt64Array) (i : USize) (v : UInt64) (h : i.toNat < a.size)
    (lo n : Nat) (hi : i.toNat < lo ∨ lo + n ≤ i.toNat) :
    (a.uset i v h).valAt lo n = a.valAt lo n :=
  valAt_congr _ fun k h₁ h₂ => by
    rw [getElem!_uset]
    simp only [show ¬(i.toNat = k) by lia, ↓reduceIte]

/-- The first `n` limbs of `r`, for `n ≤ r.size`, as a loop bound. -/
public theorem USlice.loopBound (r : USlice) {n : USize} (hn : n ≤ r.size) :
    LoopBound r.array r.start n := by
  have := r.toNat_size
  have := USize.le_iff_toNat_le.1 hn
  have := USize.le_iff_toNat_le.1 r.start_le_stop
  have := r.stop.toNat_lt_size
  have := r.stop_le_size
  constructor <;> lia

/-! ### Sub-slices -/

/--
The elements of `s` from index `i` up to, but not including, `j`, as a `USlice` of the same array.
Bounds past the end of `s` are clamped to it, and an `i` past `j` to `j`.
-/
@[inline, expose] public def USlice.slice (s : USlice) (i j : USize) : USlice :=
  let j' := min j s.size
  let i' := min i j'
  { array := s.array
    start := s.start + i'
    stop := s.start + j'
    start_le_stop := by
      have := s.toNat_size
      have := s.stop.toNat_lt_size
      have := USize.le_iff_toNat_le.1 s.start_le_stop
      have hj : j'.toNat ≤ s.size.toNat := by simp only [j', USize.toNat_min]; lia
      have hi : i'.toNat ≤ j'.toNat := by simp only [i', USize.toNat_min]; lia
      rw [USize.le_iff_toNat_le, USize.toNat_add_of_lt (by lia), USize.toNat_add_of_lt (by lia)]
      lia
    stop_le_size := by
      have := s.toNat_size
      have := s.stop.toNat_lt_size
      have := s.stop_le_size
      have := USize.le_iff_toNat_le.1 s.start_le_stop
      have hj : j'.toNat ≤ s.size.toNat := by simp only [j', USize.toNat_min]; lia
      rw [USize.toNat_add_of_lt (by lia)]
      lia }

@[simp] public theorem USlice.array_slice (s : USlice) (i j : USize) :
    (s.slice i j).array = s.array := rfl

public theorem USlice.start_slice (s : USlice) {i j : USize} (hij : i.toNat ≤ j.toNat)
    (hj : j.toNat ≤ s.size.toNat) : (s.slice i j).start.toNat = s.start.toNat + i.toNat := by
  have := s.toNat_size
  have := s.stop.toNat_lt_size
  have := USize.le_iff_toNat_le.1 s.start_le_stop
  simp only [slice]
  rw [USize.toNat_add_of_lt (by rw [USize.toNat_min, USize.toNat_min]; lia),
    USize.toNat_min, USize.toNat_min]
  lia

public theorem USlice.stop_slice (s : USlice) {j : USize} (i : USize)
    (hj : j.toNat ≤ s.size.toNat) : (s.slice i j).stop.toNat = s.start.toNat + j.toNat := by
  have := s.toNat_size
  have := s.stop.toNat_lt_size
  have := USize.le_iff_toNat_le.1 s.start_le_stop
  simp only [slice]
  rw [USize.toNat_add_of_lt (by rw [USize.toNat_min]; lia), USize.toNat_min]
  lia

public theorem USlice.size_slice (s : USlice) {i j : USize} (hij : i.toNat ≤ j.toNat)
    (hj : j.toNat ≤ s.size.toNat) : (s.slice i j).size.toNat = j.toNat - i.toNat := by
  rw [(s.slice i j).toNat_size, s.stop_slice i hj, s.start_slice hij hj]
  lia

public theorem USlice.toNat_slice (s : USlice) {i j : USize} (hij : i.toNat ≤ j.toNat)
    (hj : j.toNat ≤ s.size.toNat) :
    (s.slice i j).toNat = s.array.valAt (s.start.toNat + i.toNat) (j.toNat - i.toNat) := by
  rw [toNat_eq_valAt, s.start_slice hij hj, s.size_slice hij hj, array_slice]

/-- The low `m` of `n` limbs of a value: its residue modulo `2^(64 m)`. -/
public theorem valAt_mod (a : UInt64Array) (lo : Nat) {m n : Nat} (h : m ≤ n) :
    a.valAt lo m = a.valAt lo n % 2 ^ (64 * m) :=
  MPN.LimbArray.valAt_mod a lo h

/-- The same bounds on another array of the same size, such as the result of writing to `s`. -/
@[inline, expose] public def USlice.reseat (s : USlice) (arr : UInt64Array)
    (h : arr.size = s.array.size) : USlice where
  array := arr
  start := s.start
  stop := s.stop
  start_le_stop := s.start_le_stop
  stop_le_size := h ▸ s.stop_le_size

@[simp] public theorem USlice.array_reseat (s : USlice) (arr : UInt64Array) (h) :
    (s.reseat arr h).array = arr := rfl

@[simp] public theorem USlice.start_reseat (s : USlice) (arr : UInt64Array) (h) :
    (s.reseat arr h).start = s.start := rfl

@[simp] public theorem USlice.size_reseat (s : USlice) (arr : UInt64Array) (h) :
    (s.reseat arr h).size = s.size := rfl

@[simp] public theorem start_toUSlice (a : UInt64Array) : a.toUSlice.start = 0 := rfl

@[simp] public theorem array_toUSlice (a : UInt64Array) : a.toUSlice.array = a := rfl

public theorem size_toUSlice (a : UInt64Array) (h : a.size < USize.size) :
    a.toUSlice.size.toNat = a.size := by
  simp [toUSlice, USlice.size, usize, Nat.mod_eq_of_lt h]

/-! ### In-place loops

`foldUInPlace n f arr rs hr j b` replaces limbs `rs + j` to `rs + n - 1` of `arr` while threading
an accumulator: limb `rs + j` holding `x` becomes `(f j hj x b).1`, and `(f j hj x b).2` is the
next accumulator. Its definition is a loop of `uset`s, which checks that `arr` is exclusive at
every store; its implementation, through `foldUInPlaceThen`, makes `arr` exclusive once and then
stores without checks. That is safe because `f` only sees the limbs, never the array: anything
`f` reads, even another reference to the same array, is the object from before the loop.
-/

/-- Replaces limbs `rs + j` to `rs + n - 1` of `arr` with `f`, threading an accumulator. -/
@[expose] public def foldUInPlace {β : Type} (n : USize)
    (f : (j : USize) → j < n → UInt64 → β → UInt64 × β)
    (arr : UInt64Array) (rs : USize) (hr : LoopBound arr rs n) (j : USize) (b : β) :
    UInt64Array × β :=
  if h : j < n then
    let p := f j h (arr.uget (rs + j) (hr.uset_bound h)) b
    foldUInPlace n f (arr.uset (rs + j) p.1 (hr.uset_bound h)) rs (hr.of_uset ..) (j + 1) p.2
  else
    (arr, b)
termination_by n.toNat - j.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.1 h
  rw [USize.toNat_add_one_of_lt h]
  lia

public theorem foldUInPlace_lt {β : Type} (n : USize)
    (f : (j : USize) → j < n → UInt64 → β → UInt64 × β) (arr : UInt64Array) (rs : USize)
    (hr : LoopBound arr rs n) (j : USize) (b : β) (h : j < n) :
    foldUInPlace n f arr rs hr j b =
      foldUInPlace n f (arr.uset (rs + j) (f j h (arr.uget (rs + j) (hr.uset_bound h)) b).1
        (hr.uset_bound h)) rs (hr.of_uset ..) (j + 1)
        (f j h (arr.uget (rs + j) (hr.uset_bound h)) b).2 := by
  rw [foldUInPlace]
  simp only [h, ↓reduceDIte]

public theorem foldUInPlace_ge {β : Type} (n : USize)
    (f : (j : USize) → j < n → UInt64 → β → UInt64 × β) (arr : UInt64Array) (rs : USize)
    (hr : LoopBound arr rs n) (j : USize) (b : β) (h : ¬j < n) :
    foldUInPlace n f arr rs hr j b = (arr, b) := by
  rw [foldUInPlace]
  simp only [h, ↓reduceDIte]

public theorem size_foldUInPlace {β : Type} (n : USize)
    (f : (j : USize) → j < n → UInt64 → β → UInt64 × β) (arr : UInt64Array) (rs : USize)
    (hr : LoopBound arr rs n) (j : USize) (b : β) :
    (foldUInPlace n f arr rs hr j b).1.size = arr.size := by
  induction arr, hr, j, b using foldUInPlace.induct n f rs with
  | case1 arr hr j b h p ih =>
    rw [foldUInPlace_lt _ _ _ _ _ _ _ h]
    exact ih.trans (size_uset ..)
  | case2 arr hr j b h =>
    rw [foldUInPlace_ge _ _ _ _ _ _ _ h]

/--
`foldUInPlace` followed by `g` on the new array and the last accumulator, which the loop calls
itself instead of returning a pair. `g` also receives a proof that the size is unchanged. The
compiler runs lean4-scalar-arrays' `foldlInPlaceRangeThen` in its place
(`foldUInPlaceThen_eq_lib`), which makes `arr` exclusive once, before the loop, and then stores
without checks.
-/
@[expose]
public def foldUInPlaceThen {β γ : Type} (n : USize)
    (f : (j : USize) → j < n → UInt64 → β → UInt64 × β) (arr : UInt64Array) (rs : USize)
    (hr : LoopBound arr rs n) (j : USize) (b : β)
    (g : (arr' : UInt64Array) → arr'.size = arr.size → β → γ) : γ :=
  g (foldUInPlace n f arr rs hr j b).1 (size_foldUInPlace ..) (foldUInPlace n f arr rs hr j b).2

public theorem foldUInPlaceThen_eq {β γ : Type} (n : USize)
    (f : (j : USize) → j < n → UInt64 → β → UInt64 × β) (arr : UInt64Array) (rs : USize)
    (hr : LoopBound arr rs n) (j : USize) (b : β)
    (g : (arr' : UInt64Array) → arr'.size = arr.size → β → γ) :
    foldUInPlaceThen n f arr rs hr j b g =
      g (foldUInPlace n f arr rs hr j b).1 (size_foldUInPlace ..)
        (foldUInPlace n f arr rs hr j b).2 := by
  rw [foldUInPlaceThen]

/-! ### The compiled loops

The loops above are plain recursions of `uget` and `uset`, which the proofs are about. The
compiler runs the in-place folds of lean4-scalar-arrays in their place, through `@[csimp]`
lemmas: the fold over the `USize` range `[rs + j, rs + n)`, with its index shifted by `j`.
-/

private theorem uset_eq_set (a : UInt64Array) (i : USize) (v : UInt64) (h) (m : Nat)
    (hm : i.toNat = m) : a.uset i v h = a.set m v (hm ▸ h) := by
  subst hm; rfl

private theorem uget_eq_get (a : UInt64Array) (i : USize) (h) (m : Nat) (hm : i.toNat = m) :
    a.uget i h = a[m]'(hm ▸ h) := by
  subst hm; rfl

public theorem toNat_shift {n j₀ k : USize} (h : j₀ < n) (hk : k.toNat < (n - j₀).toNat) :
    (j₀ + k).toNat = j₀.toNat + k.toNat ∧ j₀ + k < n := by grind

private theorem toNat_toUSize_of_le {n j₀ : USize} (_h : j₀ < n) {k : Nat}
    (hk : k ≤ (n - j₀).toNat) : k.toUSize.toNat = k := by grind

/-- The slice loop of the range fold from index `k` is `foldUInPlace` from `j₀ + k`. -/
private theorem rangeLoop_eq {β : Type} (n : USize)
    (f : (j : USize) → j < n → UInt64 → β → UInt64 × β) (rs j₀ : USize) (hj₀ : j₀ < n)
    (N : Nat) (hN : N = (n - j₀).toNat)
    (f' : (k : USize) → k.toNat < N → UInt64 → β → UInt64 × β)
    (hf : ∀ k hk h', f' k hk = f (j₀ + k) h') (k : Nat) (hkN : k ≤ N) :
    ∀ (s : UInt64Array.Slice) (hs : s.size = N) (_ : s.start = (rs + j₀).toNat)
      (hr : LoopBound s.array rs n) (b : β),
      ((Slice.foldlInPlace.loop N f' s hs k b).1.array, (Slice.foldlInPlace.loop N f' s hs k b).2) =
        foldUInPlace n f s.array rs hr (j₀ + k.toUSize) b := by
  subst hN
  have hsub : (n - j₀).toNat = n.toNat - j₀.toNat := USize.toNat_sub_of_le _ _ (USize.le_of_lt hj₀)
  have h₀ := USize.lt_iff_toNat_lt.1 hj₀
  have hn := n.toNat_lt_size
  induction hd : (n - j₀).toNat - k generalizing k with
  | zero =>
    intro s hs _ hr b
    rw [Slice.foldlInPlace.loop, dite_eq_right (by lia), foldUInPlace_ge]
    intro hlt
    have := USize.lt_iff_toNat_lt.1 hlt
    rw [USize.toNat_add_of_lt (by rw [toNat_toUSize_of_le hj₀ hkN]; lia),
      toNat_toUSize_of_le hj₀ hkN] at this
    lia
  | succ d ih =>
    intro s hs hst hr b
    have hk : k < (n - j₀).toNat := by lia
    have hkk := toNat_toUSize_of_le hj₀ (Nat.le_of_lt hk)
    obtain ⟨e, hlt⟩ := toNat_shift hj₀ (k := k.toUSize) (by rw [hkk]; exact hk)
    have hrs : (rs + (j₀ + k.toUSize)).toNat = (rs + j₀).toNat + k := by
      rw [hr.toNat_add hlt, hr.toNat_add hj₀, e, hkk]; lia
    rw [Slice.foldlInPlace.loop, dite_eq_left hk, foldUInPlace_lt _ _ _ _ _ _ _ hlt]
    dsimp only
    rw [hf _ _ hlt]
    have hget : s[k]'(by lia) = s.array.uget (rs + (j₀ + k.toUSize)) (hr.uset_bound hlt) := by
      rw [Slice.getElem_eq, uget_eq_get _ _ _ (s.start + k) (by rw [hrs, hst])]
    simp only [hget]
    have hnext : j₀ + k.toUSize + 1 = j₀ + (k + 1).toUSize := by
      have hk1 := toNat_toUSize_of_le hj₀ (Nat.succ_le_of_lt hk)
      apply USize.toNat_inj.1
      rw [USize.toNat_add_of_lt (by rw [USize.toNat_one, e]; lia), USize.toNat_one, e,
        USize.toNat_add_of_lt (by rw [hk1]; lia), hk1, hkk]
      lia
    rw [hnext]
    refine (ih (k + 1) (by lia) (by lia) _ (by simpa using hs) (by simpa using hst)
      (by simpa [LoopBound] using hr) _).trans ?_
    congr 1
    rw [Slice.array_set, uset_eq_set _ _ _ _ (s.start + k) (by rw [hrs, hst])]

/-- `foldUInPlaceThen` by `foldlInPlaceRangeThen` on `[rs + j, rs + n)`. -/
@[inline, expose] public def foldUInPlaceThenLib {β γ : Type} (n : USize)
    (f : (j : USize) → j < n → UInt64 → β → UInt64 × β) (arr : UInt64Array) (rs : USize)
    (hr : LoopBound arr rs n) (j : USize) (b : β)
    (g : (arr' : UInt64Array) → arr'.size = arr.size → β → γ) : γ :=
  if h : j < n then
    arr.foldlInPlaceRangeThen (rs + j) (n - j) (by
        have h₀ := USize.lt_iff_toNat_lt.1 h
        rw [hr.toNat_add h, USize.toNat_sub_of_le _ _ (USize.le_of_lt h)]; lia -filterFacts) b
      (fun k hk x b => f (j + k) (toNat_shift h hk).2 x b) g
  else g arr rfl b

/--
`foldUInPlaceThen` with an accumulator of two parts by `foldlInPlaceRangeWith2AccThen` on
`[rs + j, rs + n)`, which keeps the parts apart.
-/
@[inline, expose] public def foldUInPlaceThen2Lib {β₁ β₂ γ : Type} (n : USize)
    (f : (j : USize) → j < n → UInt64 → β₁ → β₂ → UInt64 × β₁ × β₂) (arr : UInt64Array) (rs : USize)
    (hr : LoopBound arr rs n) (j : USize) (b₁ : β₁) (b₂ : β₂)
    (g : (arr' : UInt64Array) → arr'.size = arr.size → β₁ → β₂ → γ) : γ :=
  if h : j < n then
    arr.foldlInPlaceRangeWith2AccThen (rs + j) (n - j) (by
        have h₀ := USize.lt_iff_toNat_lt.1 h
        rw [hr.toNat_add h, USize.toNat_sub_of_le _ _ (USize.le_of_lt h)]; lia -filterFacts) b₁ b₂
      (fun k hk x c₁ c₂ => f (j + k) (toNat_shift h hk).2 x c₁ c₂) g
  else g arr rfl b₁ b₂

public theorem foldUInPlaceThen2Lib_eq {β₁ β₂ γ : Type} (n : USize)
    (f : (j : USize) → j < n → UInt64 → β₁ → β₂ → UInt64 × β₁ × β₂) (arr : UInt64Array) (rs : USize)
    (hr : LoopBound arr rs n) (j : USize) (b₁ : β₁) (b₂ : β₂)
    (g : (arr' : UInt64Array) → arr'.size = arr.size → β₁ → β₂ → γ) :
    foldUInPlaceThen2Lib n f arr rs hr j b₁ b₂ g =
      foldUInPlaceThenLib n (fun j h z c => f j h z c.1 c.2) arr rs hr j (b₁, b₂)
        (fun arr' h c => g arr' h c.1 c.2) := by
  unfold foldUInPlaceThen2Lib foldUInPlaceThenLib
  split
  · rw [foldlInPlaceRangeWith2AccThen_eq]
  · rfl

/-- A continuation applied to equal pairs, with the size proof carried along. -/
private theorem g_congr {β γ : Type} {arr : UInt64Array}
    (g : (arr' : UInt64Array) → arr'.size = arr.size → β → γ) {p q : UInt64Array × β}
    (hpq : p = q) (hp : p.1.size = arr.size) : g p.1 hp p.2 = g q.1 (hpq ▸ hp) q.2 := by
  subst hpq; rfl

@[csimp] public theorem foldUInPlaceThen_eq_lib :
    @foldUInPlaceThen = @foldUInPlaceThenLib := by
  funext β γ n f arr rs hr j b g
  rw [foldUInPlaceThen, foldUInPlaceThenLib]
  split
  · rename_i h
    rw [foldlInPlaceRangeThen_eq]
    have h₀ := USize.lt_iff_toNat_lt.1 h
    have hs := USize.toNat_sub_of_le _ _ (USize.le_of_lt h)
    have hrj := hr.toNat_add h
    have := hr.1
    have hN : (arr.toSlice (rs + j).toNat ((rs + j).toNat + (n - j).toNat)).size =
        (n - j).toNat := by
      simp only [size_toSlice]; rw [hrj, hs]; lia
    have e := rangeLoop_eq n f rs j h _ hN
      (fun k hk => f (j + k) (toNat_shift h (by rw [← hN]; exact hk)).2)
      (fun _ _ _ => rfl) 0 (Nat.zero_le _)
      (arr.toSlice (rs + j).toNat ((rs + j).toNat + (n - j).toNat)) rfl
      (by simp only [start_toSlice]; rw [hrj, hs]; lia) (by simpa using hr) b
    simp only [array_toSlice, show (0 : Nat).toUSize = 0 from rfl, USize.add_zero] at e
    exact (g_congr g (Eq.trans rfl e) _).symm
  · rename_i h
    exact g_congr g (foldUInPlace_ge _ _ _ _ _ _ _ h) _

/-! ### The word arrays of `main`

The instances of `main`'s `WordArray` and `WordFolds` on `UInt64Array`, for its loops written for
limbs of any width. Its in-place loop reading other windows of the array it writes,
`foldUInPlace2Then`, runs lean4-scalar-arrays' `foldlInPlace2Then` (`fold2Then_eq` of
`wordFolds64`).
-/

/-- `log2` of a word is `Nat.log2` of its value. -/
public theorem _root_.UInt64.toNat_log2' (x : UInt64) : x.log2.toNat = x.toNat.log2 := by rfl

/--
One limb of a multiply-subtract pass by two limbs: `z - y (x₀ + β x₁) - (c₀ + β c₁)` and the two
limbs of the borrow out. The products and the comparisons with them come first, so that the chain
from one limb to the next is a subtraction and two additions.
-/
@[inline, expose] public def subMul2W (z y x₀ x₁ c₀ c₁ : UInt64) : UInt64 × UInt64 × UInt64 :=
  let lo₀ := y * x₀
  let lo₁ := y * x₁
  let d := z - lo₀
  let e := y.mulh x₀ + (decide (z < lo₀)).toUInt64
  let f := e + lo₁
  let b₂ := (decide (d < c₀)).toUInt64
  let g := f + c₁
  let h := g + b₂
  (d - c₀, h, y.mulh x₁ + (decide (f < lo₁)).toUInt64 + (decide (g < c₁)).toUInt64 +
    (decide (h < b₂)).toUInt64)

private theorem toNat_sub_carry (a b : UInt64) :
    (a - b).toNat + b.toNat = a.toNat + 2 ^ 64 * (decide (a < b)).toUInt64.toNat := by
  have := a.toNat_lt; have := b.toNat_lt
  rw [UInt64.toNat_sub]
  by_cases h : a < b
  · rw [decide_eq_true h]; rw [UInt64.lt_iff_toNat_lt] at h; simp only [Bool.toUInt64]; lia
  · rw [decide_eq_false h]; rw [UInt64.lt_iff_toNat_lt] at h; simp only [Bool.toUInt64]; lia

private theorem toNat_add_carry (a b : UInt64) :
    (a + b).toNat + 2 ^ 64 * (decide (a + b < b)).toUInt64.toNat = a.toNat + b.toNat := by
  have := a.toNat_lt; have := b.toNat_lt
  have e := UInt64.toNat_add a b
  by_cases h : a + b < b
  · rw [decide_eq_true h]; rw [UInt64.lt_iff_toNat_lt, e] at h; simp only [Bool.toUInt64]
    rw [e]; lia
  · rw [decide_eq_false h]; rw [UInt64.lt_iff_toNat_lt, e] at h; simp only [Bool.toUInt64]
    rw [e]; lia

public theorem val_subMul2W (z y x₀ x₁ c₀ c₁ : UInt64) :
    (subMul2W z y x₀ x₁ c₀ c₁).1.toNat + y.toNat * (x₀.toNat + 2 ^ 64 * x₁.toNat) +
        (c₀.toNat + 2 ^ 64 * c₁.toNat) =
      z.toNat + 2 ^ 64 * ((subMul2W z y x₀ x₁ c₀ c₁).2.1.toNat +
        2 ^ 64 * (subMul2W z y x₀ x₁ c₀ c₁).2.2.toNat) := by
  have hy := y.toNat_lt; have hx₀ := x₀.toNat_lt; have hx₁ := x₁.toNat_lt
  -- The products, as two limbs each.
  have m₀ : (y * x₀).toNat + 2 ^ 64 * (y.mulh x₀).toNat = y.toNat * x₀.toNat := by
    rw [UInt64.toNat_mul, UInt64.toNat_mulh]; have := Nat.div_add_mod (y.toNat * x₀.toNat) (2 ^ 64)
    lia
  have m₁ : (y * x₁).toNat + 2 ^ 64 * (y.mulh x₁).toNat = y.toNat * x₁.toNat := by
    rw [UInt64.toNat_mul, UInt64.toNat_mulh]; have := Nat.div_add_mod (y.toNat * x₁.toNat) (2 ^ 64)
    lia
  have hh₀ : (y.mulh x₀).toNat + 2 ≤ 2 ^ 64 := by
    rw [UInt64.toNat_mulh]
    have : y.toNat * x₀.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by lia) (by lia)
    have := Nat.div_le_div_right (c := 2 ^ 64) this
    have : (2 ^ 64 - 1) * (2 ^ 64 - 1) / 2 ^ 64 = 2 ^ 64 - 2 := by decide
    lia
  have e : y.toNat * (x₀.toNat + 2 ^ 64 * x₁.toNat) =
      y.toNat * x₀.toNat + 2 ^ 64 * (y.toNat * x₁.toNat) := by
    rw [Nat.mul_add, Nat.mul_left_comm]
  rw [e, ← m₀, ← m₁]
  simp only [subMul2W]
  -- Each subtraction and addition, with its borrow or carry.
  have s₁ := toNat_sub_carry z (y * x₀)
  have b₁ : (decide (z < y * x₀)).toUInt64.toNat ≤ 1 := by simp only [Bool.toUInt64]; split <;> simp
  have he : (y.mulh x₀ + (decide (z < y * x₀)).toUInt64).toNat =
      (y.mulh x₀).toNat + (decide (z < y * x₀)).toUInt64.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by lia)]
  have a₁ := toNat_add_carry (y.mulh x₀ + (decide (z < y * x₀)).toUInt64) (y * x₁)
  have s₂ := toNat_sub_carry (z - y * x₀) c₀
  have a₂ := toNat_add_carry (y.mulh x₀ + (decide (z < y * x₀)).toUInt64 + y * x₁) c₁
  have a₃ := toNat_add_carry (y.mulh x₀ + (decide (z < y * x₀)).toUInt64 + y * x₁ + c₁)
    (decide (z - y * x₀ < c₀)).toUInt64
  rw [he] at a₁
  have hk : ∀ b : Bool, b.toUInt64.toNat ≤ 1 := fun b => by cases b <;> decide
  have t₁ := hk (decide (y.mulh x₀ + (decide (z < y * x₀)).toUInt64 + y * x₁ < y * x₁))
  have t₂ := hk (decide (y.mulh x₀ + (decide (z < y * x₀)).toUInt64 + y * x₁ + c₁ < c₁))
  have t₃ := hk (decide (y.mulh x₀ + (decide (z < y * x₀)).toUInt64 + y * x₁ + c₁ +
    (decide (z - y * x₀ < c₀)).toUInt64 < (decide (z - y * x₀ < c₀)).toUInt64))
  have t₄ := hk (decide (z - y * x₀ < c₀))
  -- The top limb does not wrap: the whole is below `2¹⁹²`.
  have hz := z.toNat_lt; have hc₀ := c₀.toNat_lt; have hc₁ := c₁.toNat_lt
  have ho := (z - y * x₀ - c₀).toNat_lt
  have hl₀ := (y * x₀).toNat_lt; have hl₁ := (y * x₁).toNat_lt
  have hhh := (y.mulh x₁).toNat_lt
  have hbig : y.toNat * x₁.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by lia) (by lia)
  have hbig₀ : y.toNat * x₀.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by lia) (by lia)
  rw [UInt64.toNat_add (y.mulh x₁ + _ + _), UInt64.toNat_add (y.mulh x₁ + _),
    UInt64.toNat_add (y.mulh x₁)]
  generalize (decide (y.mulh x₀ + (decide (z < y * x₀)).toUInt64 + y * x₁ < y * x₁)).toUInt64 = K₁
    at *
  generalize (decide (y.mulh x₀ + (decide (z < y * x₀)).toUInt64 + y * x₁ + c₁ < c₁)).toUInt64 = K₂
    at *
  generalize (decide (y.mulh x₀ + (decide (z < y * x₀)).toUInt64 + y * x₁ + c₁ +
    (decide (z - y * x₀ < c₀)).toUInt64 < (decide (z - y * x₀ < c₀)).toUInt64)).toUInt64 = K₃ at *
  generalize (decide (z - y * x₀ < c₀)).toUInt64 = B₂ at *
  generalize (decide (z < y * x₀)).toUInt64 = B₁ at *
  generalize (y.mulh x₀ + B₁ + y * x₁ + c₁ + B₂).toNat = H at *
  generalize (y.mulh x₀ + B₁ + y * x₁ + c₁).toNat = G at *
  generalize (y.mulh x₀ + B₁ + y * x₁).toNat = F at *
  generalize (z - y * x₀ - c₀).toNat = O at *
  generalize (z - y * x₀).toNat = D at *
  generalize (y * x₀).toNat = L₀ at *
  generalize (y * x₁).toNat = L₁ at *
  generalize (y.mulh x₀).toNat = H₀ at *
  generalize (y.mulh x₁).toNat = H₁ at *
  generalize y.toNat * x₁.toNat = P₁ at *
  generalize z.toNat = Z at *
  generalize c₀.toNat = C₀ at *
  generalize c₁.toNat = C₁ at *
  generalize B₁.toNat = b₁ at *
  generalize B₂.toNat = b₂ at *
  generalize K₁.toNat = k₁ at *
  generalize K₂.toNat = k₂ at *
  generalize K₃.toNat = k₃ at *
  generalize y.toNat * x₀.toNat = P₀ at *
  have hid : O + (L₀ + 2 ^ 64 * H₀ + 2 ^ 64 * (L₁ + 2 ^ 64 * H₁)) + (C₀ + 2 ^ 64 * C₁) =
      Z + 2 ^ 64 * (H + 2 ^ 64 * (H₁ + k₁ + k₂ + k₃)) := by lia
  have htop : H₁ + k₁ + k₂ + k₃ < 2 ^ 64 := by lia
  rw [Nat.mod_eq_of_lt (a := H₁ + k₁) (by lia), Nat.mod_eq_of_lt (a := H₁ + k₁ + k₂) (by lia),
    Nat.mod_eq_of_lt htop]
  exact hid

/-! ### Results over the memory of a dead array -/

namespace ZerosIn

/-- `d` with its elements `i` to `n - 1` set to zero, in place when `d` is not shared. -/
public def zeroUpTo (d : UInt64Array) (i n : USize) (hn : n.toNat ≤ d.size) : UInt64Array :=
  if h : i < n then
    zeroUpTo (d.uset i 0 (by have := USize.lt_iff_toNat_lt.1 h; lia)) (i + 1) n
      (by simp; exact hn)
  else d
termination_by n.toNat - i.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.1 h
  have : (i + 1).toNat = i.toNat + 1 := by have := n.toNat_lt_size; grind
  lia

public theorem size_zeroUpTo (d : UInt64Array) (i n : USize) (hn) : (zeroUpTo d i n hn).size = d.size := by
  fun_induction zeroUpTo d i n hn <;> simp_all

public theorem getElem_zeroUpTo (d : UInt64Array) (i n : USize) (hn) (j : Nat)
    (h : j < (zeroUpTo d i n hn).size) :
    (zeroUpTo d i n hn)[j] =
      if i.toNat ≤ j ∧ j < n.toNat then 0 else d[j]'(by rw [size_zeroUpTo] at h; exact h) := by
  fun_induction zeroUpTo d i n hn with
  | case1 d i hn hi ih =>
    have hi' := USize.lt_iff_toNat_lt.1 hi
    have e1 : (i + 1).toNat = i.toNat + 1 := by have := n.toNat_lt_size; grind
    have e : zeroUpTo d i n hn = zeroUpTo (d.uset i 0 (by lia)) (i + 1) n (by simp; exact hn) := by
      rw [zeroUpTo, dite_eq_left hi]
    simp only [e] at h ⊢
    rw [ih h]
    simp only [e1, UInt64Array.getElem_uset]
    by_cases e : i.toNat = j
    · subst e; simp; intro; lia
    · by_cases h2 : i.toNat + 1 ≤ j ∧ j < n.toNat
      · simp [h2, show i.toNat ≤ j by lia]
      · simp [h2, e]
        intro h3 h4; lia
  | case2 d i hn hi =>
    have hi' : ¬ i.toNat < n.toNat := fun h' => hi (USize.lt_iff_toNat_lt.2 h')
    have : ¬ (i.toNat ≤ j ∧ j < n.toNat) := by lia
    have e : zeroUpTo d i n hn = d := by rw [zeroUpTo, dite_eq_right hi]
    simp only [e] at h ⊢
    simp [this]

/-- `d` without its elements from `n` on, in place when `d` is not shared. -/
public def shrinkTo (d : UInt64Array) (n : Nat) : UInt64Array :=
  if n < d.size then shrinkTo d.pop n else d
termination_by d.size
decreasing_by simp; lia

/-- `d` with zeros pushed until it has `n` elements. -/
public def growZeros (d : UInt64Array) (n : Nat) : UInt64Array :=
  if d.size < n then growZeros (d.push 0) n else d
termination_by n - d.size
decreasing_by simp; lia

public theorem size_shrinkTo (d : UInt64Array) (n : Nat) : (shrinkTo d n).size = min d.size n := by
  fun_induction shrinkTo d n <;> simp_all <;> lia

public theorem size_growZeros (d : UInt64Array) (n : Nat) : (growZeros d n).size = max d.size n := by
  fun_induction growZeros d n <;> simp_all <;> lia

public theorem getElem_growZeros (d : UInt64Array) (n j : Nat) (h : j < (growZeros d n).size) :
    (growZeros d n)[j] = if hj : j < d.size then d[j] else 0 := by
  fun_induction growZeros d n with
  | case1 d hs ih =>
    rw [ih h]
    by_cases hj : j < d.size
    · simp [hj, show j < d.size + 1 by lia, UInt64Array.getElem_push]
    · by_cases e : j = d.size
      · subst e; simp [UInt64Array.getElem_push]
      · simp [hj, UInt64Array.getElem_push]
  | case2 d hs =>
    simp_all

/--
`n` zero limbs, in the memory of `d` when `d` is not shared and has room for them (`pop`, `set`
and `push` work in place then), and in a new array otherwise. Logically `d` is ignored
(`zerosIn64_eq`). A result that replaces `d`, such as the new value of a variable of the C API,
then reuses its memory instead of allocating.
-/
public def zerosInAux (s : UInt64Array) (n : Nat) : UInt64Array :=
  if s.size < USize.size then growZeros (zeroUpTo s 0 s.usize (UInt64Array.toNat_usize_le s)) n
  else UInt64Array.replicate n 0

public def zerosIn64 (d : UInt64Array) (n : Nat) : UInt64Array := zerosInAux (shrinkTo d n) n

public theorem zerosIn64_eq (d : UInt64Array) (n : Nat) :
    zerosIn64 d n = UInt64Array.replicate n 0 := by
  unfold zerosIn64 zerosInAux
  have hs := size_shrinkTo d n
  generalize shrinkTo d n = s at hs
  by_cases h : s.size < USize.size
  · rw [ite_eq_left h]
    have hu := UInt64Array.toNat_usize_of_lt _ h
    apply UInt64Array.ext_getElem
    · simp [size_growZeros, size_zeroUpTo]; lia
    · intro j h₁ h₂
      simp only [getElem_growZeros, getElem_zeroUpTo, UInt64Array.getElem_replicate, hu]
      split
      · rename_i hj
        rw [size_zeroUpTo] at hj
        simp [hj]
      · rfl
  · rw [ite_eq_right h]

end ZerosIn

/-- The reads, writes and word operations of `UInt64Array`, for the loops of `main`. -/
public instance wordArray64 : MPN.WordArray UInt64Array UInt64 where
  uget a i h := a.uget i h
  uset a i v h := a.uset i v h
  uget_eq a i h := uget_eq_getElem! a i h
  size_uset a i v h := size_uset a i v h
  get_uset a i v h j := getElem!_uset a i v h j
  zeros n := UInt64Array.replicate n 0
  zerosIn := ZerosIn.zerosIn64
  zerosIn_eq := ZerosIn.zerosIn64_eq
  size_zeros n := by show (UInt64Array.replicate n 0).size = n; simp
  val_get_zeros n i := by
    show (UInt64Array.replicate n 0)[i]!.toNat = 0
    rw [UInt64Array.getElem!_eq_getElem!_toArray]
    simp only [UInt64Array.toArray_replicate]
    by_cases hi : i < n
    · simp [hi]
    · simp [hi]; rfl
  val_get_ge a i h := by
    show a[i]!.toNat = 0
    rw [getElem!_neg a i (Nat.not_lt.2 h)]; rfl
  pop a := a.pop
  size_pop a := UInt64Array.size_pop a
  get_pop a i h := by
    replace h : i < a.size - 1 := h
    show a.pop[i]! = a[i]!
    rw [getElem!_eq_getElem _ _ (by rw [UInt64Array.size_pop]; lia),
      getElem!_eq_getElem _ _ (by lia), UInt64Array.getElem_pop]
  extract a i j := a.extract i j
  size_extract a i j := UInt64Array.size_extract a i j
  get_extract a i j k h := by
    replace h : k < (a.extract i j).size := h
    show (a.extract i j)[k]! = a[i + k]!
    rw [getElem!_eq_getElem _ _ h, getElem!_eq_getElem _ _ (by simp at h; lia),
      UInt64Array.getElem_extract]
  zero := 0
  one := 1
  add x y := x + y
  sub x y := x - y
  shl x b := x <<< b
  shr x b := x >>> b
  addh := UInt64.addh
  subh := UInt64.subh
  mul x y := x * y
  mulh := UInt64.mulh
  div2 := UInt64.div2
  div2Rem h l d := let q := UInt64.div2 h l d; (q, l - q * d)
  mulAdd2 y x z c :=
    let p := y * x
    let t := p + c
    (t + z, UInt64.addh (UInt64.addh (y.mulh x) p c) t z)
  ltB x y := decide (x < y)
  eqB x y := x == y
  land x y := x &&& y
  lor x y := x ||| y
  xor x y := x ^^^ y
  log2 x := x.log2.toNat
  ofBool b := b.toUInt64
  subMulB z y x c :=
    let p := y * x
    let t := p + c
    (z - t, UInt64.subh (UInt64.addh (y.mulh x) p c) z t)
  unB h := h
  b0 := 0
  addC x y c := (x + y + c, UInt64.addh (UInt64.addh 0 x y) (x + y) c)
  subC x y c := (x - y - c, UInt64.subh (UInt64.subh 0 x y) (x - y) c)
  addDiffC v x y z c := (v + x + c - 2 - y - z, UInt64.addDiffh v x y z c)
  copyIn d o s so n := s.copySlice so d o n
  subMul2B := subMul2W
  isZero x := x == 0
  ofUSize i := i.toUInt64
  wU := 64
  val_zero := rfl
  val_one := rfl
  val_add x y := UInt64.toNat_add x y
  val_sub x y := by
    show (x - y).toNat = (x.toNat + (2 ^ 64 - y.toNat)) % 2 ^ 64
    rw [UInt64.toNat_sub, Nat.add_comm]
  val_shl x b := by
    show (x <<< b).toNat = x.toNat * 2 ^ (b.toNat % 64) % 2 ^ 64
    rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
  val_shr x b := by
    show (x >>> b).toNat = x.toNat / 2 ^ (b.toNat % 64)
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  val_addh := UInt64.toNat_addh
  val_subh := UInt64.toNat_subh
  val_mul x y := UInt64.toNat_mul x y
  val_mulh := UInt64.toNat_mulh
  val_div2 h l d hd := UInt64.toNat_div2 h l d hd
  val_div2Rem h l d hd := ⟨UInt64.toNat_div2 h l d hd, (UInt64.toNat_div2_rem h l d hd).1⟩
  val_mulAdd2 y x z c := by
    show (y * x + c + z).toNat +
        2 ^ 64 * (UInt64.addh (UInt64.addh (y.mulh x) (y * x) c) (y * x + c) z).toNat =
      y.toNat * x.toNat + z.toNat + c.toNat
    have : y.toNat * x.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by have := y.toNat_lt; lia) (by have := x.toNat_lt; lia)
    have := c.toNat_lt; have := z.toNat_lt
    simp only [UInt64.toNat_addh, UInt64.toNat_mulh, UInt64.toNat_add, UInt64.toNat_mul]
    generalize y.toNat * x.toNat = p at *
    generalize c.toNat = c at *
    generalize z.toNat = z at *
    lia
  val_unB_b0 := rfl
  val_subMulB z y x c := by
    show (z - (y * x + c)).toNat + y.toNat * x.toNat + c.toNat =
      z.toNat + 2 ^ 64 * (UInt64.subh (UInt64.addh (y.mulh x) (y * x) c) z (y * x + c)).toNat
    have : y.toNat * x.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by have := y.toNat_lt; lia) (by have := x.toNat_lt; lia)
    have := c.toNat_lt; have := z.toNat_lt
    simp only [UInt64.toNat_subh, UInt64.toNat_addh, UInt64.toNat_mulh, UInt64.toNat_add,
      UInt64.toNat_sub, UInt64.toNat_mul]
    generalize y.toNat * x.toNat = p at *
    generalize c.toNat = c at *
    generalize z.toNat = z at *
    split <;> lia
  val_addC x y c := by
    show (x + y + c).toNat + 2 ^ 64 * (UInt64.addh (UInt64.addh 0 x y) (x + y) c).toNat =
      x.toNat + y.toNat + c.toNat
    have := x.toNat_lt; have := y.toNat_lt; have := c.toNat_lt
    simp only [UInt64.toNat_addh, UInt64.toNat_add, UInt64.toNat_zero]
    generalize x.toNat = x at *
    generalize y.toNat = y at *
    generalize c.toNat = c at *
    lia
  ltB_iff x y := by
    show decide (x < y) = true ↔ x.toNat < y.toNat
    rw [decide_eq_true_iff, UInt64.lt_iff_toNat_lt]
  val_subC x y c := by
    show (x - y - c).toNat + y.toNat + c.toNat =
      x.toNat + 2 ^ 64 * (UInt64.subh (UInt64.subh 0 x y) (x - y) c).toNat
    have := x.toNat_lt; have := y.toNat_lt; have := c.toNat_lt
    simp only [UInt64.toNat_subh, UInt64.toNat_sub, UInt64.toNat_zero]
    generalize x.toNat = x at *
    generalize y.toNat = y at *
    generalize c.toNat = c at *
    split <;> split <;> lia
  val_addDiffC v x y z c hc := by
    have := UInt64.addDiff_step v x y z c hc
    show (v + x + c - 2 - y - z).toNat + 2 ^ 64 * (UInt64.addDiffh v x y z c).toNat + y.toNat +
        z.toNat + 2 = v.toNat + x.toNat + c.toNat + 2 * 2 ^ 64 ∧
      (UInt64.addDiffh v x y z c).toNat ≤ 3
    exact ⟨by lia, this.2⟩
  size_copyIn d o s so n hd := by
    replace hd : o + n ≤ d.size := hd
    show (s.copySlice so d o n).size = d.size
    rw [UInt64Array.size_copySlice]; lia
  get_copyIn d o s so n i hd hs := by
    replace hd : o + n ≤ d.size := hd
    replace hs : so + n ≤ s.size := hs
    show (s.copySlice so d o n)[i]! = if o ≤ i ∧ i < o + n then s[so + (i - o)]! else d[i]!
    have hm₁ : min o d.size = o := Nat.min_eq_left (by lia)
    have hm₂ : min n (s.size - so) = n := Nat.min_eq_left (by lia)
    by_cases hi : i < d.size
    · rw [getElem!_pos _ i (by rw [UInt64Array.size_copySlice]; lia), UInt64Array.getElem_copySlice]
      simp only [hm₁, hm₂]
      by_cases h₁ : o ≤ i ∧ i < o + n
      · rw [dite_eq_right (by lia), dite_eq_left (by lia), ite_eq_left h₁,
          getElem!_pos s _ (by lia)]
      · rw [ite_eq_right h₁, getElem!_pos d i hi]
        split
        · rfl
        · rw [dite_eq_right (by lia)]
    · rw [getElem!_neg _ i (by rw [UInt64Array.size_copySlice]; lia), getElem!_neg d i hi,
        ite_eq_right (by lia)]
  val_subMul2B := val_subMul2W
  eqB_iff x y := by
    show (x == y) = true ↔ x.toNat = y.toNat
    rw [beq_iff_eq, UInt64.toNat_inj]
  isZero_iff x := by
    show (x == 0) = true ↔ x.toNat = 0
    rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_zero]
  val_ofUSize i := by
    show i.toUInt64.toNat = i.toNat % 2 ^ 64
    grind
  toNat_wU := by
    show (64 : USize).toNat = 64
    grind
  val_land x y := UInt64.toNat_and x y
  val_lor x y := UInt64.toNat_or x y
  val_xor x y := UInt64.toNat_xor x y
  log2_eq x := UInt64.toNat_log2' x
  val_ofBool b := by cases b <;> rfl
  w_ge := by decide

/-- The loop of `foldlInPlace2` from index `k` is `main`'s `foldUInPlace2` from `j₀ + k`. -/
private theorem loop2_eq {β : Type} (n : USize)
    (f : (j : USize) → j < n → UInt64 → UInt64 → β → UInt64 × β) (rs xs ys j₀ : USize)
    (hj₀ : j₀ < n) (k : Nat) (hkN : k ≤ (n - j₀).toNat) :
    ∀ (arr : UInt64Array) (hr : LoopBound arr rs n) (hx : LoopBound arr xs n)
      (hy : LoopBound arr ys n) (hx' hy' hr') (b : β),
      foldlInPlace2.loop (xs + j₀).toNat (ys + j₀).toNat (rs + j₀).toNat (n - j₀).toNat
          (fun k hk => f (j₀ + k) (toNat_shift hj₀ hk).2) arr hx' hy' hr' k b =
        MPN.WordArray.foldUInPlace2 n f arr rs xs ys hr hx hy (j₀ + k.toUSize) b := by
  have hsub : (n - j₀).toNat = n.toNat - j₀.toNat := USize.toNat_sub_of_le _ _ (USize.le_of_lt hj₀)
  have h₀ := USize.lt_iff_toNat_lt.1 hj₀
  have hn := n.toNat_lt_size
  induction hd : (n - j₀).toNat - k generalizing k with
  | zero =>
    intro arr hr hx hy hx' hy' hr' b
    rw [foldlInPlace2.loop, dite_eq_right (by lia), MPN.WordArray.foldUInPlace2]
    rw [dite_eq_right]
    intro hlt
    have := USize.lt_iff_toNat_lt.1 hlt
    rw [USize.toNat_add_of_lt (by rw [toNat_toUSize_of_le hj₀ hkN]; lia),
      toNat_toUSize_of_le hj₀ hkN] at this
    lia
  | succ d ih =>
    intro arr hr hx hy hx' hy' hr' b
    have hk : k < (n - j₀).toNat := by lia
    have hkk := toNat_toUSize_of_le hj₀ (Nat.le_of_lt hk)
    obtain ⟨e, hlt⟩ := toNat_shift hj₀ (k := k.toUSize) (by rw [hkk]; exact hk)
    have off (o : USize) (ho : LoopBound arr o n) :
        (o + (j₀ + k.toUSize)).toNat = (o + j₀).toNat + k := by
      rw [ho.toNat_add hlt, ho.toNat_add hj₀, e, hkk]; lia
    rw [foldlInPlace2.loop, dite_eq_left hk, MPN.WordArray.foldUInPlace2, dite_eq_left hlt]
    simp only [show ∀ (a : UInt64Array) i h, MPN.WordArray.uget a i h = a.uget i h from
        fun _ _ _ => rfl,
      show ∀ (a : UInt64Array) i v h, MPN.WordArray.uset a i v h = a.uset i v h from
        fun _ _ _ _ => rfl]
    have gx := uget_eq_get arr (xs + (j₀ + k.toUSize)) (hx.uset_bound hlt) _ (off xs hx)
    have gy := uget_eq_get arr (ys + (j₀ + k.toUSize)) (hy.uset_bound hlt) _ (off ys hy)
    simp only [gx, gy]
    have hnext : j₀ + k.toUSize + 1 = j₀ + (k + 1).toUSize := by
      have hk1 := toNat_toUSize_of_le hj₀ (Nat.succ_le_of_lt hk)
      apply USize.toNat_inj.1
      rw [USize.toNat_add_of_lt (by rw [USize.toNat_one, e]; lia), USize.toNat_one, e,
        USize.toNat_add_of_lt (by rw [hk1]; lia), hk1, hkk]
      lia
    have su := fun v => uset_eq_set arr (rs + (j₀ + k.toUSize)) v (hr.uset_bound hlt) _ (off rs hr)
    simp only [hnext, su]
    exact ih (k + 1) (by lia) (by lia) _ _ _ _ _ _ _ _

/--
`main`'s `foldUInPlace2Then` by `foldlInPlace2Then` on the windows from `xs + j`, `ys + j`,
`rs + j`.
-/
@[inline, expose] public def foldUInPlace2ThenLib {β γ : Type} (n : USize)
    (f : (j : USize) → j < n → UInt64 → UInt64 → β → UInt64 × β) (arr : UInt64Array)
    (rs xs ys : USize) (hr : LoopBound arr rs n) (hx : LoopBound arr xs n)
    (hy : LoopBound arr ys n) (j : USize) (b : β)
    (g : (arr' : UInt64Array) → arr'.size = arr.size → β → γ) : γ :=
  if h : j < n then
    have hs := USize.toNat_sub_of_le _ _ (USize.le_of_lt h)
    have h₀ := USize.lt_iff_toNat_lt.1 h
    arr.foldlInPlace2Then (xs + j) (ys + j) (rs + j) (n - j)
      (by rw [hx.toNat_add h, hs]; have := hx.1; lia)
      (by rw [hy.toNat_add h, hs]; have := hy.1; lia)
      (by rw [hr.toNat_add h, hs]; have := hr.1; lia) b
      (fun k hk x y b => f (j + k) (toNat_shift h hk).2 x y b) g
  else g arr rfl b


/-- `main`'s plain in-place loop is the one of `UInt64Array`. -/
public theorem foldUInPlace_main {β : Type} (n : USize)
    (f : (j : USize) → j < n → UInt64 → β → UInt64 × β) (arr : UInt64Array) (rs : USize)
    (hr : LoopBound arr rs n) (j : USize) (b : β) :
    MPN.WordArray.foldUInPlace n f arr rs hr j b = foldUInPlace n f arr rs hr j b := by
  induction arr, hr, j, b using foldUInPlace.induct n f rs with
  | case1 arr hr j b h p ih =>
    rw [MPN.WordArray.foldUInPlace, dite_eq_left_of_eq_true (eq_true h), foldUInPlace_lt _ _ _ _ _ _ _ h]
    exact ih
  | case2 arr hr j b h =>
    rw [MPN.WordArray.foldUInPlace, dite_eq_right_of_eq_false (eq_false h), foldUInPlace_ge _ _ _ _ _ _ _ h]

/--
`main`'s `foldUInPlace2x2Then` as an `inplace` program: each step reads limbs `xs + k` and
`ys + k` and writes limbs `rs + k` and `ts + k`, with both accumulators unboxed, and the program
ends with `then`, so that they reach `g` unboxed too (lean4-scalar-arrays#71 asked for this shape
as a fold, #78 for the `then`).
-/
@[inline, expose] public def foldUInPlace2x2ThenLib {β₁ β₂ γ : Type} (n : USize)
    (f₁ : (j : USize) → j < n → UInt64 → UInt64 → β₁ → UInt64 × β₁)
    (f₂ : (j : USize) → j < n → UInt64 → UInt64 → β₂ → UInt64 × β₂) (arr : UInt64Array)
    (rs ts xs ys : USize) (hr : LoopBound arr rs n) (ht : LoopBound arr ts n)
    (hx : LoopBound arr xs n) (hy : LoopBound arr ys n) (j : USize) (b₁ : β₁) (b₂ : β₂)
    (g : (arr' : UInt64Array) → arr'.size = arr.size → β₁ → β₂ → γ) : γ :=
  have := hr.1; have := ht.1; have := hx.1; have := hy.1
  inplace arr do
    for k in j...n with (c₁ := b₁) (c₂ := b₂) do
      let x := arr[xs + k]
      let y := arr[ys + k]
      let (u, d₁) := f₁ k (USize.lt_iff_toNat_lt.2 (by assumption)) x y c₁
      let (v, d₂) := f₂ k (USize.lt_iff_toNat_lt.2 (by assumption)) x y c₂
      arr[rs + k] := u
      arr[ts + k] := v
      c₁ := d₁
      c₂ := d₂
    return (c₁, c₂)
  then fun (c₁, c₂) arr' h => g arr' h c₁ c₂

/-- The loop of `foldUInPlace2x2ThenLib` is `foldUInPlace2x2`, followed by the rest `k`. -/
private theorem run_fold2x2 {β₁ β₂ γ : Type} (n lo : USize)
    (f₁ : (j : USize) → j < n → UInt64 → UInt64 → β₁ → UInt64 × β₁)
    (f₂ : (j : USize) → j < n → UInt64 → UInt64 → β₂ → UInt64 × β₂) (arr₀ : UInt64Array)
    (rs ts xs ys : USize) (hr : LoopBound arr₀ rs n) (ht : LoopBound arr₀ ts n)
    (hx : LoopBound arr₀ xs n) (hy : LoopBound arr₀ ys n)
    (k : β₁ → β₂ → InPlace.Tail arr₀.size γ) :
    ∀ (arr : UInt64Array) (hs : arr.size = arr₀.size) (j : USize) (hlo : lo.toNat ≤ j.toNat)
      (b₁ : β₁) (b₂ : β₂) hr' ht' hx' hy',
      (InPlace.Tail.forIn2From lo n j hlo b₁ b₂ (fun k' _ hk next c₁ c₂ =>
        InPlace.Tail.readThen (xs + k') (hx.uset_bound (USize.lt_iff_toNat_lt.2 hk)) fun x =>
          InPlace.Tail.readThen (ys + k') (hy.uset_bound (USize.lt_iff_toNat_lt.2 hk)) fun y =>
            InPlace.Tail.writeThen (rs + k') (hr.uset_bound (USize.lt_iff_toNat_lt.2 hk))
                (f₁ k' (USize.lt_iff_toNat_lt.2 hk) x y c₁).1
              (InPlace.Tail.writeThen (ts + k') (ht.uset_bound (USize.lt_iff_toNat_lt.2 hk))
                  (f₂ k' (USize.lt_iff_toNat_lt.2 hk) x y c₂).1
                (next (f₁ k' (USize.lt_iff_toNat_lt.2 hk) x y c₁).2
                  (f₂ k' (USize.lt_iff_toNat_lt.2 hk) x y c₂).2))) k).run arr hs =
        (k (MPN.WordArray.foldUInPlace2x2 n f₁ f₂ arr rs ts xs ys hr' ht' hx' hy' j b₁ b₂).2.1
            (MPN.WordArray.foldUInPlace2x2 n f₁ f₂ arr rs ts xs ys hr' ht' hx' hy' j b₁ b₂).2.2).run
          (MPN.WordArray.foldUInPlace2x2 n f₁ f₂ arr rs ts xs ys hr' ht' hx' hy' j b₁ b₂).1
          (Eq.trans (MPN.WordArray.size_foldUInPlace2x2 (A := UInt64Array) ..) hs) := by
  intro arr hs j
  induction hd : n.toNat - j.toNat generalizing arr j with
  | zero =>
    intro hlo b₁ b₂ hr' ht' hx' hy'
    have h : ¬ j < n := fun h => by have := USize.lt_iff_toNat_lt.1 h; lia
    have hf := MPN.WordArray.foldUInPlace2x2.eq_1 n f₁ f₂ arr rs ts xs ys hr' ht' hx' hy' j b₁ b₂
    rw [dite_eq_right_of_eq_false (eq_false h)] at hf
    rw [InPlace.Tail.forIn2From_eq, dite_eq_right_of_eq_false (eq_false h)]
    simp only [hf]
  | succ d ih =>
    intro hlo b₁ b₂ hr' ht' hx' hy'
    have h : j < n := USize.lt_iff_toNat_lt.2 (by lia)
    rw [InPlace.Tail.forIn2From_eq, dite_eq_left_of_eq_true (eq_true h)]
    have hf := MPN.WordArray.foldUInPlace2x2.eq_1 n f₁ f₂ arr rs ts xs ys hr' ht' hx' hy' j b₁ b₂
    rw [dite_eq_left_of_eq_true (eq_true h)] at hf
    simp only [InPlace.Tail.run_readThen, InPlace.Tail.run_writeThen, hf]
    exact ih _ _ _ (by rw [USize.toNat_add_one_of_lt h]; lia) _ _ _ _ _ _ _

/--
Three passes of updates over three windows in one, as an `inplace` program with three loop
variables: `foldUInPlace3Then`.
-/
@[inline, expose] public def foldUInPlace3ThenLib {β₁ β₂ β₃ γ : Type} (n : USize)
    (f₁ : (j : USize) → j < n → UInt64 → β₁ → UInt64 × β₁)
    (f₂ : (j : USize) → j < n → UInt64 → β₂ → UInt64 × β₂)
    (f₃ : (j : USize) → j < n → UInt64 → β₃ → UInt64 × β₃) (arr : UInt64Array)
    (rs ts us : USize) (hr : LoopBound arr rs n) (ht : LoopBound arr ts n)
    (hu : LoopBound arr us n) (j : USize) (b₁ : β₁) (b₂ : β₂) (b₃ : β₃)
    (g : (arr' : UInt64Array) → arr'.size = arr.size → β₁ → β₂ → β₃ → γ) : γ :=
  have := hr.1; have := ht.1; have := hu.1
  inplace arr do
    for k in j...n with (c₁ := b₁) (c₂ := b₂) (c₃ := b₃) do
      let x := arr[rs + k]
      let y := arr[ts + k]
      let z := arr[us + k]
      let (u, d₁) := f₁ k (USize.lt_iff_toNat_lt.2 (by assumption)) x c₁
      let (v, d₂) := f₂ k (USize.lt_iff_toNat_lt.2 (by assumption)) y c₂
      let (w, d₃) := f₃ k (USize.lt_iff_toNat_lt.2 (by assumption)) z c₃
      arr[rs + k] := u
      arr[ts + k] := v
      arr[us + k] := w
      c₁ := d₁
      c₂ := d₂
      c₃ := d₃
    return (c₁, c₂, c₃)
  then fun (c₁, c₂, c₃) arr' h => g arr' h c₁ c₂ c₃

/-- The loop of `foldUInPlace3ThenLib` is `foldUInPlace3`, followed by the rest `k`. -/
private theorem run_fold3 {β₁ β₂ β₃ γ : Type} (n lo : USize)
    (f₁ : (j : USize) → j < n → UInt64 → β₁ → UInt64 × β₁)
    (f₂ : (j : USize) → j < n → UInt64 → β₂ → UInt64 × β₂)
    (f₃ : (j : USize) → j < n → UInt64 → β₃ → UInt64 × β₃) (arr₀ : UInt64Array)
    (rs ts us : USize) (hr : LoopBound arr₀ rs n) (ht : LoopBound arr₀ ts n)
    (hu : LoopBound arr₀ us n) (k : β₁ → β₂ → β₃ → InPlace.Tail arr₀.size γ) :
    ∀ (arr : UInt64Array) (hs : arr.size = arr₀.size) (j : USize) (hlo : lo.toNat ≤ j.toNat)
      (b₁ : β₁) (b₂ : β₂) (b₃ : β₃) hr' ht' hu',
      (InPlace.Tail.forIn3From lo n j hlo b₁ b₂ b₃ (fun k' _ hk next c₁ c₂ c₃ =>
        InPlace.Tail.readThen (rs + k') (hr.uset_bound (USize.lt_iff_toNat_lt.2 hk)) fun x =>
          InPlace.Tail.readThen (ts + k') (ht.uset_bound (USize.lt_iff_toNat_lt.2 hk)) fun y =>
            InPlace.Tail.readThen (us + k') (hu.uset_bound (USize.lt_iff_toNat_lt.2 hk)) fun z =>
              InPlace.Tail.writeThen (rs + k') (hr.uset_bound (USize.lt_iff_toNat_lt.2 hk)) (f₁ k' (USize.lt_iff_toNat_lt.2 hk) x c₁).1
                (InPlace.Tail.writeThen (ts + k') (ht.uset_bound (USize.lt_iff_toNat_lt.2 hk)) (f₂ k' (USize.lt_iff_toNat_lt.2 hk) y c₂).1
                  (InPlace.Tail.writeThen (us + k') (hu.uset_bound (USize.lt_iff_toNat_lt.2 hk)) (f₃ k' (USize.lt_iff_toNat_lt.2 hk) z c₃).1
                    (next (f₁ k' (USize.lt_iff_toNat_lt.2 hk) x c₁).2 (f₂ k' (USize.lt_iff_toNat_lt.2 hk) y c₂).2
                      (f₃ k' (USize.lt_iff_toNat_lt.2 hk) z c₃).2)))) k).run arr hs =
        (k (MPN.WordArray.foldUInPlace3 n f₁ f₂ f₃ arr rs ts us hr' ht' hu' j b₁ b₂ b₃).2.1 (MPN.WordArray.foldUInPlace3 n f₁ f₂ f₃ arr rs ts us hr' ht' hu' j b₁ b₂ b₃).2.2.1
            (MPN.WordArray.foldUInPlace3 n f₁ f₂ f₃ arr rs ts us hr' ht' hu' j b₁ b₂ b₃).2.2.2).run
          (MPN.WordArray.foldUInPlace3 n f₁ f₂ f₃ arr rs ts us hr' ht' hu' j b₁ b₂ b₃).1
          (Eq.trans (MPN.WordArray.size_foldUInPlace3 (A := UInt64Array) ..) hs) := by
  intro arr hs j
  induction hd : n.toNat - j.toNat generalizing arr j with
  | zero =>
    intro hlo b₁ b₂ b₃ hr' ht' hu'
    have h : ¬ j < n := fun h => by have := USize.lt_iff_toNat_lt.1 h; lia
    have hf := MPN.WordArray.foldUInPlace3.eq_1 n f₁ f₂ f₃ arr rs ts us hr' ht' hu' j b₁ b₂ b₃
    rw [dite_eq_right_of_eq_false (eq_false h)] at hf
    rw [InPlace.Tail.forIn3From_eq, dite_eq_right_of_eq_false (eq_false h)]
    simp only [hf]
  | succ d ih =>
    intro hlo b₁ b₂ b₃ hr' ht' hu'
    have h : j < n := USize.lt_iff_toNat_lt.2 (by lia)
    rw [InPlace.Tail.forIn3From_eq, dite_eq_left_of_eq_true (eq_true h)]
    have hf := MPN.WordArray.foldUInPlace3.eq_1 n f₁ f₂ f₃ arr rs ts us hr' ht' hu' j b₁ b₂ b₃
    rw [dite_eq_left_of_eq_true (eq_true h)] at hf
    simp only [InPlace.Tail.run_readThen, InPlace.Tail.run_writeThen, hf]
    exact ih _ _ _ (by rw [USize.toNat_add_one_of_lt h]; lia) _ _ _ _ _ _ _

/--
`foldUInPlace3Chain` in the `inplace` notation: four reads, and three writes each from its own
limb and the limb of the next window.
-/
@[inline, expose] public def foldUInPlace3ChainThenLib {β₁ β₂ β₃ γ : Type} (n : USize)
    (f₁ : (j : USize) → j < n → UInt64 → UInt64 → β₁ → UInt64 × β₁)
    (f₂ : (j : USize) → j < n → UInt64 → UInt64 → β₂ → UInt64 × β₂)
    (f₃ : (j : USize) → j < n → UInt64 → UInt64 → β₃ → UInt64 × β₃) (arr : UInt64Array)
    (rs ts us vs : USize) (hr : LoopBound arr rs n) (ht : LoopBound arr ts n)
    (hu : LoopBound arr us n) (hv : LoopBound arr vs n) (j : USize) (b₁ : β₁) (b₂ : β₂)
    (b₃ : β₃) (g : (arr' : UInt64Array) → arr'.size = arr.size → β₁ → β₂ → β₃ → γ) : γ :=
  have := hr.1; have := ht.1; have := hu.1; have := hv.1
  inplace arr do
    for k in j...n with (c₁ := b₁) (c₂ := b₂) (c₃ := b₃) do
      let x := arr[rs + k]
      let y := arr[ts + k]
      let z := arr[us + k]
      let t := arr[vs + k]
      let (u, d₁) := f₁ k (USize.lt_iff_toNat_lt.2 (by assumption)) x y c₁
      let (v, d₂) := f₂ k (USize.lt_iff_toNat_lt.2 (by assumption)) y z c₂
      let (w, d₃) := f₃ k (USize.lt_iff_toNat_lt.2 (by assumption)) z t c₃
      arr[rs + k] := u
      arr[ts + k] := v
      arr[us + k] := w
      c₁ := d₁
      c₂ := d₂
      c₃ := d₃
    return (c₁, c₂, c₃)
  then fun (c₁, c₂, c₃) arr' h => g arr' h c₁ c₂ c₃

/-- The loop of `foldUInPlace3ChainThenLib` is `foldUInPlace3Chain`, followed by the rest `k`. -/
private theorem run_fold3Chain {β₁ β₂ β₃ γ : Type} (n lo : USize)
    (f₁ : (j : USize) → j < n → UInt64 → UInt64 → β₁ → UInt64 × β₁)
    (f₂ : (j : USize) → j < n → UInt64 → UInt64 → β₂ → UInt64 × β₂)
    (f₃ : (j : USize) → j < n → UInt64 → UInt64 → β₃ → UInt64 × β₃) (arr₀ : UInt64Array)
    (rs ts us vs : USize) (hr : LoopBound arr₀ rs n) (ht : LoopBound arr₀ ts n)
    (hu : LoopBound arr₀ us n) (hv : LoopBound arr₀ vs n)
    (k : β₁ → β₂ → β₃ → InPlace.Tail arr₀.size γ) :
    ∀ (arr : UInt64Array) (hs : arr.size = arr₀.size) (j : USize) (hlo : lo.toNat ≤ j.toNat)
      (b₁ : β₁) (b₂ : β₂) (b₃ : β₃) hr' ht' hu' hv',
      (InPlace.Tail.forIn3From lo n j hlo b₁ b₂ b₃ (fun k' _ hk next c₁ c₂ c₃ =>
        InPlace.Tail.readThen (rs + k') (hr.uset_bound (USize.lt_iff_toNat_lt.2 hk)) fun x =>
          InPlace.Tail.readThen (ts + k') (ht.uset_bound (USize.lt_iff_toNat_lt.2 hk)) fun y =>
            InPlace.Tail.readThen (us + k') (hu.uset_bound (USize.lt_iff_toNat_lt.2 hk)) fun z =>
              InPlace.Tail.readThen (vs + k') (hv.uset_bound (USize.lt_iff_toNat_lt.2 hk)) fun t =>
                InPlace.Tail.writeThen (rs + k') (hr.uset_bound (USize.lt_iff_toNat_lt.2 hk)) (f₁ k' (USize.lt_iff_toNat_lt.2 hk) x y c₁).1
                  (InPlace.Tail.writeThen (ts + k') (ht.uset_bound (USize.lt_iff_toNat_lt.2 hk)) (f₂ k' (USize.lt_iff_toNat_lt.2 hk) y z c₂).1
                    (InPlace.Tail.writeThen (us + k') (hu.uset_bound (USize.lt_iff_toNat_lt.2 hk)) (f₃ k' (USize.lt_iff_toNat_lt.2 hk) z t c₃).1
                      (next (f₁ k' (USize.lt_iff_toNat_lt.2 hk) x y c₁).2 (f₂ k' (USize.lt_iff_toNat_lt.2 hk) y z c₂).2
                        (f₃ k' (USize.lt_iff_toNat_lt.2 hk) z t c₃).2)))) k).run arr hs =
        (k (MPN.WordArray.foldUInPlace3Chain n f₁ f₂ f₃ arr rs ts us vs hr' ht' hu' hv' j b₁ b₂ b₃).2.1
            (MPN.WordArray.foldUInPlace3Chain n f₁ f₂ f₃ arr rs ts us vs hr' ht' hu' hv' j b₁ b₂ b₃).2.2.1
            (MPN.WordArray.foldUInPlace3Chain n f₁ f₂ f₃ arr rs ts us vs hr' ht' hu' hv' j b₁ b₂ b₃).2.2.2).run
          (MPN.WordArray.foldUInPlace3Chain n f₁ f₂ f₃ arr rs ts us vs hr' ht' hu' hv' j b₁ b₂ b₃).1
          (Eq.trans (MPN.WordArray.size_foldUInPlace3Chain (A := UInt64Array) ..) hs) := by
  intro arr hs j
  induction hd : n.toNat - j.toNat generalizing arr j with
  | zero =>
    intro hlo b₁ b₂ b₃ hr' ht' hu' hv'
    have h : ¬ j < n := fun h => by have := USize.lt_iff_toNat_lt.1 h; lia
    have hf := MPN.WordArray.foldUInPlace3Chain.eq_1 n f₁ f₂ f₃ arr rs ts us vs hr' ht' hu' hv' j
      b₁ b₂ b₃
    rw [dite_eq_right_of_eq_false (eq_false h)] at hf
    rw [InPlace.Tail.forIn3From_eq, dite_eq_right_of_eq_false (eq_false h)]
    simp only [hf]
  | succ d ih =>
    intro hlo b₁ b₂ b₃ hr' ht' hu' hv'
    have h : j < n := USize.lt_iff_toNat_lt.2 (by lia)
    rw [InPlace.Tail.forIn3From_eq, dite_eq_left_of_eq_true (eq_true h)]
    have hf := MPN.WordArray.foldUInPlace3Chain.eq_1 n f₁ f₂ f₃ arr rs ts us vs hr' ht' hu' hv' j
      b₁ b₂ b₃
    rw [dite_eq_left_of_eq_true (eq_true h)] at hf
    simp only [InPlace.Tail.run_readThen, InPlace.Tail.run_writeThen, hf]
    exact ih _ _ _ (by rw [USize.toNat_add_one_of_lt h]; lia) _ _ _ _ _ _ _ _

/--
`main`'s `foldUInPlace3RThen` with an accumulator of four parts, as an `inplace` program: each
step reads limbs `xs + k`, `ys + k` and `zs + k` and writes limb `rs + k`, with the four parts as
four loop variables.
-/
@[inline, expose] public def foldUInPlace3R4ThenLib {β₁ β₂ β₃ β₄ γ : Type} (n : USize)
    (f : (j : USize) → j < n → UInt64 → UInt64 → UInt64 → β₁ → β₂ → β₃ → β₄ → UInt64 × β₁ × β₂ × β₃ × β₄)
    (arr : UInt64Array) (rs xs ys zs : USize) (hr : LoopBound arr rs n) (hx : LoopBound arr xs n)
    (hy : LoopBound arr ys n) (hz : LoopBound arr zs n) (j : USize) (b₁ : β₁) (b₂ : β₂)
    (b₃ : β₃) (b₄ : β₄) (g : (arr' : UInt64Array) → arr'.size = arr.size → β₁ → β₂ → β₃ → β₄ → γ) :
    γ :=
  have := hr.1; have := hx.1; have := hy.1; have := hz.1
  inplace arr do
    for k in j...n with (c₁ := b₁) (c₂ := b₂) (c₃ := b₃) (c₄ := b₄) do
      let x := arr[xs + k]
      let y := arr[ys + k]
      let z := arr[zs + k]
      let (u, d₁, d₂, d₃, d₄) := f k (USize.lt_iff_toNat_lt.2 (by assumption)) x y z c₁ c₂ c₃ c₄
      arr[rs + k] := u
      c₁ := d₁
      c₂ := d₂
      c₃ := d₃
      c₄ := d₄
    return (c₁, c₂, c₃, c₄)
  then fun (c₁, c₂, c₃, c₄) arr' h => g arr' h c₁ c₂ c₃ c₄

/-- The loop of `foldUInPlace3R4ThenLib` is `foldUInPlace3R`, followed by the rest `k`. -/
private theorem run_fold3R4 {β₁ β₂ β₃ β₄ γ : Type} (n lo : USize)
    (f : (j : USize) → j < n → UInt64 → UInt64 → UInt64 → β₁ → β₂ → β₃ → β₄ → UInt64 × β₁ × β₂ × β₃ × β₄)
    (arr₀ : UInt64Array) (rs xs ys zs : USize) (hr : LoopBound arr₀ rs n) (hx : LoopBound arr₀ xs n)
    (hy : LoopBound arr₀ ys n) (hz : LoopBound arr₀ zs n)
    (k : β₁ → β₂ → β₃ → β₄ → InPlace.Tail arr₀.size γ) :
    ∀ (arr : UInt64Array) (hs : arr.size = arr₀.size) (j : USize) (hlo : lo.toNat ≤ j.toNat)
      (b₁ : β₁) (b₂ : β₂) (b₃ : β₃) (b₄ : β₄) hr' hx' hy' hz',
      (InPlace.Tail.forIn4From lo n j hlo b₁ b₂ b₃ b₄ (fun k' _ hk next c₁ c₂ c₃ c₄ =>
        InPlace.Tail.readThen (xs + k') (hx.uset_bound (USize.lt_iff_toNat_lt.2 hk)) fun x =>
          InPlace.Tail.readThen (ys + k') (hy.uset_bound (USize.lt_iff_toNat_lt.2 hk)) fun y =>
            InPlace.Tail.readThen (zs + k') (hz.uset_bound (USize.lt_iff_toNat_lt.2 hk)) fun z =>
              InPlace.Tail.writeThen (rs + k') (hr.uset_bound (USize.lt_iff_toNat_lt.2 hk))
                (f k' (USize.lt_iff_toNat_lt.2 hk) x y z c₁ c₂ c₃ c₄).1
                (next (f k' (USize.lt_iff_toNat_lt.2 hk) x y z c₁ c₂ c₃ c₄).2.1
                  (f k' (USize.lt_iff_toNat_lt.2 hk) x y z c₁ c₂ c₃ c₄).2.2.1
                  (f k' (USize.lt_iff_toNat_lt.2 hk) x y z c₁ c₂ c₃ c₄).2.2.2.1
                  (f k' (USize.lt_iff_toNat_lt.2 hk) x y z c₁ c₂ c₃ c₄).2.2.2.2)) k).run arr hs =
        (k (MPN.WordArray.foldUInPlace3R n (fun j h x y z c => f j h x y z c.1 c.2.1 c.2.2.1 c.2.2.2)
              arr rs xs ys zs hr' hx' hy' hz' j (b₁, b₂, b₃, b₄)).2.1
            (MPN.WordArray.foldUInPlace3R n (fun j h x y z c => f j h x y z c.1 c.2.1 c.2.2.1 c.2.2.2)
              arr rs xs ys zs hr' hx' hy' hz' j (b₁, b₂, b₃, b₄)).2.2.1
            (MPN.WordArray.foldUInPlace3R n (fun j h x y z c => f j h x y z c.1 c.2.1 c.2.2.1 c.2.2.2)
              arr rs xs ys zs hr' hx' hy' hz' j (b₁, b₂, b₃, b₄)).2.2.2.1
            (MPN.WordArray.foldUInPlace3R n (fun j h x y z c => f j h x y z c.1 c.2.1 c.2.2.1 c.2.2.2)
              arr rs xs ys zs hr' hx' hy' hz' j (b₁, b₂, b₃, b₄)).2.2.2.2).run
          (MPN.WordArray.foldUInPlace3R n (fun j h x y z c => f j h x y z c.1 c.2.1 c.2.2.1 c.2.2.2)
            arr rs xs ys zs hr' hx' hy' hz' j (b₁, b₂, b₃, b₄)).1
          (Eq.trans (MPN.WordArray.size_foldUInPlace3R (A := UInt64Array) ..) hs) := by
  intro arr hs j
  induction hd : n.toNat - j.toNat generalizing arr j with
  | zero =>
    intro hlo b₁ b₂ b₃ b₄ hr' hx' hy' hz'
    have h : ¬ j < n := fun h => by have := USize.lt_iff_toNat_lt.1 h; lia
    have hf := MPN.WordArray.foldUInPlace3R.eq_1 n
      (fun j h x y z c => f j h x y z c.1 c.2.1 c.2.2.1 c.2.2.2) arr rs xs ys zs hr' hx' hy' hz' j
      (b₁, b₂, b₃, b₄)
    rw [dite_eq_right_of_eq_false (eq_false h)] at hf
    rw [InPlace.Tail.forIn4From_eq, dite_eq_right_of_eq_false (eq_false h)]
    simp only [hf]
  | succ d ih =>
    intro hlo b₁ b₂ b₃ b₄ hr' hx' hy' hz'
    have h : j < n := USize.lt_iff_toNat_lt.2 (by lia)
    rw [InPlace.Tail.forIn4From_eq, dite_eq_left_of_eq_true (eq_true h)]
    have hf := MPN.WordArray.foldUInPlace3R.eq_1 n
      (fun j h x y z c => f j h x y z c.1 c.2.1 c.2.2.1 c.2.2.2) arr rs xs ys zs hr' hx' hy' hz' j
      (b₁, b₂, b₃, b₄)
    rw [dite_eq_left_of_eq_true (eq_true h)] at hf
    simp only [InPlace.Tail.run_readThen, InPlace.Tail.run_writeThen, hf]
    exact ih _ _ _ (by rw [USize.toNat_add_one_of_lt h]; lia) _ _ _ _ _ _ _ _ _

/-- `main`'s in-place loops on `UInt64Array`, by `foldlInPlaceRangeThen` and `foldlInPlace2Then`. -/
public instance wordFolds64 : MPN.WordFolds UInt64Array UInt64 where
  fold2Then := foldUInPlace2ThenLib
  fold2Then_eq := by
    intro β γ n f arr rs xs ys hr hx hy j b g
    rw [foldUInPlace2ThenLib, MPN.WordArray.foldUInPlace2Then]
    split
    · rename_i h
      rw [foldlInPlace2Then_eq]
      have e := loop2_eq n f rs xs ys j h 0 (Nat.zero_le _) arr hr hx hy
      simp only [show (0 : Nat).toUSize = 0 from rfl, USize.add_zero] at e
      exact g_congr g (Eq.trans rfl (e _ _ _ b)) _
    · rename_i h
      exact (g_congr g (q := (arr, b))
        (by rw [MPN.WordArray.foldUInPlace2, dite_eq_right h]) _).symm
  foldThen := foldUInPlaceThenLib
  foldThen_eq := by
    intro β γ n f arr rs hr j b g
    rw [← foldUInPlaceThen_eq_lib, foldUInPlaceThen, MPN.WordArray.foldUInPlaceThen]
    exact g_congr g (foldUInPlace_main n f arr rs hr j b).symm _
  foldThen2 := foldUInPlaceThen2Lib
  foldThen2_eq := by
    intro β₁ β₂ γ n f arr rs hr j b₁ b₂ g
    rw [foldUInPlaceThen2Lib_eq, ← foldUInPlaceThen_eq_lib, foldUInPlaceThen,
      MPN.WordArray.foldUInPlaceThen]
    exact g_congr (fun arr' h c => g arr' h c.1 c.2)
      (foldUInPlace_main _ (fun j h z c => f j h z c.1 c.2) arr rs hr j (b₁, b₂)).symm _
  fold2x2Then := foldUInPlace2x2ThenLib
  fold2x2Then_eq := by
    intro β₁ β₂ γ n f₁ f₂ arr rs ts xs ys hr ht hx hy j b₁ b₂ g
    simp only [foldUInPlace2x2ThenLib, runInPlaceThenOf_eq, InPlace.Tail.forIn2_eq]
    rw [run_fold2x2 n j f₁ f₂ arr rs ts xs ys hr ht hx hy _ arr rfl j (Nat.le_refl _) b₁ b₂
      hr ht hx hy]
    simp only [InPlace.Tail.run_done, MPN.WordArray.foldUInPlace2x2Then]
  fold3Then := foldUInPlace3ThenLib
  fold3Then_eq := by
    intro β₁ β₂ β₃ γ n f₁ f₂ f₃ arr rs ts us hr ht hu j b₁ b₂ b₃ g
    simp only [foldUInPlace3ThenLib, runInPlaceThenOf_eq, InPlace.Tail.forIn3_eq]
    rw [run_fold3 n j f₁ f₂ f₃ arr rs ts us hr ht hu _ arr rfl j (Nat.le_refl _) b₁ b₂ b₃
      hr ht hu]
    simp only [InPlace.Tail.run_done, MPN.WordArray.foldUInPlace3Then]
  fold3ChainThen := foldUInPlace3ChainThenLib
  fold3ChainThen_eq := by
    intro β₁ β₂ β₃ γ n f₁ f₂ f₃ arr rs ts us vs hr ht hu hv j b₁ b₂ b₃ g
    simp only [foldUInPlace3ChainThenLib, runInPlaceThenOf_eq, InPlace.Tail.forIn3_eq]
    rw [run_fold3Chain n j f₁ f₂ f₃ arr rs ts us vs hr ht hu hv _ arr rfl j (Nat.le_refl _) b₁ b₂
      b₃ hr ht hu hv]
    simp only [InPlace.Tail.run_done, MPN.WordArray.foldUInPlace3ChainThen]
  fold3R4Then := foldUInPlace3R4ThenLib
  fold3R4Then_eq := by
    intro β₁ β₂ β₃ β₄ γ n f arr rs xs ys zs hr hx hy hz j b₁ b₂ b₃ b₄ g
    simp only [foldUInPlace3R4ThenLib, runInPlaceThenOf_eq, InPlace.Tail.forIn4_eq]
    rw [run_fold3R4 n j f arr rs xs ys zs hr hx hy hz _ arr rfl j (Nat.le_refl _) b₁ b₂ b₃ b₄
      hr hx hy hz]
    simp only [InPlace.Tail.run_done, MPN.WordArray.foldUInPlace3RThen]

/-- A sub-slice of a whole array, `toUSlice`. -/
public theorem toUSlice_slice (a : UInt64Array) {i j : USize} (hij : i.toNat ≤ j.toNat)
    (hj : j.toNat ≤ a.size) (ha : a.size < USize.size) :
    (a.toUSlice.slice i j).array = a ∧ (a.toUSlice.slice i j).start.toNat = i.toNat ∧
      (a.toUSlice.slice i j).size.toNat = j.toNat - i.toNat ∧
      (a.toUSlice.slice i j).toNat = a.valAt i.toNat (j.toNat - i.toNat) := by
  have hs := size_toUSlice a ha
  refine ⟨rfl, ?_, a.toUSlice.size_slice hij (by rw [hs]; exact hj), ?_⟩
  · rw [a.toUSlice.start_slice hij (by rw [hs]; exact hj)]; simp
  · rw [a.toUSlice.toNat_slice hij (by rw [hs]; exact hj)]; simp

public theorem toNat_usize (a : UInt64Array) (ha : a.size < USize.size) :
    a.usize.toNat = a.size := by
  simp [usize, Nat.mod_eq_of_lt ha]

end ScalarArray.UInt64Array
