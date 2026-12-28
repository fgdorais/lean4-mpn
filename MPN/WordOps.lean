/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.DecWord
public import MPN.FFT.Fermat

/-!
# Operations of an array and one limb

`subWordA`, `a - w` for a limb `w` at most the value of `a`, by `FFT.decrAt`, which copies `a`
once and stops as soon as the borrow is zero. With `mulAddSetA`, `a m + v`, they are what natural
numbers need for an operand of one word, which would otherwise become an array of one limb first.

`mulSchoolA`, the schoolbook product of two arrays into new limbs, one `addMul1W` row per limb of
the second factor: for a few limbs, where the dispatch of the general product (windows, slices
and the thresholds of every method) costs more than the product.
-/

namespace MPN.WordArray

open LimbArray

variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L]

/-- `a - w`, in the limbs of `a`, for `w` at most the value of `a`. -/
@[inline, expose] public def subWordA (a : A) (w : L) : A :=
  if h : fitsU (LA.size a) then
    (FFT.decrAt a 0 (LA.size a).toUSize (full_bound a (lt_of_fitsU h)) 0 w).1
  else ofNatW (R := R) (valAt a 0 (LA.size a) - LA.val w)

public theorem subWordA_spec (a : A) (w : L) (hw : LA.val w ≤ valAt a 0 (LA.size a)) :
    valAt (subWordA a w) 0 (LA.size (subWordA a w)) = valAt a 0 (LA.size a) - LA.val w := by
  unfold subWordA
  split
  · rename_i h
    have e : (LA.size a).toUSize.toNat = LA.size a := toNat_toUSize_of_lt (lt_of_fitsU h)
    obtain ⟨s₁, -, s₃⟩ := FFT.decrAt_spec a 0 (LA.size a).toUSize (full_bound a (lt_of_fitsU h))
      0 w
    simp only [USize.toNat_zero, Nat.zero_add, Nat.sub_zero, e] at s₃
    rw [s₁]
    have := valAt_lt (FFT.decrAt a 0 (LA.size a).toUSize (full_bound a (lt_of_fitsU h)) 0 w).1 0
      (LA.size a)
    generalize valAt (FFT.decrAt a 0 _ _ 0 w).1 0 (LA.size a) = V at *
    generalize LA.val (FFT.decrAt a 0 _ _ 0 w).2 = c at *
    generalize 2 ^ (LA.w * LA.size a) = B at *
    have : c = 0 := by
      rcases Nat.eq_zero_or_pos c with hc | hc
      · exact hc
      · have : B ≤ B * c := Nat.le_mul_of_pos_right _ hc
        lia
    subst this
    lia
  · exact valAt_ofNatW _

variable [F : WordFolds A L]

/--
`mulAddA` by `mul1WSet`, which stores the high limb in the loop instead of returning a pair, for
`a m + v` with a word operand (`mulAddW` of `MPN.W64.natLimbs64`). The decimal passes keep
`mulAddA` (`MPN.DecWord`): inlined into the never-taken fallback of `mulAddInA`, this loop made
`parse` 5–10% slower on the M2 at 2–16 limbs, and defined next to `mulAddA`, 3–5% (code layout).
-/
@[inline, expose] public def mulAddSetA (k : Nat) (a : A) (m v : L) : A :=
  if h : fitsU (LA.size a + 1) then
    trimTo k (mul1WSet (R.zeros (LA.size a + 1)) 0 a 0 (LA.size a).toUSize m v
      (by
        have := zeros_bound' (R := R) (lt_of_fitsU h)
        exact ⟨by rw [R.size_zeros, toNat_toUSize_of_lt (by have := lt_of_fitsU h; lia)]; simp,
          by rw [toNat_toUSize_of_lt (by have := lt_of_fitsU h; lia)]; have := lt_of_fitsU h
             simp; lia⟩)
      (full_bound a (by have := lt_of_fitsU h; lia)) (LA.size a).toUSize
      (by rw [R.size_zeros, toNat_toUSize_of_lt (by have := lt_of_fitsU h; lia)]; lia))
  else trimTo k (ofNatW (R := R) (valAt a 0 (LA.size a) * LA.val m + LA.val v))

public theorem mulAddSetA_spec (k : Nat) (a : A) (m v : L) :
    valAt (mulAddSetA k a m v) 0 (LA.size (mulAddSetA k a m v)) =
      valAt a 0 (LA.size a) * LA.val m + LA.val v := by
  unfold mulAddSetA
  split
  · rename_i h
    have hU := lt_of_fitsU h
    have e := toNat_toUSize_of_lt (show LA.size a < USize.size by lia)
    obtain ⟨p₁, p₂, p₃⟩ := mul1W_spec (R.zeros (LA.size a + 1)) 0 a 0 (LA.size a).toUSize m v
      ⟨by rw [R.size_zeros, e]; simp, by rw [e]; simp; lia⟩ (full_bound a (by lia))
    simp only [USize.toNat_zero, e] at p₂ p₃
    simp only [R.size_zeros] at p₁
    rw [mul1WSet_eq, valAt_trimTo]
    simp only [R.size_uset, p₁]
    rw [valAt_add, valAt_one, Nat.zero_add, R.get_uset, e]
    simp only [↓reduceIte]
    rw [valAt_uset_of _ _ _ _ _ _ (.inr (by rw [e]; lia))]
    exact p₃
  · rw [valAt_trimTo, valAt_ofNatW]

/-- The bounds of `mulRows`: `an` limbs of `a`, `bn` limbs of `b`, and `an + bn` limbs of `r`. -/
public abbrev MulRowsBound (a b r : A) (an bn : USize) : Prop :=
  LoopBound a 0 an ∧ LoopBound b 0 bn ∧ LA.size r = an.toNat + bn.toNat ∧
    an.toNat + bn.toNat < USize.size

omit R F in
private theorem MulRowsBound.row {a b r : A} {an bn j : USize} (h : MulRowsBound a b r an bn)
    (hj : j < bn) : LoopBound r j an := by
  obtain ⟨-, -, h₁, h₂⟩ := h
  have := USize.lt_iff_toNat_lt.1 hj
  constructor <;> lia

omit R F in
private theorem MulRowsBound.top {a b r : A} {an bn j : USize} (h : MulRowsBound a b r an bn)
    (hj : j < bn) : (j + an).toNat = j.toNat + an.toNat := by
  obtain ⟨-, -, h₁, h₂⟩ := h
  have := USize.lt_iff_toNat_lt.1 hj
  exact USize.toNat_add_of_lt (by lia)

/--
`r + a x 2^(w j)` for `r` zero from limb `j + an` on: `addMul1W` on limbs `j` to `j + an - 1`, its
carry into limb `j + an`, by the continuation of the loop, which keeps the carry unboxed.
-/
@[inline, expose] public def mulRow (a : A) (an : USize) (ha : LoopBound a 0 an) (r : A) (j : USize)
    (hr : LoopBound r j an) (ht : (j + an).toNat < LA.size r) (x : L) : A :=
  F.foldThen an (addMul1Step A a 0 an ha x) r j hr 0 R.zero fun arr' e c =>
    R.uset arr' (j + an) c (by rw [e]; exact ht)

public theorem mulRow_eq (a : A) (an : USize) (ha : LoopBound a 0 an) (r : A) (j : USize)
    (hr : LoopBound r j an) (ht : (j + an).toNat < LA.size r) (x : L) :
    mulRow a an ha r j hr ht x =
      R.uset (addMul1W r j a 0 an x R.zero hr ha).1 (j + an) (addMul1W r j a 0 an x R.zero hr ha).2
        (by rw [(addMul1W_spec ..).1]; exact ht) := by
  simp only [mulRow, addMul1W, F.foldThen_eq, foldUInPlaceThen]

/-- Adds the rows `a bⱼ 2^(w j)` into `r`, for `j` up to `bn`, each by `mulRow`. -/
@[specialize] public def mulRows (a b : A) (an bn : USize) (r : A) (h : MulRowsBound a b r an bn)
    (j : USize) : A :=
  if hj : j < bn then
    have ht : (j + an).toNat < LA.size r := by
      rw [h.top hj, h.2.2.1]
      have := USize.lt_iff_toNat_lt.1 hj
      lia
    mulRows a b an bn (mulRow a an h.1 r j (h.row hj) ht
        (R.uget b j (by have := h.2.1.uset_bound hj; simpa using this)))
      ⟨h.1, h.2.1, by rw [mulRow_eq, R.size_uset, (addMul1W_spec ..).1]; exact h.2.2.1, h.2.2.2⟩
      (j + 1)
  else r
termination_by bn.toNat - j.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.1 hj
  rw [USize.toNat_add_one_of_lt hj]
  lia

public theorem mulRows_spec (a b : A) (an bn : USize) (r : A) (h : MulRowsBound a b r an bn)
    (j : USize) : j ≤ bn → (∀ i, an.toNat + j.toNat ≤ i → LA.val (LA.get r i) = 0) →
    valAt r 0 (an.toNat + j.toNat) = valAt a 0 an.toNat * valAt b 0 j.toNat →
    LA.size (mulRows a b an bn r h j) = LA.size r ∧
      valAt (mulRows a b an bn r h j) 0 (an.toNat + bn.toNat) =
        valAt a 0 an.toNat * valAt b 0 bn.toNat := by
  induction r, h, j using mulRows.induct a b an bn with
  | case1 r h j hj ht ih =>
    intro _ hz hv
    rw [mulRows]
    simp only [hj, ↓reduceDIte]
    have hj' := USize.lt_iff_toNat_lt.1 hj
    have hj₁ := USize.toNat_add_one_of_lt hj
    have ht' := h.top hj
    obtain ⟨p₁, p₂, p₃⟩ := addMul1W_spec r j a 0 an
      (R.uget b j (by have := h.2.1.uset_bound hj; simpa using this)) R.zero (h.row hj) h.1
    simp only [USize.toNat_zero, R.val_zero, Nat.add_zero] at p₃
    have hx : LA.val (R.uget b j (by have := h.2.1.uset_bound hj; simpa using this)) =
        LA.val (LA.get b j.toNat) := by rw [R.uget_eq]
    rw [hx] at p₃
    -- The row's array, with its carry on top.
    let p := addMul1W r j a 0 an (R.uget b j (by have := h.2.1.uset_bound hj; simpa using this))
      R.zero (h.row hj) h.1
    let r' := mulRow a an h.1 r j (h.row hj) ht
      (R.uget b j (by have := h.2.1.uset_bound hj; simpa using this))
    have hsz : LA.size r' = LA.size r := by simp only [r', mulRow_eq, R.size_uset, p₁]
    have hget : ∀ i, LA.get r' i =
        if j.toNat + an.toNat = i then p.2 else LA.get p.1 i := fun i => by
      simp only [r', p, mulRow_eq, R.get_uset, ht']
    refine (ih (by lia) (fun i hi => ?_) ?_).imp_left (fun e => e.trans hsz)
    · rw [hget i, ite_eq_right (by lia), p₂ i (.inr (by lia))]
      exact hz i (by lia)
    · rw [hj₁]
      -- Low `j` limbs unchanged; then `an` limbs of the row and its carry.
      have e₁ : valAt r' 0 (an.toNat + (j.toNat + 1)) =
          valAt r' 0 j.toNat + 2 ^ (LA.w * j.toNat) * valAt r' j.toNat (an.toNat + 1) := by
        rw [show an.toNat + (j.toNat + 1) = j.toNat + (an.toNat + 1) by lia, valAt_add]
        simp
      have e₂ : valAt r' 0 j.toNat = valAt r 0 j.toNat :=
        valAt_congr _ fun i _ hi => by rw [hget i, ite_eq_right (by lia), p₂ i (.inl (by lia))]
      have e₃ : valAt r' j.toNat (an.toNat + 1) =
          valAt p.1 j.toNat an.toNat + 2 ^ (LA.w * an.toNat) * LA.val p.2 := by
        rw [valAt_add, valAt_one, hget, ite_eq_left rfl]
        congr 1
        exact valAt_congr _ fun i _ hi => by rw [hget i, ite_eq_right (by lia)]
      have e₄ : valAt r 0 (an.toNat + j.toNat) =
          valAt r 0 j.toNat + 2 ^ (LA.w * j.toNat) * valAt r j.toNat an.toNat := by
        rw [Nat.add_comm, valAt_add]
        simp
      have e₅ : valAt b 0 (j.toNat + 1) =
          valAt b 0 j.toNat + 2 ^ (LA.w * j.toNat) * LA.val (LA.get b j.toNat) := by
        rw [valAt_add, valAt_one]
        simp
      rw [e₁, e₂, e₃, e₅]
      rw [e₄] at hv
      generalize valAt r 0 j.toNat = X at *
      generalize valAt r j.toNat an.toNat = Y at *
      generalize valAt p.1 j.toNat an.toNat = Y' at *
      generalize 2 ^ (LA.w * an.toNat) * LA.val p.2 = C at *
      generalize LA.val (LA.get b j.toNat) = x at *
      generalize valAt a 0 an.toNat = V at *
      generalize valAt b 0 j.toNat = W at *
      generalize 2 ^ (LA.w * j.toNat) = P at *
      grind
  | case2 r h j hj =>
    intro hle _ hv
    rw [mulRows]
    simp only [hj, ↓reduceDIte]
    have : j = bn := USize.le_antisymm hle (USize.not_lt.1 hj)
    subst this
    exact ⟨trivial, hv⟩

/-- `a b` into `size a + size b` new limbs, by `mulRows`. -/
@[inline, expose] public def mulSchoolA (a b : A) : A :=
  if h : fitsU (LA.size a + LA.size b) then
    mulRows a b (LA.size a).toUSize (LA.size b).toUSize (R.zeros (LA.size a + LA.size b))
      (by
        have := lt_of_fitsU h
        refine ⟨full_bound a (by lia), full_bound b (by lia), ?_, ?_⟩ <;>
          rw [toNat_toUSize_of_lt (by lia), toNat_toUSize_of_lt (by lia)]
        · exact R.size_zeros _
        · exact this) 0
  else ofNatW (R := R) (valAt a 0 (LA.size a) * valAt b 0 (LA.size b))

public theorem mulSchoolA_spec (a b : A) :
    valAt (mulSchoolA a b) 0 (LA.size (mulSchoolA a b)) =
      valAt a 0 (LA.size a) * valAt b 0 (LA.size b) := by
  unfold mulSchoolA
  split
  · rename_i h
    have hU := lt_of_fitsU h
    have ea : (LA.size a).toUSize.toNat = LA.size a := toNat_toUSize_of_lt (by lia)
    have eb : (LA.size b).toUSize.toNat = LA.size b := toNat_toUSize_of_lt (by lia)
    obtain ⟨s₁, s₂⟩ := mulRows_spec a b (LA.size a).toUSize (LA.size b).toUSize
      (R.zeros (LA.size a + LA.size b)) _ 0 USize.zero_le
      (fun i _ => R.val_get_zeros _ _)
      (by
        rw [valAt_eq_zero _ fun i _ _ => R.val_get_zeros _ _]
        simp)
    rw [ea, eb] at s₂
    rw [s₁, R.size_zeros, s₂]
  · exact valAt_ofNatW _

public theorem size_mulSchoolA (a b : A) (hf : fitsU (LA.size a + LA.size b) = true) :
    LA.size (mulSchoolA a b) = LA.size a + LA.size b := by
  have hU := lt_of_fitsU hf
  unfold mulSchoolA
  rw [dite_eq_left hf]
  rw [(mulRows_spec a b _ _ _ _ 0 USize.zero_le (fun i _ => R.val_get_zeros _ _)
    (by rw [valAt_eq_zero _ fun i _ _ => R.val_get_zeros _ _]; simp)).1, R.size_zeros]

/-! ## Over the memory of a dead array

`mulAddSetA` and `mulSchoolA` with their result in `R.zerosIn d`, the memory of `d` where the
instance can reuse it: the same arrays, so the same specifications.
-/

/-- `mulAddSetA`, in the memory of `d`. -/
@[inline, expose] public def mulAddSetAIn (d : A) (k : Nat) (a : A) (m v : L) : A :=
  if h : fitsU (LA.size a + 1) then
    trimTo k (mul1WSet (R.zerosIn d (LA.size a + 1)) 0 a 0 (LA.size a).toUSize m v
      (by
        have := zeros_bound' (R := R) (lt_of_fitsU h)
        exact ⟨by rw [R.zerosIn_eq, R.size_zeros, toNat_toUSize_of_lt (by have := lt_of_fitsU h; lia)]; simp,
          by rw [toNat_toUSize_of_lt (by have := lt_of_fitsU h; lia)]; have := lt_of_fitsU h
             simp; lia⟩)
      (full_bound a (by have := lt_of_fitsU h; lia)) (LA.size a).toUSize
      (by rw [R.zerosIn_eq, R.size_zeros, toNat_toUSize_of_lt (by have := lt_of_fitsU h; lia)]; lia))
  else trimTo k (ofNatW (R := R) (valAt a 0 (LA.size a) * LA.val m + LA.val v))

public theorem mulAddSetAIn_eq (d : A) (k : Nat) (a : A) (m v : L) :
    mulAddSetAIn d k a m v = mulAddSetA k a m v := by
  simp only [mulAddSetAIn, mulAddSetA, R.zerosIn_eq]

/-- `mulSchoolA`, in the memory of `d`. -/
@[inline, expose] public def mulSchoolAIn (d : A) (a b : A) : A :=
  if h : fitsU (LA.size a + LA.size b) then
    mulRows a b (LA.size a).toUSize (LA.size b).toUSize (R.zerosIn d (LA.size a + LA.size b))
      (by
        have := lt_of_fitsU h
        refine ⟨full_bound a (by lia), full_bound b (by lia), ?_, ?_⟩ <;>
          rw [toNat_toUSize_of_lt (by lia), toNat_toUSize_of_lt (by lia)]
        · rw [R.zerosIn_eq]; exact R.size_zeros _
        · exact this) 0
  else ofNatW (R := R) (valAt a 0 (LA.size a) * valAt b 0 (LA.size b))

public theorem mulSchoolAIn_eq (d : A) (a b : A) : mulSchoolAIn d a b = mulSchoolA a b := by
  simp only [mulSchoolAIn, mulSchoolA, R.zerosIn_eq]

end MPN.WordArray
