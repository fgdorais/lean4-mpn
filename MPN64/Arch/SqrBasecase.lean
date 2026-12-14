/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN64.Arch.MulBasecase

/-!
# Schoolbook squaring

`sqrBasecase r a` writes the `2 a.size` limbs of `a * a` into the slice `r`, like GMP's
`mpn_sqr_basecase`. It computes each cross product `aᵢ aⱼ` with `i < j` once, by rows into `r`,
then doubles them and adds the squares `aᵢ²` of the diagonal in one pass, since
`a² = Σ aᵢ² 2^(128 i) + 2 Σ_{i < j} aᵢ aⱼ 2^(64 (i + j))`. It requires `0 < a.size` and
`2 a.size ≤ r.size`, and leaves `r` unchanged otherwise.
-/

open ScalarArray UInt64Array

namespace MPN.W64

/-! ## The square by parts -/

/-- Limb `i` of `a`, as a number. -/
private def sqLimb (a : USlice) (i : Nat) : Nat := a.array[a.start.toNat + i]!.toNat

/-- The value of the limbs of `a` from `i` on. -/
private def sqTail (a : USlice) (i : Nat) : Nat :=
  a.array.valAt (a.start.toNat + i) (a.size.toNat - i)

/--
`Σ_{t < m} a_{i+t} · tail_{i+t+1} · 2^(128 t)`: the cross products of rows `i` to `i + m - 1`.
-/
private def crossSum (a : USlice) (i : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sqLimb a i * sqTail a (i + 1) + 2 ^ 128 * crossSum a (i + 1) m

/-- `Σ_{t < m} a_{i+t}² 2^(128 t)`: the squares of the diagonal from `i` on. -/
private def diagSum (a : USlice) (i : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sqLimb a i * sqLimb a i + 2 ^ 128 * diagSum a (i + 1) m

private theorem sqTail_succ (a : USlice) (i : Nat) (h : i < a.size.toNat) :
    sqTail a i = sqLimb a i + 2 ^ 64 * sqTail a (i + 1) := by
  rw [sqTail, sqTail, show a.size.toNat - i = a.size.toNat - (i + 1) + 1 by lia -filterFacts +splitMatch, valAt_succ,
    sqLimb, Nat.add_assoc]

private theorem sqTail_size (a : USlice) : sqTail a a.size.toNat = 0 := by
  simp [sqTail]

/-- The square of the limbs from `i` on: the diagonal, and twice the cross products. -/
private theorem sqTail_sq (a : USlice) (i : Nat) (h : i ≤ a.size.toNat) :
    sqTail a i * sqTail a i =
      diagSum a i (a.size.toNat - i) + 2 * 2 ^ 64 * crossSum a i (a.size.toNat - i) := by
  induction h : a.size.toNat - i generalizing i with
  | zero =>
    rw [show i = a.size.toNat by lia -filterFacts +splitMatch, sqTail_size]
    simp [diagSum, crossSum]
  | succ m ih =>
    rw [sqTail_succ a i (by lia -filterFacts +splitMatch), diagSum, crossSum]
    have := ih (i + 1) (by lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch)
    generalize sqTail a (i + 1) = Q at *
    generalize sqLimb a i = x
    generalize diagSum a (i + 1) m = D at *
    generalize crossSum a (i + 1) m = S at *
    grind

/-! ## Doubling and the diagonal -/

/-- Limb `k` of the diagonal `Σ aᵢ² 2^(128 i)`: the low word of `a_{k/2}²` for even `k`, else the
high word. -/
private def diagLimb (a : USlice) (k : Nat) : Nat :=
  if k % 2 = 0 then sqLimb a (k / 2) * sqLimb a (k / 2) % 2 ^ 64
  else sqLimb a (k / 2) * sqLimb a (k / 2) / 2 ^ 64

/-- The value of the diagonal limbs `k` to `k + m - 1`. -/
private def diagTail (a : USlice) (k : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => diagLimb a k + 2 ^ 64 * diagTail a (k + 1) m

private theorem diagTail_pair (a : USlice) (i m : Nat) :
    diagTail a (2 * i) (2 * m) = diagSum a i m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by lia -filterFacts +splitMatch, diagTail, diagTail,
      show 2 * i + 1 + 1 = 2 * (i + 1) by lia -filterFacts +splitMatch, ih, diagSum, diagLimb, diagLimb]
    simp only [show 2 * i % 2 = 0 by lia -filterFacts +splitMatch, show (2 * i + 1) % 2 ≠ 0 by lia -filterFacts +splitMatch, ↓reduceIte,
      show 2 * i / 2 = i by lia -filterFacts +splitMatch, show (2 * i + 1) / 2 = i by lia -filterFacts +splitMatch]
    have := Nat.mod_add_div (sqLimb a i * sqLimb a i) (2 ^ 64)
    generalize sqLimb a i * sqLimb a i = X at *
    generalize diagSum a (i + 1) m = D
    grind

/--
The step of the diagonal pass: limb `x` of the cross products, doubled, plus limb `k` of the
diagonal and the carry `c`, and the carry out.
-/
@[inline, expose] public def sqrDiagStep (a : USlice) (n : USize)
    (hn : n.toNat ≤ a.size.toNat + a.size.toNat) (k : USize) (h : k < n) (x c : UInt64) :
    UInt64 × UInt64 :=
  let y := a[k / 2]'(by grind)
  let d := if k % 2 = 0 then y * y else y.mulh y
  let p := x + x
  let q := p + d
  (q + c, UInt64.addh (UInt64.addh (x >>> 63) p d) q c)

private theorem toNat_two : (2 : USize).toNat = 2 := by grind

private theorem sqrDiagStep_spec (a : USlice) (n : USize)
    (hn : n.toNat ≤ a.size.toNat + a.size.toNat) (k : USize) (h : k < n) (x c : UInt64) :
    (sqrDiagStep a n hn k h x c).1.toNat + 2 ^ 64 * (sqrDiagStep a n hn k h x c).2.toNat =
      2 * x.toNat + diagLimb a k.toNat + c.toNat := by
  have hk := USize.lt_iff_toNat_lt.1 h
  have hk2 : (k / 2).toNat = k.toNat / 2 := by rw [USize.toNat_div, toNat_two]
  have hy : (a[k / 2]'(by rw [USize.lt_iff_toNat_lt, hk2]; lia -filterFacts +splitMatch)).toNat =
      sqLimb a (k.toNat / 2) := by
    rw [USlice.getElem_eq_getElem!, hk2, sqLimb]
  have hpar : (k % 2 = 0) ↔ k.toNat % 2 = 0 := by
    rw [← USize.toNat_inj, USize.toNat_mod, toNat_two, USize.toNat_zero]
  have hd : (if k % 2 = 0 then a[k / 2]'(by rw [USize.lt_iff_toNat_lt, hk2]; lia -filterFacts +splitMatch) *
      a[k / 2]'(by rw [USize.lt_iff_toNat_lt, hk2]; lia -filterFacts +splitMatch) else
      (a[k / 2]'(by rw [USize.lt_iff_toNat_lt, hk2]; lia -filterFacts +splitMatch)).mulh
        (a[k / 2]'(by rw [USize.lt_iff_toNat_lt, hk2]; lia -filterFacts +splitMatch))).toNat = diagLimb a k.toNat := by
    rw [diagLimb]
    by_cases hp : k % 2 = 0
    · simp only [hp, ↓reduceIte, hpar.1 hp, UInt64.toNat_mul, hy]
    · simp only [hp, ↓reduceIte, show ¬k.toNat % 2 = 0 from fun h' => hp (hpar.2 h'),
        UInt64.toNat_mulh, hy]
  simp only [sqrDiagStep]
  rw [← hd]
  generalize (if k % 2 = 0 then _ else _ : UInt64) = d
  have := x.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
  simp only [UInt64.toNat_addh, UInt64.toNat_add, UInt64.toNat_shiftRight, UInt64.reduceToNat,
    Nat.reduceMod, Nat.shiftRight_eq_div_pow]
  generalize x.toNat = x at *
  generalize c.toNat = c at *
  generalize d.toNat = d at *
  lia -filterFacts +splitMatch

/-- The diagonal pass from limb `j` on, by `foldUInPlace`. -/
private theorem diag_spec (a : USlice) (n : USize) (hn : n.toNat ≤ a.size.toNat + a.size.toNat)
    (arr : UInt64Array) (rs : USize) (hr : LoopBound arr rs n) (j : USize) (c : UInt64) :
    (foldUInPlace n (sqrDiagStep a n hn) arr rs hr j c).1.size = arr.size ∧
      (∀ i, (i < rs.toNat + j.toNat ∨ rs.toNat + n.toNat ≤ i) →
        (foldUInPlace n (sqrDiagStep a n hn) arr rs hr j c).1[i]! = arr[i]!) ∧
      (foldUInPlace n (sqrDiagStep a n hn) arr rs hr j c).1.valAt (rs.toNat + j.toNat)
          (n.toNat - j.toNat) +
          2 ^ (64 * (n.toNat - j.toNat)) *
            (foldUInPlace n (sqrDiagStep a n hn) arr rs hr j c).2.toNat =
        2 * arr.valAt (rs.toNat + j.toNat) (n.toNat - j.toNat) +
          diagTail a j.toNat (n.toNat - j.toNat) + c.toNat := by
  induction arr, hr, j, c using foldUInPlace.induct n (sqrDiagStep a n hn) rs with
  | case1 arr hr j c h p ih =>
    rw [foldUInPlace_lt _ _ _ _ _ _ _ h]
    have hj := USize.lt_iff_toNat_lt.1 h
    have hj₁ := USize.toNat_add_one_of_lt h
    have hidx := hr.toNat_add h
    obtain ⟨ih₁, ih₂, ih₃⟩ := ih
    simp only [p] at ih₁ ih₂ ih₃
    rw [hj₁] at ih₂ ih₃
    simp only [UInt64Array.size_uset] at ih₁
    have hv := ih₂ (rs.toNat + j.toNat) (.inl (by lia -filterFacts +splitMatch))
    rw [getElem!_uset, hidx] at hv
    simp only [↓reduceIte] at hv
    have hr' : (arr.uset (rs + j) (sqrDiagStep a n hn j h (arr.uget (rs + j) (hr.uset_bound h)) c).1
        (hr.uset_bound h)).valAt (rs.toNat + (j.toNat + 1))
        (n.toNat - (j.toNat + 1)) =
          arr.valAt (rs.toNat + (j.toNat + 1)) (n.toNat - (j.toNat + 1)) :=
      UInt64Array.valAt_congr _ fun i hi _ => by rw [getElem!_uset]; simp only [hidx]; split <;> lia -filterFacts +splitMatch
    have hx : arr.uget (rs + j) (hr.uset_bound h) = arr[rs.toNat + j.toNat]! := by
      rw [uget_eq_getElem!, hidx]
    refine ⟨ih₁, fun i hi => ?_, ?_⟩
    · rw [ih₂ i (by lia -filterFacts +splitMatch), getElem!_uset]
      simp only [hidx]
      split <;> lia -filterFacts +splitMatch
    · rw [hr'] at ih₃
      obtain ⟨k, hk⟩ : ∃ k, n.toNat - j.toNat = k + 1 := ⟨n.toNat - j.toNat - 1, by lia -filterFacts +splitMatch⟩
      rw [show n.toNat - (j.toNat + 1) = k by lia -filterFacts +splitMatch, ← Nat.add_assoc] at ih₃
      rw [hk, UInt64Array.valAt_succ, UInt64Array.valAt_succ, hv, diagTail, ← hx,
        Nat.mul_succ, Nat.pow_add]
      have := sqrDiagStep_spec a n hn j h (arr.uget (rs + j) (hr.uset_bound h)) c
      generalize (foldUInPlace (β := UInt64) _ _ _ _ _ _ _).1.valAt _ _ = R at *
      generalize (foldUInPlace (β := UInt64) _ _ _ _ _ _ _).2.toNat = c' at *
      generalize (sqrDiagStep a n hn j h _ c).2.toNat = c₁ at *
      generalize (sqrDiagStep a n hn j h _ c).1.toNat = s at *
      generalize arr.valAt _ k = R₀ at *
      generalize diagTail a _ k = D at *
      generalize 2 ^ (64 * k) = P at *
      grind
  | case2 arr hr j c h =>
    rw [foldUInPlace_ge _ _ _ _ _ _ _ h]
    have : n.toNat - j.toNat = 0 := by have := USize.lt_iff_toNat_lt (a := j) (b := n); lia -filterFacts +splitMatch
    simp [this, diagTail]

/-! ## The cross products -/

private theorem MulBound.toNat_add {arr : UInt64Array} {rs : USize} {n : Nat}
    (hr : MulBound arr rs n n) {i : USize} (hi : i.toNat ≤ n) :
    (rs + i).toNat = rs.toNat + i.toNat :=
  USize.toNat_add_of_lt (by lia -filterFacts +splitMatch)

private theorem MulBound.toNat_one {arr : UInt64Array} {rs : USize} {n : Nat}
    (hr : MulBound arr rs n n) {i : USize} (hi : i.toNat < n) : (i + 1).toNat = i.toNat + 1 := by
  rw [USize.toNat_add_of_lt (by rw [USize.toNat_one]; lia -filterFacts +splitMatch), USize.toNat_one]

/--
Row `i` of `sqrRowsLoop` by `addMul1LoopK`: the carry goes to its limb inside the continuation,
so that it is never boxed, and the row returns the array with its size.
-/
@[inline] def sqrRowK (arr : UInt64Array) (rs : USize) (a : USlice)
    (hr : MulBound arr rs a.size.toNat a.size.toNat) (i : USize) (hi : i.toNat ≤ a.size.toNat)
    (h : i + 1 < a.size) (hi' : i.toNat < a.size.toNat) : {arr' : UInt64Array // arr'.size = arr.size} :=
  addMul1LoopK arr.size arr rfl (rs + i) a a.size (USize.le_iff_toNat_le.2 (Nat.le_refl _))
    (by rw [LoopBound, hr.toNat_add hi]; constructor <;> lia -filterFacts +splitMatch)
    (a[i]'(USize.lt_iff_toNat_lt.2 hi')) (i + 1) 0 fun arr' h' c =>
      ⟨arr'.uset (rs + i + a.size) c (by
          rw [h', USize.toNat_add_of_lt (by rw [hr.toNat_add hi]; lia -filterFacts +splitMatch), hr.toNat_add hi]
          have := USize.lt_iff_toNat_lt.1 h
          rw [hr.toNat_one hi'] at this
          lia -filterFacts +splitMatch), by rw [size_uset, h']⟩

private theorem sqrRowK_eq (arr : UInt64Array) (rs : USize) (a : USlice)
    (hr : MulBound arr rs a.size.toNat a.size.toNat) (i : USize) (hi : i.toNat ≤ a.size.toNat)
    (h : i + 1 < a.size) (hi' : i.toNat < a.size.toNat) (hb) (hu) :
    (sqrRowK arr rs a hr i hi h hi').1 =
      (addMul1Loop arr (rs + i) a a.size (USize.le_iff_toNat_le.2 (Nat.le_refl _)) hb
        (a[i]'(USize.lt_iff_toNat_lt.2 hi')) (i + 1) 0).1.uset (rs + i + a.size)
        (addMul1Loop arr (rs + i) a a.size (USize.le_iff_toNat_le.2 (Nat.le_refl _)) hb
          (a[i]'(USize.lt_iff_toNat_lt.2 hi')) (i + 1) 0).2 hu := by
  rw [sqrRowK, addMul1LoopK_eq (hk := size_addMul1Loop ..)]

/--
Adds rows `i` to `a.size - 2` of the cross products to the limbs of `arr`: row `i` is `aᵢ` times
the limbs of `a` above `i`, from limb `rs + 2 i + 1` on, and its carry goes to limb
`rs + i + a.size`.
-/
def sqrRowsLoop (arr : UInt64Array) (rs : USize) (a : USlice)
    (hr : MulBound arr rs a.size.toNat a.size.toNat) (i : USize) (hi : i.toNat ≤ a.size.toNat) :
    UInt64Array :=
  if h : i + 1 < a.size then
    have hi' : i.toNat < a.size.toNat := by
      have := USize.lt_iff_toNat_lt.1 h
      rw [USize.toNat_add_of_lt (by rw [USize.toNat_one]; lia -filterFacts +splitMatch), USize.toNat_one] at this
      lia -filterFacts +splitMatch
    let p := sqrRowK arr rs a hr i hi h hi'
    sqrRowsLoop p.1 rs a (by simp only [MulBound, p.2]; exact hr) (i + 1)
      (by rw [hr.toNat_one hi']; lia -filterFacts +splitMatch)
  else
    arr
termination_by a.size.toNat - i.toNat
decreasing_by
  rw [hr.toNat_one hi']
  lia -filterFacts +splitMatch

private theorem sqrRowsLoop_spec (arr : UInt64Array) (rs : USize) (a : USlice)
    (hr : MulBound arr rs a.size.toNat a.size.toNat) (i : USize) (hi : i.toNat ≤ a.size.toNat) :
    (sqrRowsLoop arr rs a hr i hi).size = arr.size ∧
      (∀ k, (k < rs.toNat + 2 * i.toNat + 1 ∨ rs.toNat + 2 * a.size.toNat ≤ k) →
        (sqrRowsLoop arr rs a hr i hi)[k]! = arr[k]!) ∧
      (i.toNat + 1 ≤ a.size.toNat →
        (sqrRowsLoop arr rs a hr i hi).valAt rs.toNat (2 * a.size.toNat - 1) =
          arr.valAt rs.toNat (a.size.toNat + i.toNat) +
            2 ^ (64 * (2 * i.toNat + 1)) * crossSum a i.toNat (a.size.toNat - i.toNat)) := by
  induction arr, hr, i, hi using sqrRowsLoop.induct rs a with
  | case1 arr hr i hi h hi' p ih =>
    rw [sqrRowsLoop]
    simp only [h, ↓reduceDIte]
    have hI₁ := hr.toNat_one hi'
    have hrow := hr.toNat_add hi
    have hI₂ := USize.lt_iff_toNat_lt.1 h
    rw [hI₁] at hI₂
    have htop : (rs + i + a.size).toNat = rs.toNat + i.toNat + a.size.toNat := by
      rw [USize.toNat_add_of_lt (by rw [hrow]; lia -filterFacts +splitMatch), hrow]
    obtain ⟨hp₁, hp₂, hp₃⟩ := addMul1Loop_spec arr (rs + i) a a.size
      (USize.le_iff_toNat_le.2 (Nat.le_refl _))
      (by rw [LoopBound, hrow]; constructor <;> lia -filterFacts +splitMatch) (a[i]'(USize.lt_iff_toNat_lt.2 hi')) (i + 1) 0
    simp only [hrow, hI₁, UInt64.toNat_zero, Nat.add_zero] at hp₂ hp₃
    have e := sqrRowK_eq arr rs a hr i hi h hi' (by rw [LoopBound, hrow]; constructor <;> lia -filterFacts +splitMatch)
      (by rw [hp₁, htop]; lia -filterFacts +splitMatch)
    simp only [show p = sqrRowK arr rs a hr i hi h hi' from rfl] at ih
    obtain ⟨ih₁, ih₂, ih₃⟩ := ih
    generalize sqrRowsLoop (sqrRowK arr rs a hr i hi h hi').1 rs a _ (i + 1) _ = X at ih₁ ih₂ ih₃ ⊢
    rw [e] at ih₁ ih₂ ih₃
    simp only [size_uset] at ih₁
    rw [hI₁] at ih₂ ih₃
    refine ⟨ih₁.trans hp₁, fun k hk => ?_, fun _ => ?_⟩
    · rw [ih₂ k (by lia -filterFacts +splitMatch), getElem!_uset, htop]
      simp only [show ¬(rs.toNat + i.toNat + a.size.toNat = k) by lia -filterFacts +splitMatch, ↓reduceIte]
      exact hp₂ k (by lia -filterFacts +splitMatch)
    · rw [ih₃ (by lia -filterFacts +splitMatch)]
      generalize hp : addMul1Loop arr (rs + i) a a.size _ _ _ (i + 1) 0 = p at *
      -- The new row: the limbs below it, the row itself, and its carry.
      have hlow : (p.1.uset (rs + i + a.size) p.2 (by rw [hp₁, htop]; lia -filterFacts +splitMatch)).valAt rs.toNat
          (2 * i.toNat + 1) = arr.valAt rs.toNat (2 * i.toNat + 1) :=
        UInt64Array.valAt_congr _ fun k _ hk => by
          rw [getElem!_uset, htop]
          simp only [show ¬(rs.toNat + i.toNat + a.size.toNat = k) by lia -filterFacts +splitMatch, ↓reduceIte]
          exact hp₂ k (by lia -filterFacts +splitMatch)
      have hrow' : (p.1.uset (rs + i + a.size) p.2 (by rw [hp₁, htop]; lia -filterFacts +splitMatch)).valAt
          (rs.toNat + i.toNat + (i.toNat + 1)) (a.size.toNat - (i.toNat + 1)) =
          p.1.valAt (rs.toNat + i.toNat + (i.toNat + 1)) (a.size.toNat - (i.toNat + 1)) :=
        UInt64Array.valAt_congr _ fun k _ hk => by
          rw [getElem!_uset, htop]
          simp only [show ¬(rs.toNat + i.toNat + a.size.toNat = k) by lia -filterFacts +splitMatch, ↓reduceIte]
      have htop' : (p.1.uset (rs + i + a.size) p.2 (by rw [hp₁, htop]; lia -filterFacts +splitMatch))[rs.toNat + i.toNat +
          a.size.toNat]! = p.2 := by
        rw [getElem!_uset, htop]
        simp
      have hsplit : ∀ arr' : UInt64Array, arr'.valAt rs.toNat (a.size.toNat + (i.toNat + 1)) =
          arr'.valAt rs.toNat (2 * i.toNat + 1) + 2 ^ (64 * (2 * i.toNat + 1)) *
            (arr'.valAt (rs.toNat + i.toNat + (i.toNat + 1)) (a.size.toNat - (i.toNat + 1)) +
              2 ^ (64 * (a.size.toNat - (i.toNat + 1))) *
                arr'[rs.toNat + i.toNat + a.size.toNat]!.toNat) := by
        intro arr'
        rw [show a.size.toNat + (i.toNat + 1) = 2 * i.toNat + 1 +
            (a.size.toNat - (i.toNat + 1) + 1) by lia -filterFacts +splitMatch,
          UInt64Array.valAt_add arr' rs.toNat (2 * i.toNat + 1),
          UInt64Array.valAt_add arr' (rs.toNat + (2 * i.toNat + 1))
            (a.size.toNat - (i.toNat + 1)) 1,
          UInt64Array.valAt_one,
          show rs.toNat + (2 * i.toNat + 1) = rs.toNat + i.toNat + (i.toNat + 1) by lia -filterFacts +splitMatch,
          show rs.toNat + i.toNat + (i.toNat + 1) + (a.size.toNat - (i.toNat + 1)) =
            rs.toNat + i.toNat + a.size.toNat by lia -filterFacts +splitMatch]
      have hsplit₀ : arr.valAt rs.toNat (a.size.toNat + i.toNat) =
          arr.valAt rs.toNat (2 * i.toNat + 1) + 2 ^ (64 * (2 * i.toNat + 1)) *
            arr.valAt (rs.toNat + i.toNat + (i.toNat + 1)) (a.size.toNat - (i.toNat + 1)) := by
        rw [show a.size.toNat + i.toNat = 2 * i.toNat + 1 + (a.size.toNat - (i.toNat + 1)) by lia -filterFacts +splitMatch,
          UInt64Array.valAt_add, show rs.toNat + (2 * i.toNat + 1) =
            rs.toNat + i.toNat + (i.toNat + 1) by lia -filterFacts +splitMatch]
      rw [hsplit, hlow, hrow', htop', hsplit₀]
      have hc : crossSum a i.toNat (a.size.toNat - i.toNat) =
          sqLimb a i.toNat * sqTail a (i.toNat + 1) +
            2 ^ 128 * crossSum a (i.toNat + 1) (a.size.toNat - (i.toNat + 1)) := by
        rw [show a.size.toNat - i.toNat = a.size.toNat - (i.toNat + 1) + 1 by lia -filterFacts +splitMatch, crossSum]
      have hx : (a[i]'(USize.lt_iff_toNat_lt.2 hi')).toNat = sqLimb a i.toNat := by
        rw [USlice.getElem_eq_getElem!, sqLimb]
      rw [hx, ← sqTail] at hp₃
      rw [hc, show 2 * (i.toNat + 1) + 1 = 2 * i.toNat + 1 + 2 by lia -filterFacts +splitMatch, Nat.mul_add 64 _ 2,
        Nat.pow_add]
      generalize p.1.valAt _ _ = R at *
      generalize p.2.toNat = c at *
      generalize arr.valAt _ (a.size.toNat - (i.toNat + 1)) = R₀ at *
      generalize arr.valAt rs.toNat (2 * i.toNat + 1) = L at *
      generalize sqLimb a i.toNat = x at *
      generalize sqTail a (i.toNat + 1) = T at *
      generalize crossSum a (i.toNat + 1) _ = C at *
      generalize 2 ^ (64 * (2 * i.toNat + 1)) = P at *
      generalize 2 ^ (64 * (a.size.toNat - (i.toNat + 1))) = Q at *
      grind
  | case2 arr hr i hi h =>
    rw [sqrRowsLoop]
    simp only [h, ↓reduceDIte]
    refine ⟨by simp, by simp, fun hI => ?_⟩
    have hI' : i.toNat + 1 = a.size.toNat := by
      have hI₁ := hr.toNat_one (i := i) (by lia -filterFacts +splitMatch)
      have := mt (USize.lt_iff_toNat_lt (a := i + 1) (b := a.size)).2 h
      rw [hI₁] at this
      lia -filterFacts +splitMatch
    rw [show a.size.toNat - i.toNat = 1 by lia -filterFacts +splitMatch, crossSum, crossSum,
      show i.toNat + 1 = a.size.toNat by lia -filterFacts +splitMatch, sqTail_size,
      show a.size.toNat + i.toNat = 2 * a.size.toNat - 1 by lia -filterFacts +splitMatch]
    simp

/-! ### Two rows per pass -/

private theorem ite_ne {α : Type} {k m : Nat} (x y : α) (h : k ≠ m) :
    (if k = m then x else y) = y := by simp [h]

private theorem ite_eq' {α : Type} {k m : Nat} (x y : α) (h : k = m) :
    (if k = m then x else y) = x := by simp [h]

private theorem getElem!_set' (a : UInt64Array) (i : Nat) (v : UInt64) (h : i < a.size) (j : Nat) :
    (a.set i v h)[j]! = if i = j then v else a[j]! := by
  rw [getElem!_eq_getElem!_toArray, getElem!_eq_getElem!_toArray, toArray_set]
  have := a.size_toArray
  grind

/-- The facts that bound the indices of `sqrRow2K`. -/
private theorem sqr2_facts {arr : UInt64Array} {rs : USize} {a : USlice}
    (hr : MulBound arr rs a.size.toNat a.size.toNat) {i : USize} (hi' : i.toNat < a.size.toNat)
    (h : i + 1 + 1 < a.size) :
    (rs + i).toNat + a.size.toNat ≤ arr.size ∧ (i + 1).toNat < a.size.toNat ∧
      (i + 1).toNat = i.toNat + 1 ∧ (i + 1 + 1).toNat = i.toNat + 2 ∧
      i.toNat + 2 < a.size.toNat ∧ (rs + i).toNat = rs.toNat + i.toNat ∧
      (rs + i + a.size).toNat = rs.toNat + i.toNat + a.size.toNat ∧
      (rs + i + a.size + 1).toNat = rs.toNat + i.toNat + a.size.toNat + 1 ∧
      rs.toNat + a.size.toNat + a.size.toNat ≤ arr.size ∧
      rs.toNat + a.size.toNat + a.size.toNat < USize.size := by
  have h₁ := hr.toNat_one hi'
  have h₂ := USize.lt_iff_toNat_lt.1 h
  have hm := hr
  rw [MulBound] at hm
  rw [USize.toNat_add_of_lt (by rw [USize.toNat_one]; lia -filterFacts +splitMatch), USize.toNat_one, h₁] at h₂
  have hrow := hr.toNat_add (i := i) (by lia -filterFacts +splitMatch)
  have htop : (rs + i + a.size).toNat = rs.toNat + i.toNat + a.size.toNat := by
    rw [USize.toNat_add_of_lt (by rw [hrow]; lia -filterFacts +splitMatch), hrow]
  refine ⟨by rw [hrow]; lia -filterFacts +splitMatch, by rw [h₁]; lia -filterFacts +splitMatch, h₁, ?_, by lia -filterFacts +splitMatch, hrow, htop, ?_, hm.1, hm.2⟩
  · rw [USize.toNat_add_of_lt (by rw [USize.toNat_one, h₁]; lia -filterFacts +splitMatch), USize.toNat_one, h₁]
  · rw [USize.toNat_add_of_lt (by rw [USize.toNat_one, htop]; lia -filterFacts +splitMatch), USize.toNat_one, htop]

/--
Rows `i` and `i + 1` of the cross products in one pass, like GMP's `mpn_addmul_2`, as an
`inplace` program: row `i`'s first product `aᵢ aᵢ₊₁` alone into limb `rs + 2 i + 1`, then
`aᵢ + β aᵢ₊₁` times the limbs of `a` from `i + 2` on, from limb `rs + 2 i + 2` on, and the
carries into the two limbs above. It ends with `then`, so that nothing is paired: without it, the
program's result pair cost 14–15% of the squares from 16 to 88 limbs.
-/
@[inline] def sqrRow2K (arr : UInt64Array) (rs : USize) (a : USlice)
    (hr : MulBound arr rs a.size.toNat a.size.toNat) (i : USize) (hi' : i.toNat < a.size.toNat)
    (h : i + 1 + 1 < a.size) : {arr' : UInt64Array // arr'.size = arr.size} :=
  have hf := sqr2_facts hr hi' h
  let x₀ := a[i]'(USize.lt_iff_toNat_lt.2 hi')
  let x₁ := a[i + 1]'(USize.lt_iff_toNat_lt.2 hf.2.1)
  inplace arr do
    let z := arr[rs + i + (i + 1)]
    let (w, e₀, e₁) := addMul2Word z x₁ x₀ 0 0 0
    arr[rs + i + (i + 1)] := w
    for j in (i + 1 + 1)...a.size with (c₀ := e₀) (c₁ := e₁) do
      let z := arr[rs + i + j]
      let (w, d₀, d₁) := addMul2Word z (a[j]'(USize.lt_iff_toNat_lt.2 (by assumption))) x₀ x₁ c₀ c₁
      arr[rs + i + j] := w
      c₀ := d₀
      c₁ := d₁
    arr[rs + i + a.size] := c₀
    arr[rs + i + a.size + 1] := c₁
  then fun _ arr' h => ⟨arr', h⟩

private theorem sqrRow2K_spec (arr : UInt64Array) (rs : USize) (a : USlice)
    (hr : MulBound arr rs a.size.toNat a.size.toNat) (i : USize) (hi' : i.toNat < a.size.toNat)
    (h : i + 1 + 1 < a.size) :
    (sqrRow2K arr rs a hr i hi' h).1.size = arr.size ∧
      (∀ k, (k < rs.toNat + 2 * i.toNat + 1 ∨ rs.toNat + i.toNat + a.size.toNat + 2 ≤ k) →
        (sqrRow2K arr rs a hr i hi' h).1[k]! = arr[k]!) ∧
      (sqrRow2K arr rs a hr i hi' h).1.valAt (rs.toNat + 2 * i.toNat + 1)
          (a.size.toNat - i.toNat + 1) =
        arr.valAt (rs.toNat + 2 * i.toNat + 1) (a.size.toNat - i.toNat - 1) +
          crossSum a i.toNat 2 := by
  obtain ⟨hw, h1, hI₁, hI₂, hI, hrow, htop, htop1, hm1, hm2⟩ := sqr2_facts hr hi' h
  have lb : ∀ arr' : UInt64Array, arr'.size = arr.size → LoopBound arr' (rs + i) a.size :=
    fun arr' hs => by rw [LoopBound, hs, hrow]; constructor <;> lia -filterFacts +splitMatch
  have e := fun (γ : Type) (k : UInt64 → UInt64 → InPlace.Tail arr.size γ) arr' hs c =>
    run_addMul2Loop a (a[i]'(USize.lt_iff_toNat_lt.2 hi')) (a[i + 1]'(USize.lt_iff_toNat_lt.2 h1))
      (rs + i) (i + 1 + 1) hw k arr' (lb arr' hs) (i + 1 + 1) (Nat.le_refl _) c hs
  simp only [sqrRow2K, runInPlaceThenOf_eq, InPlace.Tail.run_readThen, InPlace.Tail.run_writeThen,
    InPlace.Tail.forIn2_eq, InPlace.Tail.run_done, e]
  have hfirst : (rs + i + (i + 1)).toNat = rs.toNat + 2 * i.toNat + 1 := by
    rw [USize.toNat_add_of_lt (by rw [hrow, hI₁]; lia -filterFacts +splitMatch), hrow, hI₁]; lia -filterFacts +splitMatch
  have hb₁ : (rs + i + (i + 1)).toNat < arr.size := by rw [hfirst]; lia -filterFacts +splitMatch
  have hz' : arr[(rs + i + (i + 1)).toNat]! = arr[(rs + i + (i + 1)).toNat]'hb₁ :=
    getElem!_eq_getElem _ _ hb₁
  generalize arr[(rs + i + (i + 1)).toNat]'hb₁ = z at hz' ⊢
  have hW := addMul2_word z (a[i + 1]'(USize.lt_iff_toNat_lt.2 h1))
    (a[i]'(USize.lt_iff_toNat_lt.2 hi')) 0 0 0
  generalize addMul2Word z (a[i + 1]'(USize.lt_iff_toNat_lt.2 h1))
    (a[i]'(USize.lt_iff_toNat_lt.2 hi')) 0 0 0 = W at hW ⊢
  have hA₁ : ∀ k, (arr.set (rs + i + (i + 1)).toNat W.1 hb₁)[k]! =
      if (rs + i + (i + 1)).toNat = k then W.1 else arr[k]! := fun k => getElem!_set' ..
  obtain ⟨q₁, q₂, q₃⟩ := addMul2Loop_spec (arr.set (rs + i + (i + 1)).toNat W.1 hb₁) (rs + i) a
    a.size (USize.le_iff_toNat_le.2 (Nat.le_refl _)) (lb _ (size_set ..))
    (a[i]'(USize.lt_iff_toNat_lt.2 hi')) (a[i + 1]'(USize.lt_iff_toNat_lt.2 h1)) (i + 1 + 1) W.2
  simp only [hrow, hI₂] at q₂ q₃
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = addMul2Loop (arr.set (rs + i + (i + 1)).toNat W.1 hb₁) (rs + i) a
      a.size (USize.le_iff_toNat_le.2 (Nat.le_refl _)) (lb _ (size_set ..))
      (a[i]'(USize.lt_iff_toNat_lt.2 hi')) (a[i + 1]'(USize.lt_iff_toNat_lt.2 h1)) (i + 1 + 1)
      W.2 := ⟨_, rfl⟩
  rw [← hQ] at q₁ q₂ q₃
  simp only [← hQ]
  rw [size_set] at q₁
  have hQ₁ : (rs + i + a.size).toNat < Q.1.size := by rw [q₁, htop]; lia -filterFacts +splitMatch
  have hQ₂ : (rs + i + a.size + 1).toNat < (Q.1.set (rs + i + a.size).toNat Q.2.1 hQ₁).size := by
    rw [size_set, q₁, htop1]; lia -filterFacts +splitMatch
  have hgp : ∀ k, ((Q.1.set (rs + i + a.size).toNat Q.2.1 hQ₁).set (rs + i + a.size + 1).toNat
      Q.2.2 hQ₂)[k]! = if k = rs.toNat + i.toNat + a.size.toNat + 1 then Q.2.2 else
        if k = rs.toNat + i.toNat + a.size.toNat then Q.2.1 else Q.1[k]! := by
    intro k
    rw [getElem!_set', getElem!_set', htop, htop1]
    by_cases e₁ : k = rs.toNat + i.toNat + a.size.toNat + 1
    · simp [e₁]
    · by_cases e₂ : k = rs.toNat + i.toNat + a.size.toNat
      · simp [e₂]
      · simp only [e₁, e₂, ↓reduceIte, show ¬ rs.toNat + i.toNat + a.size.toNat + 1 = k by lia -filterFacts +splitMatch,
          show ¬ rs.toNat + i.toNat + a.size.toNat = k by lia -filterFacts +splitMatch]
  refine ⟨by rw [size_set, size_set, q₁], fun k hk => ?_, ?_⟩
  · rw [hgp, ite_ne _ _ (by lia -filterFacts +splitMatch), ite_ne _ _ (by lia -filterFacts +splitMatch), q₂ k (by lia -filterFacts +splitMatch), hA₁, hfirst,
      ite_ne _ _ (by lia -filterFacts +splitMatch)]
  · -- The window: the first limb, the pass, and the two carries.
    generalize ((Q.1.set (rs + i + a.size).toNat Q.2.1 hQ₁).set (rs + i + a.size + 1).toNat
      Q.2.2 hQ₂) = P at hgp ⊢
    have hp₀ : P[rs.toNat + 2 * i.toNat + 1]! = W.1 := by
      rw [hgp, ite_ne _ _ (by lia -filterFacts +splitMatch), ite_ne _ _ (by lia -filterFacts +splitMatch), q₂ _ (.inl (by lia -filterFacts +splitMatch)), hA₁, hfirst,
        ite_eq' _ _ rfl]
    have hpt : P.valAt (rs.toNat + i.toNat + a.size.toNat) 2 =
        Q.2.1.toNat + 2 ^ 64 * Q.2.2.toNat := by
      rw [UInt64Array.valAt_succ, UInt64Array.valAt_one, hgp, hgp, ite_ne _ _ (by lia -filterFacts +splitMatch),
        ite_eq' _ _ rfl, ite_eq' _ _ rfl]
    have hmid : P.valAt (rs.toNat + i.toNat + (i.toNat + 2)) (a.size.toNat - (i.toNat + 2)) =
        Q.1.valAt (rs.toNat + i.toNat + (i.toNat + 2)) (a.size.toNat - (i.toNat + 2)) :=
      UInt64Array.valAt_congr _ fun k _ hk => by rw [hgp, ite_ne _ _ (by lia -filterFacts +splitMatch), ite_ne _ _ (by lia -filterFacts +splitMatch)]
    have hmid₁ : (arr.set (rs + i + (i + 1)).toNat W.1 hb₁).valAt
        (rs.toNat + i.toNat + (i.toNat + 2)) (a.size.toNat - (i.toNat + 2)) =
        arr.valAt (rs.toNat + i.toNat + (i.toNat + 2)) (a.size.toNat - (i.toNat + 2)) :=
      UInt64Array.valAt_congr _ fun k _ hk => by rw [hA₁, hfirst, ite_ne _ _ (by lia -filterFacts +splitMatch)]
    rw [show a.size.toNat - i.toNat + 1 = 1 + (a.size.toNat - (i.toNat + 2) + 2) by lia -filterFacts +splitMatch,
      UInt64Array.valAt_add, UInt64Array.valAt_add _ _ (a.size.toNat - (i.toNat + 2)) 2,
      UInt64Array.valAt_one, hp₀,
      show rs.toNat + 2 * i.toNat + 1 + 1 = rs.toNat + i.toNat + (i.toNat + 2) by lia -filterFacts +splitMatch, hmid,
      show rs.toNat + i.toNat + (i.toNat + 2) + (a.size.toNat - (i.toNat + 2)) =
        rs.toNat + i.toNat + a.size.toNat by lia -filterFacts +splitMatch, hpt,
      show a.size.toNat - i.toNat - 1 = 1 + (a.size.toNat - (i.toNat + 2)) by lia -filterFacts +splitMatch,
      UInt64Array.valAt_add, UInt64Array.valAt_one, ← hfirst, hz', hfirst,
      show rs.toNat + 2 * i.toNat + 1 + 1 = rs.toNat + i.toNat + (i.toNat + 2) by lia -filterFacts +splitMatch]
    rw [hmid₁] at q₃
    -- The cross products of rows `i` and `i + 1`.
    have hx₀ : (a[i]'(USize.lt_iff_toNat_lt.2 hi')).toNat = sqLimb a i.toNat := by
      rw [USlice.getElem_eq_getElem!, sqLimb]
    have hx₁ : (a[i + 1]'(USize.lt_iff_toNat_lt.2 h1)).toNat = sqLimb a (i.toNat + 1) := by
      rw [USlice.getElem_eq_getElem!, sqLimb, hI₁]
    have hT : a.array.valAt (a.start.toNat + (i.toNat + 2)) (a.size.toNat - (i.toNat + 2)) =
        sqTail a (i.toNat + 2) := by rw [sqTail]
    rw [hx₀, hx₁, hT] at q₃
    rw [hx₀, hx₁] at hW
    simp only [UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero] at hW
    simp only [crossSum, Nat.mul_zero, Nat.add_zero]
    rw [sqTail_succ a (i.toNat + 1) (by lia -filterFacts +splitMatch)]
    generalize Q.1.valAt _ _ = R at *
    generalize arr.valAt _ _ = R₀ at *
    generalize sqTail a (i.toNat + 2) = T at *
    generalize sqLimb a i.toNat = x₀ at *
    generalize sqLimb a (i.toNat + 1) = x₁ at *
    generalize 2 ^ (64 * (a.size.toNat - (i.toNat + 2))) = M at *
    generalize W.1.toNat = w at *
    generalize W.2.1.toNat = e₀ at *
    generalize W.2.2.toNat = e₁ at *
    generalize Q.2.1.toNat = c₀ at *
    generalize Q.2.2.toNat = c₁ at *
    generalize z.toNat = z' at *
    grind

/--
`sqrRowsLoop` two rows at a time by `sqrRow2K`, and the last row by `sqrRowK` when only one row
with cross products is left.
-/
def sqrRowsLoop2 (arr : UInt64Array) (rs : USize) (a : USlice)
    (hr : MulBound arr rs a.size.toNat a.size.toNat) (i : USize) (hi : i.toNat ≤ a.size.toNat) :
    UInt64Array :=
  if h : i + 1 < a.size then
    have hi' : i.toNat < a.size.toNat := by
      have := USize.lt_iff_toNat_lt.1 h
      rw [USize.toNat_add_of_lt (by rw [USize.toNat_one]; lia -filterFacts +splitMatch), USize.toNat_one] at this
      lia -filterFacts +splitMatch
    if h' : i + 1 + 1 < a.size then
      let p := sqrRow2K arr rs a hr i hi' h'
      sqrRowsLoop2 p.1 rs a (by simp only [MulBound, p.2]; exact hr) (i + 1 + 1)
        (by have := (sqr2_facts hr hi' h').2.2.2; lia -filterFacts +splitMatch)
    else
      (sqrRowK arr rs a hr i hi h hi').1
  else
    arr
termination_by a.size.toNat - i.toNat
decreasing_by
  have := (sqr2_facts hr hi' h').2.2.2
  lia -filterFacts +splitMatch

private theorem sqrRowsLoop2_spec (arr : UInt64Array) (rs : USize) (a : USlice)
    (hr : MulBound arr rs a.size.toNat a.size.toNat) (i : USize) (hi : i.toNat ≤ a.size.toNat) :
    (sqrRowsLoop2 arr rs a hr i hi).size = arr.size ∧
      (∀ k, (k < rs.toNat + 2 * i.toNat + 1 ∨ rs.toNat + 2 * a.size.toNat ≤ k) →
        (sqrRowsLoop2 arr rs a hr i hi)[k]! = arr[k]!) ∧
      (i.toNat + 1 ≤ a.size.toNat →
        (sqrRowsLoop2 arr rs a hr i hi).valAt rs.toNat (2 * a.size.toNat - 1) =
          arr.valAt rs.toNat (a.size.toNat + i.toNat) +
            2 ^ (64 * (2 * i.toNat + 1)) * crossSum a i.toNat (a.size.toNat - i.toNat)) := by
  induction arr, hr, i, hi using sqrRowsLoop2.induct rs a with
  | case1 arr hr i hi h hi' h' p ih =>
    rw [sqrRowsLoop2]
    simp only [h, h', ↓reduceDIte]
    obtain ⟨-, -, -, hI₂, hI, -⟩ := sqr2_facts hr hi' h'
    obtain ⟨p₁, p₂, p₃⟩ := sqrRow2K_spec arr rs a hr i hi' h'
    simp only [show p = sqrRow2K arr rs a hr i hi' h' from rfl] at ih
    obtain ⟨ih₁, ih₂, ih₃⟩ := ih
    rw [hI₂] at ih₂ ih₃
    generalize sqrRowsLoop2 (sqrRow2K arr rs a hr i hi' h').1 rs a _ (i + 1 + 1) _ = X at ih₁ ih₂ ih₃ ⊢
    generalize (sqrRow2K arr rs a hr i hi' h').1 = P at p₁ p₂ p₃ ih₁ ih₂ ih₃
    refine ⟨ih₁.trans p₁, fun k hk => by rw [ih₂ k (by lia -filterFacts +splitMatch), p₂ k (by lia -filterFacts +splitMatch)], fun _ => ?_⟩
    rw [ih₃ (by lia -filterFacts +splitMatch)]
    have hlow : P.valAt rs.toNat (2 * i.toNat + 1) = arr.valAt rs.toNat (2 * i.toNat + 1) :=
      UInt64Array.valAt_congr _ fun k _ hk => p₂ k (.inl (by lia -filterFacts +splitMatch))
    rw [show a.size.toNat + (i.toNat + 2) = 2 * i.toNat + 1 + (a.size.toNat - i.toNat + 1) by lia -filterFacts +splitMatch,
      UInt64Array.valAt_add P rs.toNat (2 * i.toNat + 1), hlow, ← Nat.add_assoc, p₃,
      show a.size.toNat + i.toNat = 2 * i.toNat + 1 + (a.size.toNat - i.toNat - 1) by lia -filterFacts +splitMatch,
      UInt64Array.valAt_add arr rs.toNat (2 * i.toNat + 1), ← Nat.add_assoc,
      show a.size.toNat - i.toNat = a.size.toNat - (i.toNat + 2) + 1 + 1 by lia -filterFacts +splitMatch]
    simp only [crossSum, Nat.mul_zero, Nat.add_zero]
    rw [show i.toNat + 1 + 1 = i.toNat + 2 by lia -filterFacts +splitMatch,
      show 64 * (2 * (i.toNat + 2) + 1) = 64 * (2 * i.toNat + 1) + 128 + 128 by lia -filterFacts +splitMatch,
      Nat.pow_add, Nat.pow_add]
    generalize crossSum a (i.toNat + 2) _ = C
    generalize arr.valAt _ (a.size.toNat - i.toNat - 1) = R
    generalize arr.valAt rs.toNat (2 * i.toNat + 1) = L
    generalize sqLimb a i.toNat * sqTail a (i.toNat + 1) = u
    generalize sqLimb a (i.toNat + 1) * sqTail a (i.toNat + 2) = v
    generalize 2 ^ (64 * (2 * i.toNat + 1)) = M
    grind
  | case2 arr hr i hi h hi' h' =>
    rw [sqrRowsLoop2]
    simp only [h, h', ↓reduceDIte]
    -- The last row: one step of `sqrRowsLoop`, after which it stops.
    have e : (sqrRowK arr rs a hr i hi h hi').1 = sqrRowsLoop arr rs a hr i hi := by
      rw [sqrRowsLoop]
      simp only [h, ↓reduceDIte]
      rw [sqrRowsLoop]
      simp only [h', ↓reduceDIte]
    rw [e]
    exact sqrRowsLoop_spec arr rs a hr i hi
  | case3 arr hr i hi h =>
    rw [sqrRowsLoop2]
    simp only [h, ↓reduceDIte]
    have := sqrRowsLoop_spec arr rs a hr i hi
    rw [show sqrRowsLoop arr rs a hr i hi = arr by rw [sqrRowsLoop]; simp [h]] at this
    exact ⟨trivial, fun _ _ => trivial, this.2.2⟩

/-! ## The square -/

/-! ### Row 0 -/

/-- Limb `rs` cleared, then row 0, `a₀` times the limbs of `a` above it, from limb `rs + 1` on. -/
def sqrRow0 (arr : UInt64Array) (rs : USize) (a : USlice)
    (hb : MulBound arr rs a.size.toNat a.size.toNat) (ha : 0 < a.size) : UInt64Array :=
  let arr₀ := arr.uset rs 0 (by rw [MulBound] at hb; have := USize.lt_iff_toNat_lt.1 ha; lia -filterFacts +splitMatch)
  let p := mul1Loop arr₀ rs a a.size (USize.le_iff_toNat_le.2 (Nat.le_refl _))
    (by simp only [arr₀, LoopBound, size_uset]; rw [MulBound] at hb; constructor <;> lia -filterFacts +splitMatch)
    (a[(0 : USize)]'ha) 1 0
  p.1.uset (rs + a.size) p.2 (by
    simp only [p, size_mul1Loop, arr₀, size_uset]
    rw [hb.toNat_add (Nat.le_refl _)]
    rw [MulBound] at hb
    have := USize.lt_iff_toNat_lt.1 ha
    rw [USize.toNat_zero] at this
    lia -filterFacts +splitMatch)

private theorem sqrRow0_spec (arr : UInt64Array) (rs : USize) (a : USlice)
    (hb : MulBound arr rs a.size.toNat a.size.toNat) (ha : 0 < a.size) :
    (sqrRow0 arr rs a hb ha).size = arr.size ∧
      (∀ k, (k < rs.toNat ∨ rs.toNat + a.size.toNat < k) → (sqrRow0 arr rs a hb ha)[k]! = arr[k]!) ∧
      (sqrRow0 arr rs a hb ha).valAt rs.toNat (a.size.toNat + 1) =
        2 ^ 64 * (sqLimb a 0 * sqTail a 1) := by
  have hn := USize.lt_iff_toNat_lt.1 ha
  rw [USize.toNat_zero] at hn
  have hm := hb
  rw [MulBound] at hm
  have hi := hb.toNat_add (i := a.size) (Nat.le_refl _)
  obtain ⟨hp₁, hp₂, hp₃⟩ := mul1Loop_spec (arr.uset rs 0 (by lia -filterFacts +splitMatch)) rs a a.size
    (USize.le_iff_toNat_le.2 (Nat.le_refl _))
    (by simp only [LoopBound, size_uset]; constructor <;> lia -filterFacts +splitMatch)
    (a[(0 : USize)]'ha) 1 0
  simp only [USize.toNat_one, UInt64.toNat_zero, Nat.add_zero, size_uset] at hp₁ hp₂ hp₃
  have hx : (a[(0 : USize)]'ha).toNat = sqLimb a 0 := by
    rw [USlice.getElem_eq_getElem!, USize.toNat_zero, sqLimb]
  rw [hx, ← sqTail] at hp₃
  refine ⟨by simp [sqrRow0, hp₁], fun k hk => ?_, ?_⟩
  · simp only [sqrRow0]
    rw [getElem!_uset, hi]
    simp only [show ¬(rs.toNat + a.size.toNat = k) by lia -filterFacts +splitMatch, ↓reduceIte]
    rw [hp₂ k (by lia -filterFacts +splitMatch), getElem!_uset]
    simp only [show ¬(rs.toNat = k) by lia -filterFacts +splitMatch, ↓reduceIte]
  · simp only [sqrRow0]
    rw [show a.size.toNat + 1 = 1 + ((a.size.toNat - 1) + 1) by lia -filterFacts +splitMatch, UInt64Array.valAt_add,
      UInt64Array.valAt_add, UInt64Array.valAt_one, UInt64Array.valAt_one, getElem!_uset,
      getElem!_uset, hi]
    simp only [show ¬(rs.toNat + a.size.toNat = rs.toNat) by lia -filterFacts +splitMatch,
      show rs.toNat + 1 + (a.size.toNat - 1) = rs.toNat + a.size.toNat by lia -filterFacts +splitMatch, ↓reduceIte]
    rw [hp₂ _ (.inl (by lia -filterFacts +splitMatch)), getElem!_uset]
    simp only [↓reduceIte, UInt64.toNat_zero, Nat.zero_add]
    rw [valAt_uset_of _ _ _ _ _ _ (.inr (by rw [hi]; lia -filterFacts +splitMatch))]
    rw [Nat.mul_one, Nat.mul_comm (sqLimb a 0), ← hp₃]

/-! ### The other rows -/

private theorem sqr_top {arr : UInt64Array} {rs : USize} {a : USlice}
    (hb : MulBound arr rs a.size.toNat a.size.toNat) (ha : 0 < a.size) :
    (rs + (a.size + a.size - 1)).toNat = rs.toNat + (2 * a.size.toNat - 1) := by
  have hn := USize.lt_iff_toNat_lt.1 ha
  rw [USize.toNat_zero] at hn
  rw [MulBound] at hb
  have hs : (a.size + a.size).toNat = a.size.toNat + a.size.toNat := USize.toNat_add_of_lt (by lia -filterFacts +splitMatch)
  have h₁ : (a.size + a.size - 1).toNat = 2 * a.size.toNat - 1 := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by rw [hs, USize.toNat_one]; lia -filterFacts +splitMatch)), hs,
      USize.toNat_one]
    lia -filterFacts +splitMatch
  rw [USize.toNat_add_of_lt (by rw [h₁]; lia -filterFacts +splitMatch), h₁]

/-- Rows 1 on, two at a time, and the top limb cleared: the cross products, from row 0's. -/
def sqrCross (arr : UInt64Array) (rs : USize) (a : USlice)
    (hb : MulBound arr rs a.size.toNat a.size.toNat) (ha : 0 < a.size) : UInt64Array :=
  (sqrRowsLoop2 arr rs a hb 1 (by
      have := USize.lt_iff_toNat_lt.1 ha
      rw [USize.toNat_zero] at this; rw [USize.toNat_one]; lia -filterFacts +splitMatch)).uset
    (rs + (a.size + a.size - 1)) 0 (by
      rw [(sqrRowsLoop2_spec ..).1, sqr_top hb ha]
      rw [MulBound] at hb
      have := USize.lt_iff_toNat_lt.1 ha; rw [USize.toNat_zero] at this
      lia -filterFacts +splitMatch)

private theorem sqrCross_spec (arr : UInt64Array) (rs : USize) (a : USlice)
    (hb : MulBound arr rs a.size.toNat a.size.toNat) (ha : 0 < a.size) :
    (sqrCross arr rs a hb ha).size = arr.size ∧
      (∀ k, (k < rs.toNat + 1 ∨ rs.toNat + 2 * a.size.toNat ≤ k) →
        (sqrCross arr rs a hb ha)[k]! = arr[k]!) ∧
      (arr.valAt rs.toNat (a.size.toNat + 1) = 2 ^ 64 * (sqLimb a 0 * sqTail a 1) →
        (sqrCross arr rs a hb ha).valAt rs.toNat (2 * a.size.toNat) =
          2 ^ 64 * crossSum a 0 a.size.toNat) := by
  have hn := USize.lt_iff_toNat_lt.1 ha
  rw [USize.toNat_zero] at hn
  have ht := sqr_top hb ha
  obtain ⟨h2s, h2u, h2v⟩ := sqrRowsLoop2_spec arr rs a hb 1 (by rw [USize.toNat_one]; lia -filterFacts +splitMatch)
  simp only [USize.toNat_one] at h2u h2v
  refine ⟨by simp [sqrCross, h2s], fun k hk => ?_, fun hpre => ?_⟩
  · simp only [sqrCross]
    rw [getElem!_uset, ht]
    simp only [show ¬(rs.toNat + (2 * a.size.toNat - 1) = k) by lia -filterFacts +splitMatch, ↓reduceIte]
    exact h2u k (by lia -filterFacts +splitMatch)
  · simp only [sqrCross]
    rw [show 2 * a.size.toNat = (2 * a.size.toNat - 1) + 1 by lia -filterFacts +splitMatch, UInt64Array.valAt_add,
      UInt64Array.valAt_one, getElem!_uset, ht]
    simp only [↓reduceIte, UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero]
    rw [valAt_uset_of _ _ _ _ _ _ (.inr (by rw [ht]; lia -filterFacts +splitMatch))]
    rcases Nat.lt_or_ge 1 a.size.toNat with h₂ | h₂
    · rw [h2v (by lia -filterFacts +splitMatch), hpre, show a.size.toNat = (a.size.toNat - 1) + 1 by lia -filterFacts +splitMatch, crossSum,
        show a.size.toNat - 1 + 1 - 1 = a.size.toNat - 1 by lia -filterFacts +splitMatch,
        show 64 * (2 * 1 + 1) = 64 + 128 by lia -filterFacts +splitMatch, Nat.pow_add, Nat.zero_add]
      generalize sqTail a 1 = T
      generalize sqLimb a 0 = x
      generalize crossSum a 1 _ = C
      grind
    · -- One limb: no other rows, and no cross products.
      have h1 : a.size.toNat = 1 := by lia -filterFacts +splitMatch
      have hT1 : sqTail a 1 = 0 := by rw [← h1]; exact sqTail_size a
      rw [hT1, Nat.mul_zero, Nat.mul_zero, h1, UInt64Array.valAt_succ,
        UInt64Array.valAt_one] at hpre
      rw [h1, show 2 * 1 - 1 = 1 by rfl, UInt64Array.valAt_one, h2u _ (.inl (by lia -filterFacts +splitMatch))]
      simp only [crossSum, hT1, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      lia -filterFacts +splitMatch

/-! ### The diagonal pass -/

/-- The diagonal pass on `arr`, which holds the cross products. -/
def sqrFinish (arr : UInt64Array) (rs : USize) (a : USlice)
    (hs : (a.size + a.size).toNat = a.size.toNat + a.size.toNat)
    (hr : LoopBound arr rs (a.size + a.size)) : UInt64Array :=
  foldUInPlaceThen (a.size + a.size) (sqrDiagStep a (a.size + a.size) (Nat.le_of_eq hs)) arr rs hr
    0 0 fun arr _ _ => arr

private theorem sqrFinish_spec (arr : UInt64Array) (rs : USize) (a : USlice)
    (hs : (a.size + a.size).toNat = a.size.toNat + a.size.toNat)
    (hr : LoopBound arr rs (a.size + a.size)) :
    (sqrFinish arr rs a hs hr).size = arr.size ∧
      (∀ k, (k < rs.toNat ∨ rs.toNat + 2 * a.size.toNat ≤ k) →
        (sqrFinish arr rs a hs hr)[k]! = arr[k]!) ∧
      (arr.valAt rs.toNat (2 * a.size.toNat) = 2 ^ 64 * crossSum a 0 a.size.toNat →
        (sqrFinish arr rs a hs hr).valAt rs.toNat (2 * a.size.toNat) = a.toNat * a.toNat) := by
  obtain ⟨h3s, h3u, h3v⟩ := diag_spec a (a.size + a.size) (Nat.le_of_eq hs) arr rs hr 0 0
  simp only [USize.toNat_zero, Nat.add_zero, Nat.sub_zero, UInt64.toNat_zero, hs] at h3u h3v
  simp only [sqrFinish, foldUInPlaceThen_eq]
  refine ⟨h3s, fun k hk => h3u k (by lia -filterFacts +splitMatch), fun hT => ?_⟩
  rw [show 2 * a.size.toNat = a.size.toNat + a.size.toNat by lia -filterFacts +splitMatch] at hT ⊢
  have hD := diagTail_pair a 0 a.size.toNat
  simp only [Nat.mul_zero, show 2 * a.size.toNat = a.size.toNat + a.size.toNat by lia -filterFacts +splitMatch] at hD
  rw [hT, hD] at h3v
  have hsq := sqTail_sq a 0 (Nat.zero_le _)
  rw [Nat.sub_zero] at hsq
  have hA : sqTail a 0 = a.toNat := by
    rw [sqTail, Nat.add_zero, Nat.sub_zero, USlice.toNat_eq_valAt]
  rw [hA] at hsq
  have hlt : a.toNat * a.toNat < 2 ^ (64 * (a.size.toNat + a.size.toNat)) := by
    have := valAt_lt a.array a.start.toNat a.size.toNat
    rw [← USlice.toNat_eq_valAt] at this
    rw [Nat.mul_add, Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt this this
  generalize (foldUInPlace (β := UInt64) _ _ _ _ _ 0 0).2.toNat = c at *
  generalize (foldUInPlace (β := UInt64) _ _ _ _ _ 0 0).1.valAt _ _ = V at *
  generalize 2 ^ (64 * (a.size.toNat + a.size.toNat)) = P at *
  generalize a.toNat * a.toNat = S at *
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc; lia -filterFacts +splitMatch
  · have := Nat.le_mul_of_pos_right P hc
    generalize P * c = Pc at *
    lia -filterFacts +splitMatch

/-! ### The square -/

private theorem sqr_bound (r a : USlice) (h : a.size ≤ r.size ∧ a.size ≤ r.size - a.size) :
    MulBound r.array r.start a.size.toNat a.size.toNat ∧
      (a.size + a.size).toNat = a.size.toNat + a.size.toNat := by
  have hr := r.loopBound (USize.le_iff_toNat_le.2 (Nat.le_refl r.size.toNat))
  have h₁ := USize.le_iff_toNat_le.1 h.1
  have h₂ := USize.le_iff_toNat_le.1 h.2
  rw [USize.toNat_sub_of_le _ _ h.1] at h₂
  simp only [LoopBound] at hr
  exact ⟨⟨by lia -filterFacts +splitMatch, by lia -filterFacts +splitMatch⟩, USize.toNat_add_of_lt (by lia -filterFacts +splitMatch)⟩

private theorem sqr_loopBound {arr : UInt64Array} {rs : USize} {a : USlice}
    (hb : MulBound arr rs a.size.toNat a.size.toNat)
    (hs : (a.size + a.size).toNat = a.size.toNat + a.size.toNat) :
    LoopBound arr rs (a.size + a.size) := by
  rw [MulBound] at hb
  rw [LoopBound, hs]
  constructor <;> lia -filterFacts +splitMatch

/--
Writes the `2 a.size` limbs of `a * a` into `r`, like GMP's `mpn_sqr_basecase`. It requires
`0 < a.size` and `2 a.size ≤ r.size`, and leaves `r` unchanged otherwise.
-/
public def sqrBasecase (r a : USlice) : UInt64Array :=
  if h : 0 < a.size ∧ a.size ≤ r.size ∧ a.size ≤ r.size - a.size then
    have hb := sqr_bound r a h.2
    sqrFinish (sqrCross (sqrRow0 r.array r.start a hb.1 h.1) r.start a
        (by simp only [MulBound, (sqrRow0_spec ..).1]; exact hb.1) h.1) r.start a hb.2
      (sqr_loopBound
        (by simp only [MulBound, (sqrCross_spec ..).1, (sqrRow0_spec ..).1]; exact hb.1)
        hb.2)
  else
    r.array

@[simp] public theorem size_sqrBasecase (r a : USlice) :
    (sqrBasecase r a).size = r.array.size := by
  rw [sqrBasecase]
  split
  · rw [(sqrFinish_spec ..).1, (sqrCross_spec ..).1, (sqrRow0_spec ..).1]
  · rfl

/-- `sqrBasecase` leaves the limbs of `r` outside the ones it writes unchanged. -/
public theorem getElem!_sqrBasecase (r a : USlice) (k : Nat)
    (hk : k < r.start.toNat ∨ r.start.toNat + 2 * a.size.toNat ≤ k) :
    (sqrBasecase r a)[k]! = r.array[k]! := by
  rw [sqrBasecase]
  split
  · rw [(sqrFinish_spec ..).2.1 k hk, (sqrCross_spec ..).2.1 k (by lia -filterFacts +splitMatch),
      (sqrRow0_spec ..).2.1 k (by lia -filterFacts +splitMatch)]
  · rfl

public theorem valAt_sqrBasecase (r a : USlice) (ha : 0 < a.size)
    (hr : 2 * a.size.toNat ≤ r.size.toNat) :
    (sqrBasecase r a).valAt r.start.toNat (2 * a.size.toNat) = a.toNat * a.toNat := by
  have h : 0 < a.size ∧ a.size ≤ r.size ∧ a.size ≤ r.size - a.size := by
    refine ⟨ha, USize.le_iff_toNat_le.2 (by lia -filterFacts +splitMatch), USize.le_iff_toNat_le.2 ?_⟩
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by lia -filterFacts +splitMatch))]
    lia -filterFacts +splitMatch
  rw [sqrBasecase]
  simp only [h, and_self, ↓reduceDIte]
  exact (sqrFinish_spec ..).2.2 ((sqrCross_spec ..).2.2 (sqrRow0_spec ..).2.2)

end MPN.W64
