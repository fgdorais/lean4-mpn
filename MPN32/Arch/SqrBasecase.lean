/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN32.Add
public import MPN32.Mul.Limb
public import MPN32.Arch.Comba
public import MPN32.Arch.Rows
public import MPN32.Settings

/-!
# Schoolbook squaring

`sqrBasecase a` is the schoolbook square, after GMP's `mpn_sqr_basecase`. Squaring needs each
product `aᵢ aⱼ` with `i ≠ j` only once, since it appears twice: `a² = D + 2 S` where `D` holds the
squares `aᵢ²` on the diagonal and `S` is the sum of the products `aᵢ aⱼ` with `j < i`. That is about
half the limb products of `mulBasecase a a`.

`S` is built one row at a time: row `i` adds `aᵢ * a[0...i]` at limb `i` and stores the carry,
with `addMul1SetPre`, which reads the first `i` limbs of `a` without a slice. After `i` rows,
`2 S + D` is the square of the first `i` limbs, since adding the limb `aᵢ` adds
`2 βⁱ Aᵢ aᵢ + β²ⁱ aᵢ²` to the square of `Aᵢ`. A last pass, `sqrAddDiag`, computes `2 S + D` in
place, like GMP's `mpn_sqr_diag_addlsh1`.
-/

open ScalarArray

namespace MPN.W32

/-- The value of the squares of the first `i` limbs of `a`, the square of limb `j` at limb `2 j`. -/
@[expose] public def sqDiag (a : UInt32Array.Slice) : Nat → Nat
  | 0 => 0
  | i + 1 => sqDiag a i + 2 ^ (64 * i) * ((a.getD i 0).toNat * (a.getD i 0).toNat)

public theorem sqDiag_succ (a : UInt32Array.Slice) (i : Nat) :
    sqDiag a (i + 1) = sqDiag a i + 2 ^ (64 * i) * ((a.getD i 0).toNat * (a.getD i 0).toNat) := by
  rw [sqDiag]

private theorem getD_of_lt (a : UInt32Array.Slice) {i : Nat} (h : i < a.size) :
    a.getD i 0 = a[i] := by
  rw [UInt32Array.Slice.getD_eq, dite_eq_left h]

/-- Adds the rows `a[i] * a[0...i]` from `i` on into `r` at limb `i`, one `addMul1` per row. -/
def sqrRowsLoop (a : UInt32Array.Slice) (r : UInt32Array) (i : Nat) (h : r.size = 2 * a.size) :
    UInt32Array :=
  if hi : i < a.size then
    sqrRowsLoop a (addMul1SetPre r i a i a[i] (by lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch)) (i + 1)
      (by simp [h])
  else
    r
termination_by a.size - i

private theorem sqrRowsLoop_spec (a : UInt32Array.Slice) (r : UInt32Array) (i : Nat)
    (h : r.size = 2 * a.size) (hi : i ≤ a.size)
    (hr : 2 * r.valAt 0 r.size + sqDiag a i =
      a.array.valAt a.start i * a.array.valAt a.start i) :
    (sqrRowsLoop a r i h).size = 2 * a.size ∧
      2 * (sqrRowsLoop a r i h).valAt 0 (sqrRowsLoop a r i h).size + sqDiag a a.size =
        toNat a * toNat a := by
  induction r, i, h using sqrRowsLoop.induct a with
  | case1 r i h hi' ih =>
    rw [sqrRowsLoop]
    simp only [hi', ↓reduceDIte]
    apply ih (by lia -filterFacts +splitMatch)
    -- The limb at `i + i` is zero, since the rows so far are below `2^(32 (i + i))`.
    have hA := UInt32Array.valAt_lt a.array a.start i
    have hlt : r.valAt 0 r.size < 2 ^ (32 * (i + i)) := by
      have : a.array.valAt a.start i * a.array.valAt a.start i < 2 ^ (32 * i) * 2 ^ (32 * i) :=
        Nat.mul_lt_mul'' hA hA
      rw [Nat.mul_add, Nat.pow_add]
      lia -filterFacts +splitMatch
    have hz := UInt32Array.getElem_eq_zero_of_valAt_lt r (k := i + i) (by lia -filterFacts +splitMatch) hlt
    have hadd := (toNat_addMul1SetPre r i a i a[i] (by lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch) (by simpa using hz)).2
    rw [toNat_array_eq_valAt, toNat_array_eq_valAt] at hadd
    have hA1 : a.array.valAt a.start (i + 1) =
        a.array.valAt a.start i + 2 ^ (32 * i) * a[i].toNat := by
      rw [UInt32Array.valAt_add, UInt32Array.valAt_one, ← UInt32Array.Slice.getElem_eq_getElem!]
    rw [hadd, hA1, sqDiag_succ, getD_of_lt a hi']
    have hpow : 2 ^ (64 * i) = 2 ^ (32 * i) * 2 ^ (32 * i) := by
      rw [← Nat.pow_add]
      congr 1
      lia -filterFacts +splitMatch
    rw [hpow] at *
    generalize r.valAt 0 r.size = R at *
    generalize a.array.valAt a.start i = A at *
    generalize sqDiag a i = D at *
    generalize 2 ^ (32 * i) = P at *
    generalize a[i].toNat = x at *
    grind
  | case2 r i h hi' =>
    rw [sqrRowsLoop]
    simp only [hi', ↓reduceDIte]
    refine ⟨h, ?_⟩
    have : i = a.size := by lia -filterFacts +splitMatch
    rw [this] at hr
    rw [hr, toNat_eq_valAt]

/-! ## Doubling and adding the diagonal

The last pass computes `2 S + D` in place over `S`, like GMP's `mpn_sqr_diag_addlsh1`: limb `k`
becomes `2 sₖ + dₖ` plus the carry, where `dₖ` is the low or the high word of `a[k / 2]²`.
-/

/-- Limb `k` of the diagonal of `a`: the low or high word of `a[k / 2]²`. -/
@[inline] def diagLimb (a : UInt32Array.Slice) (k : Nat) : UInt32 :=
  let x := a.getD (k / 2) 0
  if k % 2 = 0 then (x.mulAddAdd x 0 0).1 else (x.mulAddAdd x 0 0).2

/-- The value of the `n` limbs of the diagonal of `a` from limb `k`. -/
def diagVal (a : UInt32Array.Slice) (k : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (diagLimb a k).toNat + 2 ^ 32 * diagVal a (k + 1) n

private theorem diagVal_zero (a : UInt32Array.Slice) (k : Nat) : diagVal a k 0 = 0 := rfl

private theorem diagVal_succ (a : UInt32Array.Slice) (k n : Nat) :
    diagVal a k (n + 1) = (diagLimb a k).toNat + 2 ^ 32 * diagVal a (k + 1) n := by
  rw [diagVal]

private theorem diagVal_add (a : UInt32Array.Slice) : ∀ (m k n : Nat),
    diagVal a k (m + n) = diagVal a k m + 2 ^ (32 * m) * diagVal a (k + m) n
  | 0, k, n => by simp [diagVal_zero]
  | m + 1, k, n => by
    rw [show m + 1 + n = (m + n) + 1 by lia -filterFacts +splitMatch, diagVal_succ, diagVal_succ, diagVal_add a m (k + 1) n,
      show k + 1 + m = k + (m + 1) by lia -filterFacts +splitMatch, Nat.mul_succ, Nat.pow_add]
    generalize diagVal a (k + 1) m = X
    generalize diagVal a (k + (m + 1)) n = Y
    generalize 2 ^ (32 * m) = P
    generalize (2 : Nat) ^ 32 = B
    grind

/-- Limbs `2 i` and `2 i + 1` of the diagonal are the square of limb `i`. -/
private theorem diagLimb_pair (a : UInt32Array.Slice) (i : Nat) :
    (diagLimb a (2 * i)).toNat + 2 ^ 32 * (diagLimb a (2 * i + 1)).toNat =
      (a.getD i 0).toNat * (a.getD i 0).toNat := by
  have := UInt32.mulAddAdd_spec (a.getD i 0) (a.getD i 0) 0 0
  simp only [UInt32.toNat_zero, Nat.add_zero] at this
  simp only [diagLimb, show 2 * i / 2 = i by lia -filterFacts +splitMatch, show (2 * i + 1) / 2 = i by lia -filterFacts +splitMatch,
    show 2 * i % 2 = 0 by lia -filterFacts +splitMatch, show (2 * i + 1) % 2 = 1 by lia -filterFacts +splitMatch, ↓reduceIte]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  lia -filterFacts +splitMatch

/-- The diagonal is zero past twice the size of `a`. -/
private theorem diagLimb_of_le (a : UInt32Array.Slice) {k : Nat} (h : 2 * a.size ≤ k) :
    diagLimb a k = 0 := by
  have hx : a.getD (k / 2) 0 = 0 := by
    rw [UInt32Array.Slice.getD_eq, dite_eq_right (by lia -filterFacts +splitMatch)]
  have := UInt32.mulAddAdd_spec 0 0 0 0
  simp only [UInt32.toNat_zero, Nat.mul_zero, Nat.add_zero] at this
  simp only [diagLimb, hx]
  split <;> exact UInt32.toNat_inj.1 (by rw [UInt32.toNat_zero]; lia -filterFacts +splitMatch)

private theorem diagVal_of_le (a : UInt32Array.Slice) :
    ∀ (n k : Nat), 2 * a.size ≤ k → diagVal a k n = 0
  | 0, _, _ => rfl
  | n + 1, k, h => by
    rw [diagVal_succ, diagLimb_of_le a h, diagVal_of_le a n (k + 1) (by lia -filterFacts +splitMatch)]
    rfl

private theorem diagVal_two_mul (a : UInt32Array.Slice) : ∀ m, diagVal a 0 (2 * m) = sqDiag a m
  | 0 => rfl
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 2 by lia -filterFacts +splitMatch, diagVal_add, diagVal_two_mul a m, Nat.zero_add,
      diagVal_succ, diagVal_succ, diagVal_zero, sqDiag_succ, ← diagLimb_pair a m,
      show 32 * (2 * m) = 64 * m by lia -filterFacts +splitMatch, Nat.mul_zero, Nat.add_zero]

/-- The whole diagonal is the value of the squares of the limbs. -/
private theorem diagVal_full (a : UInt32Array.Slice) {n : Nat} (h : 2 * a.size ≤ n) :
    diagVal a 0 n = sqDiag a a.size := by
  rw [show n = 2 * a.size + (n - 2 * a.size) by lia -filterFacts +splitMatch, diagVal_add, diagVal_two_mul,
    diagVal_of_le a _ _ (by lia -filterFacts +splitMatch), Nat.mul_zero, Nat.add_zero]

/-- Replaces limbs `r[k...]` by `2 rᵢ + dᵢ` with the carry `c`, where `dᵢ = diagLimb a i`. -/
def sqrAddDiagLoop (a : UInt32Array.Slice) (r : UInt32Array) (k : Nat) (c : UInt32) :
    UInt32Array × UInt32 :=
  if h : k < r.size then
    let p := r[k].dblAddAdd (diagLimb a k) c
    sqrAddDiagLoop a (r.set k p.1 h) (k + 1) p.2
  else
    (r, c)
termination_by r.size - k

private theorem sqrAddDiagLoop_spec (a : UInt32Array.Slice) (r : UInt32Array) (k : Nat)
    (c : UInt32) (hk : k ≤ r.size) :
    (sqrAddDiagLoop a r k c).1.size = r.size ∧
      (sqrAddDiagLoop a r k c).1.valAt 0 r.size +
          2 ^ (32 * r.size) * (sqrAddDiagLoop a r k c).2.toNat =
        r.valAt 0 r.size + 2 ^ (32 * k) * (c.toNat + r.valAt k (r.size - k) +
          diagVal a k (r.size - k)) := by
  induction r, k, c using sqrAddDiagLoop.induct a with
  | case1 r k c h p ih =>
    rw [sqrAddDiagLoop]
    simp only [h, ↓reduceDIte]
    obtain ⟨ih₁, ih₂⟩ := ih (by simp; lia -filterFacts +splitMatch)
    simp only [UInt32Array.size_set] at ih₁ ih₂
    refine ⟨ih₁, ?_⟩
    have hset := UInt32Array.valAt_set r k p.1 h 0 r.size (Nat.zero_le _) (by lia -filterFacts +splitMatch)
    rw [Nat.sub_zero] at hset
    have hstep := UInt32.dblAddAdd_spec r[k] (diagLimb a k) c
    have hc : (r.set k p.1 h).valAt (k + 1) (r.size - (k + 1)) =
        r.valAt (k + 1) (r.size - (k + 1)) :=
      UInt32Array.valAt_congr _ fun i h₁ _ => by
        rw [UInt32Array.getElem!_set, ite_eq_right (by lia -filterFacts +splitMatch)]
    have hr' : r.valAt k (r.size - k) = r[k].toNat + 2 ^ 32 * r.valAt (k + 1) (r.size - (k + 1)) :=
      by rw [show r.size - k = (r.size - (k + 1)) + 1 by lia -filterFacts +splitMatch, UInt32Array.valAt_succ,
        UInt32Array.getElem!_eq_getElem _ _ h]
    have hd : diagVal a k (r.size - k) =
        (diagLimb a k).toNat + 2 ^ 32 * diagVal a (k + 1) (r.size - (k + 1)) := by
      rw [show r.size - k = (r.size - (k + 1)) + 1 by lia -filterFacts +splitMatch, diagVal_succ]
    rw [hc] at ih₂
    rw [ih₂, Nat.mul_add 32 k 1, Nat.mul_one, Nat.pow_add, hr', hd]
    generalize (r.set k p.1 h).valAt 0 r.size = R₁ at *
    generalize r.valAt 0 r.size = R at *
    generalize r.valAt (k + 1) (r.size - (k + 1)) = T at *
    generalize diagVal a (k + 1) (r.size - (k + 1)) = D at *
    generalize 2 ^ (32 * k) = P at *
    generalize p.1.toNat = lo at *
    generalize p.2.toNat = hi at *
    generalize (diagLimb a k).toNat = d at *
    generalize r[k].toNat = y at *
    grind
  | case2 r k c h =>
    rw [sqrAddDiagLoop]
    simp only [h, ↓reduceDIte]
    have h₃ : k = r.size := by lia -filterFacts +splitMatch
    rw [h₃, Nat.sub_self, UInt32Array.valAt_zero, diagVal_zero]
    simp

/-- `2 S + D` in place over `r`, with the carry out. -/
public def sqrAddDiag (a : UInt32Array.Slice) (r : UInt32Array) : UInt32Array × UInt32 :=
  sqrAddDiagLoop a r 0 0

private theorem toNat_shiftRight_one (k : USize) : (k >>> 1).toNat = k.toNat / 2 := by
  have : 1 % System.Platform.numBits = 1 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  rw [USize.toNat_shiftRight]
  simp [Nat.shiftRight_eq_div_pow, this]

private theorem and_one_eq_zero_iff (k : USize) : k &&& 1 = 0 ↔ k.toNat % 2 = 0 := by
  rw [← USize.toNat_inj, USize.toNat_and]
  simp [Nat.and_one_is_mod]

/--
Limb `k` of the diagonal of the `n` limbs of `arr` from `st`, read with `USize` indices, for
`k < len ≤ 2 n`.
-/
@[inline] def diagLimbU (arr : UInt32Array) (st n : USize) (has : arr.size < USize.size)
    (h : st.toNat + n.toNat ≤ arr.size) (len : USize) (hlen : len.toNat ≤ 2 * n.toNat)
    (k : USize) (hk : k.toNat < len.toNat) : UInt32 :=
  let x := arr.uget (st + (k >>> 1)) (by
    rw [toNat_add_usize (by rw [toNat_shiftRight_one]; lia -filterFacts +splitMatch), toNat_shiftRight_one]
    lia -filterFacts +splitMatch)
  if k &&& 1 = 0 then (x.mulAddAdd x 0 0).1 else (x.mulAddAdd x 0 0).2

/-- The step of the fold of `sqrAddDiagFast`. -/
@[inline] def sqrAddDiagStep (arr : UInt32Array) (st n : USize) (has : arr.size < USize.size)
    (h : st.toNat + n.toNat ≤ arr.size) (len : USize) (hlen : len.toNat ≤ 2 * n.toNat)
    (k : USize) (hk : k < len) (y c : UInt32) : UInt32 × UInt32 :=
  y.dblAddAdd (diagLimbU arr st n has h len hlen k (USize.lt_iff_toNat_lt.1 hk)) c

private theorem diagLimbU_eq (a : UInt32Array.Slice) (has : a.array.size < USize.size)
    (len : USize) (hlen : len.toNat ≤ 2 * a.size.toUSize.toNat) (k : Nat) (hk)
    (hk' : k < 2 * a.size) (hk₀ : k < USize.size) :
    diagLimbU a.array a.start.toUSize a.size.toUSize has (limbU_bound a has) len hlen k.toUSize hk =
      diagLimb a k := by
  have := a.stop_le_array_size
  have := a.start_le_stop
  have := a.size_eq
  have hsh : (k.toUSize >>> 1).toNat = k / 2 := by rw [toNat_shiftRight_one, toNat_toUSize hk₀]
  have hst : a.start.toUSize.toNat = a.start := toNat_toUSize (by lia -filterFacts +splitMatch)
  have hidx : (a.start.toUSize + k.toUSize >>> 1).toNat = a.start + k / 2 := by
    rw [toNat_add_usize (by rw [hsh, hst]; lia -filterFacts +splitMatch), hsh, hst]
  have hx : a.array.uget (a.start.toUSize + k.toUSize >>> 1) (by rw [hidx]; lia -filterFacts +splitMatch) =
      a.getD (k / 2) 0 := by
    rw [uget_eq_getElem _ _ _ hidx, UInt32Array.Slice.getD_eq]
    simp only [show k / 2 < a.size by lia -filterFacts +splitMatch, ↓reduceDIte]
    rfl
  have hp : (k.toUSize &&& 1 = 0) ↔ k % 2 = 0 := by
    rw [and_one_eq_zero_iff, toNat_toUSize hk₀]
  simp only [diagLimbU, diagLimb, hx]
  by_cases he : k % 2 = 0
  · simp [he, hp.2 he]
  · simp [he, show ¬ (k.toUSize &&& 1 = 0) from fun h' => he (hp.1 h')]

/-- `diagLimbU_eq` at a `USize` index. -/
private theorem diagLimbU_eq' (a : UInt32Array.Slice) (has : a.array.size < USize.size)
    (len : USize) (hlen : len.toNat ≤ 2 * a.size.toUSize.toNat) (j : USize) (k : Nat)
    (hjk : j.toNat = k) (hk) (hk' : k < 2 * a.size) :
    diagLimbU a.array a.start.toUSize a.size.toUSize has (limbU_bound a has) len hlen j hk =
      diagLimb a k := by
  have hk₀ : k < USize.size := by rw [← hjk]; exact j.toNat_lt_size
  have e : j = k.toUSize := USize.toNat_inj.1 (by rw [toNat_toUSize hk₀, hjk])
  subst e
  exact diagLimbU_eq a has len hlen k hk hk' hk₀

/-- `sqrAddDiag` with `foldUInPlace`, which the compiler uses in its place. -/
public def sqrAddDiagFast (a : UInt32Array.Slice) (r : UInt32Array) : UInt32Array × UInt32 :=
  if hs : r.size < 4294967295 ∧ a.array.size < 4294967295 ∧ r.size ≤ 2 * a.size then
    have has := lt_usizeSize hs.2.1
    have hrs := lt_usizeSize hs.1
    let arr := a.array
    let st := a.start.toUSize
    UInt32Array.foldUInPlaceThen r.size.toUSize
      (sqrAddDiagStep arr st a.size.toUSize has (limbU_bound a has) r.size.toUSize (by
        have := a.stop_le_array_size
        have := a.start_le_stop
        have := a.size_eq
        rw [toNat_toUSize hrs, toNat_toUSize (by lia -filterFacts +splitMatch)]
        exact hs.2.2)) r 0
      (by simp only [UInt32Array.LoopBound, USize.toNat_zero, Nat.zero_add, toNat_toUSize hrs]
          exact ⟨Nat.le_refl _, hrs⟩) 0 0 fun r' _ c => (r', c)
  else
    sqrAddDiagLoop a r 0 0

/-- The fold of `sqrAddDiagFast` from limb `k` on is `sqrAddDiagLoop` from limb `k` on. -/
private theorem fold_sqrAddDiag (a : UInt32Array.Slice) (has : a.array.size < USize.size)
    (len : USize) (hl : len.toNat ≤ 2 * a.size.toUSize.toNat) (hla : len.toNat ≤ 2 * a.size)
    (r : UInt32Array) (hn : len.toNat = r.size) (k : Nat) (c : UInt32) :
    ∀ (j : USize) (hr : UInt32Array.LoopBound r 0 len), j.toNat = k →
      UInt32Array.foldUInPlace len
          (sqrAddDiagStep a.array a.start.toUSize a.size.toUSize has (limbU_bound a has) len hl)
          r 0 hr j c =
        sqrAddDiagLoop a r k c := by
  induction r, k, c using sqrAddDiagLoop.induct a with
  | case1 r k c h p ih =>
    intro j hr hj
    have hlt : j < len := USize.lt_iff_toNat_lt.2 (by lia -filterFacts +splitMatch)
    have hjr : j.toNat < r.size := by lia -filterFacts +splitMatch
    have hstep : sqrAddDiagStep a.array a.start.toUSize a.size.toUSize has (limbU_bound a has) len
        hl j hlt r[j.toNat] c = p := by
      simp only [sqrAddDiagStep, p, diagLimbU_eq' a has len hl j k hj _ (by lia -filterFacts +splitMatch)]
      simp only [hj]
    have hr' : UInt32Array.LoopBound (r.set j.toNat (sqrAddDiagStep a.array a.start.toUSize
        a.size.toUSize has (limbU_bound a has) len hl j hlt r[j.toNat] c).1 hjr) 0 len := by
      simp only [UInt32Array.LoopBound, UInt32Array.size_set]; exact hr
    have hr2 : UInt32Array.LoopBound (r.set k p.1 h) 0 len := by
      simp only [UInt32Array.LoopBound, UInt32Array.size_set]; exact hr
    rw [foldUInPlace_lt0 _ _ _ _ _ _ hlt hjr hr', sqrAddDiagLoop]
    simp only [h, ↓reduceDIte]
    rw [foldUInPlace_congr (B := r.set k p.1 h) (c' := p.2) (by rw [hstep]; simp only [hj])
      (by rw [hstep]) hr' hr2]
    exact ih (by simp [hn]) (j + 1) hr2 (by rw [USize.toNat_add_one_of_lt hlt, hj])
  | case2 r k c h =>
    intro j hr hj
    rw [UInt32Array.foldUInPlace_ge _ _ _ _ _ _ _ (fun e => by
      have := USize.lt_iff_toNat_lt.1 e; lia -filterFacts +splitMatch), sqrAddDiagLoop]
    simp only [h, ↓reduceDIte]

@[csimp] public theorem sqrAddDiag_eq_sqrAddDiagFast : @sqrAddDiag = @sqrAddDiagFast := by
  funext a r
  rw [sqrAddDiag, sqrAddDiagFast]
  split
  · rename_i hs
    have := USize.le_size
    have := a.stop_le_array_size
    have := a.start_le_stop
    have := a.size_eq
    have hrs := lt_usizeSize hs.1
    rw [UInt32Array.foldUInPlaceThen]
    exact (fold_sqrAddDiag a (lt_usizeSize hs.2.1) _ _
      (by rw [toNat_toUSize hrs]; exact hs.2.2) r (toNat_toUSize hrs) 0 0 0 _ rfl).symm
  · rfl

private theorem sqrAddDiag_spec (a : UInt32Array.Slice) (r : UInt32Array)
    (hD : 2 * a.size ≤ r.size) :
    (sqrAddDiag a r).1.size = r.size ∧
      (sqrAddDiag a r).1.valAt 0 r.size + 2 ^ (32 * r.size) * (sqrAddDiag a r).2.toNat =
        2 * r.valAt 0 r.size + sqDiag a a.size := by
  obtain ⟨h₁, h₂⟩ := sqrAddDiagLoop_spec a r 0 0 (Nat.zero_le _)
  refine ⟨h₁, ?_⟩
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.one_mul, UInt32.toNat_zero, Nat.zero_add,
    Nat.sub_zero, diagVal_full a hD] at h₂
  rw [sqrAddDiag, h₂]
  lia -filterFacts +splitMatch

/-- All `2 * a.size` limbs of `a * a`, untrimmed, by the schoolbook algorithm. -/
public def sqrBasecase (a : UInt32Array.Slice) : UInt32Array :=
  (sqrAddDiag a (sqrRowsLoop a (.replicate (2 * a.size) 0) 0 (by simp))).1

public theorem sqrBasecase_spec (a : UInt32Array.Slice) :
    (sqrBasecase a).size = a.size + a.size ∧ toNat (sqrBasecase a) = toNat a * toNat a := by
  rw [toNat_array_eq_valAt]
  unfold sqrBasecase
  obtain ⟨hss, hs⟩ := sqrRowsLoop_spec a (.replicate (2 * a.size) 0) 0 (by simp) (Nat.zero_le _)
    (by simp [sqDiag])
  generalize sqrRowsLoop a (.replicate (2 * a.size) 0) 0 (by simp) = s at *
  obtain ⟨hds, hd⟩ := sqrAddDiag_spec a s (by lia -filterFacts +splitMatch)
  have hlt : toNat a * toNat a < 2 ^ (32 * s.size) := by
    rw [hss, show 32 * (2 * a.size) = 32 * a.size + 32 * a.size by lia -filterFacts +splitMatch, Nat.pow_add]
    exact Nat.mul_lt_mul'' (toNat_lt a) (toNat_lt a)
  -- The square fits in `2 n` limbs, so the carry out is zero.
  have hc : (sqrAddDiag a s).2.toNat = 0 := by
    rcases Nat.eq_zero_or_pos (sqrAddDiag a s).2.toNat with h | h
    · exact h
    · have : 2 ^ (32 * s.size) * 1 ≤ 2 ^ (32 * s.size) * (sqrAddDiag a s).2.toNat :=
        Nat.mul_le_mul_left _ h
      lia -filterFacts +splitMatch
  refine ⟨by rw [hds, hss]; lia -filterFacts +splitMatch, ?_⟩
  rw [hds, ← hs]
  rw [hc, Nat.mul_zero, Nat.add_zero] at hd
  exact hd

/-! ## Squares by rows into wide accumulators

`sqrRowsMul a` adds the rows `aᵢ a[i + 1...]` into `UInt64` accumulators at limb `2 i + 1` with
`addRow`, as `rowsMul` does for products, which gives the products below the diagonal, `S`. The
last pass computes `2 S + D` and the carries in one: limb `k` is twice accumulator `k`, plus the
limb `k` of the diagonal, plus the carry.
-/

private theorem slice_from_start (a : UInt32Array.Slice) (k : Nat) (hk : k ≤ a.size) :
    (a.slice k a.size).start = a.start + k := by
  have := a.stop_le_array_size; have := a.start_le_stop; have := a.size_eq
  simp only [UInt32Array.Slice.slice, UInt32Array.start_toSlice]
  lia -filterFacts +splitMatch

private theorem slice_from_array (a : UInt32Array.Slice) (k : Nat) :
    (a.slice k a.size).array = a.array := by
  simp [UInt32Array.Slice.slice]

private theorem toNat_slice_from (a : UInt32Array.Slice) (k : Nat) :
    toNat (a.slice k a.size) = a.array.valAt (a.start + k) (a.size - k) := by
  rw [toNat_slice, Nat.min_self]

/-- The rows `aᵢ a[i + 1...]` from `i` on, added into `acc` at limb `2 i + 1`. -/
def sqrRowsAcc (a : UInt32Array.Slice) (ha : a.array.size < USize.size)
    (hn : 2 * a.size < USize.size) (sa na : USize) (hsa : sa = a.start.toUSize)
    (hna : na = a.size.toUSize) (acc : UInt64Array) (hacc : acc.size = 2 * a.size)
    (i : USize) : UInt64Array :=
  if hi : i < na then
    have hna' : na.toNat = a.size := by rw [hna, toNat_toUSize (by lia -filterFacts +splitMatch)]
    have hi' : i.toNat < a.size := by rw [USize.lt_iff_toNat_lt, hna'] at hi; exact hi
    have hst : a.start + a.size < USize.size := by
      have := a.stop_le_array_size; have := a.start_le_stop; have := a.size_eq; lia -filterFacts +splitMatch
    let x := limbU a.array sa na ha (hsa ▸ hna ▸ limbU_bound a ha) i hi
    sqrRowsAcc a ha hn sa na hsa hna
      (addRow (a.slice (i.toNat + 1) a.size) a.array (slice_from_array a _).symm ha
        (sa + i + 1) (na - i - 1)
        (by
          apply USize.toNat_inj.1
          rw [slice_from_start a _ hi', toNat_toUSize (by lia -filterFacts +splitMatch), toNat_add_usize, toNat_add_usize,
            hsa, toNat_toUSize (by lia -filterFacts +splitMatch)]
          · lia -filterFacts +splitMatch
          · rw [hsa, toNat_toUSize (by lia -filterFacts +splitMatch)]; lia -filterFacts +splitMatch
          · rw [toNat_add_usize] <;> rw [hsa, toNat_toUSize (by lia -filterFacts +splitMatch)] <;> (try simp) <;> lia -filterFacts +splitMatch)
        (by
          apply USize.toNat_inj.1
          rw [UInt32Array.Slice.size_slice, toNat_toUSize (by lia -filterFacts +splitMatch), USize.toNat_sub_of_le,
            USize.toNat_sub_of_le, hna']
          · (try simp) <;> lia -filterFacts +splitMatch
          · rw [USize.le_iff_toNat_le]; (try simp) <;> lia -filterFacts +splitMatch
          · rw [USize.le_iff_toNat_le, USize.toNat_sub_of_le _ _ (by
                rw [USize.le_iff_toNat_le]; lia -filterFacts +splitMatch)]
            (try simp) <;> lia -filterFacts +splitMatch)
        x acc (i + i + 1) (by
          rw [toNat_add_usize, toNat_add_usize, USize.toNat_sub_of_le, USize.toNat_sub_of_le,
            hna', hacc]
          · (try simp) <;> lia -filterFacts +splitMatch
          · rw [USize.le_iff_toNat_le]; (try simp) <;> lia -filterFacts +splitMatch
          · rw [USize.le_iff_toNat_le, USize.toNat_sub_of_le _ _ (by
                rw [USize.le_iff_toNat_le]; lia -filterFacts +splitMatch)]
            (try simp) <;> lia -filterFacts +splitMatch
          · (try simp) <;> lia -filterFacts +splitMatch
          · rw [toNat_add_usize (by lia -filterFacts +splitMatch)]; (try simp) <;> lia -filterFacts +splitMatch))
      (by rw [size_addRow, hacc]) (i + 1)
  else acc
termination_by na.toNat - i.toNat
decreasing_by
  have : i.toNat < na.toNat := hi
  rw [toNat_add_usize (by have := na.toNat_lt_size; simp; lia -filterFacts +splitMatch)]; simp; lia -filterFacts +splitMatch


/-- The arithmetic of one row of the square, with `Q = β²ⁱ`. -/
private theorem sqr_row_arith (S V Q x T₁ D : Nat) (hS : S = V + Q * 2 ^ 32 * (x * T₁)) :
    2 * S + Q * 2 ^ 64 * (T₁ * T₁) + (D + Q * (x * x)) =
      2 * V + Q * ((x + 2 ^ 32 * T₁) * (x + 2 ^ 32 * T₁)) + D := by
  subst hS
  have h64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
  rw [h64]
  generalize (2 : Nat) ^ 32 = β
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  lia -filterFacts +splitMatch

private theorem sqrRowsAcc_spec (a : UInt32Array.Slice) (ha : a.array.size < USize.size)
    (hn : 2 * a.size < USize.size) (ha31 : a.size < 2 ^ 30) (sa na : USize)
    (hsa : sa = a.start.toUSize) (hna : na = a.size.toUSize) :
    ∀ d (i : USize) (acc : UInt64Array) (hacc : acc.size = 2 * a.size),
      a.size - i.toNat = d → i.toNat ≤ a.size →
      (∀ k (hk : k < acc.size), acc[k].toNat ≤ 2 ^ 33 * i.toNat) →
      2 * accVal acc 0 acc.size + 2 ^ (64 * i.toNat) *
          (a.array.valAt (a.start + i.toNat) (a.size - i.toNat) *
            a.array.valAt (a.start + i.toNat) (a.size - i.toNat)) +
          sqDiag a i.toNat = toNat a * toNat a →
      let res := sqrRowsAcc a ha hn sa na hsa hna acc hacc i
      res.size = 2 * a.size ∧ 2 * accVal res 0 res.size + sqDiag a a.size = toNat a * toNat a ∧
        ∀ k (hk : k < res.size), res[k].toNat ≤ 2 ^ 33 * a.size := by
  have hna' : na.toNat = a.size := by rw [hna, toNat_toUSize (by lia -filterFacts +splitMatch)]
  intro d
  induction d with
  | zero =>
    intro i acc hacc hd hi hall hval
    have hia : i.toNat = a.size := by lia -filterFacts +splitMatch
    rw [sqrRowsAcc, dite_eq_right (by rw [USize.lt_iff_toNat_lt, hna']; lia -filterFacts +splitMatch)]
    simp only [hia, Nat.sub_self, UInt32Array.valAt_zero, Nat.mul_zero, Nat.add_zero] at hval
    exact ⟨hacc, hval, by rw [← hia]; exact hall⟩
  | succ d ih =>
    intro i acc hacc hd hi hall hval
    have hia : i.toNat < a.size := by clear ih; lia -filterFacts +splitMatch
    have hlt : i < na := by rw [USize.lt_iff_toNat_lt, hna']; exact hia
    rw [sqrRowsAcc, dite_eq_left hlt]
    dsimp only
    have hxa : limbU a.array sa na ha (hsa ▸ hna ▸ limbU_bound a ha) i hlt = a[i.toNat] := by
      subst hsa hna; exact limbU_eq' a ha i hlt hia
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [toNat_add_usize (by have := na.toNat_lt_size; simp; clear ih; lia -filterFacts +splitMatch)]; simp
    have hbase : (i + i + 1).toNat = 2 * i.toNat + 1 := by
      have h1 : (i + i).toNat = i.toNat + i.toNat := toNat_add_usize (by clear ih; lia -filterFacts +splitMatch)
      rw [toNat_add_usize (by rw [h1, USize.toNat_one]; clear ih; lia -filterFacts +splitMatch), h1, USize.toNat_one]
      lia -filterFacts +splitMatch
    obtain ⟨hv, hbd⟩ := addRow_spec (a.slice (i.toNat + 1) a.size) a.array _ ha _ _ _ _ _ acc
      (i + i + 1) (2 ^ 33 * i.toNat)
      (by
        clear ih
        have h1 : i.toNat + 1 < 2 ^ 31 := by lia -filterFacts +splitMatch
        have := Nat.mul_lt_mul_of_pos_left h1 (show 0 < 2 ^ 33 by decide)
        rw [Nat.mul_succ] at this
        lia -filterFacts +splitMatch)
      (by rw [hbase, hacc, UInt32Array.Slice.size_slice]; clear ih; lia -filterFacts +splitMatch)
      (by rw [hacc]; exact hn) hall _
    have hd' : a.size - (i + 1).toNat = d := by rw [hi1, Nat.sub_succ, hd]; rfl
    refine ih (i + 1) _ _ hd' (by rw [hi1]; exact hia)
      (fun k hk => by have := hbd k hk; rw [hi1, Nat.mul_succ]; exact this) ?_
    rw [size_addRow, hv, hi1, ← hval, hxa, hbase, toNat_slice_from,
      valAt_from_of_lt a hia, sqDiag_succ, getD_of_lt a hia]
    have hp1 : 2 ^ (32 * (2 * i.toNat + 1)) = 2 ^ (64 * i.toNat) * 2 ^ 32 := by
      rw [← Nat.pow_add]; congr 1; lia -filterFacts +splitMatch
    have hp2 : 2 ^ (64 * (i.toNat + 1)) = 2 ^ (64 * i.toNat) * 2 ^ 64 := by
      rw [Nat.mul_succ, Nat.pow_add]
    rw [hp1, hp2]
    exact sqr_row_arith _ _ _ _ _ _ rfl


/-- The step of the last pass at limb `k`: twice accumulator `k`, the diagonal and the carry. -/
@[inline] def carrySqStep (acc : UInt64Array) (n : USize) (hn : n.toNat ≤ acc.size)
    (arr : UInt32Array) (st na : USize) (has : arr.size < USize.size)
    (h : st.toNat + na.toNat ≤ arr.size) (hlen : n.toNat ≤ 2 * na.toNat) (k : USize)
    (hk : k < n) (_ : UInt32) (c : UInt64) : UInt32 × UInt64 :=
  have hk' := USize.lt_iff_toNat_lt.1 hk
  let v := acc.uget k (by lia -filterFacts +splitMatch) + acc.uget k (by lia -filterFacts +splitMatch) +
    (diagLimbU arr st na has h n hlen k hk').toUInt64 + c
  (v.toUInt32, v >>> 32)

private theorem carry_sq_arith (S R Q A d c v T E : Nat) (hv : v = A + A + d + c)
    (hset : S = R + Q * (v % 2 ^ 32)) :
    S + Q * 2 ^ 32 * (v / 2 ^ 32 + (2 * T + E)) =
      R + Q * (c + (2 * (A + 2 ^ 32 * T) + (d + 2 ^ 32 * E))) := by
  have hdm := Nat.div_add_mod v (2 ^ 32)
  rw [hset]
  have : Q * (v % 2 ^ 32) + Q * 2 ^ 32 * (v / 2 ^ 32 + (2 * T + E)) =
      Q * (v % 2 ^ 32 + 2 ^ 32 * (v / 2 ^ 32)) + Q * (2 ^ 32 * (2 * T + E)) := by
    simp only [Nat.mul_add, Nat.mul_assoc]; lia -filterFacts +splitMatch
  rw [Nat.add_assoc, this, Nat.mod_add_div, hv]
  simp only [Nat.mul_add]; lia -filterFacts +splitMatch

private theorem carrySqLoop_spec (a : UInt32Array.Slice) (has : a.array.size < USize.size)
    (acc : UInt64Array) (N : Nat) (hN : N = acc.size) (hN2 : N = 2 * a.size)
    (hNU : N < USize.size) (E : Nat) (hE : 2 * E + 2 ^ 36 < 2 ^ 64)
    (hall : ∀ k (hk : k < acc.size), acc[k].toNat ≤ E) :
    ∀ d (j : USize) (r : UInt32Array) (c : UInt64) (hr : UInt32Array.LoopBound r 0 N.toUSize),
      N - j.toNat = d → j.toNat ≤ N → c.toNat ≤ 2 ^ 35 →
      (∀ k (hk : k < r.size), j.toNat ≤ k → r[k] = 0) →
      let res := UInt32Array.foldUInPlace N.toUSize
        (carrySqStep acc N.toUSize (by rw [toNat_toUSize hNU]; lia -filterFacts +splitMatch) a.array a.start.toUSize
          a.size.toUSize has (limbU_bound a has)
          (by rw [toNat_toUSize hNU, toNat_toUSize (by lia -filterFacts +splitMatch)]; lia -filterFacts +splitMatch)) r 0 hr j c
      res.1.size = r.size ∧
        res.1.valAt 0 r.size + 2 ^ (32 * N) * res.2.toNat =
          r.valAt 0 r.size + 2 ^ (32 * j.toNat) * (c.toNat + (2 * accVal acc j.toNat (N - j.toNat) +
            diagVal a j.toNat (N - j.toNat))) := by
  have hNu : N.toUSize.toNat = N := toNat_toUSize hNU
  intro d
  induction d with
  | zero =>
    intro j r c hr hd hj hc hz
    have hjN : j.toNat = N := by lia -filterFacts +splitMatch
    rw [UInt32Array.foldUInPlace_ge _ _ _ _ _ _ _ (fun h => by
      have := USize.lt_iff_toNat_lt.1 h; lia -filterFacts +splitMatch)]
    simp only [hjN, Nat.sub_self, accVal, diagVal_zero, Nat.mul_zero, Nat.add_zero]
    exact ⟨trivial, trivial⟩
  | succ d ih =>
    intro j r c hr hd hj hc hz
    have hjN : j.toNat < N := by clear ih; lia -filterFacts +splitMatch
    have hlt : j < N.toUSize := USize.lt_iff_toNat_lt.2 (by rw [hNu]; exact hjN)
    have hjr : j.toNat < r.size := by have := hr.1; clear ih; simp at this; lia -filterFacts +splitMatch
    have hj1 : (j + 1).toNat = j.toNat + 1 := USize.toNat_add_one_of_lt hlt
    have hjacc : j.toNat < acc.size := by clear ih; lia -filterFacts +splitMatch
    have hdg := diagLimbU_eq' a has N.toUSize
      (by rw [hNu, toNat_toUSize (by lia -filterFacts +splitMatch)]; lia -filterFacts +splitMatch) j j.toNat rfl
      (by rw [hNu]; exact hjN) (by clear ih; lia -filterFacts +splitMatch)
    have hstep : carrySqStep acc N.toUSize (by rw [hNu]; lia -filterFacts +splitMatch) a.array a.start.toUSize
        a.size.toUSize has (limbU_bound a has) (by rw [hNu, toNat_toUSize (by lia -filterFacts +splitMatch)]; lia -filterFacts +splitMatch) j hlt
        r[j.toNat] c =
        ((acc[j.toNat] + acc[j.toNat] + (diagLimb a j.toNat).toUInt64 + c).toUInt32,
          (acc[j.toNat] + acc[j.toNat] + (diagLimb a j.toNat).toUInt64 + c) >>> 32) := by
      simp only [carrySqStep, UInt64Array.uget_eq_getElem, hdg]
    have hr' : UInt32Array.LoopBound (r.set j.toNat (carrySqStep acc N.toUSize (by rw [hNu]; lia -filterFacts +splitMatch)
        a.array a.start.toUSize a.size.toUSize has (limbU_bound a has)
        (by rw [hNu, toNat_toUSize (by lia -filterFacts +splitMatch)]; lia -filterFacts +splitMatch) j hlt r[j.toNat] c).1 hjr) 0 N.toUSize := by
      simp only [UInt32Array.LoopBound, UInt32Array.size_set]; exact hr
    rw [foldUInPlace_lt0 _ _ _ _ _ _ hlt hjr hr']
    have hA := hall _ hjacc
    have hDl := (diagLimb a j.toNat).toNat_lt
    have hv : (acc[j.toNat] + acc[j.toNat] + (diagLimb a j.toNat).toUInt64 + c).toNat =
        acc[j.toNat].toNat + acc[j.toNat].toNat + (diagLimb a j.toNat).toNat + c.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt32.toNat_toUInt64]
      rw [Nat.mod_eq_of_lt (by clear ih; lia -filterFacts +splitMatch), Nat.mod_eq_of_lt (by clear ih; lia -filterFacts +splitMatch),
        Nat.mod_eq_of_lt (by clear ih; lia -filterFacts +splitMatch)]
    have hc' : ((acc[j.toNat] + acc[j.toNat] + (diagLimb a j.toNat).toUInt64 + c) >>> 32).toNat ≤
        2 ^ 35 := by
      rw [UInt64.toNat_shiftRight, hv]
      simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow]
      exact Nat.le_of_lt (Nat.div_lt_of_lt_mul (by clear ih; lia -filterFacts +splitMatch))
    obtain ⟨ih₁, ih₂⟩ := ih (j + 1) _
      (carrySqStep acc N.toUSize (by rw [hNu]; lia -filterFacts +splitMatch) a.array a.start.toUSize a.size.toUSize has
        (limbU_bound a has) (by rw [hNu, toNat_toUSize (by lia -filterFacts +splitMatch)]; lia -filterFacts +splitMatch) j hlt r[j.toNat] c).2 hr'
      (by rw [hj1]; clear ih; lia -filterFacts +splitMatch) (by rw [hj1]; lia -filterFacts +splitMatch) (by rw [hstep]; exact hc')
      (fun k hk hjk => by
        rw [UInt32Array.getElem_set, ite_eq_right (by rw [hj1] at hjk; clear ih; lia -filterFacts +splitMatch)]
        exact hz k (by simpa using hk) (by rw [hj1] at hjk; clear ih; lia -filterFacts +splitMatch))
    simp only [hstep, UInt32Array.size_set] at ih₁ ih₂ ⊢
    refine ⟨ih₁, ?_⟩
    rw [ih₂, hj1]
    have hset := UInt32Array.valAt_set r j.toNat
      (acc[j.toNat] + acc[j.toNat] + (diagLimb a j.toNat).toUInt64 + c).toUInt32 hjr 0 r.size
      (Nat.zero_le _) (by lia -filterFacts +splitMatch)
    have hr0 : r[j.toNat] = 0 := hz _ hjr (Nat.le_refl _)
    rw [hr0, UInt32.toNat_zero, Nat.mul_zero, Nat.add_zero, UInt64.toNat_toUInt32, hv,
      Nat.sub_zero] at hset
    rw [show N - j.toNat = (N - (j.toNat + 1)) + 1 by clear ih; lia -filterFacts +splitMatch, accVal_succ,
      getElem!_pos acc j.toNat hjacc, diagVal_succ, UInt64.toNat_shiftRight, hv]
    simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ (32 * (j.toNat + 1)) = 2 ^ (32 * j.toNat) * 2 ^ 32 := by
      rw [Nat.mul_succ, Nat.pow_add]
    rw [hpow]
    exact carry_sq_arith _ _ _ _ _ _ _ _ _ rfl hset

/-- The conditions under which `sqrRowsMul` runs: a nonempty operand, and sizes that fit. -/
@[expose] public def SqrRowsOK (a : UInt32Array.Slice) : Prop :=
  0 < a.size ∧ a.size < 2 ^ 26 ∧ a.array.size < 4294967295

public instance (a : UInt32Array.Slice) : Decidable (SqrRowsOK a) := by
  unfold SqrRowsOK; infer_instance

private theorem size_sqrRowsAcc (a : UInt32Array.Slice) (ha : a.array.size < USize.size)
    (hn : 2 * a.size < USize.size) (sa na : USize) (hsa hna) :
    ∀ d (i : USize) (acc : UInt64Array) (hacc : acc.size = 2 * a.size),
      na.toNat - i.toNat = d → (sqrRowsAcc a ha hn sa na hsa hna acc hacc i).size = 2 * a.size := by
  intro d
  induction d with
  | zero =>
    intro i acc hacc hd
    rw [sqrRowsAcc, dite_eq_right (by rw [USize.lt_iff_toNat_lt]; lia -filterFacts +splitMatch)]
    exact hacc
  | succ d ih =>
    intro i acc hacc hd
    have hlt : i < na := by rw [USize.lt_iff_toNat_lt]; clear ih; lia -filterFacts +splitMatch
    rw [sqrRowsAcc, dite_eq_left hlt]
    exact ih _ _ _ (by
      rw [toNat_add_usize (by have := na.toNat_lt_size; simp; clear ih; lia -filterFacts +splitMatch)]; simp; clear ih; lia -filterFacts +splitMatch)

/-- All `2 * a.size` limbs of `a * a`, by rows into wide accumulators, then `2 S + D`. -/
public def sqrRowsMul (a : UInt32Array.Slice) (h : SqrRowsOK a) : UInt32Array :=
  have ha := lt_usizeSize h.2.2
  have hn : 2 * a.size < USize.size := lt_usizeSize (by have := h.2.1; lia -filterFacts +splitMatch)
  UInt32Array.foldUInPlaceThen (2 * a.size).toUSize
    (carrySqStep (sqrRowsAcc a ha hn a.start.toUSize a.size.toUSize rfl rfl
        (UInt64Array.replicate (2 * a.size) 0) (by simp) 0)
      (2 * a.size).toUSize
      (by rw [toNat_toUSize hn, size_sqrRowsAcc a ha hn _ _ _ _ _ 0 _ _ rfl]
          exact Nat.le_refl _)
      a.array a.start.toUSize a.size.toUSize ha (limbU_bound a ha)
      (by rw [toNat_toUSize hn, toNat_toUSize (by lia -filterFacts +splitMatch)]; exact Nat.le_refl _))
    (UInt32Array.replicate (2 * a.size) 0) 0
    (by simp only [UInt32Array.LoopBound, UInt32Array.size_replicate, USize.toNat_zero,
      Nat.zero_add, toNat_toUSize hn]; exact ⟨Nat.le_refl _, hn⟩)
    0 0 (fun r _ _ => r)

public theorem sqrRowsMul_spec (a : UInt32Array.Slice) (h : SqrRowsOK a) :
    (sqrRowsMul a h).size = a.size + a.size ∧ toNat (sqrRowsMul a h) = toNat a * toNat a := by
  have ha := lt_usizeSize h.2.2
  have hn : 2 * a.size < USize.size := lt_usizeSize (by have := h.2.1; lia -filterFacts +splitMatch)
  have ha30 : a.size < 2 ^ 30 := by have := h.2.1; lia -filterFacts +splitMatch
  obtain ⟨hs, hv, hbd⟩ := sqrRowsAcc_spec a ha hn ha30 _ _ rfl rfl a.size 0
    (UInt64Array.replicate (2 * a.size) 0) (by simp) (by simp) (Nat.zero_le _)
    (fun k hk => by simp)
    (by rw [accVal_replicate_zero]; simp [sqDiag, toNat_eq_valAt])
  simp only [sqrRowsMul, UInt32Array.foldUInPlaceThen]
  have hE : 2 * (2 ^ 33 * a.size) + 2 ^ 36 < 2 ^ 64 := by
    have h1 : a.size < 2 ^ 26 := h.2.1
    have := Nat.mul_lt_mul_of_pos_left h1 (show 0 < 2 * 2 ^ 33 by decide)
    lia -filterFacts +splitMatch
  obtain ⟨h₁, h₂⟩ := carrySqLoop_spec a ha
    (sqrRowsAcc a ha hn a.start.toUSize a.size.toUSize rfl rfl
      (UInt64Array.replicate (2 * a.size) 0) (by simp) 0)
    (2 * a.size) hs.symm rfl hn (2 ^ 33 * a.size) hE
    hbd
    (2 * a.size) 0 (UInt32Array.replicate (2 * a.size) 0) 0 _ (by simp)
    (by simp) (by simp) (fun k hk _ => by simp)
  rw [hs] at hv
  simp only [UInt32Array.valAt_replicate_zero, UInt32Array.size_replicate, Nat.mul_zero,
    Nat.zero_add, Nat.sub_zero, UInt64.toNat_zero, Nat.pow_zero, Nat.one_mul,
    diagVal_two_mul, USize.toNat_zero] at h₂
  rw [hv] at h₂
  revert h₁ h₂
  generalize UInt32Array.foldUInPlace (2 * a.size).toUSize
    (carrySqStep (sqrRowsAcc a ha hn a.start.toUSize a.size.toUSize rfl rfl
        (UInt64Array.replicate (2 * a.size) 0) (by simp) 0) (2 * a.size).toUSize _ a.array
      a.start.toUSize a.size.toUSize ha (limbU_bound a ha) _)
    (UInt32Array.replicate (2 * a.size) 0) 0 _ 0 0 = R
  intro h₁ h₂
  have hlt : toNat a * toNat a < 2 ^ (32 * (2 * a.size)) := by
    rw [show 32 * (2 * a.size) = 32 * a.size + 32 * a.size by lia -filterFacts +splitMatch, Nat.pow_add]
    exact Nat.mul_lt_mul'' (toNat_lt a) (toNat_lt a)
  have hR2 : R.2.toNat = 0 := by
    rcases Nat.eq_zero_or_pos R.2.toNat with h0 | h0
    · exact h0
    · have : 2 ^ (32 * (2 * a.size)) ≤ 2 ^ (32 * (2 * a.size)) * R.2.toNat :=
        Nat.le_mul_of_pos_right _ h0
      lia -filterFacts +splitMatch
  rw [hR2, Nat.mul_zero, Nat.add_zero] at h₂
  refine ⟨by rw [h₁]; simp; lia -filterFacts +splitMatch, ?_⟩
  rw [toNat_array_eq_valAt, h₁, UInt32Array.size_replicate]
  exact h₂

/-! ## The compiled square

`sqrBasecaseFast` squares by rows into wide accumulators (`sqrRowsMul`) from `config.sqrRows`
limbs, and by Comba's method (`csqMul`) below, whose lower fixed cost made it up to 29% faster below
16 limbs on Zen 3. `@[csimp]` makes the compiler use it in place of `sqrBasecase`: both compute all
`2 * a.size` limbs of the square, and limbs of a given length are determined by their value.
-/

/-- `sqrBasecase`, by rows into wide accumulators from `r` limbs, or by Comba's method when the
size allows it. -/
public def sqrBasecaseWith (r : Nat) (a : UInt32Array.Slice) : UInt32Array :=
  if h : r ≤ a.size ∧ SqrRowsOK a then sqrRowsMul a h.2
  else if h : SqrOK a then csqMul a h
  else sqrBasecase a

public theorem sqrBasecase_eq_sqrBasecaseWith (r : Nat) (a : UInt32Array.Slice) :
    sqrBasecase a = sqrBasecaseWith r a := by
  unfold sqrBasecaseWith
  obtain ⟨hs', hv'⟩ := sqrBasecase_spec a
  split
  · rename_i h
    obtain ⟨hs, hv⟩ := sqrRowsMul_spec a h.2
    refine UInt32Array.eq_of_valAt_eq (by rw [hs, hs']) ?_
    rw [← toNat_array_eq_valAt, ← toNat_array_eq_valAt, hv', hv]
  · split
    · rename_i h
      obtain ⟨hs, hv⟩ := csqMul_spec a h
      refine UInt32Array.eq_of_valAt_eq (by rw [hs, hs']) ?_
      rw [← toNat_array_eq_valAt, ← toNat_array_eq_valAt, hv', hv]
    · rfl

/-- `sqrBasecaseWith` with the threshold `config.sqrRows`. -/
public def sqrBasecaseFast (a : UInt32Array.Slice) : UInt32Array := sqrBasecaseWith config.sqrRows a

@[csimp] public theorem sqrBasecase_eq_sqrBasecaseFast : @sqrBasecase = @sqrBasecaseFast := by
  funext a
  exact sqrBasecase_eq_sqrBasecaseWith ..

end MPN.W32
