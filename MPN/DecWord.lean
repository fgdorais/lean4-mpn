/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Trim
public import MPN.MulLimbW
public import MPN.Div.ByLimb

/-!
# The array operations of decimal strings, for limbs of any width

The operations that `DecOps` asks of a width's arrays, on any `WordArray`: `isZeroA` (by `ltA`),
`divRem1A`, the quotient and the remainder by a limb (by `divRem1W` into new limbs), `mod1A`, the
remainder alone (by `mod1W`, which writes no quotient), and `mulAddA`,
`a m + v` (by `mul1W` into new limbs), the arrays trimmed to `k` limbs. Past the sizes of the
fast paths they compute from the values, which never happens.
-/

namespace MPN.WordArray

open LimbArray

variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L] [F : WordFolds A L]

omit F in
/-- Whether `a` is zero, from its top limb down. -/
@[inline, expose] public def isZeroA (a : A) : Bool := !ltA (R.zeros 0) a

omit F in
public theorem isZeroA_iff (a : A) : isZeroA a = true ↔ valAt a 0 (LA.size a) = 0 := by
  rw [isZeroA, Bool.not_eq_true', ← Bool.not_eq_true, ltA_iff, R.size_zeros, valAt_zero]
  lia

variable (A) in
/-- A limb of value `v % 2ʷ`. -/
@[inline, expose] public def limbOf (v : Nat) : L := LA.get (LA.set (R.zeros 1) 0 v) 0

omit F in
public theorem val_limbOf (v : Nat) : LA.val (limbOf A v) = v % 2 ^ LA.w :=
  LA.val_get_set_self _ _ _ (by rw [R.size_zeros]; lia)

omit F in
/-- `a / d` and `a % d`, the quotient trimmed to `k` limbs, by `divRem1W` with the thresholds `t`
and `tu` into new limbs. -/
@[inline, expose] public def divRem1A (k : Nat) (t tu : USize) (a : A) (d : L) : A × L :=
  if h : fitsU (LA.size a) then
    let p := divRem1W A t tu (R.zeros (LA.size a)) 0 a 0 (LA.size a).toUSize
      (zeros_bound' (lt_of_fitsU h)) (full_bound a (lt_of_fitsU h)) d
    (trimTo k p.1, p.2)
  else
    (trimTo k (ofNatW (R := R) (valAt a 0 (LA.size a) / LA.val d)),
      limbOf A (valAt a 0 (LA.size a) % LA.val d))

omit F in
public theorem divRem1A_spec (k : Nat) (t tu : USize) (a : A) (d : L) (hd : 0 < LA.val d) :
    valAt (divRem1A k t tu a d).1 0 (LA.size (divRem1A k t tu a d).1) =
        valAt a 0 (LA.size a) / LA.val d ∧
      LA.val (divRem1A k t tu a d).2 = valAt a 0 (LA.size a) % LA.val d := by
  unfold divRem1A
  split
  · rename_i h
    have hU := lt_of_fitsU h
    have e := toNat_toUSize_of_lt hU
    obtain ⟨d₁, -, d₃, d₄⟩ := divRem1W_spec t tu (R.zeros (LA.size a)) 0 a 0
      (LA.size a).toUSize (zeros_bound' hU) (full_bound a hU) d hd
    simp only [USize.toNat_zero, e] at d₃
    rw [R.size_zeros] at d₁
    dsimp only
    rw [valAt_trimTo, d₁]
    generalize divRem1W A t tu (R.zeros (LA.size a)) 0 a 0 (LA.size a).toUSize
      (zeros_bound' hU) (full_bound a hU) d = q at d₁ d₃ d₄ ⊢
    have hq : valAt a 0 (LA.size a) / LA.val d = valAt q.1 0 (LA.size a) := by
      rw [← d₃, Nat.mul_add_div hd, Nat.div_eq_of_lt d₄, Nat.add_zero]
    have hr : valAt a 0 (LA.size a) % LA.val d = LA.val q.2 := by
      rw [← d₃, Nat.mul_add_mod, Nat.mod_eq_of_lt d₄]
    exact ⟨hq.symm, hr.symm⟩
  · dsimp only
    rw [valAt_trimTo, valAt_ofNatW, val_limbOf, Nat.mod_eq_of_lt]
    · exact ⟨rfl, rfl⟩
    · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hd) (Nat.le_of_lt (LA.val_lt d))

omit F in
/--
`divRem1A` in place: the quotient written over `a` (`divRem1In`) and trimmed to `k` limbs, which
takes no new array when `a` is held once, as by `chunksLoop` on its own quotients.
-/
@[inline, expose] public def divRem1InA (k : Nat) (t : USize) (a : A) (d : L) : A × L :=
  if h : fitsU (LA.size a) then
    let p := divRem1In A t a 0 (LA.size a).toUSize (full_bound a (lt_of_fitsU h)) d
    (trimTo k p.1, p.2)
  else
    (trimTo k (ofNatW (R := R) (valAt a 0 (LA.size a) / LA.val d)),
      limbOf A (valAt a 0 (LA.size a) % LA.val d))

omit F in
public theorem divRem1InA_spec (k : Nat) (t : USize) (a : A) (d : L) (hd : 0 < LA.val d) :
    valAt (divRem1InA k t a d).1 0 (LA.size (divRem1InA k t a d).1) =
        valAt a 0 (LA.size a) / LA.val d ∧
      LA.val (divRem1InA k t a d).2 = valAt a 0 (LA.size a) % LA.val d := by
  unfold divRem1InA
  split
  · rename_i h
    have hU := lt_of_fitsU h
    have e := toNat_toUSize_of_lt hU
    obtain ⟨d₁, d₃, d₄⟩ := divRem1In_spec t a 0 (LA.size a).toUSize (full_bound a hU) d hd
    simp only [USize.toNat_zero, e] at d₃
    dsimp only
    rw [valAt_trimTo, d₁]
    generalize divRem1In A t a 0 (LA.size a).toUSize (full_bound a hU) d = q at d₁ d₃ d₄ ⊢
    have hq : valAt a 0 (LA.size a) / LA.val d = valAt q.1 0 (LA.size a) := by
      rw [← d₃, Nat.mul_add_div hd, Nat.div_eq_of_lt d₄, Nat.add_zero]
    have hr : valAt a 0 (LA.size a) % LA.val d = LA.val q.2 := by
      rw [← d₃, Nat.mul_add_mod, Nat.mod_eq_of_lt d₄]
    exact ⟨hq.symm, hr.symm⟩
  · dsimp only
    rw [valAt_trimTo, valAt_ofNatW, val_limbOf, Nat.mod_eq_of_lt]
    · exact ⟨rfl, rfl⟩
    · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hd) (Nat.le_of_lt (LA.val_lt d))

omit F in
/-- `a % d`, by `mod1W` with the thresholds `t` and `tu`, without the quotient. -/
@[inline, expose] public def mod1A (t tu : USize) (a : A) (d : L) : L :=
  if h : fitsU (LA.size a) then
    mod1W A t tu a 0 (LA.size a).toUSize (full_bound a (lt_of_fitsU h)) d
  else limbOf A (valAt a 0 (LA.size a) % LA.val d)

omit F in
public theorem val_mod1A (t tu : USize) (a : A) (d : L) (hd : 0 < LA.val d) :
    LA.val (mod1A t tu a d) = valAt a 0 (LA.size a) % LA.val d := by
  unfold mod1A
  split
  · rename_i h
    rw [mod1W_spec _ _ _ _ _ _ _ hd, USize.toNat_zero, toNat_toUSize_of_lt (lt_of_fitsU h)]
  · rw [val_limbOf, Nat.mod_eq_of_lt]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hd) (Nat.le_of_lt (LA.val_lt d))

/-- `a m + v`, trimmed to `k` limbs, by `mul1W` with the carry in `v`, into new limbs. -/
@[inline, expose] public def mulAddA (k : Nat) (a : A) (m v : L) : A :=
  if h : fitsU (LA.size a + 1) then
    let p := mul1W (R.zeros (LA.size a + 1)) 0 a 0 (LA.size a).toUSize m v
      (by
        have := zeros_bound' (R := R) (lt_of_fitsU h)
        exact ⟨by rw [R.size_zeros, toNat_toUSize_of_lt (by have := lt_of_fitsU h; lia)]; simp,
          by rw [toNat_toUSize_of_lt (by have := lt_of_fitsU h; lia)]; have := lt_of_fitsU h
             simp; lia⟩)
      (full_bound a (by have := lt_of_fitsU h; lia))
    trimTo k (R.uset p.1 (LA.size a).toUSize p.2
      (by rw [(mul1W_spec ..).1, R.size_zeros, toNat_toUSize_of_lt (by have := lt_of_fitsU h; lia)]
          lia))
  else trimTo k (ofNatW (R := R) (valAt a 0 (LA.size a) * LA.val m + LA.val v))

public theorem mulAddA_spec (k : Nat) (a : A) (m v : L) :
    valAt (mulAddA k a m v) 0 (LA.size (mulAddA k a m v)) =
      valAt a 0 (LA.size a) * LA.val m + LA.val v := by
  unfold mulAddA
  split
  · rename_i h
    have hU := lt_of_fitsU h
    have e := toNat_toUSize_of_lt (show LA.size a < USize.size by lia)
    obtain ⟨p₁, p₂, p₃⟩ := mul1W_spec (R.zeros (LA.size a + 1)) 0 a 0 (LA.size a).toUSize m v
      ⟨by rw [R.size_zeros, e]; simp, by rw [e]; simp; lia⟩ (full_bound a (by lia))
    simp only [USize.toNat_zero, e] at p₂ p₃
    simp only [R.size_zeros] at p₁
    dsimp only
    rw [valAt_trimTo]
    simp only [R.size_uset, p₁]
    rw [valAt_add, valAt_one, Nat.zero_add, R.get_uset, e]
    simp only [↓reduceIte]
    rw [valAt_uset_of _ _ _ _ _ _ (.inr (by rw [e]; lia))]
    exact p₃
  · rw [valAt_trimTo, valAt_ofNatW]

/--
`mulAddA` by `mul1WSet`, which stores the high limb in the loop instead of returning a pair, for
`a m + v` with a word operand (`mulAddW` of `MPN.W64.Limbs64`). The decimal passes keep `mulAddA`:
inlined into the never-taken fallback of `mulAddInA`, this loop made `parse` 5–10% slower on the M2
at 2–16 limbs.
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

omit R F in
/-- The value of limbs that are zero from `u` on is that of their low `u` limbs. -/
public theorem valAt_of_zeros_from (a : A) (u n : Nat) (hn : u ≤ n)
    (hz : ∀ i, u ≤ i → LA.val (LA.get a i) = 0) : valAt a 0 n = valAt a 0 u := by
  obtain ⟨k, rfl⟩ : ∃ k, n = u + k := ⟨n - u, by lia⟩
  rw [valAt_add, valAt_eq_zero k (fun i h _ => hz i (by lia)), Nat.mul_zero, Nat.add_zero]

/--
`a m + v` for limbs `a` that are zero from `u` on, and the limb from which the result is zero: in
place when `u` is below the size of `a`, by one pass over its `u + 1` low limbs, and otherwise by
`mulAddA` into new limbs.
-/
@[inline, expose] public def mulAddInA (k : Nat) (a : A) (u : Nat) (m v : L) : A × Nat :=
  if h : u < LA.size a ∧ fitsU (LA.size a) = true then
    (F.foldThen (u + 1).toUSize (fun _ _ z c => R.mulAdd2 z m R.zero c) a 0
      (by
        have := lt_of_fitsU h.2
        have e : (u + 1).toUSize.toNat = u + 1 := toNat_toUSize_of_lt (by lia)
        exact ⟨by rw [e]; simp; lia, by rw [e]; simp; lia⟩) 0 v fun arr _ _ => arr, u + 1)
  else
    let r := mulAddA k a m v
    (r, LA.size r)

public theorem mulAddInA_spec (k : Nat) (a : A) (u : Nat) (m v : L) (hu : u ≤ LA.size a)
    (hz : ∀ i, u ≤ i → LA.val (LA.get a i) = 0) :
    (mulAddInA k a u m v).2 ≤ LA.size (mulAddInA k a u m v).1 ∧
      (∀ i, (mulAddInA k a u m v).2 ≤ i → LA.val (LA.get (mulAddInA k a u m v).1 i) = 0) ∧
      valAt (mulAddInA k a u m v).1 0 (LA.size (mulAddInA k a u m v).1) =
        valAt a 0 (LA.size a) * LA.val m + LA.val v := by
  unfold mulAddInA
  split
  · rename_i h
    have hU := lt_of_fitsU h.2
    have e : (u + 1).toUSize.toNat = u + 1 := toNat_toUSize_of_lt (by lia)
    have hb : LoopBound a 0 (u + 1).toUSize := ⟨by rw [e]; simp; lia, by rw [e]; simp; lia⟩
    rw [F.foldThen_eq, foldUInPlaceThen]
    dsimp only
    obtain ⟨q, hq⟩ : ∃ q, foldUInPlace (u + 1).toUSize (fun _ _ z c => R.mulAdd2 z m R.zero c) a 0
        hb 0 v = q := ⟨_, rfl⟩
    obtain ⟨i₁, -, i₂, i₃⟩ := foldUInPlace_spec1 (u + 1).toUSize
      (fun _ _ z c => R.mulAdd2 z m R.zero c) a 0 LA.val (fun _ => 0) 1 0 0 (LA.val m) 0
      (fun _ => True) (fun _ _ _ _ _ => trivial)
      (fun j h z c _ => by
        have := R.val_mulAdd2 z m R.zero c
        rw [R.val_zero] at this
        rw [Nat.mul_comm (LA.val m)]
        lia) a 0 hb 0 v trivial
    rw [hq] at i₁ i₂ i₃
    rw [hq]
    simp only [USize.toNat_zero, e, Nat.zero_add, Nat.sub_zero, Nat.one_mul, Nat.zero_mul,
      Nat.add_zero, Nat.mul_zero] at i₁ i₂ i₃
    have hau : valAt a 0 (u + 1) = valAt a 0 u :=
      valAt_of_zeros_from a u (u + 1) (by lia) hz
    have hsz : valAt a 0 (LA.size a) = valAt a 0 u := valAt_of_zeros_from a u _ hu hz
    -- the carry out is zero: the product fits in `u + 1` limbs
    have hlt : valAt a 0 u * LA.val m + LA.val v < 2 ^ (LA.w * (u + 1)) := by
      have h₁ := valAt_lt a 0 u
      have h₂ := LA.val_lt m
      have h₃ := LA.val_lt v
      rw [Nat.mul_succ, Nat.pow_add]
      generalize 2 ^ (LA.w * u) = P at h₁ ⊢
      generalize 2 ^ LA.w = W at h₂ h₃ ⊢
      have : valAt a 0 u * LA.val m ≤ (P - 1) * (W - 1) :=
        Nat.mul_le_mul (by lia) (by lia)
      have : (P - 1) * (W - 1) + (W - 1) = P * (W - 1) := by
        rw [← Nat.succ_mul]; congr 1; lia
      have : P * (W - 1) < P * W := (Nat.mul_lt_mul_left (by lia)).2 (by lia)
      lia
    have hc : LA.val q.2 = 0 := by
      rw [hau] at i₃
      rcases Nat.eq_zero_or_pos (LA.val q.2) with h0 | h0
      · exact h0
      · have : 2 ^ (LA.w * (u + 1)) ≤ 2 ^ (LA.w * (u + 1)) * LA.val q.2 := Nat.le_mul_of_pos_right _ h0
        lia
    have htop : ∀ i, u + 1 ≤ i → LA.val (LA.get q.1 i) = 0 := fun i hi => by
      rw [i₂ i (.inr hi)]; exact hz i (by lia)
    refine ⟨by rw [i₁]; lia, htop, ?_⟩
    rw [valAt_of_zeros_from q.1 (u + 1) _ (by rw [i₁]; lia) htop, hsz]
    rw [hc, Nat.mul_zero, Nat.add_zero, hau, Nat.mul_comm] at i₃
    rw [i₃, Nat.mul_comm]
  · dsimp only
    exact ⟨Nat.le_refl _, fun i hi => R.val_get_ge _ _ hi, mulAddA_spec k a m v⟩

/--
One limb of a pass by the two limbs `m₀ + 2ʷ m₁`: the low limb of `z m₀ + p m₁ + c`, the old limb
`z`, which the next limb multiplies by `m₁`, and the carry out. The two products are added before
the carry, so that the chain from one limb to the next is one addition.
-/
@[inline, expose] public def mulBy2Step (m₀ m₁ z p c : L) : L × L × L :=
  let lo₀ := R.mul z m₀
  let lo₁ := R.mul p m₁
  let s := R.add lo₀ lo₁
  (R.add s c, z, R.addh (R.addh (R.add (R.mulh z m₀) (R.mulh p m₁)) lo₀ lo₁) s c)

/--
`(a b + hi) b + lo` for limbs `a` that are zero from `u` on and `b² = m₀ + 2ʷ m₁`, and the limb
from which the result is zero: in place when there are two limbs of room, by one pass over the
`u + 2` low limbs of `a` by the two limbs of `b²`, and otherwise by two passes of `mulAddInA`.
-/
@[inline, expose] public def mulAddIn2A (k : Nat) (a : A) (u : Nat) (b m₀ m₁ hi lo : L) :
    A × Nat :=
  if h : u + 2 ≤ LA.size a ∧ fitsU (LA.size a) = true then
    have hU := lt_of_fitsU h.2
    have e : (u + 2).toUSize.toNat = u + 2 := toNat_toUSize_of_lt (by lia)
    have h0 : (0 : USize).toNat < LA.size a := by simp; lia
    let v := R.mulAdd2 hi b lo R.zero
    let z := R.uget a 0 h0
    let r := R.mulAdd2 z m₀ v.1 R.zero
    (F.foldThen2 (u + 2).toUSize (fun _ _ z p c => mulBy2Step (A := A) m₀ m₁ z p c) (R.uset a 0 r.1 h0) 0
      ⟨by rw [e]; simp [R.size_uset]; lia, by rw [e]; simp; lia⟩ 1 z
      (R.add r.2 v.2) fun arr _ _ _ => arr, u + 2)
  else
    let r := mulAddInA k a u b hi
    mulAddInA k r.1 r.2 b lo

private theorem mulBy2_arith (W A B c z p m0 m1 : Nat) (hA : A = z * m0) (hB : B = p * m1) (hz : z < W) (hp : p < W) (hc : c < W)
    (hm : m0 + m1 < W) :
    (((A % W + B % W) % W) + c) % W + W * ((((A / W + B / W) % W + (A % W + B % W) / W) % W + (((A % W + B % W) % W) + c) / W) % W + m1 * z) = (m0 + W * m1) * z + (c + m1 * p) := by
  have hbound : A + B + c < W * W := by
    have : A + B ≤ (W - 1) * (m0 + m1) := by
      rw [hA, hB, Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (by lia)) (Nat.mul_le_mul_right _ (by lia))
    have : (W - 1) * (m0 + m1) ≤ (W - 1) * (W - 1) := Nat.mul_le_mul_left _ (by lia)
    have : (W - 1) * (W - 1) + W ≤ W * W := by
      cases W with
      | zero => lia
      | succ V => simp [Nat.succ_mul, Nat.mul_succ]
    lia
  have eA := Nat.div_add_mod A W
  have eB := Nat.div_add_mod B W
  have lA := Nat.mod_lt A (show 0 < W by lia)
  have lB := Nat.mod_lt B (show 0 < W by lia)
  generalize A / W = hi0 at *
  generalize A % W = lo0 at *
  generalize B / W = hi1 at *
  generalize B % W = lo1 at *
  have e1 := Nat.div_add_mod (lo0 + lo1) W
  have l1 := Nat.mod_lt (lo0 + lo1) (show 0 < W by lia)
  generalize (lo0 + lo1) / W = q1 at *
  generalize (lo0 + lo1) % W = s at *
  have e2 := Nat.div_add_mod (s + c) W
  have l2 := Nat.mod_lt (s + c) (show 0 < W by lia)
  generalize (s + c) / W = q2 at *
  generalize (s + c) % W = out at *
  have hq1 : q1 ≤ 1 := by
    false_or_by_contra
    have : W * 2 ≤ W * q1 := Nat.mul_le_mul_left _ (by lia)
    lia
  have hT : hi0 + hi1 + q1 < W := by
    apply Nat.lt_of_mul_lt_mul_left (a := W)
    rw [Nat.mul_add, Nat.mul_add]; lia
  rw [Nat.mod_eq_of_lt (a := hi0 + hi1) (by lia), Nat.mod_eq_of_lt hT]
  have hU : hi0 + hi1 + q1 + q2 < W := by
    apply Nat.lt_of_mul_lt_mul_left (a := W)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; lia
  rw [Nat.mod_eq_of_lt hU, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.add_mul,
    Nat.mul_assoc, Nat.mul_comm m0 z, Nat.mul_comm m1 p]
  rw [hA] at eA; rw [hB] at eB
  lia

omit F in
/-- `mulBy2Step` as one limb of `(m₀ + 2ʷ m₁) z` plus what the previous limb carries into it. -/
public theorem mulBy2Step_law (m₀ m₁ z p c : L) (hm : LA.val m₀ + LA.val m₁ < 2 ^ LA.w) :
    LA.val (mulBy2Step (A := A) m₀ m₁ z p c).1 + 2 ^ LA.w *
        (LA.val (mulBy2Step (A := A) m₀ m₁ z p c).2.2 +
          LA.val m₁ * LA.val (mulBy2Step (A := A) m₀ m₁ z p c).2.1) =
      (LA.val m₀ + 2 ^ LA.w * LA.val m₁) * LA.val z + (LA.val c + LA.val m₁ * LA.val p) := by
  simp only [mulBy2Step, R.val_add, R.val_addh, R.val_mul, R.val_mulh]
  exact mulBy2_arith _ _ _ _ _ _ _ _ rfl rfl (LA.val_lt z) (LA.val_lt p) (LA.val_lt c) hm

public theorem mulAddIn2A_spec (k : Nat) (a : A) (u : Nat) (b m₀ m₁ hi lo : L)
    (hb : LA.val m₀ + 2 ^ LA.w * LA.val m₁ = LA.val b * LA.val b)
    (hm : LA.val m₀ + LA.val m₁ < 2 ^ LA.w) (hhi : LA.val hi < LA.val b)
    (hlo : LA.val lo < LA.val b) (hu : u ≤ LA.size a)
    (hz : ∀ i, u ≤ i → LA.val (LA.get a i) = 0) :
    (mulAddIn2A k a u b m₀ m₁ hi lo).2 ≤ LA.size (mulAddIn2A k a u b m₀ m₁ hi lo).1 ∧
      (∀ i, (mulAddIn2A k a u b m₀ m₁ hi lo).2 ≤ i →
        LA.val (LA.get (mulAddIn2A k a u b m₀ m₁ hi lo).1 i) = 0) ∧
      valAt (mulAddIn2A k a u b m₀ m₁ hi lo).1 0 (LA.size (mulAddIn2A k a u b m₀ m₁ hi lo).1) =
        (valAt a 0 (LA.size a) * LA.val b + LA.val hi) * LA.val b + LA.val lo := by
  unfold mulAddIn2A
  split
  · rename_i h
    have hU := lt_of_fitsU h.2
    have e : (u + 2).toUSize.toNat = u + 2 := toNat_toUSize_of_lt (by lia)
    have h0 : (0 : USize).toNat < LA.size a := by simp; lia
    have hW : 0 < 2 ^ LA.w := Nat.two_pow_pos _
    have hb' : LoopBound (R.uset a 0 (R.mulAdd2 (R.uget a 0 h0) m₀ (R.mulAdd2 hi b lo R.zero).1
        R.zero).1 h0) 0 (u + 2).toUSize :=
      ⟨by rw [e]; simp [R.size_uset]; lia, by rw [e]; simp; lia⟩
    dsimp only
    rw [F.foldThen2_eq, foldUInPlaceThen]
    obtain ⟨q, hq⟩ : ∃ q, foldUInPlace (u + 2).toUSize
        (fun _ _ z c => mulBy2Step (A := A) m₀ m₁ z c.1 c.2)
        (R.uset a 0 (R.mulAdd2 (R.uget a 0 h0) m₀ (R.mulAdd2 hi b lo R.zero).1 R.zero).1 h0) 0 hb'
        1 (R.uget a 0 h0, R.add (R.mulAdd2 (R.uget a 0 h0) m₀ (R.mulAdd2 hi b lo R.zero).1
          R.zero).2 (R.mulAdd2 hi b lo R.zero).2) = q := ⟨_, rfl⟩
    obtain ⟨i₁, -, i₂, i₃⟩ := foldUInPlace_spec1 (u + 2).toUSize
      (fun _ _ z c => mulBy2Step (A := A) m₀ m₁ z c.1 c.2) a 0
      (fun c => LA.val c.2 + LA.val m₁ * LA.val c.1) (fun _ => 0) 1 0 0
      (LA.val m₀ + 2 ^ LA.w * LA.val m₁) 0 (fun _ => True) (fun _ _ _ _ _ => trivial)
      (fun j h z c _ => by
        have := mulBy2Step_law (A := A) m₀ m₁ z c.1 c.2 hm
        simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.mul_zero]
        exact this) _ 0 hb' 1 _ trivial
    rw [hq] at i₁ i₂ i₃
    rw [hq]
    -- the two chunks as two limbs, and the low limb of the product
    have hW : 0 < 2 ^ LA.w := Nat.two_pow_pos _
    have hv := R.val_mulAdd2 hi b lo R.zero
    have hr := R.val_mulAdd2 (R.uget a 0 h0) m₀ (R.mulAdd2 hi b lo R.zero).1 R.zero
    rw [R.val_zero, Nat.add_zero] at hv hr
    have hz0 := R.uget_eq a 0 h0
    simp only [USize.toNat_zero] at hz0 i₁ i₂ i₃
    generalize R.mulAdd2 hi b lo R.zero = v at hv hr i₁ i₂ i₃
    generalize R.uget a 0 h0 = z at hr hz0 i₁ i₂ i₃
    generalize R.mulAdd2 z m₀ v.1 R.zero = r at hr i₁ i₂ i₃
    -- the carry into limb 1 is a limb
    have hb2 : LA.val b * LA.val b = LA.val m₀ + 2 ^ LA.w * LA.val m₁ := hb.symm
    have hvb : LA.val hi * LA.val b + LA.val lo < LA.val m₀ + 2 ^ LA.w * LA.val m₁ := by
      rw [← hb2]
      have : LA.val hi * LA.val b + LA.val b ≤ LA.val b * LA.val b := by
        rw [Nat.mul_comm (LA.val b), ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hhi
      lia
    have hv2 : LA.val v.2 ≤ LA.val m₁ := by
      have : 2 ^ LA.w * LA.val v.2 < 2 ^ LA.w * (LA.val m₁ + 1) := by
        rw [Nat.mul_add_one]; lia
      exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left this)
    have hr2 : LA.val r.2 ≤ LA.val m₀ := by
      have h₁ : LA.val z * LA.val m₀ + LA.val m₀ ≤ 2 ^ LA.w * LA.val m₀ := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (LA.val_lt z)
      have h₂ := LA.val_lt v.1
      have : 2 ^ LA.w * LA.val r.2 < 2 ^ LA.w * (LA.val m₀ + 1) := by
        rw [Nat.mul_add_one]
        rcases Nat.eq_zero_or_pos (LA.val m₀) with h₀ | h₀
        · rw [h₀, Nat.mul_zero] at h₁ ⊢; rw [h₀, Nat.mul_zero] at hr; lia
        · have : 2 ^ LA.w ≤ 2 ^ LA.w * LA.val m₀ := Nat.le_mul_of_pos_right _ h₀
          lia
      exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left this)
    have hc0 : LA.val (R.add r.2 v.2) = LA.val r.2 + LA.val v.2 := by
      rw [R.val_add, Nat.mod_eq_of_lt (by lia)]
    have e1 : (1 : USize).toNat = 1 := USize.toNat_one
    simp only [e, e1, Nat.zero_add, Nat.one_mul, Nat.zero_mul, Nat.add_zero,
      Nat.mul_zero, R.size_uset] at i₁ i₂ i₃
    have hsub : u + 2 - 1 = u + 1 := by lia
    rw [hsub, hc0] at i₃
    -- limb `0` is the low limb of the first product, and the other limbs of `a` are untouched
    have hq0 : LA.val (LA.get q.1 0) = LA.val r.1 := by
      rw [i₂ 0 (.inl (by lia)), R.get_uset]; simp
    have ha1 : valAt (R.uset a 0 r.1 h0) 1 (u + 1) = valAt a 1 (u + 1) :=
      valAt_uset_of _ _ _ _ _ _ (.inl (by simp))
    rw [ha1] at i₃
    have hX : valAt q.1 0 (u + 2) = LA.val r.1 + 2 ^ LA.w * valAt q.1 1 (u + 1) := by
      rw [valAt_succ, hq0]
    have hA : valAt a 0 (u + 2) = LA.val z + 2 ^ LA.w * valAt a 1 (u + 1) := by
      rw [valAt_succ, ← hz0]
    have hau : valAt a 0 (u + 2) = valAt a 0 u := valAt_of_zeros_from a u (u + 2) (by lia) hz
    have hsz : valAt a 0 (LA.size a) = valAt a 0 u := valAt_of_zeros_from a u _ hu hz
    -- the whole product, with what the pass carries out of limb `u + 1`
    have htot : valAt q.1 0 (u + 2) + 2 ^ (LA.w * (u + 2)) *
        (LA.val q.2.2 + LA.val m₁ * LA.val q.2.1) =
          (LA.val m₀ + 2 ^ LA.w * LA.val m₁) * valAt a 0 (u + 2) +
            (LA.val hi * LA.val b + LA.val lo) := by
      rw [hX, hA, show LA.w * (u + 2) = LA.w + LA.w * (u + 1) by
        rw [show u + 2 = (u + 1) + 1 from rfl, Nat.mul_succ, Nat.add_comm], Nat.pow_add]
      generalize 2 ^ (LA.w * (u + 1)) = P1 at i₃ ⊢
      generalize LA.val q.2.2 + LA.val m₁ * LA.val q.2.1 = Pf at i₃ ⊢
      generalize valAt q.1 1 (u + 1) = Q at i₃ ⊢
      generalize valAt a 1 (u + 1) = A1 at i₃ ⊢
      generalize 2 ^ LA.w = β at *
      have := congrArg (β * ·) i₃
      simp only [Nat.mul_add, Nat.add_mul] at this hr hv ⊢
      grind
    -- it is below `2^(w (u + 2))`, so nothing is carried out
    have hlt : (LA.val m₀ + 2 ^ LA.w * LA.val m₁) * valAt a 0 (u + 2) +
        (LA.val hi * LA.val b + LA.val lo) < 2 ^ (LA.w * (u + 2)) := by
      rw [hau, ← hb2]
      have h₁ := valAt_lt a 0 u
      have h₂ := LA.val_lt b
      have h₃ : LA.val b * LA.val b ≤ 2 ^ LA.w * 2 ^ LA.w := Nat.mul_le_mul (by lia) (by lia)
      rw [show LA.w * (u + 2) = LA.w * u + (LA.w + LA.w) by rw [Nat.mul_add, Nat.mul_two],
        Nat.pow_add, Nat.pow_add]
      rw [← hb2] at hvb
      generalize 2 ^ (LA.w * u) = P at h₁ ⊢
      generalize LA.val b * LA.val b = B at hvb h₃ ⊢
      have : B * valAt a 0 u + B ≤ B * P := by
        rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left _ h₁
      have : B * P ≤ P * (2 ^ LA.w * 2 ^ LA.w) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ h₃
      lia
    have hPf : LA.val q.2.2 + LA.val m₁ * LA.val q.2.1 = 0 := by
      rcases Nat.eq_zero_or_pos (LA.val q.2.2 + LA.val m₁ * LA.val q.2.1) with h' | h'
      · exact h'
      · have : 2 ^ (LA.w * (u + 2)) ≤ 2 ^ (LA.w * (u + 2)) *
            (LA.val q.2.2 + LA.val m₁ * LA.val q.2.1) := Nat.le_mul_of_pos_right _ h'
        lia
    rw [hPf, Nat.mul_zero, Nat.add_zero] at htot
    have htop : ∀ i, u + 2 ≤ i → LA.val (LA.get q.1 i) = 0 := fun i hi' => by
      rw [i₂ i (.inr hi'), R.get_uset, ite_eq_right (by simp; lia)]; exact hz i (by lia)
    refine ⟨by rw [i₁]; lia, htop, ?_⟩
    rw [valAt_of_zeros_from q.1 (u + 2) _ (by rw [i₁]; lia) htop, htot, hau, hsz, ← hb2]
    grind
  · dsimp only
    obtain ⟨p₁, p₂, p₃⟩ := mulAddInA_spec k a u b hi hu hz
    obtain ⟨q₁, q₂, q₃⟩ := mulAddInA_spec k (mulAddInA k a u b hi).1 (mulAddInA k a u b hi).2 b lo
      p₁ p₂
    exact ⟨q₁, q₂, by rw [q₃, p₃]⟩

end MPN.WordArray
