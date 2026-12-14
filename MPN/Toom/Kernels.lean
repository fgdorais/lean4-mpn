/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.MulLimbW
public import MPN.Bitwise
public import MPN.FFT.Fermat
public import MPN.Toom.Ops
public import MPN.Toom.Mid

/-!
# The kernels of the Toom methods, for limbs of any width

The in-place operations of `ToomOps` on windows `[o, o + len)` of arrays of limbs, over
`WordArray` and `WordFolds`: each checks that its windows fit in `USize` indices, runs one or two
folds over the window written, and otherwise writes the value of its specification with
`LimbArray.writeNat`, which never happens.

* `addIntoK` and `subIntoK` add `S` to `D` and subtract it, a fold over the limbs of `S` (`addC`,
  or `subMulB` by one) and the carry or borrow through the rest of the window (`FFT.incrAt`,
  `FFT.decrAt`);
* `addMulIntoK` and `subMulIntoK` add and subtract `S v`, by `addMul1W` and `subMul1W` and the
  carry or borrow;
* `zeroIntoK` writes zeros;
* `evals3K`, `sub3LinK` and `sub3ChainK` read or write three windows in one pass
  (`WordFolds.fold3Then`, `WordFolds.fold3ChainThen`): the values of three pieces at `1`, `2` and
  `3`, three windows minus `S + vᵢ T`, and a chain of three windows each minus `v` times the old
  value of the next;
* `toom3StageK` is the second stage of Toom-3's interpolation in three passes, each writing one
  window while reading three (`WordFolds.fold3R4Then`): `c₃`, a sum, an exact division by `3` and
  a halving in one pass, then `c₂` and `c₁`.
-/

namespace MPN.WordArray

open Toom LimbArray

variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L] [F : WordFolds A L]

/-! ## Windows -/

/-- Whether the window `[o, o + len)` is in `d`, whose size fits in a `USize`. -/
@[inline, expose] public def winOK (d : A) (o len : Nat) : Bool :=
  decide (o + len ≤ LA.size d) && decide (LA.size d < 4294967295)

private theorem toNat_toUSize' {n : Nat} (h : n < 4294967295) : n.toUSize.toNat = n := by
  rw [Nat.toUSize_eq, USize.toNat_ofNat_of_lt' (by have := USize.size_eq; omega)]

omit R F in
/-- The window of a checked `winOK`, as a loop bound. -/
public theorem winOK_spec {d : A} {o len : Nat} (h : winOK d o len = true) :
    o + len ≤ LA.size d ∧ o.toUSize.toNat = o ∧ len.toUSize.toNat = len ∧
      LoopBound d o.toUSize len.toUSize := by
  simp only [winOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have e₁ := toNat_toUSize' (n := o) (by lia -filterFacts +splitMatch)
  have e₂ := toNat_toUSize' (n := len) (by lia -filterFacts +splitMatch)
  refine ⟨h.1, e₁, e₂, ?_, ?_⟩
  · rw [e₁, e₂]; exact h.1
  · rw [e₁, e₂]; have := USize.size_eq; omega

omit R F in
/-- A loop bound for the first `n` limbs of a window. -/
public theorem bound_le {d : A} {o len n : USize} (h : LoopBound d o len)
    (hn : n.toNat ≤ len.toNat) : LoopBound d o n := ⟨by have := h.1; lia -filterFacts +splitMatch, by have := h.2; lia -filterFacts +splitMatch⟩

omit R F in
/-- The fallback: the value of the specification, written. -/
private theorem fallback (d : A) (o len v : Nat) (h : o + len ≤ LA.size d)
    (hv : v < 2 ^ (LA.w * len)) :
    Writes (writeNat d o len v) d o len ∧ valAt (writeNat d o len v) o len = v :=
  ⟨writes_writeNat .., by rw [valAt_writeNat _ _ _ _ h]; exact Nat.mod_eq_of_lt hv⟩

/-! ## Adding -/

variable (A) in
/-- The step of `addIntoK`: the limb `z` plus limb `so + j` of `s`, with a carry. -/
@[inline, expose] public def addCStep (s : A) (so n : USize) (hs : LoopBound s so n) (j : USize)
    (h : j < n) (z c : L) : L × L :=
  R.addC z (R.uget s (so + j) (hs.uset_bound h)) c

/-- `D + S` in the window of `D`, for `S` of at most as many limbs: `addInto d o len s so sl`. -/
public def addIntoK (d : A) (o len : Nat) (s : A) (so sl : Nat) : A :=
  if h : winOK d o len = true ∧ winOK s so sl = true ∧ sl ≤ len then
    have hd := winOK_spec h.1
    have hs := winOK_spec h.2.1
    have hsl : sl.toUSize.toNat ≤ len.toUSize.toNat := by rw [hs.2.2.1, hd.2.2.1]; exact h.2.2
    F.foldThen sl.toUSize (addCStep A s so.toUSize sl.toUSize hs.2.2.2) d o.toUSize
      (bound_le hd.2.2.2 hsl) 0 R.zero fun arr ha c =>
        (FFT.incrAt arr o.toUSize len.toUSize (hd.2.2.2.of_size ha) sl.toUSize c).1
  else writeNat d o len (valAt d o len + valAt s so sl)

omit F in
/-- The fold of `addCStep`: the window of `D` plus `S`, below the carry. -/
private theorem addC_fold (s : A) (so n : USize) (hs : LoopBound s so n) (arr : A) (rs : USize)
    (hr : LoopBound arr rs n) :
    LA.size (foldUInPlace n (addCStep A s so n hs) arr rs hr 0 R.zero).1 = LA.size arr ∧
      (∀ i, (i < rs.toNat ∨ rs.toNat + n.toNat ≤ i) →
        LA.get (foldUInPlace n (addCStep A s so n hs) arr rs hr 0 R.zero).1 i = LA.get arr i) ∧
      valAt (foldUInPlace n (addCStep A s so n hs) arr rs hr 0 R.zero).1 rs.toNat n.toNat +
          2 ^ (LA.w * n.toNat) *
            LA.val (foldUInPlace n (addCStep A s so n hs) arr rs hr 0 R.zero).2 =
        valAt arr rs.toNat n.toNat + valAt s so.toNat n.toNat := by
  obtain ⟨i₁, -, i₂, i₃⟩ := foldUInPlace_spec1 n (addCStep A s so n hs) s so LA.val (fun _ => 0)
    1 0 0 1 1 (fun _ => True) (fun _ _ _ _ _ => trivial)
    (fun j h z c _ => by
      have := R.val_addC z (R.uget s (so + j) (hs.uset_bound h)) c
      rw [congrArg LA.val (show R.uget s (so + j) (hs.uset_bound h) =
        LA.get s (so.toNat + j.toNat) by rw [R.uget_eq, hs.toNat_add h])] at this
      simp only [addCStep]
      lia -filterFacts +splitMatch) arr rs hr 0 R.zero trivial
  simp only [USize.toNat_zero, Nat.add_zero, Nat.sub_zero, Nat.one_mul, Nat.zero_mul,
    Nat.mul_zero, Nat.add_zero, R.val_zero] at i₂ i₃
  exact ⟨i₁, i₂, by lia -filterFacts +splitMatch⟩

omit F in
/--
The carry pass of an addition: a first pass `p` over the low `sl` limbs of the window, whose value
and carry are those of the low part of `D + S`, then `incrAt` through the rest, give `D + S` when
it fits.
-/
private theorem carry_pass (d : A) (o len sl : Nat) (Sv : Nat) (p : A × L) (hsl : sl ≤ len)
    (oU lenU slU : USize) (e₁ : oU.toNat = o) (e₂ : lenU.toNat = len) (e₄ : slU.toNat = sl)
    (a₁ : LA.size p.1 = LA.size d)
    (a₂ : ∀ i, (i < o ∨ o + sl ≤ i) → LA.get p.1 i = LA.get d i)
    (a₃ : valAt p.1 o sl + 2 ^ (LA.w * sl) * LA.val p.2 = valAt d o sl + Sv)
    (hv : valAt d o len + Sv < 2 ^ (LA.w * len)) (hb : LoopBound p.1 oU lenU) :
    Writes (FFT.incrAt p.1 oU lenU hb slU p.2).1 d o len ∧
      valAt (FFT.incrAt p.1 oU lenU hb slU p.2).1 o len = valAt d o len + Sv := by
  obtain ⟨b₁, b₂, b₃⟩ := FFT.incrAt_spec p.1 oU lenU hb slU p.2
  generalize FFT.incrAt p.1 oU lenU hb slU p.2 = q at b₁ b₂ b₃ ⊢
  rw [e₁, e₂, e₄] at b₂ b₃
  refine ⟨⟨by rw [b₁, a₁], fun i hi => by rw [b₂ i (by lia -filterFacts +splitMatch), a₂ i (by lia -filterFacts +splitMatch)]⟩, ?_⟩
  -- The low `sl` limbs, and the rest with the carry.
  have hlow : valAt q.1 o sl = valAt p.1 o sl :=
    valAt_congr _ fun i _ hi => b₂ i (.inl (by lia -filterFacts +splitMatch))
  have hhigh : valAt p.1 (o + sl) (len - sl) = valAt d (o + sl) (len - sl) :=
    valAt_congr _ fun i h₁ _ => a₂ i (.inr (by lia -filterFacts +splitMatch))
  have hsplit : ∀ x : A,
      valAt x o len = valAt x o sl + 2 ^ (LA.w * sl) * valAt x (o + sl) (len - sl) := by
    intro x; rw [← valAt_add, Nat.add_sub_cancel' hsl]
  rw [hsplit q.1, hlow]
  rw [hsplit d] at hv ⊢
  rw [hhigh] at b₃
  have hpow : 2 ^ (LA.w * len) = 2 ^ (LA.w * sl) * 2 ^ (LA.w * (len - sl)) := by
    rw [← Nat.pow_add]; congr 1; rw [← Nat.mul_add, Nat.add_sub_cancel' hsl]
  rw [hpow] at hv
  -- The carry out is zero, since the sum fits.
  generalize valAt q.1 (o + sl) (len - sl) = Qh at b₃ ⊢
  generalize valAt d (o + sl) (len - sl) = Dh at b₃ hv ⊢
  generalize valAt p.1 o sl = Pl at a₃ ⊢
  generalize valAt d o sl = Dl at a₃ hv ⊢
  generalize LA.val q.2 = c₂ at b₃
  generalize LA.val p.2 = c₁ at a₃ b₃
  generalize 2 ^ (LA.w * sl) = P at *
  generalize 2 ^ (LA.w * (len - sl)) = H at *
  have hc₂ : c₂ = 0 := by
    rcases Nat.eq_zero_or_pos c₂ with e | e
    · exact e
    · exfalso
      have : P * H ≤ P * (H * c₂) := Nat.mul_le_mul_left P (Nat.le_mul_of_pos_right H e)
      have : P * (Qh + H * c₂) = P * (Dh + c₁) := by rw [b₃]
      grind
  subst hc₂
  grind

public theorem addIntoK_spec (d : A) (o len : Nat) (s : A) (so sl : Nat)
    (hw : o + len ≤ LA.size d) (hv : valAt d o len + valAt s so sl < 2 ^ (LA.w * len)) :
    Writes (addIntoK d o len s so sl) d o len ∧
      valAt (addIntoK d o len s so sl) o len = valAt d o len + valAt s so sl := by
  unfold addIntoK
  split
  · rename_i h
    obtain ⟨-, e₁, e₂, hd⟩ := winOK_spec h.1
    obtain ⟨-, e₃, e₄, hs⟩ := winOK_spec h.2.1
    have hsl := h.2.2
    rw [F.foldThen_eq, foldUInPlaceThen]
    obtain ⟨a₁, a₂, a₃⟩ := addC_fold s so.toUSize sl.toUSize hs d o.toUSize
      (bound_le hd (by rw [e₄, e₂]; exact hsl))
    simp only [e₁, e₃, e₄] at a₂ a₃
    exact carry_pass d o len sl _ _ hsl _ _ _ e₁ e₂ e₄ a₁ a₂ a₃ hv _
  · exact fallback _ _ _ _ hw hv

omit F in
/--
The borrow pass of a subtraction: a first pass `p` over the low `sl` limbs of the window, whose
value plus `S` is the low part of `D` and the borrow, then `decrAt` through the rest, give `D - S`
when `S ≤ D`.
-/
private theorem borrow_pass (d : A) (o len sl : Nat) (Sv : Nat) (p : A × L) (c : L)
    (hsl : sl ≤ len) (oU lenU slU : USize) (e₁ : oU.toNat = o) (e₂ : lenU.toNat = len)
    (e₄ : slU.toNat = sl) (a₁ : LA.size p.1 = LA.size d)
    (a₂ : ∀ i, (i < o ∨ o + sl ≤ i) → LA.get p.1 i = LA.get d i)
    (a₃ : valAt p.1 o sl + Sv = valAt d o sl + 2 ^ (LA.w * sl) * LA.val c)
    (hv : Sv ≤ valAt d o len) (hb : LoopBound p.1 oU lenU) :
    Writes (FFT.decrAt p.1 oU lenU hb slU c).1 d o len ∧
      valAt (FFT.decrAt p.1 oU lenU hb slU c).1 o len = valAt d o len - Sv := by
  obtain ⟨b₁, b₂, b₃⟩ := FFT.decrAt_spec p.1 oU lenU hb slU c
  generalize FFT.decrAt p.1 oU lenU hb slU c = q at b₁ b₂ b₃ ⊢
  rw [e₁, e₂, e₄] at b₂ b₃
  refine ⟨⟨by rw [b₁, a₁], fun i hi => by rw [b₂ i (by lia -filterFacts +splitMatch), a₂ i (by lia -filterFacts +splitMatch)]⟩, ?_⟩
  have hlow : valAt q.1 o sl = valAt p.1 o sl :=
    valAt_congr _ fun i _ hi => b₂ i (.inl (by lia -filterFacts +splitMatch))
  have hhigh : valAt p.1 (o + sl) (len - sl) = valAt d (o + sl) (len - sl) :=
    valAt_congr _ fun i h₁ _ => a₂ i (.inr (by lia -filterFacts +splitMatch))
  have hsplit : ∀ x : A,
      valAt x o len = valAt x o sl + 2 ^ (LA.w * sl) * valAt x (o + sl) (len - sl) := by
    intro x; rw [← valAt_add, Nat.add_sub_cancel' hsl]
  have hq := valAt_lt q.1 o len
  rw [hsplit q.1, hlow] at hq ⊢
  rw [hsplit d] at hv ⊢
  rw [hhigh] at b₃
  have hpow : 2 ^ (LA.w * len) = 2 ^ (LA.w * sl) * 2 ^ (LA.w * (len - sl)) := by
    rw [← Nat.pow_add]; congr 1; rw [← Nat.mul_add, Nat.add_sub_cancel' hsl]
  rw [hpow] at hq
  generalize valAt q.1 (o + sl) (len - sl) = Qh at b₃ hq ⊢
  generalize valAt d (o + sl) (len - sl) = Dh at b₃ hv ⊢
  generalize valAt p.1 o sl = Pl at a₃ hq ⊢
  generalize valAt d o sl = Dl at a₃ hv ⊢
  generalize LA.val q.2 = c₂ at b₃
  generalize LA.val c = c₁ at a₃ b₃
  generalize 2 ^ (LA.w * sl) = P at *
  generalize 2 ^ (LA.w * (len - sl)) = H at *
  -- The borrow out is zero, since `S ≤ D`.
  have e : Pl + P * Qh + Sv = Dl + P * Dh + P * H * c₂ := by
    have : P * (Qh + c₁) = P * (Dh + H * c₂) := by rw [b₃]
    grind
  have hc₂ : c₂ = 0 := by
    rcases Nat.eq_zero_or_pos c₂ with h | h
    · exact h
    · exfalso
      have : P * H ≤ P * H * c₂ := Nat.le_mul_of_pos_right _ h
      lia -filterFacts +splitMatch
  subst hc₂
  lia -filterFacts +splitMatch

/-! ## Subtracting -/

/-- `D - S` in the window of `D`, for `S` of at most as many limbs: `subInto d o len s so sl`. -/
public def subIntoK (d : A) (o len : Nat) (s : A) (so sl : Nat) : A :=
  if h : winOK d o len = true ∧ winOK s so sl = true ∧ sl ≤ len then
    have hd := winOK_spec h.1
    have hs := winOK_spec h.2.1
    have hsl : sl.toUSize.toNat ≤ len.toUSize.toNat := by rw [hs.2.2.1, hd.2.2.1]; exact h.2.2
    F.foldThen sl.toUSize (subMul1Step A s so.toUSize sl.toUSize hs.2.2.2 R.one) d o.toUSize
      (bound_le hd.2.2.2 hsl) 0 R.b0 fun arr ha c =>
        (FFT.decrAt arr o.toUSize len.toUSize (hd.2.2.2.of_size ha) sl.toUSize (R.unB c)).1
  else writeNat d o len (valAt d o len - valAt s so sl)

public theorem subIntoK_spec (d : A) (o len : Nat) (s : A) (so sl : Nat)
    (hw : o + len ≤ LA.size d) (hv : valAt s so sl ≤ valAt d o len) :
    Writes (subIntoK d o len s so sl) d o len ∧
      valAt (subIntoK d o len s so sl) o len = valAt d o len - valAt s so sl := by
  unfold subIntoK
  split
  · rename_i h
    obtain ⟨-, e₁, e₂, hd⟩ := winOK_spec h.1
    obtain ⟨-, e₃, e₄, hs⟩ := winOK_spec h.2.1
    have hsl := h.2.2
    rw [F.foldThen_eq, foldUInPlaceThen]
    obtain ⟨a₁, a₂, a₃⟩ := subMul1Fold_spec s so.toUSize sl.toUSize hs R.one d o.toUSize
      (bound_le hd (by rw [e₄, e₂]; exact hsl)) 0 R.b0
    simp only [USize.toNat_zero, Nat.add_zero, Nat.sub_zero, e₁, e₃, e₄, R.val_one, Nat.mul_one,
      R.val_unB_b0] at a₂ a₃
    exact borrow_pass d o len sl _ _ _ hsl _ _ _ e₁ e₂ e₄ a₁ a₂ a₃ hv _
  · exact fallback _ _ _ _ hw (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (valAt_lt ..))

/-! ## Adding and subtracting a multiple -/

/-- `D + S v` in the window of `D`, for a limb `v`: `addMulInto d o len s so sl v`. -/
public def addMulIntoK (d : A) (o len : Nat) (s : A) (so sl v : Nat) : A :=
  if h : winOK d o len = true ∧ winOK s so sl = true ∧ sl ≤ len ∧ v < 2 ^ LA.w ∧ v < 4294967295 then
    have hd := winOK_spec h.1
    have hs := winOK_spec h.2.1
    have hsl : sl.toUSize.toNat ≤ len.toUSize.toNat := by rw [hs.2.2.1, hd.2.2.1]; exact h.2.2.1
    F.foldThen sl.toUSize (addMul1Step A s so.toUSize sl.toUSize hs.2.2.2 (R.ofUSize v.toUSize)) d
      o.toUSize (bound_le hd.2.2.2 hsl) 0 R.zero fun arr ha c =>
        (FFT.incrAt arr o.toUSize len.toUSize (hd.2.2.2.of_size ha) sl.toUSize c).1
  else writeNat d o len (valAt d o len + valAt s so sl * v)

omit F in
/-- A limb `v`, as `ofUSize` of its `USize`. -/
private theorem val_ofUSize_lt {v : Nat} (h : v < 2 ^ LA.w) (h' : v < 4294967295) :
    LA.val (R.ofUSize v.toUSize) = v := by
  have hv : v < USize.size := by have := USize.size_eq; omega
  rw [R.val_ofUSize, Nat.toUSize_eq, USize.toNat_ofNat_of_lt' hv, Nat.mod_eq_of_lt h]

public theorem addMulIntoK_spec (d : A) (o len : Nat) (s : A) (so sl v : Nat)
    (hw : o + len ≤ LA.size d) (hvw : v < 2 ^ LA.w)
    (hv : valAt d o len + valAt s so sl * v < 2 ^ (LA.w * len)) :
    Writes (addMulIntoK d o len s so sl v) d o len ∧
      valAt (addMulIntoK d o len s so sl v) o len = valAt d o len + valAt s so sl * v := by
  unfold addMulIntoK
  split
  · rename_i h
    obtain ⟨-, e₁, e₂, hd⟩ := winOK_spec h.1
    obtain ⟨-, e₃, e₄, hs⟩ := winOK_spec h.2.1
    have hsl := h.2.2.1
    rw [F.foldThen_eq, foldUInPlaceThen]
    obtain ⟨a₁, a₂, a₃⟩ := addMul1Fold_spec s so.toUSize sl.toUSize hs (R.ofUSize v.toUSize) d
      o.toUSize (bound_le hd (by rw [e₄, e₂]; exact hsl)) 0 R.zero
    simp only [USize.toNat_zero, Nat.add_zero, Nat.sub_zero, e₁, e₃, e₄,
      val_ofUSize_lt hvw h.2.2.2.2,
      R.val_zero] at a₂ a₃
    exact carry_pass d o len sl _ _ hsl _ _ _ e₁ e₂ e₄ a₁ a₂ (by rw [a₃]) hv _
  · exact fallback _ _ _ _ hw hv

/-- `D + S x` in the window of `D`, for the limb `x` itself: `addMulIntoK` without the conversion. -/
public def addMulIntoL (d : A) (o len : Nat) (s : A) (so sl : Nat) (x : L) : A :=
  if h : winOK d o len = true ∧ winOK s so sl = true ∧ sl ≤ len then
    have hd := winOK_spec h.1
    have hs := winOK_spec h.2.1
    have hsl : sl.toUSize.toNat ≤ len.toUSize.toNat := by rw [hs.2.2.1, hd.2.2.1]; exact h.2.2
    F.foldThen sl.toUSize (addMul1Step A s so.toUSize sl.toUSize hs.2.2.2 x) d
      o.toUSize (bound_le hd.2.2.2 hsl) 0 R.zero fun arr ha c =>
        (FFT.incrAt arr o.toUSize len.toUSize (hd.2.2.2.of_size ha) sl.toUSize c).1
  else writeNat d o len (valAt d o len + valAt s so sl * LA.val x)

public theorem addMulIntoL_spec (d : A) (o len : Nat) (s : A) (so sl : Nat) (x : L)
    (hw : o + len ≤ LA.size d) (hv : valAt d o len + valAt s so sl * LA.val x < 2 ^ (LA.w * len)) :
    Writes (addMulIntoL d o len s so sl x) d o len ∧
      valAt (addMulIntoL d o len s so sl x) o len = valAt d o len + valAt s so sl * LA.val x := by
  unfold addMulIntoL
  split
  · rename_i h
    obtain ⟨-, e₁, e₂, hd⟩ := winOK_spec h.1
    obtain ⟨-, e₃, e₄, hs⟩ := winOK_spec h.2.1
    have hsl := h.2.2
    rw [F.foldThen_eq, foldUInPlaceThen]
    obtain ⟨a₁, a₂, a₃⟩ := addMul1Fold_spec s so.toUSize sl.toUSize hs x d
      o.toUSize (bound_le hd (by rw [e₄, e₂]; exact hsl)) 0 R.zero
    simp only [USize.toNat_zero, Nat.add_zero, Nat.sub_zero, e₁, e₃, e₄, R.val_zero] at a₂ a₃
    exact carry_pass d o len sl _ _ hsl _ _ _ e₁ e₂ e₄ a₁ a₂ (by rw [a₃]) hv _
  · exact fallback _ _ _ _ hw hv

/--
`D - S v` for a limb `v`, with `S` the window of `sl` limbs at `so` of the same array: one pass
of `fold2Then`, which reads `S` from the array it writes, then the borrow propagated.
-/
@[expose, specialize]
public def subMulWinK (d : A) (o len so sl v : Nat) : A :=
  if h : winOK d o len = true ∧ winOK d so sl = true ∧ sl ≤ len ∧ v < 2 ^ LA.w ∧
      v < 4294967295 then
    have hd := winOK_spec h.1
    have hs := winOK_spec h.2.1
    have hsl : sl.toUSize.toNat ≤ len.toUSize.toNat := by rw [hs.2.2.1, hd.2.2.1]; exact h.2.2.1
    F.fold2Then sl.toUSize (fun _ _ z y c => R.subMulB z y (R.ofUSize v.toUSize) c) d o.toUSize
      o.toUSize so.toUSize (bound_le hd.2.2.2 hsl) (bound_le hd.2.2.2 hsl)
      (by rw [hs.2.2.1] at hs; exact ⟨by have := hs.2.2.2.1; lia -filterFacts +splitMatch, hs.2.2.2.2⟩) 0 R.b0
      fun arr ha c =>
        (FFT.decrAt arr o.toUSize len.toUSize (hd.2.2.2.of_size ha) sl.toUSize (R.unB c)).1
  else writeNat d o len (valAt d o len - valAt d so sl * v)

/-- `D - S v` in the window of `D`, for a limb `v`: `subMulInto d o len s so sl v`. -/
public def subMulIntoK (d : A) (o len : Nat) (s : A) (so sl v : Nat) : A :=
  if h : winOK d o len = true ∧ winOK s so sl = true ∧ sl ≤ len ∧ v < 2 ^ LA.w ∧ v < 4294967295 then
    have hd := winOK_spec h.1
    have hs := winOK_spec h.2.1
    have hsl : sl.toUSize.toNat ≤ len.toUSize.toNat := by rw [hs.2.2.1, hd.2.2.1]; exact h.2.2.1
    F.foldThen sl.toUSize (subMul1Step A s so.toUSize sl.toUSize hs.2.2.2 (R.ofUSize v.toUSize)) d
      o.toUSize (bound_le hd.2.2.2 hsl) 0 R.b0 fun arr ha c =>
        (FFT.decrAt arr o.toUSize len.toUSize (hd.2.2.2.of_size ha) sl.toUSize (R.unB c)).1
  else writeNat d o len (valAt d o len - valAt s so sl * v)

public theorem subMulIntoK_spec (d : A) (o len : Nat) (s : A) (so sl v : Nat)
    (hw : o + len ≤ LA.size d) (hvw : v < 2 ^ LA.w) (hv : valAt s so sl * v ≤ valAt d o len) :
    Writes (subMulIntoK d o len s so sl v) d o len ∧
      valAt (subMulIntoK d o len s so sl v) o len = valAt d o len - valAt s so sl * v := by
  unfold subMulIntoK
  split
  · rename_i h
    obtain ⟨-, e₁, e₂, hd⟩ := winOK_spec h.1
    obtain ⟨-, e₃, e₄, hs⟩ := winOK_spec h.2.1
    have hsl := h.2.2.1
    rw [F.foldThen_eq, foldUInPlaceThen]
    obtain ⟨a₁, a₂, a₃⟩ := subMul1Fold_spec s so.toUSize sl.toUSize hs (R.ofUSize v.toUSize) d
      o.toUSize (bound_le hd (by rw [e₄, e₂]; exact hsl)) 0 R.b0
    simp only [USize.toNat_zero, Nat.add_zero, Nat.sub_zero, e₁, e₃, e₄,
      val_ofUSize_lt hvw h.2.2.2.2,
      R.val_unB_b0] at a₂ a₃
    exact borrow_pass d o len sl _ _ _ hsl _ _ _ e₁ e₂ e₄ a₁ a₂ a₃ hv _
  · exact fallback _ _ _ _ hw (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (valAt_lt ..))

public theorem subMulWinK_spec (d : A) (o len so sl v : Nat) (hw : o + len ≤ LA.size d)
    (_hsw : so + sl ≤ LA.size d) (hds : o + len ≤ so ∨ so + sl ≤ o) (hsl : sl ≤ len)
    (hvw : v < 2 ^ LA.w) (hv : valAt d so sl * v ≤ valAt d o len) :
    Writes (subMulWinK d o len so sl v) d o len ∧
      valAt (subMulWinK d o len so sl v) o len = valAt d o len - valAt d so sl * v := by
  unfold subMulWinK
  split
  · rename_i h
    obtain ⟨-, e₁, e₂, hd⟩ := winOK_spec h.1
    obtain ⟨-, e₃, e₄, hs⟩ := winOK_spec h.2.1
    rw [fold2Then_eq']
    obtain ⟨f₁, -, f₂, f₃⟩ := foldUInPlace2_spec sl.toUSize
      (fun _ _ z y c => R.subMulB z y (R.ofUSize v.toUSize) c) (fun _ => 0)
      (fun c => LA.val (R.unB c)) 0 (LA.val (R.ofUSize v.toUSize : L)) 1 0 (fun _ => True)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ z y c _ => by
        have := R.val_subMulB z y (R.ofUSize v.toUSize) c
        lia -filterFacts +splitMatch) d o.toUSize o.toUSize so.toUSize _ _ _ (by lia -filterFacts +splitMatch) (by rw [e₁, e₃, e₄]; lia -filterFacts +splitMatch) 0 R.b0
      trivial
    simp only [USize.toNat_zero, Nat.add_zero, Nat.sub_zero, e₁, e₃, e₄,
      val_ofUSize_lt hvw h.2.2.2.2, R.val_unB_b0, Nat.zero_mul, Nat.mul_zero, Nat.one_mul]
      at f₂ f₃
    exact borrow_pass d o len sl _ _ _ hsl _ _ _ e₁ e₂ e₄ f₁ f₂ (by rw [Nat.mul_comm] at f₃; lia -filterFacts +splitMatch)
      hv _
  · exact fallback _ _ _ _ hw (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (valAt_lt ..))

/-! ## Zeros -/

variable (A) in
/-- The step of `zeroIntoK`. -/
@[inline, expose] public def zeroStep (n : USize) (j : USize) (_ : j < n) (_z c : L) : L × L :=
  (R.zero, c)

/-- `0` in the window: `zeroInto d o len`. -/
public def zeroIntoK (d : A) (o len : Nat) : A :=
  if h : winOK d o len = true then
    have hd := winOK_spec h
    F.foldThen len.toUSize (zeroStep A len.toUSize) d o.toUSize hd.2.2.2 0 R.zero
      fun arr _ _ => arr
  else writeNat d o len 0

public theorem zeroIntoK_spec (d : A) (o len : Nat) (hw : o + len ≤ LA.size d) :
    Writes (zeroIntoK d o len) d o len ∧ valAt (zeroIntoK d o len) o len = 0 := by
  unfold zeroIntoK
  split
  · rename_i h
    obtain ⟨-, e₁, e₂, hd⟩ := winOK_spec h
    rw [F.foldThen_eq, foldUInPlaceThen]
    obtain ⟨i₁, -, i₂, i₃⟩ := foldUInPlace_spec1 len.toUSize (zeroStep A len.toUSize) d o.toUSize
      (fun _ => 0) (fun _ => 0) 1 0 0 0 0 (fun _ => True) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ => by simp [zeroStep, R.val_zero]) d o.toUSize hd 0 R.zero trivial
    simp only [USize.toNat_zero, Nat.add_zero, Nat.sub_zero, Nat.one_mul, Nat.zero_mul,
      Nat.mul_zero] at i₂ i₃
    rw [e₁, e₂] at i₂ i₃
    exact ⟨⟨i₁, i₂⟩, by lia -filterFacts +splitMatch⟩
  · exact fallback _ _ _ _ hw (Nat.two_pow_pos _)

/-! ## Shifts -/

variable (A) in
/-- The step of `shlTopK`: `z 2ˢ` plus the high bits of the limb below. -/
@[inline, expose] public def shlStep1 (n : USize) (b : L) (j : USize) (_ : j < n) (z c : L) :
    L × L :=
  (R.add (R.shl z b) c, R.shr z (R.sub (R.ofUSize R.wU) b))

omit F in
private theorem val_wm1 : LA.val (R.ofUSize (R.wU - 1) : L) = LA.w - 1 := by
  have hw := R.w_ge
  have hwU : LA.w < USize.size := by rw [← R.toNat_wU]; exact USize.toNat_lt_size _
  rw [R.val_ofUSize, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by
    rw [R.toNat_wU, USize.toNat_one]; lia -filterFacts +splitMatch)), R.toNat_wU, USize.toNat_one,
    Nat.mod_eq_of_lt (by have := Nat.lt_two_pow_self (n := LA.w); lia -filterFacts +splitMatch)]

/-- `D 2^(w - 1)`, wrapped: `shlTop d o len`. -/
public def shlTopK (d : A) (o len : Nat) : A :=
  if h : winOK d o len = true then
    have hd := winOK_spec h
    F.foldThen len.toUSize (shlStep1 A len.toUSize (R.ofUSize (R.wU - 1))) d o.toUSize hd.2.2.2 0
      R.zero fun arr _ _ => arr
  else writeNat d o len (valAt d o len * 2 ^ (LA.w - 1) % 2 ^ (LA.w * len))

public theorem shlTopK_spec (d : A) (o len : Nat) (hw : o + len ≤ LA.size d) :
    Writes (shlTopK d o len) d o len ∧
      valAt (shlTopK d o len) o len = valAt d o len * 2 ^ (LA.w - 1) % 2 ^ (LA.w * len) := by
  have hw2 := R.w_ge
  have hs := val_wm1 (R := R)
  unfold shlTopK
  split
  · rename_i h
    obtain ⟨-, e₁, e₂, hd⟩ := winOK_spec h
    rw [F.foldThen_eq, foldUInPlaceThen]
    obtain ⟨i₁, -, i₂, i₃⟩ := foldUInPlace_spec1 len.toUSize
      (shlStep1 A len.toUSize (R.ofUSize (R.wU - 1))) d o.toUSize LA.val (fun _ => 0) 1 0 0
      (2 ^ (LA.w - 1)) 0 (fun c => LA.val c < 2 ^ (LA.w - 1))
      (fun _ _ z c hc => by
        have := (shl_step z c (R.ofUSize (R.wU - 1)) (by rw [hs]; lia -filterFacts +splitMatch) (by rw [hs]; lia -filterFacts +splitMatch)
          (by rw [hs]; exact hc)).2
        rw [hs] at this; exact this)
      (fun _ _ z c hc => by
        have := (shl_step z c (R.ofUSize (R.wU - 1)) (by rw [hs]; lia -filterFacts +splitMatch) (by rw [hs]; lia -filterFacts +splitMatch)
          (by rw [hs]; exact hc)).1
        rw [hs] at this
        simp only [shlStep1]
        lia -filterFacts +splitMatch) d o.toUSize hd 0 R.zero (by rw [R.val_zero]; exact Nat.two_pow_pos _)
    simp only [USize.toNat_zero, Nat.add_zero, Nat.sub_zero, Nat.one_mul, Nat.zero_mul,
      Nat.mul_zero, R.val_zero, e₁, e₂] at i₂ i₃
    refine ⟨⟨i₁, i₂⟩, ?_⟩
    have hlt := valAt_lt (foldUInPlace len.toUSize (shlStep1 A len.toUSize (R.ofUSize (R.wU - 1)))
      d o.toUSize hd 0 R.zero).1 o len
    rw [Nat.mul_comm (valAt d o len), ← i₃, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · exact fallback _ _ _ _ hw (Nat.mod_lt _ (Nat.two_pow_pos _))

variable (A) in
/--
`D / 2ˢ` in place, from limb `o + j - 1` down: each limb is shifted right by `s` and takes the
low bits of the limb `u` above it, read at the step before, by `sw = w - s`.
-/
@[expose, specialize]
public def shrSelf (d : A) (o : USize) (b bw : L) (j : USize) (hd : LoopBound d o j) (u : L) : A :=
  if hj : j = 0 then d
  else
    have hm := pos_of_ne hj
    let z := R.uget d (o + (j - 1)) (hd.uset_bound (pred_lt' hm))
    shrSelf (R.uset d (o + (j - 1)) (R.add (R.shr z b) (R.shl u bw)) (hd.uset_bound (pred_lt' hm)))
      o b bw (j - 1) ((bound_pred hd hm).of_uset ..) z
termination_by j.toNat
decreasing_by
  have := toNat_pred' (pos_of_ne hj)
  have := USize.lt_iff_toNat_lt.1 (pos_of_ne hj)
  lia -filterFacts +splitMatch

omit F in
public theorem shrSelf_spec (d : A) (o : USize) (b : L) (hb₀ : 0 < LA.val b) (hb : LA.val b < LA.w)
    (j : USize) (hd : LoopBound d o j) (u : L) :
    LA.size (shrSelf A d o b (R.sub (R.ofUSize R.wU) b) j hd u) = LA.size d ∧
      (∀ i, (i < o.toNat ∨ o.toNat + j.toNat ≤ i) →
        LA.get (shrSelf A d o b (R.sub (R.ofUSize R.wU) b) j hd u) i = LA.get d i) ∧
      valAt (shrSelf A d o b (R.sub (R.ofUSize R.wU) b) j hd u) o.toNat j.toNat =
        (valAt d o.toNat j.toNat + 2 ^ (LA.w * j.toNat) * (LA.val u % 2 ^ LA.val b)) /
          2 ^ LA.val b := by
  induction d, j, hd, u using shrSelf.induct A (R := R) o b (R.sub (R.ofUSize R.wU) b) with
  | case1 d hd u =>
    rw [shrSelf, dite_eq_left rfl]
    refine ⟨rfl, fun _ _ => rfl, ?_⟩
    simp only [USize.toNat_zero, valAt_zero, Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
    exact (Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))).symm
  | case2 d j hd u hj hm z ih =>
    rw [shrSelf, dite_eq_right hj]
    obtain ⟨i₁, i₂, i₃⟩ := ih
    have hp := toNat_pred' hm
    have hj₀ := USize.lt_iff_toNat_lt.1 hm
    have hidx := hd.toNat_add (pred_lt' hm)
    rw [hp] at hidx i₂ i₃
    refine ⟨by rw [i₁, R.size_uset], fun i hi => ?_, ?_⟩
    · rw [i₂ i (by lia -filterFacts +splitMatch), R.get_uset, ite_eq_right (by rw [hidx]; lia -filterFacts +splitMatch)]
    · have hz : LA.val z = LA.val (LA.get d (o.toNat + (j.toNat - 1))) := by
        simp only [z]; rw [R.uget_eq, hidx]
      have htop := i₂ (o.toNat + (j.toNat - 1)) (.inr (Nat.le_refl _))
      rw [R.get_uset, ite_eq_left hidx] at htop
      have hlow : valAt (R.uset d (o + (j - 1))
          (R.add (R.shr z b) (R.shl u (R.sub (R.ofUSize R.wU) b)))
          (hd.uset_bound (pred_lt' hm))) o.toNat (j.toNat - 1) = valAt d o.toNat (j.toNat - 1) :=
        valAt_uset_of _ _ _ _ _ _ (.inr (by rw [hidx]; exact Nat.le_refl _))
      rw [hlow] at i₃
      have hs := shr_step z u b hb₀ hb
      rw [hz] at i₃ hs
      obtain ⟨k, hk⟩ : ∃ k, j.toNat = k + 1 := ⟨j.toNat - 1, by lia -filterFacts +splitMatch⟩
      rw [hk, Nat.add_sub_cancel] at i₃ htop hs
      rw [hk, valAt_add, valAt_add, valAt_one, valAt_one, htop, hs, i₃]
      -- `(V + Bᵏ z + Bᵏ⁺¹ u') / 2ᵇ`, with `z = 2ᵇ (z / 2ᵇ) + z mod 2ᵇ` and `B = 2ᵇ 2^(w - b)`.
      have hB : 2 ^ LA.w = 2 ^ LA.val b * 2 ^ (LA.w - LA.val b) := by
        rw [← Nat.pow_add]; congr 1; lia -filterFacts +splitMatch
      have hzd := Nat.div_add_mod (LA.val (LA.get d (o.toNat + k))) (2 ^ LA.val b)
      have hS : 0 < 2 ^ LA.val b := Nat.two_pow_pos _
      rw [Nat.mul_succ, Nat.pow_add, hB]
      generalize valAt d o.toNat k = V
      generalize LA.val (LA.get d (o.toNat + k)) = Z at hzd
      generalize LA.val u % 2 ^ LA.val b = U
      generalize 2 ^ (LA.w * k) = P
      generalize 2 ^ (LA.w - LA.val b) = Q
      generalize 2 ^ LA.val b = S at hzd hS
      rw [← hzd]
      have e : V + P * (S * (Z / S) + Z % S) + P * (S * Q) * U =
          (V + P * (Z % S)) + S * (P * (Z / S) + P * Q * U) := by grind
      rw [e, Nat.add_mul_div_left _ _ hS]
      grind

omit F in
/-- A shift `0 < s < w`, as `ofUSize` of its `USize`. -/
public theorem val_ofUSize_w {s : Nat} (h : s < LA.w) : LA.val (R.ofUSize s.toUSize : L) = s := by
  have hwU : LA.w < USize.size := by rw [← R.toNat_wU]; exact USize.toNat_lt_size _
  rw [R.val_ofUSize, Nat.toUSize_eq, USize.toNat_ofNat_of_lt' (by lia -filterFacts +splitMatch),
    Nat.mod_eq_of_lt (by have := Nat.lt_two_pow_self (n := LA.w); lia -filterFacts +splitMatch)]

/-- `D / 2ˢ` for `0 < s < w`, in place: `shr d o len s`. -/
public def shrK (d : A) (o len s : Nat) : A :=
  if h : winOK d o len = true ∧ 0 < s ∧ s < LA.w then
    have hd := winOK_spec h.1
    shrSelf A d o.toUSize (R.ofUSize s.toUSize) (R.sub (R.ofUSize R.wU) (R.ofUSize s.toUSize))
      len.toUSize hd.2.2.2 R.zero
  else writeNat d o len (valAt d o len / 2 ^ s)

omit F in
public theorem shrK_spec (d : A) (o len s : Nat) (hw : o + len ≤ LA.size d) (_hs₀ : 0 < s)
    (_hs : s < LA.w) :
    Writes (shrK d o len s) d o len ∧ valAt (shrK d o len s) o len = valAt d o len / 2 ^ s := by
  unfold shrK
  split
  · rename_i h
    obtain ⟨-, e₁, e₂, hd⟩ := winOK_spec h.1
    have hb := val_ofUSize_w (R := R) h.2.2
    obtain ⟨i₁, i₂, i₃⟩ := shrSelf_spec d o.toUSize (R.ofUSize s.toUSize) (by rw [hb]; exact h.2.1)
      (by rw [hb]; exact h.2.2) len.toUSize hd R.zero
    rw [e₁, e₂, hb, R.val_zero, Nat.zero_mod, Nat.mul_zero, Nat.add_zero] at i₃
    rw [e₁, e₂] at i₂
    exact ⟨⟨i₁, i₂⟩, i₃⟩
  · exact fallback _ _ _ _ hw (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (valAt_lt ..))

/-! ## Exact division -/

variable (A) in
/-- The inverse of an odd `q` modulo `2ʷ`, by six steps of Newton's iteration from `q`. -/
@[inline, expose] public def invW (q : L) : L :=
  let two := R.add R.one R.one
  let x := R.mul q (R.sub two (R.mul q q))
  let x := R.mul x (R.sub two (R.mul q x))
  let x := R.mul x (R.sub two (R.mul q x))
  let x := R.mul x (R.sub two (R.mul q x))
  let x := R.mul x (R.sub two (R.mul q x))
  R.mul x (R.sub two (R.mul q x))

variable (A) in
/--
The step of `divExactK`, like GMP's `mpn_divexact_1`: the quotient limb `t = (z - c) q⁻¹` and the
carry `⌊t q / β⌋` plus the borrow of `z - c`, with `q t + c = z + β c'`.
-/
@[inline, expose] public def divExactStep (q inv : L) (n : USize) (j : USize) (_ : j < n)
    (z c : L) : L × L :=
  let t := R.mul (R.sub z c) inv
  (t, R.add (R.mulh t q) (R.ofBool (R.ltB z c)))

omit F in
private theorem divExactStep_law (q inv : L) (hinv : LA.val (R.mul q inv) = 1) (n j : USize)
    (h : j < n) (z c : L) :
    LA.val q * LA.val (divExactStep A q inv n j h z c).1 + LA.val c =
      LA.val z + 2 ^ LA.w * LA.val (divExactStep A q inv n j h z c).2 := by
  have hB := four_le (R := R)
  have hq := LA.val_lt q; have hz := LA.val_lt z; have hc := LA.val_lt c
  have ht := LA.val_lt (R.mul (R.sub z c) inv)
  simp only [divExactStep]
  -- `t q ≡ z - c` modulo `β`.
  rw [R.val_mul] at hinv
  have hq₀ : 0 < LA.val q := by
    rcases Nat.eq_zero_or_pos (LA.val q) with e | e
    · rw [e, Nat.zero_mul, Nat.zero_mod] at hinv; exact absurd hinv (by decide)
    · exact e
  have hmod : LA.val (R.mul (R.sub z c) inv) * LA.val q % 2 ^ LA.w = LA.val (R.sub z c) := by
    rw [R.val_mul]
    have e : LA.val (R.sub z c) * LA.val inv % 2 ^ LA.w * LA.val q % 2 ^ LA.w =
        LA.val (R.sub z c) * (LA.val q * LA.val inv) % 2 ^ LA.w := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_comm (LA.val inv)]
    rw [e, Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (LA.val_lt _)]
  have hsub := sub_mod_eq (B := 2 ^ LA.w) hz hc
  rw [← R.val_sub] at hsub
  have hh : LA.val (R.mulh (R.mul (R.sub z c) inv) q) < LA.val q := by
    rw [R.val_mulh, Nat.div_lt_iff_lt_mul (by lia -filterFacts +splitMatch), Nat.mul_comm (LA.val q)]
    exact Nat.mul_lt_mul_of_pos_right ht hq₀
  have hb : LA.val (R.ofBool (R.ltB z c) : L) = if LA.val z < LA.val c then 1 else 0 := by
    rw [R.val_ofBool]
    by_cases e : LA.val z < LA.val c
    · rw [ite_eq_left e, ite_eq_left ((R.ltB_iff ..).2 e)]
    · rw [ite_eq_right e, ite_eq_right (fun e' => e ((R.ltB_iff ..).1 e'))]
  rw [R.val_add, hb, R.val_mulh]
  rw [R.val_mulh] at hh
  have hdm := Nat.div_add_mod (LA.val (R.mul (R.sub z c) inv) * LA.val q) (2 ^ LA.w)
  rw [hmod] at hdm
  generalize LA.val (R.mul (R.sub z c) inv) = T at *
  generalize LA.val (R.sub z c) = S at *
  generalize LA.val q = Q at *
  generalize 2 ^ LA.w = B at *
  have : (T * Q / B + if LA.val z < LA.val c then 1 else 0) < B := by split <;> lia -filterFacts +splitMatch
  rw [Nat.mod_eq_of_lt this]
  by_cases e : LA.val z < LA.val c
  · simp only [e, ↓reduceIte] at hsub this ⊢
    grind
  · simp only [e, ↓reduceIte] at hsub this ⊢
    grind

/-- `D / q` in place, exactly, for an odd limb `q` that divides `D`: `divExact d o len q`. -/
public def divExactK (d : A) (o len q : Nat) : A :=
  let qL : L := R.ofUSize q.toUSize
  let inv := invW A qL
  if h : winOK d o len = true ∧ q < 2 ^ LA.w ∧ q < 4294967295 ∧
      R.eqB (R.mul qL inv) R.one = true then
    have hd := winOK_spec h.1
    F.foldThen len.toUSize (divExactStep A qL inv len.toUSize) d o.toUSize hd.2.2.2 0 R.zero
      fun arr _ _ => arr
  else writeNat d o len (valAt d o len / q)

public theorem divExactK_spec (d : A) (o len q : Nat) (hw : o + len ≤ LA.size d) (hq : q % 2 = 1)
    (_hqw : q < 2 ^ LA.w) (hdq : valAt d o len % q = 0) :
    Writes (divExactK d o len q) d o len ∧
      valAt (divExactK d o len q) o len = valAt d o len / q := by
  unfold divExactK
  dsimp only
  split
  · rename_i h
    obtain ⟨-, e₁, e₂, hd⟩ := winOK_spec h.1
    have hqv := val_ofUSize_lt (R := R) h.2.1 h.2.2.1
    have hinv : LA.val (R.mul (R.ofUSize q.toUSize) (invW A (R.ofUSize q.toUSize))) = 1 := by
      have := (R.eqB_iff ..).1 h.2.2.2; rw [this, R.val_one]
    rw [F.foldThen_eq, foldUInPlaceThen]
    have hq₀ : 0 < q := by lia -filterFacts +splitMatch
    obtain ⟨i₁, i₀, i₂, i₃⟩ := foldUInPlace_spec1 len.toUSize
      (divExactStep A (R.ofUSize q.toUSize) (invW A (R.ofUSize q.toUSize)) len.toUSize) d o.toUSize
      (fun _ => 0) LA.val q 0 0 1 0 (fun c => LA.val c < q)
      (fun j h z c hc => by
        have hl := divExactStep_law _ _ hinv len.toUSize j h z c
        rw [hqv] at hl
        have ht := LA.val_lt (divExactStep A (R.ofUSize q.toUSize) (invW A (R.ofUSize q.toUSize))
          len.toUSize j h z c).1
        have h₁ := Nat.mul_le_mul_left q (Nat.succ_le_of_lt ht)
        generalize LA.val (divExactStep A (R.ofUSize q.toUSize) (invW A (R.ofUSize q.toUSize))
          len.toUSize j h z c).1 = T at hl ht h₁
        generalize LA.val (divExactStep A (R.ofUSize q.toUSize) (invW A (R.ofUSize q.toUSize))
          len.toUSize j h z c).2 = C at hl ⊢
        generalize 2 ^ LA.w = B at *
        refine Nat.lt_of_not_le fun hge => ?_
        have h₃ := Nat.mul_le_mul_left B hge
        rw [Nat.mul_succ] at h₁
        grind)
      (fun j h z c _ => by
        have := divExactStep_law _ _ hinv len.toUSize j h z c
        rw [hqv] at this
        lia -filterFacts +splitMatch) d o.toUSize hd 0 R.zero (by rw [R.val_zero]; exact hq₀)
    simp only [USize.toNat_zero, Nat.add_zero, Nat.sub_zero, Nat.one_mul, Nat.zero_mul,
      Nat.mul_zero, R.val_zero, e₁, e₂] at i₀ i₂ i₃
    refine ⟨⟨i₁, i₂⟩, ?_⟩
    -- The carry out is a multiple of `q` below it, so zero.
    generalize valAt (foldUInPlace len.toUSize _ d o.toUSize hd 0 R.zero).1 o len = Q at i₃ ⊢
    generalize LA.val (foldUInPlace len.toUSize _ d o.toUSize hd 0 R.zero).2 = c at i₀ i₃
    have hcop : Nat.Coprime q (2 ^ (LA.w * len)) := by
      apply Nat.Coprime.pow_right
      show Nat.gcd q 2 = 1
      rw [Nat.gcd_comm, Nat.gcd_rec, hq]; rfl
    have hdvd : q ∣ 2 ^ (LA.w * len) * c := by
      have h₁ : q ∣ q * Q := Nat.dvd_mul_right q Q
      rw [i₃] at h₁
      exact (Nat.dvd_add_right (Nat.dvd_of_mod_eq_zero hdq)).1 h₁
    have hc : c = 0 := by
      rcases Nat.eq_zero_or_pos c with e | e
      · exact e
      · exact absurd (Nat.le_of_dvd e (hcop.dvd_of_dvd_mul_left hdvd)) (by lia -filterFacts +splitMatch)
    subst hc
    rw [Nat.mul_zero, Nat.add_zero] at i₃
    rw [← i₃, Nat.mul_div_cancel_left _ hq₀]
  · exact fallback _ _ _ _ hw (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (valAt_lt ..))

/-! ## Sums -/

/-- `x + y` in the `xl + 1` zeros of `z`, for `yl ≤ xl`: `sum x xo xl y yo yl` with `z` of zeros. -/
public def sumK (z x : A) (xo xl : Nat) (y : A) (yo yl : Nat) : A :=
  if h : winOK z 0 (xl + 1) = true ∧ winOK x xo xl = true then
    have hz := winOK_spec h.1
    have hx := winOK_spec h.2
    addIntoK (copyW z 0 x xo.toUSize xl.toUSize
      ⟨by have := hz.1; rw [USize.toNat_zero, hx.2.2.1]; lia -filterFacts +splitMatch,
        by have := hz.2.2.2.2; rw [hz.2.2.1] at this; rw [USize.toNat_zero, hx.2.2.1]; lia -filterFacts +splitMatch⟩
      hx.2.2.2) 0 (xl + 1) y yo yl
  else writeNat z 0 (xl + 1) (valAt x xo xl + valAt y yo yl)

public theorem sumK_spec (z x : A) (xo xl : Nat) (y : A) (yo yl : Nat) (hyl : yl ≤ xl)
    (hzs : LA.size z = xl + 1) (hz0 : ∀ i, LA.val (LA.get z i) = 0) :
    LA.size (sumK z x xo xl y yo yl) = xl + 1 ∧
      valAt (sumK z x xo xl y yo yl) 0 (xl + 1) = valAt x xo xl + valAt y yo yl := by
  have hX := valAt_lt x xo xl
  have hY := valAt_lt y yo yl
  have hfit : valAt x xo xl + valAt y yo yl < 2 ^ (LA.w * (xl + 1)) := by
    have : 2 ^ (LA.w * yl) ≤ 2 ^ (LA.w * xl) := Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ hyl)
    have : 2 * 2 ^ (LA.w * xl) ≤ 2 ^ (LA.w * (xl + 1)) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by have := four_le (R := R); lia -filterFacts +splitMatch)
    lia -filterFacts +splitMatch
  unfold sumK
  split
  · rename_i h
    dsimp only
    obtain ⟨-, -, e₂, -⟩ := winOK_spec h.2
    obtain ⟨c₁, c₂, c₃⟩ := copyW_spec z 0 x xo.toUSize xl.toUSize _ (winOK_spec h.2).2.2.2
    generalize copyW z 0 x xo.toUSize xl.toUSize _ _ = c at c₁ c₂ c₃ ⊢
    rw [USize.toNat_zero, e₂, (winOK_spec h.2).2.1] at c₃
    simp only [USize.toNat_zero, Nat.zero_add, e₂] at c₂
    have hcv : valAt c 0 (xl + 1) = valAt x xo xl := by
      rw [valAt_add, c₃, valAt_one, Nat.zero_add, c₂ xl (.inr (Nat.le_refl _)), hz0, Nat.mul_zero,
        Nat.add_zero]
    obtain ⟨w₁, w₂⟩ := addIntoK_spec c 0 (xl + 1) y yo yl (by rw [c₁, hzs]; lia -filterFacts +splitMatch)
      (by rw [hcv]; exact hfit)
    refine ⟨by rw [w₁.1, c₁, hzs], by rw [w₂, hcv]⟩
  · exact ⟨by rw [size_writeNat, hzs], by rw [valAt_writeNat _ _ _ _ (by rw [hzs]; lia -filterFacts +splitMatch),
      Nat.mod_eq_of_lt hfit]⟩

end MPN.WordArray

namespace MPN.Toom

open LimbArray WordArray

variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L] [F : WordFolds A L]

/--
The operations of `ToomOps` that depend on the limbs beyond their word operations: Karatsuba's
middle term and the products below the thresholds, which the branches compute by their own
methods, and the width, at least 32 bits. The rest of `ToomOps` are the kernels of this file.
-/
public class ToomBase (A : Type) (L : outParam Type) [LimbArray A L] where
  /-- The limbs have at least 32 bits, for the multipliers of the interpolations, up to `9¹⁰`. -/
  w_ge : 32 ≤ LimbArray.w A
  /-- Karatsuba's middle term into `d`, from the products in `t`: `mid d o k n t`. -/
  mid : A → Nat → Nat → Nat → A → A
  mid_spec : ∀ (d : A) (o k n : Nat) (t : A), o + n ≤ LimbArray.size d →
    Writes (mid d o k n t) d o n ∧
      ∀ Z₁, valAt t 0 (k + k + 2) = valAt d o (k + k) + Z₁ + valAt d (o + (k + k)) (n - (k + k)) →
        valAt d o (k + k) + 2 ^ (LimbArray.w A * k) * Z₁ +
            2 ^ (LimbArray.w A * (k + k)) * valAt d (o + (k + k)) (n - (k + k)) <
          2 ^ (LimbArray.w A * n) →
        valAt (mid d o k n t) o n = valAt d o (k + k) + 2 ^ (LimbArray.w A * k) * Z₁ +
          2 ^ (LimbArray.w A * (k + k)) * valAt d (o + (k + k)) (n - (k + k))
  /-- `x y` into the `xl + yl` limbs of `d` from `o` on: `mulBase d o x xo xl y yo yl`. -/
  mulBase : A → Nat → A → Nat → Nat → A → Nat → Nat → A
  mulBase_spec : ∀ (d : A) (o : Nat) (x : A) (xo xl : Nat) (y : A) (yo yl : Nat),
    o + (xl + yl) ≤ LimbArray.size d →
    Writes (mulBase d o x xo xl y yo yl) d o (xl + yl) ∧
      valAt (mulBase d o x xo xl y yo yl) o (xl + yl) = valAt x xo xl * valAt y yo yl
  /-- `x²` into the `2 xl` limbs of `d` from `o` on: `sqrBase d o x xo xl`. -/
  sqrBase : A → Nat → A → Nat → Nat → A
  sqrBase_spec : ∀ (d : A) (o : Nat) (x : A) (xo xl : Nat), o + (xl + xl) ≤ LimbArray.size d →
    Writes (sqrBase d o x xo xl) d o (xl + xl) ∧
      valAt (sqrBase d o x xo xl) o (xl + xl) = valAt x xo xl * valAt x xo xl

/-! ## Three windows at once -/

/--
One limb of `Dᵢ - (S + T v)`: `z - (x + y v) - c` modulo `2ʷ` and the borrow out, at most `v + 1`,
where `y` is `0` past the `tl` limbs of `T`.
-/
@[inline, expose] public def lin3Step (s : A) (so to tl n : USize) (hs : LoopBound s so n)
    (ht : LoopBound s to tl) (v : L) (j : USize) (h : j < n) (z c : L) : L × L :=
  let x := R.uget s (so + j) (hs.uset_bound h)
  let y := if h' : j < tl then R.uget s (to + j) (ht.uset_bound h') else R.zero
  let p := R.mulAdd2 y v x c
  let q := R.subC z p.1 R.zero
  (q.1, R.add p.2 q.2)

/-- `FFT.decrAt` from limb `j` of a window given by its `Nat` bounds. -/
@[inline, expose] public def decrWin (d : A) (o len j : Nat) (c : L) : A :=
  if h : winOK d o len = true then
    (FFT.decrAt d o.toUSize len.toUSize (winOK_spec h).2.2.2 j.toUSize c).1
  else d

/-- `Dᵢ - (S + T vᵢ)` in three windows of `d` in one pass, and the three borrows above `S`. -/
public def sub3LinK (d : A) (o₁ o₂ o₃ len : Nat) (s : A) (so sl to tl v₁ v₂ v₃ : Nat) : A :=
  if h : winOK d o₁ len = true ∧ winOK d o₂ len = true ∧ winOK d o₃ len = true ∧
      winOK s so sl = true ∧ winOK s to tl = true ∧ sl ≤ len ∧ tl ≤ sl ∧ v₁ + 1 < 2 ^ LA.w ∧
      v₁ < 4294967295 ∧ v₂ + 1 < 2 ^ LA.w ∧ v₂ < 4294967295 ∧ v₃ + 1 < 2 ^ LA.w ∧
      v₃ < 4294967295 then
    have h₁ := winOK_spec h.1
    have h₂ := winOK_spec h.2.1
    have h₃ := winOK_spec h.2.2.1
    have hs := winOK_spec h.2.2.2.1
    have ht := winOK_spec h.2.2.2.2.1
    have hsl : sl.toUSize.toNat ≤ len.toUSize.toNat := by
      rw [hs.2.2.1, h₁.2.2.1]; exact h.2.2.2.2.2.1
    F.fold3Then sl.toUSize
      (lin3Step s so.toUSize to.toUSize tl.toUSize sl.toUSize hs.2.2.2 ht.2.2.2
        (R.ofUSize v₁.toUSize))
      (lin3Step s so.toUSize to.toUSize tl.toUSize sl.toUSize hs.2.2.2 ht.2.2.2
        (R.ofUSize v₂.toUSize))
      (lin3Step s so.toUSize to.toUSize tl.toUSize sl.toUSize hs.2.2.2 ht.2.2.2
        (R.ofUSize v₃.toUSize))
      d o₁.toUSize o₂.toUSize o₃.toUSize (bound_le h₁.2.2.2 hsl)
      (bound_le h₂.2.2.2 (by rw [h₂.2.2.1, ← h₁.2.2.1]; exact hsl))
      (bound_le h₃.2.2.2 (by rw [h₃.2.2.1, ← h₁.2.2.1]; exact hsl)) 0 R.zero R.zero R.zero
      fun arr _ c₁ c₂ c₃ =>
        decrWin (decrWin (decrWin arr o₁ len sl c₁) o₂ len sl c₂) o₃ len sl c₃
  else
    let S := valAt s so sl
    let T := valAt s to tl
    let d := writeNat d o₁ len (valAt d o₁ len - (S + T * v₁))
    let d := writeNat d o₂ len (valAt d o₂ len - (S + T * v₂))
    writeNat d o₃ len (valAt d o₃ len - (S + T * v₃))

omit F in
/-- The law of `lin3Step`, with its borrow at most `v + 1`. -/
private theorem lin3Step_law (s : A) (so to tl n : USize) (hs : LoopBound s so n)
    (ht : LoopBound s to tl) (v : Nat) (hv : v + 1 < 2 ^ LA.w) (hv' : v < 4294967295) (j : USize)
    (h : j < n) (z c : L) (hc : LA.val c ≤ v + 1) :
    LA.val (lin3Step s so to tl n hs ht (R.ofUSize v.toUSize) j h z c).2 ≤ v + 1 ∧
      LA.val (lin3Step s so to tl n hs ht (R.ofUSize v.toUSize) j h z c).1 +
          (LA.val (LA.get s (so.toNat + j.toNat)) + v *
            (if j.toNat < tl.toNat then LA.val (LA.get s (to.toNat + j.toNat)) else 0)) +
          LA.val c =
        LA.val z + 2 ^ LA.w * LA.val (lin3Step s so to tl n hs ht (R.ofUSize v.toUSize) j h z c).2 := by
  have ev := val_ofUSize_lt (R := R) (v := v) (by lia -filterFacts +splitMatch) hv'
  have hx : R.uget s (so + j) (hs.uset_bound h) = LA.get s (so.toNat + j.toNat) := by
    rw [R.uget_eq, hs.toNat_add h]
  have hy : LA.val (if h' : j < tl then R.uget s (to + j) (ht.uset_bound h') else R.zero) =
      if j.toNat < tl.toNat then LA.val (LA.get s (to.toNat + j.toNat)) else 0 := by
    by_cases h' : j < tl
    · have e := USize.lt_iff_toNat_lt.1 h'
      simp only [h', e, ↓reduceDIte, ↓reduceIte, R.uget_eq, ht.toNat_add h']
    · have e : ¬ j.toNat < tl.toNat := fun e => h' (USize.lt_iff_toNat_lt.2 e)
      simp only [h', e, ↓reduceDIte, ↓reduceIte, R.val_zero]
  simp only [lin3Step]
  rw [← hy, ← hx]
  generalize (if h' : j < tl then R.uget s (to + j) (ht.uset_bound h') else R.zero) = y
  generalize R.uget s (so + j) (hs.uset_bound h) = x
  have m := R.val_mulAdd2 y (R.ofUSize v.toUSize) x c
  generalize R.mulAdd2 y (R.ofUSize v.toUSize) x c = p at m ⊢
  have sc := R.val_subC z p.1 R.zero
  generalize R.subC z p.1 R.zero = q at sc ⊢
  rw [R.val_add]
  rw [R.val_zero, ev] at *
  have hW := R.four_le
  have lx := LA.val_lt x
  have ly := LA.val_lt y
  have lz := LA.val_lt z
  have lp := LA.val_lt p.1
  have lq := LA.val_lt q.1
  generalize 2 ^ LA.w = W at *
  generalize LA.val p.1 = lo at *
  generalize LA.val p.2 = hi at *
  generalize LA.val q.1 = o at *
  generalize LA.val q.2 = bit at *
  have hyv : LA.val y * v + v ≤ W * v := by
    have := Nat.mul_le_mul_right v (show LA.val y + 1 ≤ W by lia -filterFacts +splitMatch)
    rw [Nat.add_mul, Nat.one_mul] at this
    exact this
  have hhi : hi ≤ v + 1 :=
    Nat.le_of_mul_le_mul_left (show W * hi ≤ W * (v + 1) by rw [Nat.mul_succ]; lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch)
  have hbit : bit < 2 := Nat.lt_of_mul_lt_mul_left (show W * bit < W * 2 by lia -filterFacts +splitMatch)
  have hsum : hi + bit ≤ v + 1 := by
    rcases Nat.lt_or_ge hi (v + 1) with e | e
    · lia -filterFacts +splitMatch
    · have e' : hi = v + 1 := by lia -filterFacts +splitMatch
      subst e'
      have : lo = 0 := by rw [Nat.mul_succ] at m; lia -filterFacts +splitMatch
      subst this
      have : bit < 1 := Nat.lt_of_mul_lt_mul_left (show W * bit < W * 1 by lia -filterFacts +splitMatch)
      lia -filterFacts +splitMatch
  rw [Nat.mod_eq_of_lt (by lia -filterFacts +splitMatch : hi + bit < W)]
  refine ⟨hsum, ?_⟩
  rw [Nat.mul_add, Nat.mul_comm v]
  lia -filterFacts +splitMatch

omit F in
/--
The borrow pass of a window, after a first pass over its low `sl` limbs whose value plus `S` is
the low part of `D` and the borrow `c`, and whose high limbs are those of `D`.
-/
private theorem borrow_win (X D : A) (o len sl Sv : Nat) (c : L) (hsl : sl ≤ len)
    (hw : winOK X o len = true)
    (a₃ : valAt X o sl + Sv = valAt D o sl + 2 ^ (LA.w * sl) * LA.val c)
    (hhigh : valAt X (o + sl) (len - sl) = valAt D (o + sl) (len - sl))
    (hv : Sv ≤ valAt D o len) :
    LA.size (decrWin X o len sl c) = LA.size X ∧
      (∀ i, (i < o ∨ o + len ≤ i) → LA.get (decrWin X o len sl c) i = LA.get X i) ∧
      valAt (decrWin X o len sl c) o len = valAt D o len - Sv := by
  obtain ⟨-, e₁, e₂, hb⟩ := winOK_spec hw
  have e₄ : sl.toUSize.toNat = sl := by
    rw [← e₂] at hsl; simp only [winOK, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact toNat_toUSize' (by lia -filterFacts +splitMatch)
  unfold decrWin
  simp only [hw, ↓reduceDIte]
  obtain ⟨b₁, b₂, b₃⟩ := FFT.decrAt_spec X o.toUSize len.toUSize (winOK_spec hw).2.2.2 sl.toUSize c
  generalize FFT.decrAt X o.toUSize len.toUSize (winOK_spec hw).2.2.2 sl.toUSize c = q at b₁ b₂ b₃ ⊢
  rw [e₁, e₂, e₄] at b₂ b₃
  refine ⟨b₁, fun i hi => b₂ i (by lia -filterFacts +splitMatch), ?_⟩
  have hlow : valAt q.1 o sl = valAt X o sl :=
    valAt_congr _ fun i _ hi => b₂ i (.inl (by lia -filterFacts +splitMatch))
  have hsplit : ∀ x : A,
      valAt x o len = valAt x o sl + 2 ^ (LA.w * sl) * valAt x (o + sl) (len - sl) := by
    intro x; rw [← valAt_add, Nat.add_sub_cancel' hsl]
  have hq := valAt_lt q.1 o len
  rw [hsplit q.1, hlow] at hq ⊢
  rw [hsplit D] at hv ⊢
  rw [hhigh] at b₃
  have hpow : 2 ^ (LA.w * len) = 2 ^ (LA.w * sl) * 2 ^ (LA.w * (len - sl)) := by
    rw [← Nat.pow_add]; congr 1; rw [← Nat.mul_add, Nat.add_sub_cancel' hsl]
  rw [hpow] at hq
  generalize valAt q.1 (o + sl) (len - sl) = Qh at b₃ hq ⊢
  generalize valAt D (o + sl) (len - sl) = Dh at b₃ hv ⊢
  generalize valAt X o sl = Pl at a₃ hq ⊢
  generalize valAt D o sl = Dl at a₃ hv ⊢
  generalize LA.val q.2 = c₂ at b₃
  generalize LA.val c = c₁ at a₃ b₃
  generalize 2 ^ (LA.w * sl) = P at *
  generalize 2 ^ (LA.w * (len - sl)) = H at *
  have e : Pl + P * Qh + Sv = Dl + P * Dh + P * H * c₂ := by
    have : P * (Qh + c₁) = P * (Dh + H * c₂) := by rw [b₃]
    grind
  have hc₂ : c₂ = 0 := by
    rcases Nat.eq_zero_or_pos c₂ with h | h
    · exact h
    · exfalso
      have : P * H ≤ P * H * c₂ := Nat.le_mul_of_pos_right _ h
      lia -filterFacts +splitMatch
  subst hc₂
  lia -filterFacts +splitMatch

/--
One limb of `D - y v`: `z - y v - c` modulo `2ʷ` and the borrow out, at most `v + 1`, for a
chain of windows each minus a multiple of the next.
-/
@[inline, expose] public def chainStep (v : L) (n : USize) (j : USize) (_ : j < n) (z y c : L) :
    L × L :=
  let p := WordArray.mulAdd2 (A := A) y v (WordArray.zero A) c
  let q := WordArray.subC (A := A) z p.1 (WordArray.zero A)
  (q.1, WordArray.add (A := A) p.2 q.2)

/-- `Dᵢ - v Dᵢ₊₁` in three windows of a chain of four in one pass, from the old values. -/
public def sub3ChainK (d : A) (o₁ o₂ o₃ o₄ len v : Nat) : A :=
  if h : winOK d o₁ len = true ∧ winOK d o₂ len = true ∧ winOK d o₃ len = true ∧
      winOK d o₄ len = true ∧ v + 1 < 2 ^ LA.w ∧ v < 4294967295 then
    have h₁ := winOK_spec h.1
    have h₂ := winOK_spec h.2.1
    have h₃ := winOK_spec h.2.2.1
    have h₄ := winOK_spec h.2.2.2.1
    F.fold3ChainThen len.toUSize (chainStep (A := A) (R.ofUSize v.toUSize) len.toUSize)
      (chainStep (A := A) (R.ofUSize v.toUSize) len.toUSize) (chainStep (A := A) (R.ofUSize v.toUSize) len.toUSize)
      d o₁.toUSize o₂.toUSize o₃.toUSize o₄.toUSize h₁.2.2.2 h₂.2.2.2 h₃.2.2.2 h₄.2.2.2 0
      R.zero R.zero R.zero fun arr _ _ _ _ => arr
  else
    let V₁ := valAt d o₁ len
    let V₂ := valAt d o₂ len
    let V₃ := valAt d o₃ len
    let V₄ := valAt d o₄ len
    let d := writeNat d o₁ len (V₁ - v * V₂)
    let d := writeNat d o₂ len (V₂ - v * V₃)
    writeNat d o₃ len (V₃ - v * V₄)

omit F in
/-- The law of `chainStep`, with its borrow at most `v + 1`. -/
private theorem chainStep_law (v : Nat) (hv : v + 1 < 2 ^ LA.w) (hv' : v < 4294967295)
    (n j : USize) (h : j < n) (z y c : L) (hc : LA.val c ≤ v + 1) :
    LA.val (chainStep (A := A) (R.ofUSize v.toUSize) n j h z y c).2 ≤ v + 1 ∧
      LA.val (chainStep (A := A) (R.ofUSize v.toUSize) n j h z y c).1 + v * LA.val y + LA.val c =
        LA.val z + 2 ^ LA.w * LA.val (chainStep (A := A) (R.ofUSize v.toUSize) n j h z y c).2 := by
  have ev := val_ofUSize_lt (R := R) (v := v) (by lia -filterFacts +splitMatch) hv'
  simp only [chainStep]
  have m := R.val_mulAdd2 y (R.ofUSize v.toUSize) R.zero c
  generalize R.mulAdd2 y (R.ofUSize v.toUSize) R.zero c = p at m ⊢
  have sc := R.val_subC z p.1 R.zero
  generalize R.subC z p.1 R.zero = q at sc ⊢
  rw [R.val_add]
  rw [R.val_zero, ev] at *
  have hW := R.four_le
  have ly := LA.val_lt y
  have lz := LA.val_lt z
  have lp := LA.val_lt p.1
  have lq := LA.val_lt q.1
  generalize 2 ^ LA.w = W at *
  generalize LA.val p.1 = lo at *
  generalize LA.val p.2 = hi at *
  generalize LA.val q.1 = o at *
  generalize LA.val q.2 = bit at *
  have hyv : LA.val y * v + v ≤ W * v := by
    have := Nat.mul_le_mul_right v (show LA.val y + 1 ≤ W by lia -filterFacts +splitMatch)
    rw [Nat.add_mul, Nat.one_mul] at this
    exact this
  have hhi : hi ≤ v + 1 :=
    Nat.le_of_mul_le_mul_left (show W * hi ≤ W * (v + 1) by rw [Nat.mul_succ]; lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch)
  have hbit : bit < 2 := Nat.lt_of_mul_lt_mul_left (show W * bit < W * 2 by lia -filterFacts +splitMatch)
  have hsum : hi + bit ≤ v + 1 := by
    rcases Nat.lt_or_ge hi (v + 1) with e | e
    · lia -filterFacts +splitMatch
    · have e' : hi = v + 1 := by lia -filterFacts +splitMatch
      subst e'
      have : lo = 0 := by rw [Nat.mul_succ] at m; lia -filterFacts +splitMatch
      subst this
      have : bit < 1 := Nat.lt_of_mul_lt_mul_left (show W * bit < W * 1 by lia -filterFacts +splitMatch)
      lia -filterFacts +splitMatch
  rw [Nat.mod_eq_of_lt (by lia -filterFacts +splitMatch : hi + bit < W)]
  refine ⟨hsum, ?_⟩
  rw [Nat.mul_comm v]
  lia -filterFacts +splitMatch

/-- A window whose value plus `M` is `V` plus a multiple of `2^(w len)`, with `M ≤ V`, is `V - M`. -/
private theorem no_borrow {X M V P Q : Nat} (h : X + M + 0 = V + P * Q) (hX : X < P)
    (hM : M ≤ V) : X = V - M := by
  rcases Nat.eq_zero_or_pos Q with h0 | hpos
  · subst h0; lia -filterFacts +splitMatch
  · have := Nat.le_mul_of_pos_right P hpos; lia -filterFacts +splitMatch

public theorem sub3ChainK_spec (d : A) (o₁ o₂ o₃ o₄ len v : Nat)
    (h₁ : o₁ + len ≤ LA.size d) (h₂ : o₂ + len ≤ LA.size d) (h₃ : o₃ + len ≤ LA.size d)
    (_h₄ : o₄ + len ≤ LA.size d)
    (d₁₂ : o₁ + len ≤ o₂ ∨ o₂ + len ≤ o₁) (d₁₃ : o₁ + len ≤ o₃ ∨ o₃ + len ≤ o₁)
    (d₁₄ : o₁ + len ≤ o₄ ∨ o₄ + len ≤ o₁) (d₂₃ : o₂ + len ≤ o₃ ∨ o₃ + len ≤ o₂)
    (d₂₄ : o₂ + len ≤ o₄ ∨ o₄ + len ≤ o₂) (d₃₄ : o₃ + len ≤ o₄ ∨ o₄ + len ≤ o₃)
    (hb₁ : v * valAt d o₂ len ≤ valAt d o₁ len) (hb₂ : v * valAt d o₃ len ≤ valAt d o₂ len)
    (hb₃ : v * valAt d o₄ len ≤ valAt d o₃ len) :
    LA.size (sub3ChainK d o₁ o₂ o₃ o₄ len v) = LA.size d ∧
      (∀ i, (i < o₁ ∨ o₁ + len ≤ i) → (i < o₂ ∨ o₂ + len ≤ i) → (i < o₃ ∨ o₃ + len ≤ i) →
        LA.get (sub3ChainK d o₁ o₂ o₃ o₄ len v) i = LA.get d i) ∧
      valAt (sub3ChainK d o₁ o₂ o₃ o₄ len v) o₁ len = valAt d o₁ len - v * valAt d o₂ len ∧
      valAt (sub3ChainK d o₁ o₂ o₃ o₄ len v) o₂ len = valAt d o₂ len - v * valAt d o₃ len ∧
      valAt (sub3ChainK d o₁ o₂ o₃ o₄ len v) o₃ len = valAt d o₃ len - v * valAt d o₄ len := by
  unfold sub3ChainK
  split
  · rename_i h
    have hw := h.2.2.2.2.1
    have hw' := h.2.2.2.2.2
    obtain ⟨-, e₁, eL, -⟩ := winOK_spec h.1
    obtain ⟨-, e₂, -, -⟩ := winOK_spec h.2.1
    obtain ⟨-, e₃, -, -⟩ := winOK_spec h.2.2.1
    obtain ⟨-, e₄, -, -⟩ := winOK_spec h.2.2.2.1
    rw [F.fold3ChainThen_eq, foldUInPlace3ChainThen]
    obtain ⟨f₀, f₁, f₂, f₃, f₄⟩ := foldUInPlace3Chain_spec len.toUSize _ _ _ v v v
      (fun c => LA.val c) (fun c => LA.val c) (fun c => LA.val c)
      (fun c => LA.val c ≤ v + 1) (fun c => LA.val c ≤ v + 1) (fun c => LA.val c ≤ v + 1)
      (fun j h z y c hc => (chainStep_law (A := A) v hw hw' _ j h z y c hc).1)
      (fun j h z y c hc => (chainStep_law (A := A) v hw hw' _ j h z y c hc).1)
      (fun j h z y c hc => (chainStep_law (A := A) v hw hw' _ j h z y c hc).1)
      (fun j h z y c hc => (chainStep_law (A := A) v hw hw' _ j h z y c hc).2)
      (fun j h z y c hc => (chainStep_law (A := A) v hw hw' _ j h z y c hc).2)
      (fun j h z y c hc => (chainStep_law (A := A) v hw hw' _ j h z y c hc).2)
      d o₁.toUSize o₂.toUSize o₃.toUSize o₄.toUSize _ _ _ _
      (by rw [e₁, e₂, eL]; lia -filterFacts +splitMatch) (by rw [e₁, e₃, eL]; lia -filterFacts +splitMatch) (by rw [e₁, e₄, eL]; lia -filterFacts +splitMatch)
      (by rw [e₂, e₃, eL]; lia -filterFacts +splitMatch) (by rw [e₂, e₄, eL]; lia -filterFacts +splitMatch) (by rw [e₃, e₄, eL]; lia -filterFacts +splitMatch)
      0 R.zero R.zero R.zero
      (by rw [R.val_zero]; lia -filterFacts +splitMatch) (by rw [R.val_zero]; lia -filterFacts +splitMatch) (by rw [R.val_zero]; lia -filterFacts +splitMatch)
    simp only [USize.toNat_zero, Nat.add_zero, Nat.sub_zero, e₁, e₂, e₃, e₄, eL,
      R.val_zero] at f₁ f₂ f₃ f₄
    generalize foldUInPlace3Chain len.toUSize _ _ _ d o₁.toUSize o₂.toUSize o₃.toUSize
      o₄.toUSize _ _ _ _ 0 R.zero R.zero R.zero = X at f₀ f₁ f₂ f₃ f₄ ⊢
    exact ⟨f₀, fun i hi₁ hi₂ hi₃ => f₁ i (by lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch),
      no_borrow f₂ (valAt_lt ..) hb₁, no_borrow f₃ (valAt_lt ..) hb₂,
      no_borrow f₄ (valAt_lt ..) hb₃⟩
  · dsimp only
    have lt : ∀ o (y : Nat), valAt d o len - y < 2 ^ (LA.w * len) :=
      fun o y => Nat.lt_of_le_of_lt (Nat.sub_le _ _) (valAt_lt ..)
    obtain ⟨w₁, v₁e⟩ := fallback d o₁ len _ h₁ (lt o₁ (v * valAt d o₂ len))
    generalize writeNat d o₁ len _ = D₁ at w₁ v₁e ⊢
    obtain ⟨w₂, v₂e⟩ := fallback D₁ o₂ len _ (by rw [w₁.1]; exact h₂)
      (lt o₂ (v * valAt d o₃ len))
    generalize writeNat D₁ o₂ len _ = D₂ at w₂ v₂e ⊢
    obtain ⟨w₃, v₃e⟩ := fallback D₂ o₃ len _ (by rw [w₂.1, w₁.1]; exact h₃)
      (lt o₃ (v * valAt d o₄ len))
    generalize writeNat D₂ o₃ len _ = D₃ at w₃ v₃e ⊢
    refine ⟨w₃.1.trans (w₂.1.trans w₁.1), fun i hi₁ hi₂ hi₃ => ?_, ?_, ?_, v₃e⟩
    · rw [w₃.2 i hi₃, w₂.2 i hi₂, w₁.2 i hi₁]
    · rw [w₃.valAt_eq (by lia -filterFacts +splitMatch), w₂.valAt_eq (by lia -filterFacts +splitMatch), v₁e]
    · rw [w₃.valAt_eq (by lia -filterFacts +splitMatch), v₂e]

public theorem sub3LinK_spec (d : A) (o₁ o₂ o₃ len : Nat) (s : A) (so sl to tl v₁ v₂ v₃ : Nat)
    (h₁ : o₁ + len ≤ LA.size d) (h₂ : o₂ + len ≤ LA.size d) (h₃ : o₃ + len ≤ LA.size d)
    (h₁₂ : o₁ + len ≤ o₂) (h₂₃ : o₂ + len ≤ o₃)
    (hb₁ : valAt s so sl + valAt s to tl * v₁ ≤ valAt d o₁ len)
    (hb₂ : valAt s so sl + valAt s to tl * v₂ ≤ valAt d o₂ len)
    (hb₃ : valAt s so sl + valAt s to tl * v₃ ≤ valAt d o₃ len) :
    LA.size (sub3LinK d o₁ o₂ o₃ len s so sl to tl v₁ v₂ v₃) = LA.size d ∧
      (∀ i, (i < o₁ ∨ o₁ + len ≤ i) → (i < o₂ ∨ o₂ + len ≤ i) → (i < o₃ ∨ o₃ + len ≤ i) →
        LA.get (sub3LinK d o₁ o₂ o₃ len s so sl to tl v₁ v₂ v₃) i = LA.get d i) ∧
      valAt (sub3LinK d o₁ o₂ o₃ len s so sl to tl v₁ v₂ v₃) o₁ len =
        valAt d o₁ len - (valAt s so sl + valAt s to tl * v₁) ∧
      valAt (sub3LinK d o₁ o₂ o₃ len s so sl to tl v₁ v₂ v₃) o₂ len =
        valAt d o₂ len - (valAt s so sl + valAt s to tl * v₂) ∧
      valAt (sub3LinK d o₁ o₂ o₃ len s so sl to tl v₁ v₂ v₃) o₃ len =
        valAt d o₃ len - (valAt s so sl + valAt s to tl * v₃) := by
  have hW := R.four_le
  unfold sub3LinK
  split
  · rename_i h
    have k₁ := h.1
    have k₂ := h.2.1
    have k₃ := h.2.2.1
    have ks := h.2.2.2.1
    have kt := h.2.2.2.2.1
    have hsl : sl ≤ len := h.2.2.2.2.2.1
    have htl : tl ≤ sl := h.2.2.2.2.2.2.1
    have hw₁ := h.2.2.2.2.2.2.2.1
    have hw₁' := h.2.2.2.2.2.2.2.2.1
    have hw₂ := h.2.2.2.2.2.2.2.2.2.1
    have hw₂' := h.2.2.2.2.2.2.2.2.2.2.1
    have hw₃ := h.2.2.2.2.2.2.2.2.2.2.2.1
    have hw₃' := h.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨-, e₁, eL, -⟩ := winOK_spec k₁
    obtain ⟨-, e₂, -, -⟩ := winOK_spec k₂
    obtain ⟨-, e₃, -, -⟩ := winOK_spec k₃
    obtain ⟨-, es, esl, -⟩ := winOK_spec ks
    obtain ⟨-, et, etl, -⟩ := winOK_spec kt
    rw [F.fold3Then_eq, foldUInPlace3Then]
    let E : Nat → Nat → Nat := fun v i => LA.val (LA.get s (so.toUSize.toNat + i)) +
      v * (if i < tl.toUSize.toNat then LA.val (LA.get s (to.toUSize.toNat + i)) else 0)
    obtain ⟨f₀, -, -, -, f₁, f₂, f₃, f₄⟩ := foldUInPlace3_spec sl.toUSize _ _ _ (E v₁) (E v₂) (E v₃)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun c => LA.val c) (fun _ => 0)
      (fun c => LA.val c) (fun _ => 0) (fun c => LA.val c)
      (fun c => LA.val c ≤ v₁ + 1) (fun c => LA.val c ≤ v₂ + 1) (fun c => LA.val c ≤ v₃ + 1)
      (fun j h z c hc => (lin3Step_law s _ _ _ _ _ _ v₁ hw₁ hw₁' j h z c hc).1)
      (fun j h z c hc => (lin3Step_law s _ _ _ _ _ _ v₂ hw₂ hw₂' j h z c hc).1)
      (fun j h z c hc => (lin3Step_law s _ _ _ _ _ _ v₃ hw₃ hw₃' j h z c hc).1)
      (fun j h z c hc => by
        have := (lin3Step_law s so.toUSize to.toUSize tl.toUSize sl.toUSize
          (winOK_spec ks).2.2.2 (winOK_spec kt).2.2.2 v₁ hw₁ hw₁' j h z c hc).2
        simp only [E, Nat.mul_zero, Nat.add_zero]; exact this)
      (fun j h z c hc => by
        have := (lin3Step_law s so.toUSize to.toUSize tl.toUSize sl.toUSize
          (winOK_spec ks).2.2.2 (winOK_spec kt).2.2.2 v₂ hw₂ hw₂' j h z c hc).2
        simp only [E, Nat.mul_zero, Nat.add_zero]; exact this)
      (fun j h z c hc => by
        have := (lin3Step_law s so.toUSize to.toUSize tl.toUSize sl.toUSize
          (winOK_spec ks).2.2.2 (winOK_spec kt).2.2.2 v₃ hw₃ hw₃' j h z c hc).2
        simp only [E, Nat.mul_zero, Nat.add_zero]; exact this)
      d o₁.toUSize o₂.toUSize o₃.toUSize _ _ _ (by rw [e₁, e₂, esl]; lia -filterFacts +splitMatch)
      (by rw [e₁, e₃, esl]; lia -filterFacts +splitMatch) (by rw [e₂, e₃, esl]; lia -filterFacts +splitMatch) 0 R.zero R.zero R.zero
      (by rw [R.val_zero]; lia -filterFacts +splitMatch) (by rw [R.val_zero]; lia -filterFacts +splitMatch) (by rw [R.val_zero]; lia -filterFacts +splitMatch)
    simp only [USize.toNat_zero, Nat.add_zero, Nat.sub_zero, e₁, e₂, e₃, esl, R.val_zero,
      wsum_zero, Nat.mul_zero] at f₁ f₂ f₃ f₄
    have hE : ∀ v, wsum LA.w (E v) 0 sl = valAt s so sl + valAt s to tl * v := by
      intro v
      simp only [E]
      rw [wsum_add_mul LA.w (fun i => LA.val (LA.get s (so.toUSize.toNat + i)))
        (fun i => if i < tl.toUSize.toNat then LA.val (LA.get s (to.toUSize.toNat + i)) else 0),
        wsum_get, wsum_pad _ _ _ _ _ (by rw [etl]; lia -filterFacts +splitMatch), es, et, etl, Nat.add_zero, Nat.add_zero,
        Nat.sub_zero, Nat.mul_comm v]
    rw [hE] at f₂ f₃ f₄
    generalize foldUInPlace3 sl.toUSize _ _ _ d o₁.toUSize o₂.toUSize o₃.toUSize _ _ _ 0
      R.zero R.zero R.zero = X at f₀ f₁ f₂ f₃ f₄ ⊢
    have ok : ∀ Y : A, LA.size Y = LA.size d → ∀ o, winOK d o len = true → winOK Y o len = true :=
      fun Y hY o h => by unfold winOK at h ⊢; rw [hY]; exact h
    have hhigh : ∀ o, (o = o₁ ∨ o = o₂ ∨ o = o₃) →
        valAt X.1 (o + sl) (len - sl) = valAt d (o + sl) (len - sl) := by
      intro o ho
      exact valAt_congr _ fun i _ _ => f₁ i (by lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch)
    obtain ⟨y₁, y₂, y₃⟩ := borrow_win X.1 d o₁ len sl _ X.2.1 hsl (ok _ f₀ _ k₁) (by lia -filterFacts +splitMatch)
      (hhigh o₁ (.inl rfl)) hb₁
    generalize decrWin X.1 o₁ len sl X.2.1 = Y₁ at y₁ y₂ y₃ ⊢
    obtain ⟨z₁, z₂, z₃⟩ := borrow_win Y₁ d o₂ len sl _ X.2.2.1 hsl (ok _ (y₁.trans f₀) _ k₂)
      (by rw [show valAt Y₁ o₂ sl = valAt X.1 o₂ sl from
            valAt_congr _ fun i _ _ => y₂ i (by lia -filterFacts +splitMatch)]; lia -filterFacts +splitMatch)
      ((valAt_congr _ fun i _ _ => y₂ i (by lia -filterFacts +splitMatch)).trans (hhigh o₂ (.inr (.inl rfl)))) hb₂
    generalize decrWin Y₁ o₂ len sl X.2.2.1 = Y₂ at z₁ z₂ z₃ ⊢
    obtain ⟨u₁, u₂, u₃⟩ := borrow_win Y₂ d o₃ len sl _ X.2.2.2 hsl
      (ok _ (z₁.trans (y₁.trans f₀)) _ k₃)
      (by rw [show valAt Y₂ o₃ sl = valAt X.1 o₃ sl from
            valAt_congr _ fun i _ _ => (z₂ i (by lia -filterFacts +splitMatch)).trans (y₂ i (by lia -filterFacts +splitMatch))]; lia -filterFacts +splitMatch)
      ((valAt_congr _ fun i _ _ => (z₂ i (by lia -filterFacts +splitMatch)).trans (y₂ i (by lia -filterFacts +splitMatch))).trans
        (hhigh o₃ (.inr (.inr rfl)))) hb₃
    generalize decrWin Y₂ o₃ len sl X.2.2.2 = Y₃ at u₁ u₂ u₃ ⊢
    refine ⟨u₁.trans (z₁.trans (y₁.trans f₀)), fun i hi₁ hi₂ hi₃ => ?_, ?_, ?_, u₃⟩
    · rw [u₂ i hi₃, z₂ i hi₂, y₂ i hi₁, f₁ i (by lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch)]
    · rw [← y₃]
      exact valAt_congr _ fun i _ _ => (u₂ i (by lia -filterFacts +splitMatch)).trans (z₂ i (by lia -filterFacts +splitMatch))
    · rw [← z₃]
      exact valAt_congr _ fun i _ _ => u₂ i (by lia -filterFacts +splitMatch)
  · dsimp only
    have b : ∀ (x : A) o (y : Nat), valAt x o len - y < 2 ^ (LA.w * len) :=
      fun x o y => Nat.lt_of_le_of_lt (Nat.sub_le _ _) (valAt_lt ..)
    obtain ⟨w₁, v₁e⟩ := fallback d o₁ len _ h₁ (b d o₁ (valAt s so sl + valAt s to tl * v₁))
    generalize writeNat d o₁ len _ = D₁ at w₁ v₁e ⊢
    obtain ⟨w₂, v₂e⟩ := fallback D₁ o₂ len _ (by rw [w₁.1]; exact h₂)
      (b D₁ o₂ (valAt s so sl + valAt s to tl * v₂))
    have e₂ : valAt D₁ o₂ len = valAt d o₂ len := w₁.valAt_eq (by lia -filterFacts +splitMatch)
    have e₃ : valAt D₁ o₃ len = valAt d o₃ len := w₁.valAt_eq (by lia -filterFacts +splitMatch)
    generalize writeNat D₁ o₂ len _ = D₂ at w₂ v₂e ⊢
    rw [e₂] at v₂e
    obtain ⟨w₃, v₃e⟩ := fallback D₂ o₃ len _ (by rw [w₂.1, w₁.1]; exact h₃)
      (b D₂ o₃ (valAt s so sl + valAt s to tl * v₃))
    generalize writeNat D₂ o₃ len _ = D₃ at w₃ v₃e ⊢
    rw [w₂.valAt_eq (by lia -filterFacts +splitMatch), e₃] at v₃e
    refine ⟨w₃.1.trans (w₂.1.trans w₁.1), fun i hi₁ hi₂ hi₃ => ?_, ?_, ?_, v₃e⟩
    · rw [w₃.2 i hi₃, w₂.2 i hi₂, w₁.2 i hi₁]
    · rw [w₃.valAt_eq (by lia -filterFacts +splitMatch), w₂.valAt_eq (by lia -filterFacts +splitMatch), v₁e]
    · rw [w₃.valAt_eq (by lia -filterFacts +splitMatch), v₂e]

/-! ## Toom-3's second stage

With `V₁ = c₁ + c₂ + c₃`, `V₂ = 2 c₁ + 4 c₂ + 8 c₃` and `V₃ = 3 c₁ + 9 c₂ + 27 c₃` in the windows
of `L` limbs at `0`, `L` and `2 L` of `W`, three passes over the three windows (`fold3R4Then`)
leave `c₁`, `c₂` and `c₃` where `Toom.interp4W` adds them into the result, instead of its nine
passes: `c₃ β = (V₃ + 3 V₁ - 3 V₂) 2^(w - 1) / 3` at `2 L`, a sum, an exact division by `3` and a
halving with four carries; then `c₂ β = (V₂ - 2 V₁) 2^(w - 1) - 3 c₃ β` at `L`; then
`c₁ = V₁ - c₂ - c₃` at `0`, from the windows at `L + 1` and `2 L + 1`. Multiplying by `2^(w - 1)`
halves a window into the window one limb up, as `shlTop` does.
-/

variable (A) in
/--
One limb of `c₃ β`: `x + 3 z - …`, from limbs `x`, `y`, `z` of `V₁`, `V₂`, `V₃`, with the carry
`ca` of `3 x + z`, the borrow `cb` of `- 3 y`, the borrow `cd` of the exact division by `3` (by
`inv`, its inverse modulo `2ʷ`) and the low bit `cs` of the halving.
-/
@[inline, expose] public def c3Step (three inv b : L) (n : USize) (j : USize) (h : j < n)
    (x y z ca cb cd cs : L) : L × L × L × L × L :=
  let p := R.mulAdd2 x three z ca
  let q := R.mulAdd2 y three R.zero cb
  let r := R.subC p.1 q.1 R.zero
  let d := divExactStep A three inv n j h r.1 cd
  let s := shlStep1 A n b j h d.1 cs
  (s.1, p.2, R.add q.2 r.2, d.2, s.2)

variable (A) in
/--
One limb of `c₂ β`: from limbs `x`, `y`, `z` of `V₁`, `V₂` and `c₃ β`, with the borrow `eb` of
`y - 2 x`, the low bit `es` of the halving and the borrow `ec` of `- 3 z`.
-/
@[inline, expose] public def c2Step (two three b : L) (n : USize) (j : USize) (h : j < n)
    (x y z eb es ec : L) (u : Unit) : L × L × L × L × Unit :=
  let p := R.mulAdd2 x two R.zero eb
  let r := R.subC y p.1 R.zero
  let s := shlStep1 A n b j h r.1 es
  let q := R.mulAdd2 z three R.zero ec
  let t := R.subC s.1 q.1 R.zero
  (t.1, R.add p.2 r.2, s.2, R.add q.2 t.2, u)

variable (A) in
/-- One limb of `c₁ = x - y - z`, with the borrow `cc`. -/
@[inline, expose] public def c1Step (n : USize) (j : USize) (_ : j < n) (x y z cc : L)
    (u v w : Unit) : L × L × Unit × Unit × Unit :=
  let p := R.addC y z cc
  let r := R.subC x p.1 R.zero
  (r.1, R.add p.2 r.2, u, v, w)

omit F in
/-- A word sum of two small words. -/
private theorem val_add_small {x y : L} (h : LA.val x + LA.val y < 2 ^ LA.w) :
    LA.val (R.add x y) = LA.val x + LA.val y := by
  rw [R.val_add, Nat.mod_eq_of_lt h]

omit F in
/-- The law of `c3Step`, with the low bit of the halving below `2^(w - 1)`. -/
private theorem c3Step_law (three inv b : L) (h3 : LA.val three = 3)
    (hinv : LA.val (R.mul three inv) = 1) (hb : LA.val b = LA.w - 1) (n j : USize) (h : j < n)
    (x y z ca cb cd cs : L) (hcs : LA.val cs < 2 ^ (LA.w - 1)) (hw8 : 8 ≤ 2 ^ LA.w) :
    LA.val (c3Step A three inv b n j h x y z ca cb cd cs).2.2.2.2 < 2 ^ (LA.w - 1) ∧
      3 * LA.val (c3Step A three inv b n j h x y z ca cb cd cs).1 +
          2 ^ LA.w * (3 * LA.val (c3Step A three inv b n j h x y z ca cb cd cs).2.2.2.2 +
            2 ^ (LA.w - 1) * LA.val (c3Step A three inv b n j h x y z ca cb cd cs).2.1) +
          3 * 2 ^ (LA.w - 1) * LA.val y + (2 ^ (LA.w - 1) * LA.val cb + 2 ^ (LA.w - 1) * LA.val cd) =
        3 * 2 ^ (LA.w - 1) * LA.val x + 2 ^ (LA.w - 1) * LA.val z +
          2 ^ LA.w * (2 ^ (LA.w - 1) * LA.val (c3Step A three inv b n j h x y z ca cb cd cs).2.2.1 +
            2 ^ (LA.w - 1) * LA.val (c3Step A three inv b n j h x y z ca cb cd cs).2.2.2.1) +
          (3 * LA.val cs + 2 ^ (LA.w - 1) * LA.val ca) := by
  have hw := R.w_ge
  have hB : 2 ^ LA.w = 2 * 2 ^ (LA.w - 1) := by
    rw [← Nat.pow_succ']; congr 1; lia -filterFacts +splitMatch
  simp only [c3Step]
  have L1 := R.val_mulAdd2 x three z ca
  have L2 := R.val_mulAdd2 y three R.zero cb
  generalize R.mulAdd2 x three z ca = p at *
  generalize R.mulAdd2 y three R.zero cb = q at *
  have L3 := R.val_subC p.1 q.1 R.zero
  generalize R.subC p.1 q.1 R.zero = r at *
  have L4 := divExactStep_law three inv hinv n j h r.1 cd
  generalize divExactStep A three inv n j h r.1 cd = d at *
  have L5 := shl_step d.1 cs b (by rw [hb]; lia -filterFacts +splitMatch) (by rw [hb]; lia -filterFacts +splitMatch) (by rw [hb]; exact hcs)
  have e5 : shlStep1 A n b j h d.1 cs =
      (R.add (R.shl d.1 b) cs, R.shr d.1 (R.sub (R.ofUSize R.wU) b)) := rfl
  rw [e5]
  rw [hb] at L5
  obtain ⟨L5, L5b⟩ := L5
  rw [h3, R.val_zero] at *
  have lq1 := LA.val_lt q.1
  have lq2 := LA.val_lt q.2
  have ly := LA.val_lt y
  have lcb := LA.val_lt cb
  have lr1 := LA.val_lt r.1
  have lp1 := LA.val_lt p.1
  have hB4 := four_le (R := R)
  have hq2 : LA.val q.2 ≤ 3 := by
    refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := 2 ^ LA.w) ?_); lia -filterFacts +splitMatch
  have hr2 : LA.val r.2 ≤ 1 := by
    refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := 2 ^ LA.w) ?_); lia -filterFacts +splitMatch
  rw [val_add_small (x := q.2) (y := r.2) (by lia -filterFacts +splitMatch)]
  refine ⟨L5b, ?_⟩
  generalize 2 ^ (LA.w - 1) = H at *
  generalize 2 ^ LA.w = B at *
  subst hB
  dsimp only
  grind

omit F in
/-- The law of `c2Step`, with the low bit of the halving below `2^(w - 1)`. -/
private theorem c2Step_law (two three b : L) (h2 : LA.val two = 2) (h3 : LA.val three = 3)
    (hb : LA.val b = LA.w - 1) (n j : USize) (h : j < n) (x y z eb es ec : L) (u : Unit)
    (hes : LA.val es < 2 ^ (LA.w - 1)) (hw8 : 8 ≤ 2 ^ LA.w) :
    LA.val (c2Step A two three b n j h x y z eb es ec u).2.2.1 < 2 ^ (LA.w - 1) ∧
      LA.val (c2Step A two three b n j h x y z eb es ec u).1 +
          2 ^ LA.w * LA.val (c2Step A two three b n j h x y z eb es ec u).2.2.1 +
          2 ^ LA.w * LA.val x + 3 * LA.val z + (LA.val ec + 2 ^ (LA.w - 1) * LA.val eb) =
        2 ^ (LA.w - 1) * LA.val y +
          2 ^ LA.w * (LA.val (c2Step A two three b n j h x y z eb es ec u).2.2.2.1 +
            2 ^ (LA.w - 1) * LA.val (c2Step A two three b n j h x y z eb es ec u).2.1) +
          LA.val es := by
  have hw := R.w_ge
  have hB : 2 ^ LA.w = 2 * 2 ^ (LA.w - 1) := by
    rw [← Nat.pow_succ']; congr 1; lia -filterFacts +splitMatch
  simp only [c2Step]
  have L1 := R.val_mulAdd2 x two R.zero eb
  generalize R.mulAdd2 x two R.zero eb = p at *
  have L2 := R.val_subC y p.1 R.zero
  generalize R.subC y p.1 R.zero = r at *
  have L3 := shl_step r.1 es b (by rw [hb]; lia -filterFacts +splitMatch) (by rw [hb]; lia -filterFacts +splitMatch) (by rw [hb]; exact hes)
  have e3 : shlStep1 A n b j h r.1 es =
      (R.add (R.shl r.1 b) es, R.shr r.1 (R.sub (R.ofUSize R.wU) b)) := rfl
  rw [e3]
  rw [hb] at L3
  obtain ⟨L3, L3b⟩ := L3
  generalize R.add (R.shl r.1 b) es = s₁ at *
  have L4 := R.val_mulAdd2 z three R.zero ec
  generalize R.mulAdd2 z three R.zero ec = q at *
  have L5 := R.val_subC s₁ q.1 R.zero
  generalize R.subC s₁ q.1 R.zero = t at *
  rw [h2, h3, R.val_zero] at *
  have hB4 := four_le (R := R)
  have lp1 := LA.val_lt p.1
  have lx := LA.val_lt x
  have leb := LA.val_lt eb
  have lq1 := LA.val_lt q.1
  have lz := LA.val_lt z
  have lec := LA.val_lt ec
  have lr1 := LA.val_lt r.1
  have lt1 := LA.val_lt t.1
  have ls1 := LA.val_lt s₁
  have lyv := LA.val_lt y
  have hp2 : LA.val p.2 ≤ 2 := by
    refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := 2 ^ LA.w) ?_); lia -filterFacts +splitMatch
  have hr2 : LA.val r.2 ≤ 1 := by
    refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := 2 ^ LA.w) ?_); lia -filterFacts +splitMatch
  have hq2 : LA.val q.2 ≤ 3 := by
    refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := 2 ^ LA.w) ?_); lia -filterFacts +splitMatch
  have ht2 : LA.val t.2 ≤ 1 := by
    refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := 2 ^ LA.w) ?_); lia -filterFacts +splitMatch
  rw [val_add_small (x := p.2) (y := r.2) (by lia -filterFacts +splitMatch), val_add_small (x := q.2) (y := t.2) (by lia -filterFacts +splitMatch)]
  refine ⟨L3b, ?_⟩
  generalize 2 ^ (LA.w - 1) = H at *
  generalize 2 ^ LA.w = B at *
  subst hB
  grind

omit F in
/-- The law of `c1Step`. -/
private theorem c1Step_law (n j : USize) (h : j < n) (x y z cc : L) (u v w : Unit) :
    LA.val (c1Step A n j h x y z cc u v w).1 + 2 ^ LA.w * 0 + 0 * LA.val x + 1 * LA.val y +
        1 * LA.val z + LA.val cc =
      1 * LA.val x + 0 * LA.val y + 0 * LA.val z +
        2 ^ LA.w * LA.val (c1Step A n j h x y z cc u v w).2.1 + 0 := by
  simp only [c1Step]
  have L1 := R.val_addC y z cc
  generalize R.addC y z cc = p at *
  have L2 := R.val_subC x p.1 R.zero
  generalize R.subC x p.1 R.zero = r at *
  rw [R.val_zero] at L2
  have hB4 := four_le (R := R)
  have ly := LA.val_lt y
  have lz := LA.val_lt z
  have lc := LA.val_lt cc
  have lp1 := LA.val_lt p.1
  have lr1 := LA.val_lt r.1
  have lx := LA.val_lt x
  have hp2 : LA.val p.2 ≤ 2 := by
    refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := 2 ^ LA.w) ?_); lia -filterFacts +splitMatch
  have hr2 : LA.val r.2 ≤ 1 := by
    refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := 2 ^ LA.w) ?_); lia -filterFacts +splitMatch
  rw [val_add_small (x := p.2) (y := r.2) (by lia -filterFacts +splitMatch)]
  generalize 2 ^ LA.w = B at *
  grind

/--
Toom-3's second stage in three passes: from `V₁`, `V₂`, `V₃` in the windows of `n` limbs at `0`,
`n` and `2 n` of `W`, `c₁` in the window at `0` and `c₂` and `c₃` in the windows of `n - 1` limbs
at `n + 1` and `2 n + 1`: `toom3Stage W n`.
-/
public def toom3StageK (W : A) (n : Nat) : A :=
  let three : L := R.ofUSize (3 : Nat).toUSize
  let two : L := R.ofUSize (2 : Nat).toUSize
  let inv := invW A three
  let b : L := R.ofUSize (R.wU - 1)
  if h : winOK W 0 n = true ∧ winOK W n n = true ∧ winOK W (2 * n) n = true ∧
      winOK W 0 (n - 1) = true ∧ winOK W (n + 1) (n - 1) = true ∧
      winOK W (2 * n + 1) (n - 1) = true ∧ R.eqB (R.mul three inv) R.one = true then
    have h₀ := (winOK_spec h.1).2.2.2
    have h₁ := (winOK_spec h.2.1).2.2.2
    have h₂ := (winOK_spec h.2.2.1).2.2.2
    have h₃ := (winOK_spec h.2.2.2.1).2.2.2
    have h₄ := (winOK_spec h.2.2.2.2.1).2.2.2
    have h₅ := (winOK_spec h.2.2.2.2.2.1).2.2.2
    F.fold3R4Then n.toUSize (c3Step A three inv b n.toUSize) W (2 * n).toUSize (0 : Nat).toUSize
      n.toUSize (2 * n).toUSize h₂ h₀ h₁ h₂ 0 R.zero R.zero R.zero R.zero fun W₁ s₁ _ _ _ _ =>
    F.fold3R4Then n.toUSize (c2Step A two three b n.toUSize) W₁ n.toUSize (0 : Nat).toUSize
      n.toUSize (2 * n).toUSize (h₁.of_size s₁) (h₀.of_size s₁) (h₁.of_size s₁) (h₂.of_size s₁) 0
      R.zero R.zero R.zero () fun W₂ s₂ _ _ _ _ =>
    F.fold3R4Then (n - 1).toUSize (c1Step A (n - 1).toUSize) W₂ (0 : Nat).toUSize
      (0 : Nat).toUSize (n + 1).toUSize (2 * n + 1).toUSize (h₃.of_size (s₂.trans s₁))
      (h₃.of_size (s₂.trans s₁)) (h₄.of_size (s₂.trans s₁)) (h₅.of_size (s₂.trans s₁)) 0 R.zero
      () () () fun W₃ _ c _ _ _ => decrWin W₃ 0 n (n - 1) c
  else
    let V₁ := valAt W 0 n
    let V₂ := valAt W n n
    let V₃ := valAt W (2 * n) n
    let c₃ := (V₃ + 3 * V₁ - 3 * V₂) / 6
    let c₂ := (V₂ - 2 * V₁) / 2 - 3 * c₃
    let W := writeNat W (2 * n + 1) (n - 1) c₃
    let W := writeNat W (n + 1) (n - 1) c₂
    writeNat W 0 n (V₁ - c₂ - c₃)

/-- `u a ≡ u b` modulo a power of two, for an odd `u`, and `a, b` below it: `a = b`. -/
private theorem cancel_odd {u a b p q M : Nat} (hu : Nat.Coprime M u) (ha : a < M) (hb : b < M)
    (h : u * a + M * p = u * b + M * q) : a = b := by
  have key : ∀ {a b p q : Nat}, a < M → b < M → u * a + M * p = u * b + M * q → a ≤ b → a = b := by
    intro a b p q ha hb h hab
    have e : u * (b - a) = M * (p - q) := by
      rw [Nat.mul_sub, Nat.mul_sub]
      have : u * a ≤ u * b := Nat.mul_le_mul_left u hab
      generalize u * a = X at *
      generalize u * b = Y at *
      generalize M * p = P at *
      generalize M * q = Q at *
      lia -filterFacts +splitMatch
    have hd : M ∣ b - a := hu.dvd_of_dvd_mul_left ⟨p - q, e⟩
    rcases Nat.eq_zero_or_pos (b - a) with h0 | h0
    · lia -filterFacts +splitMatch
    · exact absurd (Nat.le_of_dvd h0 hd) (by lia -filterFacts +splitMatch)
  rcases Nat.le_total a b with hab | hab
  · exact key ha hb h hab
  · exact (key hb ha h.symm hab).symm

/-- A window whose value is `β c` has `c` above its low limb. -/
private theorem shift_eq {v X c B : Nat} (hv : v < B) (h : v + B * X = B * c) : X = c := by
  rcases Nat.lt_trichotomy X c with e | e | e
  · have := Nat.mul_le_mul_left B (Nat.succ_le_of_lt e); rw [Nat.mul_succ] at this; lia -filterFacts +splitMatch
  · exact e
  · have := Nat.mul_le_mul_left B (Nat.succ_le_of_lt e); rw [Nat.mul_succ] at this; lia -filterFacts +splitMatch

omit R F in
private theorem winOK_of_size {d d' : A} {o len : Nat} (h : winOK d o len = true)
    (hs : LA.size d' = LA.size d) : winOK d' o len = true := by
  simp only [winOK, hs] at h ⊢; exact h

public theorem toom3StageK_spec (W : A) (n c₁ c₂ c₃ : Nat) (hw32 : 32 ≤ LA.w) (hL : 2 ≤ n)
    (hW : LA.size W = 3 * n) (hv₁ : valAt W 0 n = c₁ + c₂ + c₃)
    (hv₂ : valAt W n n = 2 * c₁ + 4 * c₂ + 8 * c₃)
    (hv₃ : valAt W (2 * n) n = 3 * c₁ + 9 * c₂ + 27 * c₃)
    (hb : 3 * c₁ + 9 * c₂ + 27 * c₃ < 2 ^ (LA.w * (n - 1))) :
    LA.size (toom3StageK W n) = 3 * n ∧ valAt (toom3StageK W n) 0 n = c₁ ∧
      valAt (toom3StageK W n) (n + 1) (n - 1) = c₂ ∧
      valAt (toom3StageK W n) (2 * n + 1) (n - 1) = c₃ := by
  have hB : 2 ^ LA.w = 2 * 2 ^ (LA.w - 1) := by
    rw [← Nat.pow_succ']; congr 1; lia -filterFacts +splitMatch
  have hw8 : 8 ≤ 2 ^ LA.w :=
    calc 8 = 2 ^ 3 := rfl
      _ ≤ 2 ^ LA.w := Nat.pow_le_pow_right (by decide) (by lia -filterFacts +splitMatch)
  have hBL : 2 ^ (LA.w * n) = 2 ^ LA.w * 2 ^ (LA.w * (n - 1)) := by
    rw [← Nat.pow_add]; congr 1
    rw [show n = (n - 1) + 1 by lia -filterFacts +splitMatch, Nat.mul_succ]; lia -filterFacts +splitMatch
  have hc₃ : c₃ < 2 ^ (LA.w * (n - 1)) := by lia -filterFacts +splitMatch
  have hc₂ : c₂ < 2 ^ (LA.w * (n - 1)) := by lia -filterFacts +splitMatch
  have hc₃B : 2 ^ LA.w * c₃ < 2 ^ (LA.w * n) := by
    rw [hBL]; exact Nat.mul_lt_mul_of_pos_left hc₃ (Nat.two_pow_pos _)
  have hc₂B : 2 ^ LA.w * c₂ < 2 ^ (LA.w * n) := by
    rw [hBL]; exact Nat.mul_lt_mul_of_pos_left hc₂ (Nat.two_pow_pos _)
  generalize hG : toom3StageK W n = G
  unfold toom3StageK at hG
  dsimp only at hG
  split at hG
  · rename_i h
    obtain ⟨-, e₀, eL, h₀⟩ := winOK_spec h.1
    obtain ⟨-, -, -, h₁⟩ := winOK_spec h.2.1
    obtain ⟨-, e₂L, -, h₂⟩ := winOK_spec h.2.2.1
    obtain ⟨-, -, eL1, h₃⟩ := winOK_spec h.2.2.2.1
    obtain ⟨-, eL₁, -, h₄⟩ := winOK_spec h.2.2.2.2.1
    obtain ⟨-, e₂L₁, -, h₅⟩ := winOK_spec h.2.2.2.2.2.1
    have h3 : LA.val (R.ofUSize (3 : Nat).toUSize : L) = 3 := val_ofUSize_lt (by lia -filterFacts +splitMatch) (by decide)
    have h2 : LA.val (R.ofUSize (2 : Nat).toUSize : L) = 2 := val_ofUSize_lt (by lia -filterFacts +splitMatch) (by decide)
    have hinv : LA.val (R.mul (R.ofUSize (3 : Nat).toUSize) (invW A (R.ofUSize (3 : Nat).toUSize))) = 1 := by
      have := (R.eqB_iff ..).1 h.2.2.2.2.2.2; rw [this, R.val_one]
    have hbv := val_wm1 (R := R)
    -- The pass of `c₃ β`.
    obtain ⟨W₁, s₁, k₁, f₁, hG₁⟩ := fold3R4Then_cases hG
    clear hG
    have P₁ := foldUInPlace3R_spec n.toUSize
      (fun j h x y z c => c3Step A (R.ofUSize (3 : Nat).toUSize) (invW A (R.ofUSize (3 : Nat).toUSize))
        (R.ofUSize (R.wU - 1)) n.toUSize j h x y z c.1 c.2.1 c.2.2.1 c.2.2.2)
      (fun c => 3 * LA.val c.2.2.2 + 2 ^ (LA.w - 1) * LA.val c.1)
      (fun c => 2 ^ (LA.w - 1) * LA.val c.2.1 + 2 ^ (LA.w - 1) * LA.val c.2.2.1)
      3 0 (3 * 2 ^ (LA.w - 1)) 0 (3 * 2 ^ (LA.w - 1)) 0 (2 ^ (LA.w - 1))
      (fun c => LA.val c.2.2.2 < 2 ^ (LA.w - 1))
      (fun j h x y z c hc => (c3Step_law _ _ _ h3 hinv hbv _ j h x y z c.1 c.2.1 c.2.2.1 c.2.2.2 hc hw8).1)
      (fun j h x y z c hc => by
        have := (c3Step_law _ _ _ h3 hinv hbv _ j h x y z c.1 c.2.1 c.2.2.1 c.2.2.2 hc hw8).2
        simp only [Nat.zero_mul, Nat.add_zero] at this ⊢
        lia -filterFacts +splitMatch)
      W (2 * n).toUSize (0 : Nat).toUSize n.toUSize (2 * n).toUSize h₂ h₀ h₁ h₂
      (by rw [e₂L, e₀]; lia -filterFacts +splitMatch) (by rw [e₂L, eL]; lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch) 0 (R.zero, R.zero, R.zero, R.zero)
      (by simp only [R.val_zero]; exact Nat.two_pow_pos _)
    rw [f₁] at P₁
    obtain ⟨-, -, p₁u, p₁v⟩ := P₁
    simp only [USize.toNat_zero, Nat.add_zero, Nat.sub_zero, e₂L, e₀, eL, R.val_zero,
      Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at p₁u p₁v
    rw [hv₁, hv₂, hv₃] at p₁v
    have v₁ : valAt W₁ (2 * n) n = 2 ^ LA.w * c₃ := by
      refine cancel_odd (u := 3) (M := 2 ^ (LA.w * n))
        (p := 3 * LA.val k₁.2.2.2 + 2 ^ (LA.w - 1) * LA.val k₁.1)
        (q := 2 ^ (LA.w - 1) * LA.val k₁.2.1 + 2 ^ (LA.w - 1) * LA.val k₁.2.2.1)
        (Nat.Coprime.pow_left _ (by decide : Nat.Coprime 2 3)) (valAt_lt ..) hc₃B ?_
      rw [hB] at hc₃B ⊢
      generalize 2 ^ (LA.w - 1) = H at *
      generalize 2 ^ (LA.w * n) = M at *
      grind
    have v₁h : valAt W₁ (2 * n + 1) (n - 1) = c₃ := by
      have e := valAt_succ W₁ (2 * n) (n - 1)
      rw [show n - 1 + 1 = n by lia -filterFacts +splitMatch, v₁] at e
      exact shift_eq (LA.val_lt _) e.symm
    have x₁ : valAt W₁ 0 n = c₁ + c₂ + c₃ := by
      rw [← hv₁]; exact valAt_congr _ fun i _ _ => p₁u i (.inl (by lia -filterFacts +splitMatch))
    have y₁ : valAt W₁ n n = 2 * c₁ + 4 * c₂ + 8 * c₃ := by
      rw [← hv₂]; exact valAt_congr _ fun i _ _ => p₁u i (.inl (by lia -filterFacts +splitMatch))
    -- The pass of `c₂ β`.
    obtain ⟨W₂, s₂, k₂, f₂, hG₂⟩ := fold3R4Then_cases hG₁
    clear hG₁
    have P₂ := foldUInPlace3R_spec n.toUSize
      (fun j h x y z c => c2Step A (R.ofUSize (2 : Nat).toUSize) (R.ofUSize (3 : Nat).toUSize)
        (R.ofUSize (R.wU - 1)) n.toUSize j h x y z c.1 c.2.1 c.2.2.1 c.2.2.2)
      (fun c => LA.val c.2.1)
      (fun c => LA.val c.2.2.1 + 2 ^ (LA.w - 1) * LA.val c.1)
      1 (2 ^ LA.w) 0 3 0 (2 ^ (LA.w - 1)) 0
      (fun c => LA.val c.2.1 < 2 ^ (LA.w - 1))
      (fun j h x y z c hc =>
        (c2Step_law _ _ _ h2 h3 hbv _ j h x y z c.1 c.2.1 c.2.2.1 c.2.2.2 hc hw8).1)
      (fun j h x y z c hc => by
        have := (c2Step_law _ _ _ h2 h3 hbv _ j h x y z c.1 c.2.1 c.2.2.1 c.2.2.2 hc hw8).2
        simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul, Nat.zero_add] at this ⊢
        lia -filterFacts +splitMatch)
      W₁ n.toUSize (0 : Nat).toUSize n.toUSize (2 * n).toUSize (h₁.of_size s₁) (h₀.of_size s₁)
      (h₁.of_size s₁) (h₂.of_size s₁) (by rw [eL, e₀]; lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch) (by rw [eL, e₂L]; lia -filterFacts +splitMatch) 0
      (R.zero, R.zero, R.zero, ()) (by simp only [R.val_zero]; exact Nat.two_pow_pos _)
    rw [f₂] at P₂
    obtain ⟨-, -, p₂u, p₂v⟩ := P₂
    simp only [USize.toNat_zero, Nat.add_zero, Nat.sub_zero, e₂L, e₀, eL, R.val_zero,
      Nat.mul_zero, Nat.zero_mul, Nat.one_mul] at p₂u p₂v
    rw [x₁, y₁, v₁] at p₂v
    have v₂ : valAt W₂ n n = 2 ^ LA.w * c₂ := by
      refine cancel_odd (u := 1) (M := 2 ^ (LA.w * n)) (p := LA.val k₂.2.1)
        (q := LA.val k₂.2.2.1 + 2 ^ (LA.w - 1) * LA.val k₂.1) (Nat.coprime_one_right _)
        (valAt_lt ..) hc₂B ?_
      rw [hB] at hc₂B ⊢
      generalize 2 ^ (LA.w - 1) = H at *
      generalize 2 ^ (LA.w * n) = M at *
      grind
    have v₂h : valAt W₂ (n + 1) (n - 1) = c₂ := by
      have e := valAt_succ W₂ n (n - 1)
      rw [show n - 1 + 1 = n by lia -filterFacts +splitMatch, v₂] at e
      exact shift_eq (LA.val_lt _) e.symm
    have v₂c : valAt W₂ (2 * n + 1) (n - 1) = c₃ := by
      rw [← v₁h]; exact valAt_congr _ fun i _ _ => p₂u i (.inr (by lia -filterFacts +splitMatch))
    have x₂ : valAt W₂ 0 n = c₁ + c₂ + c₃ := by
      rw [← x₁]; exact valAt_congr _ fun i _ _ => p₂u i (.inl (by lia -filterFacts +splitMatch))
    -- The pass of `c₁`.
    obtain ⟨W₃, s₃, k₃, f₃, hG₃⟩ := fold3R4Then_cases hG₂
    clear hG₂
    have P₃ := foldUInPlace3R_spec (n - 1).toUSize
      (fun j h x y z c => c1Step A (n - 1).toUSize j h x y z c.1 c.2.1 c.2.2.1 c.2.2.2)
      (fun _ => 0) (fun c => LA.val c.1) 1 0 1 1 1 0 0 (fun _ => True)
      (fun _ _ _ _ _ _ _ => trivial)
      (fun j h x y z c _ => by
        rw [Nat.one_mul]; exact c1Step_law (A := A) _ j h x y z c.1 c.2.1 c.2.2.1 c.2.2.2)
      W₂ (0 : Nat).toUSize (0 : Nat).toUSize (n + 1).toUSize (2 * n + 1).toUSize
      (h₃.of_size (s₂.trans s₁)) (h₃.of_size (s₂.trans s₁)) (h₄.of_size (s₂.trans s₁))
      (h₅.of_size (s₂.trans s₁)) (by lia -filterFacts +splitMatch) (by rw [e₀, eL₁]; lia -filterFacts +splitMatch) (by rw [e₀, e₂L₁]; lia -filterFacts +splitMatch) 0
      (R.zero, (), (), ()) trivial
    rw [f₃] at P₃
    obtain ⟨-, -, p₃u, p₃v⟩ := P₃
    simp only [USize.toNat_zero, Nat.add_zero, Nat.sub_zero, e₀, eL1, eL₁, e₂L₁, R.val_zero,
      Nat.mul_zero, Nat.zero_mul, Nat.one_mul, Nat.zero_add] at p₃u p₃v
    rw [v₂h, v₂c] at p₃v
    have hw₃ : winOK W₃ 0 n = true := winOK_of_size h.1 (s₃.trans (s₂.trans s₁))
    obtain ⟨b₁, b₂, b₃⟩ := borrow_win W₃ W₂ 0 n (n - 1) (c₂ + c₃) k₃.1 (by lia -filterFacts +splitMatch) hw₃
      (by lia -filterFacts +splitMatch)
      (by rw [Nat.zero_add]; exact valAt_congr _ fun i h₁ _ => p₃u i (.inr h₁))
      (by rw [x₂]; lia -filterFacts +splitMatch)
    rw [x₂] at b₃
    subst hG₃
    refine ⟨by rw [b₁, s₃, s₂, s₁, hW], by rw [b₃]; lia -filterFacts +splitMatch, ?_, ?_⟩
    · rw [← v₂h]
      exact valAt_congr _ fun i h₁ _ => (b₂ i (.inr (by lia -filterFacts +splitMatch))).trans (p₃u i (.inr (by lia -filterFacts +splitMatch)))
    · rw [← v₂c]
      exact valAt_congr _ fun i h₁ _ => (b₂ i (.inr (by lia -filterFacts +splitMatch))).trans (p₃u i (.inr (by lia -filterFacts +splitMatch)))
  · -- The fallback, which never runs.
    have e₃ : (valAt W (2 * n) n + 3 * valAt W 0 n - 3 * valAt W n n) / 6 = c₃ := by
      rw [hv₁, hv₂, hv₃, show 3 * c₁ + 9 * c₂ + 27 * c₃ + 3 * (c₁ + c₂ + c₃) -
        3 * (2 * c₁ + 4 * c₂ + 8 * c₃) = 6 * c₃ by lia -filterFacts +splitMatch]
      lia -filterFacts +splitMatch
    have e₂ : (valAt W n n - 2 * valAt W 0 n) / 2 - 3 * c₃ = c₂ := by
      rw [hv₁, hv₂, show 2 * c₁ + 4 * c₂ + 8 * c₃ - 2 * (c₁ + c₂ + c₃) = 2 * (c₂ + 3 * c₃) by lia -filterFacts +splitMatch]
      lia -filterFacts +splitMatch
    rw [e₃, e₂, hv₁] at hG
    subst hG
    have hs : ∀ (X : A) (o len v : Nat), LA.size (writeNat X o len v) = LA.size X :=
      fun X o len v => size_writeNat X o len v
    refine ⟨by rw [hs, hs, hs, hW], ?_, ?_, ?_⟩
    · rw [valAt_writeNat _ _ _ _ (by rw [hs, hs, hW]; lia -filterFacts +splitMatch), Nat.mod_eq_of_lt (by
        have : 2 ^ (LA.w * (n - 1)) ≤ 2 ^ (LA.w * n) := Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left _ (by lia -filterFacts +splitMatch))
        lia -filterFacts +splitMatch)]
      lia -filterFacts +splitMatch
    · rw [valAt_congr _ fun i h₁ _ => get_writeNat _ _ _ _ i (.inr (by lia -filterFacts +splitMatch)),
        valAt_writeNat _ _ _ _ (by rw [hs, hW]; lia -filterFacts +splitMatch), Nat.mod_eq_of_lt hc₂]
    · rw [valAt_congr _ fun i h₁ _ => (get_writeNat _ _ _ _ i (.inr (by lia -filterFacts +splitMatch))).trans
        (get_writeNat _ _ _ _ i (.inr (by lia -filterFacts +splitMatch))), valAt_writeNat _ _ _ _ (by rw [hW]; lia -filterFacts +splitMatch),
        Nat.mod_eq_of_lt hc₃]

/-! ## Three values at once -/

/--
One limb of `z + X₀ + j X₁ + j² X₂` and the carry out, at most `14` for `j ≤ 3`, where `X₁` and `X₂` are `0` past their `l₁` and
`l₂` limbs.
-/
@[inline, expose] public def eval3Step (x : A) (o₀ o₁ o₂ l₁ l₂ n : USize) (h₀ : LoopBound x o₀ n)
    (h₁ : LoopBound x o₁ l₁) (h₂ : LoopBound x o₂ l₂) (j j₂ : L) (t : USize) (h : t < n)
    (z c : L) : L × L :=
  let a₀ := R.uget x (o₀ + t) (h₀.uset_bound h)
  let a₁ := if h' : t < l₁ then R.uget x (o₁ + t) (h₁.uset_bound h') else R.zero
  let a₂ := if h' : t < l₂ then R.uget x (o₂ + t) (h₂.uset_bound h') else R.zero
  let p := R.mulAdd2 a₁ j a₀ c
  let q := R.mulAdd2 a₂ j₂ p.1 z
  (q.1, R.add p.2 q.2)

/-- `FFT.incrAt` from limb `j` of a window given by its `Nat` bounds. -/
@[inline, expose] public def incrWin (d : A) (o len j : Nat) (c : L) : A :=
  if h : winOK d o len = true then
    (FFT.incrAt d o.toUSize len.toUSize (winOK_spec h).2.2.2 j.toUSize c).1
  else d

/-- The values at `1`, `2` and `3` of the three pieces of `X`, in one pass. -/
public def evals3K (x : A) (xo xl k : Nat) : A :=
  let e := R.zeros (3 * (k + 1))
  let n := min k xl
  let l₁ := min k (xl - k)
  let l₂ := min k (xl - 2 * k)
  if h : winOK e 0 (k + 1) = true ∧ winOK e (k + 1) (k + 1) = true ∧
      winOK e (2 * (k + 1)) (k + 1) = true ∧ winOK x xo n = true ∧ winOK x (xo + k) l₁ = true ∧
      winOK x (xo + 2 * k) l₂ = true then
    have e₀ := winOK_spec h.1
    have e₁ := winOK_spec h.2.1
    have e₂ := winOK_spec h.2.2.1
    have hx₀ := winOK_spec h.2.2.2.1
    have hx₁ := winOK_spec h.2.2.2.2.1
    have hx₂ := winOK_spec h.2.2.2.2.2
    have hn : n.toUSize.toNat ≤ (k + 1).toUSize.toNat := by
      rw [hx₀.2.2.1, e₀.2.2.1]; lia -filterFacts +splitMatch
    F.fold3Then n.toUSize
      (eval3Step x xo.toUSize (xo + k).toUSize (xo + 2 * k).toUSize l₁.toUSize l₂.toUSize n.toUSize
        hx₀.2.2.2 hx₁.2.2.2 hx₂.2.2.2 R.one R.one)
      (eval3Step x xo.toUSize (xo + k).toUSize (xo + 2 * k).toUSize l₁.toUSize l₂.toUSize n.toUSize
        hx₀.2.2.2 hx₁.2.2.2 hx₂.2.2.2 (R.ofUSize 2) (R.ofUSize 4))
      (eval3Step x xo.toUSize (xo + k).toUSize (xo + 2 * k).toUSize l₁.toUSize l₂.toUSize n.toUSize
        hx₀.2.2.2 hx₁.2.2.2 hx₂.2.2.2 (R.ofUSize 3) (R.ofUSize 9))
      e (0 : Nat).toUSize (k + 1).toUSize (2 * (k + 1)).toUSize (bound_le e₀.2.2.2 hn)
      (bound_le e₁.2.2.2 (by rw [e₁.2.2.1]; rw [e₀.2.2.1] at hn; exact hn))
      (bound_le e₂.2.2.2 (by rw [e₂.2.2.1]; rw [e₀.2.2.1] at hn; exact hn)) 0 R.zero R.zero R.zero
      fun arr _ c₁ c₂ c₃ =>
        incrWin (incrWin (incrWin arr 0 (k + 1) n c₁) (k + 1) (k + 1) n c₂) (2 * (k + 1)) (k + 1) n
          c₃
  else
    let v := fun j => valAt x xo (min k xl) + j * valAt x (xo + k) (min k (xl - k)) +
      j ^ 2 * valAt x (xo + 2 * k) (min k (xl - 2 * k))
    let e := writeNat e 0 (k + 1) (v 1)
    let e := writeNat e (k + 1) (k + 1) (v 2)
    writeNat e (2 * (k + 1)) (k + 1) (v 3)

omit F in
/-- The law of `eval3Step`, with its carry at most `14`. -/
private theorem eval3Step_law (hw : 32 ≤ LA.w) (x : A) (o₀ o₁ o₂ l₁ l₂ n : USize)
    (h₀ : LoopBound x o₀ n) (h₁ : LoopBound x o₁ l₁) (h₂ : LoopBound x o₂ l₂) (j j₂ : L)
    (hj : LA.val j ≤ 3) (hj₂ : LA.val j₂ ≤ 9) (t : USize) (h : t < n) (z c : L)
    (hc : LA.val c ≤ 14) :
    LA.val (eval3Step x o₀ o₁ o₂ l₁ l₂ n h₀ h₁ h₂ j j₂ t h z c).2 ≤ 14 ∧
      LA.val (eval3Step x o₀ o₁ o₂ l₁ l₂ n h₀ h₁ h₂ j j₂ t h z c).1 +
          2 ^ LA.w * LA.val (eval3Step x o₀ o₁ o₂ l₁ l₂ n h₀ h₁ h₂ j j₂ t h z c).2 =
        LA.val z + (LA.val (LA.get x (o₀.toNat + t.toNat)) +
          LA.val j * (if t.toNat < l₁.toNat then LA.val (LA.get x (o₁.toNat + t.toNat)) else 0) +
          LA.val j₂ * (if t.toNat < l₂.toNat then LA.val (LA.get x (o₂.toNat + t.toNat)) else 0)) +
          LA.val c := by
  have hW : 16 ≤ 2 ^ LA.w :=
    calc 16 = 2 ^ 4 := rfl
      _ ≤ 2 ^ LA.w := Nat.pow_le_pow_right (by decide) (by lia -filterFacts +splitMatch)
  have hx : R.uget x (o₀ + t) (h₀.uset_bound h) = LA.get x (o₀.toNat + t.toNat) := by
    rw [R.uget_eq, h₀.toNat_add h]
  have hy : ∀ (o l : USize) (hl : LoopBound x o l),
      LA.val (if h' : t < l then R.uget x (o + t) (hl.uset_bound h') else R.zero) =
        if t.toNat < l.toNat then LA.val (LA.get x (o.toNat + t.toNat)) else 0 := by
    intro o l hl
    by_cases h' : t < l
    · have e := USize.lt_iff_toNat_lt.1 h'
      simp only [h', e, ↓reduceDIte, ↓reduceIte, R.uget_eq, hl.toNat_add h']
    · have e : ¬ t.toNat < l.toNat := fun e => h' (USize.lt_iff_toNat_lt.2 e)
      simp only [h', e, ↓reduceDIte, ↓reduceIte, R.val_zero]
  simp only [eval3Step]
  rw [← hy o₁ l₁ h₁, ← hy o₂ l₂ h₂, ← hx]
  generalize (if h' : t < l₁ then R.uget x (o₁ + t) (h₁.uset_bound h') else R.zero) = a₁
  generalize (if h' : t < l₂ then R.uget x (o₂ + t) (h₂.uset_bound h') else R.zero) = a₂
  generalize R.uget x (o₀ + t) (h₀.uset_bound h) = a₀
  have m := R.val_mulAdd2 a₁ j a₀ c
  generalize R.mulAdd2 a₁ j a₀ c = p at m ⊢
  have m' := R.val_mulAdd2 a₂ j₂ p.1 z
  generalize R.mulAdd2 a₂ j₂ p.1 z = q at m' ⊢
  rw [R.val_add]
  have l₀ := LA.val_lt a₀
  have l₁ := LA.val_lt a₁
  have l₂ := LA.val_lt a₂
  have lz := LA.val_lt z
  have lp := LA.val_lt p.1
  generalize 2 ^ LA.w = W at *
  generalize LA.val p.1 = lo at *
  generalize LA.val p.2 = hi at *
  generalize LA.val q.1 = o at *
  generalize LA.val q.2 = hq at *
  have b₁ : LA.val a₁ * LA.val j ≤ 3 * W := by
    calc LA.val a₁ * LA.val j ≤ W * 3 := Nat.mul_le_mul (by lia -filterFacts +splitMatch) hj
      _ = 3 * W := Nat.mul_comm _ _
  have b₂ : LA.val a₂ * LA.val j₂ ≤ 9 * W := by
    calc LA.val a₂ * LA.val j₂ ≤ W * 9 := Nat.mul_le_mul (by lia -filterFacts +splitMatch) hj₂
      _ = 9 * W := Nat.mul_comm _ _
  have hhi : hi < 5 := Nat.lt_of_mul_lt_mul_left (show W * hi < W * 5 by lia -filterFacts +splitMatch)
  have hhq : hq < 11 := Nat.lt_of_mul_lt_mul_left (show W * hq < W * 11 by lia -filterFacts +splitMatch)
  have hs : hi + hq ≤ 14 := by lia -filterFacts +splitMatch
  rw [Nat.mod_eq_of_lt (by lia -filterFacts +splitMatch : hi + hq < W)]
  refine ⟨hs, ?_⟩
  rw [Nat.mul_add, Nat.mul_comm (LA.val j), Nat.mul_comm (LA.val j₂)]
  lia -filterFacts +splitMatch

omit F in
/--
The carry pass of a window, after a first pass over its low `n` limbs whose value and carry `c`
make `S`, and whose high limbs are zero, gives `S` when it fits in the window.
-/
private theorem carry_win (X : A) (o len n S : Nat) (c : L) (hn : n ≤ len)
    (hw : winOK X o len = true) (a₃ : valAt X o n + 2 ^ (LA.w * n) * LA.val c = S)
    (hhigh : valAt X (o + n) (len - n) = 0) (hS : S < 2 ^ (LA.w * len)) :
    LA.size (incrWin X o len n c) = LA.size X ∧
      (∀ i, (i < o ∨ o + len ≤ i) → LA.get (incrWin X o len n c) i = LA.get X i) ∧
      valAt (incrWin X o len n c) o len = S := by
  obtain ⟨-, e₁, e₂, hb⟩ := winOK_spec hw
  have e₄ : n.toUSize.toNat = n := by
    rw [← e₂] at hn; simp only [winOK, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact toNat_toUSize' (by lia -filterFacts +splitMatch)
  unfold incrWin
  simp only [hw, ↓reduceDIte]
  obtain ⟨b₁, b₂, b₃⟩ := FFT.incrAt_spec X o.toUSize len.toUSize (winOK_spec hw).2.2.2 n.toUSize c
  generalize FFT.incrAt X o.toUSize len.toUSize (winOK_spec hw).2.2.2 n.toUSize c = q at b₁ b₂ b₃ ⊢
  rw [e₁, e₂, e₄, hhigh, Nat.zero_add] at b₃
  rw [e₁, e₂, e₄] at b₂
  refine ⟨b₁, fun i hi => b₂ i (by lia -filterFacts +splitMatch), ?_⟩
  have hlow : valAt q.1 o n = valAt X o n :=
    valAt_congr _ fun i _ hi => b₂ i (.inl (by lia -filterFacts +splitMatch))
  have hsplit : valAt q.1 o len = valAt q.1 o n + 2 ^ (LA.w * n) * valAt q.1 (o + n) (len - n) := by
    rw [← valAt_add, Nat.add_sub_cancel' hn]
  have hpow : 2 ^ (LA.w * len) = 2 ^ (LA.w * n) * 2 ^ (LA.w * (len - n)) := by
    rw [← Nat.pow_add]; congr 1; rw [← Nat.mul_add, Nat.add_sub_cancel' hn]
  rw [hsplit, hlow]
  rw [hpow] at hS
  generalize valAt q.1 (o + n) (len - n) = Qh at b₃ ⊢
  generalize LA.val q.2 = c₂ at b₃
  generalize LA.val c = c₁ at a₃ b₃
  generalize valAt X o n = Xl at a₃ ⊢
  generalize 2 ^ (LA.w * n) = P at *
  generalize 2 ^ (LA.w * (len - n)) = H at *
  -- The carry out is zero, since `S` fits.
  have hc₂ : c₂ = 0 := by
    rcases Nat.eq_zero_or_pos c₂ with h | h
    · exact h
    · exfalso
      have : H ≤ H * c₂ := Nat.le_mul_of_pos_right _ h
      have : P * H ≤ P * c₁ := by
        calc P * H ≤ P * (Qh + H * c₂) := Nat.mul_le_mul_left _ (by lia -filterFacts +splitMatch)
          _ = P * c₁ := by rw [b₃]
      lia -filterFacts +splitMatch
  subst hc₂
  have : P * Qh = P * c₁ := by rw [← b₃]; simp
  lia -filterFacts +splitMatch

omit R F in
/-- The value of three pieces at `j ≤ 3` fits in `k + 1` limbs. -/
private theorem evals3_lt (hw : 32 ≤ LA.w) (x : A) (xo xl k j : Nat) (hj : j ≤ 3) :
    valAt x xo (min k xl) + j * valAt x (xo + k) (min k (xl - k)) +
      j ^ 2 * valAt x (xo + 2 * k) (min k (xl - 2 * k)) < 2 ^ (LA.w * (k + 1)) := by
  have hW : 16 ≤ 2 ^ LA.w :=
    calc 16 = 2 ^ 4 := rfl
      _ ≤ 2 ^ LA.w := Nat.pow_le_pow_right (by decide) (by lia -filterFacts +splitMatch)
  have hb : ∀ o l, l ≤ k → valAt x o l < 2 ^ (LA.w * k) := fun o l hl =>
    Nat.lt_of_lt_of_le (valAt_lt x o l) (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hl))
  have a₀ := hb xo (min k xl) (Nat.min_le_left _ _)
  have a₁ := hb (xo + k) (min k (xl - k)) (Nat.min_le_left _ _)
  have a₂ := hb (xo + 2 * k) (min k (xl - 2 * k)) (Nat.min_le_left _ _)
  rw [Nat.mul_succ, Nat.pow_add]
  have hj2 : j ^ 2 ≤ 9 := by
    calc j ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left hj 2
      _ = 9 := rfl
  generalize 2 ^ (LA.w * k) = K at *
  generalize 2 ^ LA.w = W at *
  have : j * valAt x (xo + k) (min k (xl - k)) ≤ 3 * K := Nat.mul_le_mul hj (by lia -filterFacts +splitMatch)
  have : j ^ 2 * valAt x (xo + 2 * k) (min k (xl - 2 * k)) ≤ 9 * K := Nat.mul_le_mul hj2 (by lia -filterFacts +splitMatch)
  have : 16 * K ≤ K * W := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hW
  lia -filterFacts +splitMatch

public theorem evals3K_spec (hw : 32 ≤ LA.w) (x : A) (xo xl k : Nat) :
    LA.size (evals3K x xo xl k) = 3 * (k + 1) ∧
      ∀ j, 1 ≤ j → j ≤ 3 → valAt (evals3K x xo xl k) ((j - 1) * (k + 1)) (k + 1) =
        valAt x xo (min k xl) + j * valAt x (xo + k) (min k (xl - k)) +
          j ^ 2 * valAt x (xo + 2 * k) (min k (xl - 2 * k)) := by
  have hW : 16 ≤ 2 ^ LA.w :=
    calc 16 = 2 ^ 4 := rfl
      _ ≤ 2 ^ LA.w := Nat.pow_le_pow_right (by decide) (by lia -filterFacts +splitMatch)
  have hv2 : LA.val (R.ofUSize (2 : USize)) = 2 := by
    rw [R.val_ofUSize, show (2 : USize).toNat = 2 from toNat_toUSize' (n := 2) (by decide),
      Nat.mod_eq_of_lt (by lia -filterFacts +splitMatch)]
  have hv3 : LA.val (R.ofUSize (3 : USize)) = 3 := by
    rw [R.val_ofUSize, show (3 : USize).toNat = 3 from toNat_toUSize' (n := 3) (by decide),
      Nat.mod_eq_of_lt (by lia -filterFacts +splitMatch)]
  have hv4 : LA.val (R.ofUSize (4 : USize)) = 4 := by
    rw [R.val_ofUSize, show (4 : USize).toNat = 4 from toNat_toUSize' (n := 4) (by decide),
      Nat.mod_eq_of_lt (by lia -filterFacts +splitMatch)]
  have hv9 : LA.val (R.ofUSize (9 : USize)) = 9 := by
    rw [R.val_ofUSize, show (9 : USize).toNat = 9 from toNat_toUSize' (n := 9) (by decide),
      Nat.mod_eq_of_lt (by lia -filterFacts +splitMatch)]
  have hz : ∀ o l, valAt (R.zeros (3 * (k + 1))) o l = 0 :=
    fun _ _ => valAt_eq_zero _ fun i _ _ => R.val_get_zeros _ i
  have hsz := R.size_zeros (3 * (k + 1))
  have hlt := evals3_lt hw x xo xl k
  unfold evals3K
  dsimp only
  split
  · rename_i hh
    obtain ⟨-, e₀, eK, -⟩ := winOK_spec hh.1
    obtain ⟨-, e₁, -, -⟩ := winOK_spec hh.2.1
    obtain ⟨-, e₂, -, -⟩ := winOK_spec hh.2.2.1
    obtain ⟨-, ex₀, en, -⟩ := winOK_spec hh.2.2.2.1
    obtain ⟨-, ex₁, el₁, -⟩ := winOK_spec hh.2.2.2.2.1
    obtain ⟨-, ex₂, el₂, -⟩ := winOK_spec hh.2.2.2.2.2
    rw [F.fold3Then_eq, foldUInPlace3Then]
    let G : L → L → Nat → Nat := fun j j₂ t =>
      LA.val (LA.get x (xo.toUSize.toNat + t)) +
        LA.val j * (if t < (min k (xl - k)).toUSize.toNat then
          LA.val (LA.get x ((xo + k).toUSize.toNat + t)) else 0) +
        LA.val j₂ * (if t < (min k (xl - 2 * k)).toUSize.toNat then
          LA.val (LA.get x ((xo + 2 * k).toUSize.toNat + t)) else 0)
    obtain ⟨f₀, -, -, -, f₁, f₂, f₃, f₄⟩ := foldUInPlace3_spec (min k xl).toUSize _ _ _
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (G R.one R.one) (G (R.ofUSize 2) (R.ofUSize 4))
      (G (R.ofUSize 3) (R.ofUSize 9)) (fun c => LA.val c) (fun _ => 0) (fun c => LA.val c)
      (fun _ => 0) (fun c => LA.val c) (fun _ => 0)
      (fun c => LA.val c ≤ 14) (fun c => LA.val c ≤ 14) (fun c => LA.val c ≤ 14)
      (fun t h z c hc => (eval3Step_law hw x xo.toUSize (xo + k).toUSize (xo + 2 * k).toUSize
          (min k (xl - k)).toUSize (min k (xl - 2 * k)).toUSize (min k xl).toUSize
          (winOK_spec hh.2.2.2.1).2.2.2 (winOK_spec hh.2.2.2.2.1).2.2.2
          (winOK_spec hh.2.2.2.2.2).2.2.2 R.one R.one (by rw [R.val_one]; lia -filterFacts +splitMatch) (by rw [R.val_one]; lia -filterFacts +splitMatch) t h z c hc).1)
      (fun t h z c hc => (eval3Step_law hw x xo.toUSize (xo + k).toUSize (xo + 2 * k).toUSize
          (min k (xl - k)).toUSize (min k (xl - 2 * k)).toUSize (min k xl).toUSize
          (winOK_spec hh.2.2.2.1).2.2.2 (winOK_spec hh.2.2.2.2.1).2.2.2
          (winOK_spec hh.2.2.2.2.2).2.2.2 (R.ofUSize 2) (R.ofUSize 4) (by rw [hv2]; lia -filterFacts +splitMatch) (by rw [hv4]; lia -filterFacts +splitMatch) t h z c hc).1)
      (fun t h z c hc => (eval3Step_law hw x xo.toUSize (xo + k).toUSize (xo + 2 * k).toUSize
          (min k (xl - k)).toUSize (min k (xl - 2 * k)).toUSize (min k xl).toUSize
          (winOK_spec hh.2.2.2.1).2.2.2 (winOK_spec hh.2.2.2.2.1).2.2.2
          (winOK_spec hh.2.2.2.2.2).2.2.2 (R.ofUSize 3) (R.ofUSize 9) (by rw [hv3]; lia -filterFacts +splitMatch) (by rw [hv9]; lia -filterFacts +splitMatch) t h z c hc).1)
      (fun t h z c hc => by
        have := (eval3Step_law hw x xo.toUSize (xo + k).toUSize (xo + 2 * k).toUSize
          (min k (xl - k)).toUSize (min k (xl - 2 * k)).toUSize (min k xl).toUSize
          (winOK_spec hh.2.2.2.1).2.2.2 (winOK_spec hh.2.2.2.2.1).2.2.2
          (winOK_spec hh.2.2.2.2.2).2.2.2 R.one R.one (by rw [R.val_one]; lia -filterFacts +splitMatch) (by rw [R.val_one]; lia -filterFacts +splitMatch) t h z c hc).2
        simp only [G, Nat.mul_zero, Nat.add_zero]
        exact this)
      (fun t h z c hc => by
        have := (eval3Step_law hw x xo.toUSize (xo + k).toUSize (xo + 2 * k).toUSize
          (min k (xl - k)).toUSize (min k (xl - 2 * k)).toUSize (min k xl).toUSize
          (winOK_spec hh.2.2.2.1).2.2.2 (winOK_spec hh.2.2.2.2.1).2.2.2
          (winOK_spec hh.2.2.2.2.2).2.2.2 (R.ofUSize 2) (R.ofUSize 4) (by rw [hv2]; lia -filterFacts +splitMatch) (by rw [hv4]; lia -filterFacts +splitMatch) t h z c hc).2
        simp only [G, Nat.mul_zero, Nat.add_zero]
        exact this)
      (fun t h z c hc => by
        have := (eval3Step_law hw x xo.toUSize (xo + k).toUSize (xo + 2 * k).toUSize
          (min k (xl - k)).toUSize (min k (xl - 2 * k)).toUSize (min k xl).toUSize
          (winOK_spec hh.2.2.2.1).2.2.2 (winOK_spec hh.2.2.2.2.1).2.2.2
          (winOK_spec hh.2.2.2.2.2).2.2.2 (R.ofUSize 3) (R.ofUSize 9) (by rw [hv3]; lia -filterFacts +splitMatch) (by rw [hv9]; lia -filterFacts +splitMatch) t h z c hc).2
        simp only [G, Nat.mul_zero, Nat.add_zero]
        exact this)
      (R.zeros (3 * (k + 1))) (0 : Nat).toUSize (k + 1).toUSize (2 * (k + 1)).toUSize _ _ _
      (by rw [e₀, e₁, en]; lia -filterFacts +splitMatch) (by rw [e₀, e₂, en]; lia -filterFacts +splitMatch) (by rw [e₁, e₂, en]; lia -filterFacts +splitMatch)
      0 R.zero R.zero R.zero (by rw [R.val_zero]; lia -filterFacts +splitMatch) (by rw [R.val_zero]; lia -filterFacts +splitMatch)
      (by rw [R.val_zero]; lia -filterFacts +splitMatch)
    have hG : ∀ (j j₂ : L) (a b : Nat), LA.val j = a → LA.val j₂ = b →
        wsum LA.w (G j j₂) 0 (min k xl) =
          valAt x xo (min k xl) + a * valAt x (xo + k) (min k (xl - k)) +
            b * valAt x (xo + 2 * k) (min k (xl - 2 * k)) := by
      intro j j₂ a b ha hb
      simp only [G, ha, hb]
      rw [wsum_add_mul LA.w (fun t => LA.val (LA.get x (xo.toUSize.toNat + t)) +
          a * (if t < (min k (xl - k)).toUSize.toNat then
            LA.val (LA.get x ((xo + k).toUSize.toNat + t)) else 0)),
        wsum_add_mul, wsum_get, wsum_pad _ _ _ _ _ (by rw [el₁]; lia -filterFacts +splitMatch),
        wsum_pad _ _ _ _ _ (by rw [el₂]; lia -filterFacts +splitMatch), ex₀, ex₁, ex₂, el₁, el₂]
      simp only [Nat.add_zero, Nat.sub_zero]
    simp only [USize.toNat_zero, Nat.add_zero, Nat.sub_zero, e₀, e₁, e₂, en, R.val_zero,
      wsum_zero, Nat.mul_zero, hz] at f₂ f₃ f₄
    rw [hG _ _ 1 1 R.val_one R.val_one] at f₂
    rw [hG _ _ 2 4 hv2 hv4] at f₃
    rw [hG _ _ 3 9 hv3 hv9] at f₄
    generalize foldUInPlace3 (min k xl).toUSize _ _ _ (R.zeros (3 * (k + 1))) _ _ _ _ _ _ 0
      R.zero R.zero R.zero = X at f₀ f₁ f₂ f₃ f₄ ⊢
    have ok : ∀ Y : A, LA.size Y = LA.size (R.zeros (3 * (k + 1))) → ∀ o,
        winOK (R.zeros (3 * (k + 1))) o (k + 1) = true → winOK Y o (k + 1) = true :=
      fun Y hY o h => by unfold winOK at h ⊢; rw [hY]; exact h
    have hn : min k xl ≤ k + 1 := by lia -filterFacts +splitMatch
    have hX : ∀ i, min k xl ≤ i → (i < k + 1 ∨ k + 1 + min k xl ≤ i) →
        (i < 2 * (k + 1) ∨ 2 * (k + 1) + min k xl ≤ i) → LA.val (LA.get X.1 i) = 0 :=
      fun i h₁ h₂ h₃ => by
        rw [f₁ i (by rw [e₀, en]; lia -filterFacts +splitMatch) (by rw [e₁, en]; lia -filterFacts +splitMatch) (by rw [e₂, en]; lia -filterFacts +splitMatch)]
        exact R.val_get_zeros _ i
    -- The first window.
    obtain ⟨y₁, y₂, y₃⟩ := carry_win X.1 0 (k + 1) (min k xl) _ X.2.1 hn (ok _ f₀ _ hh.1)
      (by simpa using f₂)
      (valAt_eq_zero _ fun i h₁ h₂ => hX i (by lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch)) (hlt 1 (by lia -filterFacts +splitMatch))
    generalize incrWin X.1 0 (k + 1) (min k xl) X.2.1 = Y₁ at y₁ y₂ y₃ ⊢
    have hY₁ : ∀ i, k + 1 ≤ i → LA.get Y₁ i = LA.get X.1 i := fun i hi => y₂ i (.inr (by lia -filterFacts +splitMatch))
    obtain ⟨z₁, z₂, z₃⟩ := carry_win Y₁ (k + 1) (k + 1) (min k xl) _ X.2.2.1 hn
      (ok _ (y₁.trans f₀) _ hh.2.1)
      (by rw [valAt_congr _ fun i h₁ _ => hY₁ i h₁]; simpa using f₃)
      (valAt_eq_zero _ fun i h₁ h₂ => by rw [hY₁ i (by lia -filterFacts +splitMatch)]; exact hX i (by lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch))
      (hlt 2 (by lia -filterFacts +splitMatch))
    generalize incrWin Y₁ (k + 1) (k + 1) (min k xl) X.2.2.1 = Y₂ at z₁ z₂ z₃ ⊢
    have hY₂ : ∀ i, 2 * (k + 1) ≤ i → LA.get Y₂ i = LA.get X.1 i :=
      fun i hi => (z₂ i (.inr (by lia -filterFacts +splitMatch))).trans (hY₁ i (by lia -filterFacts +splitMatch))
    obtain ⟨u₁, u₂, u₃⟩ := carry_win Y₂ (2 * (k + 1)) (k + 1) (min k xl) _ X.2.2.2 hn
      (ok _ (z₁.trans (y₁.trans f₀)) _ hh.2.2.1)
      (by rw [valAt_congr _ fun i h₁ _ => hY₂ i h₁]; simpa using f₄)
      (valAt_eq_zero _ fun i h₁ h₂ => by rw [hY₂ i (by lia -filterFacts +splitMatch)]; exact hX i (by lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch) (by lia -filterFacts +splitMatch))
      (hlt 3 (by lia -filterFacts +splitMatch))
    generalize incrWin Y₂ (2 * (k + 1)) (k + 1) (min k xl) X.2.2.2 = Y₃ at u₁ u₂ u₃ ⊢
    refine ⟨u₁.trans (z₁.trans (y₁.trans (f₀.trans hsz))), fun j h₁ h₂ => ?_⟩
    obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by lia -filterFacts +splitMatch
    · rw [show (1 - 1) * (k + 1) = 0 by simp, ← y₃,
        valAt_congr _ fun i _ _ => (u₂ i (.inl (by lia -filterFacts +splitMatch))).trans (z₂ i (.inl (by lia -filterFacts +splitMatch)))]
    · rw [show (2 - 1) * (k + 1) = k + 1 by simp, ← z₃,
        valAt_congr _ fun i _ _ => u₂ i (.inl (by lia -filterFacts +splitMatch))]
    · rw [show (3 - 1) * (k + 1) = 2 * (k + 1) by simp, u₃]
  · have hw₀ : 0 + (k + 1) ≤ LA.size (R.zeros (3 * (k + 1))) := by rw [hsz]; lia -filterFacts +splitMatch
    obtain ⟨w₁, v₁⟩ := fallback _ 0 (k + 1) _ hw₀ (hlt 1 (by lia -filterFacts +splitMatch))
    generalize writeNat (R.zeros (3 * (k + 1))) 0 (k + 1) _ = D₁ at w₁ v₁ ⊢
    obtain ⟨w₂, v₂⟩ := fallback D₁ (k + 1) (k + 1) _ (by rw [w₁.1, hsz]; lia -filterFacts +splitMatch) (hlt 2 (by lia -filterFacts +splitMatch))
    generalize writeNat D₁ (k + 1) (k + 1) _ = D₂ at w₂ v₂ ⊢
    obtain ⟨w₃, v₃⟩ := fallback D₂ (2 * (k + 1)) (k + 1) _ (by rw [w₂.1, w₁.1, hsz]; lia -filterFacts +splitMatch)
      (hlt 3 (by lia -filterFacts +splitMatch))
    generalize writeNat D₂ (2 * (k + 1)) (k + 1) _ = D₃ at w₃ v₃ ⊢
    refine ⟨w₃.1.trans (w₂.1.trans (w₁.1.trans hsz)), fun j h₁ h₂ => ?_⟩
    obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by lia -filterFacts +splitMatch
    · rw [show (1 - 1) * (k + 1) = 0 by simp, w₃.valAt_eq (by lia -filterFacts +splitMatch), w₂.valAt_eq (by lia -filterFacts +splitMatch), v₁]
    · rw [show (2 - 1) * (k + 1) = k + 1 by simp, w₃.valAt_eq (by lia -filterFacts +splitMatch), v₂]
    · rw [show (3 - 1) * (k + 1) = 2 * (k + 1) by simp, v₃]

/-- The operations of the Karatsuba and Toom methods: the kernels of this file and `ToomBase`. -/
public instance toomOpsW [B : ToomBase A L] : ToomOps A L where
  w_ge := B.w_ge
  zeros := R.zeros
  size_zeros := R.size_zeros
  val_get_zeros := R.val_get_zeros
  addInto := addIntoK
  addInto_spec := addIntoK_spec
  subInto := subIntoK
  subInto_spec := subIntoK_spec
  addMulInto := addMulIntoK
  addMulInto_spec := addMulIntoK_spec
  subMulInto := subMulIntoK
  subMulInto_spec := subMulIntoK_spec
  subMulWin := subMulWinK
  subMulWin_spec d o len so sl v hw hsw hds hsl hvw hv := subMulWinK_spec d o len so sl v hw hsw hds hsl hvw hv
  evals3 := evals3K
  evals3_spec := evals3K_spec B.w_ge
  sub3Lin := sub3LinK
  sub3Lin_spec := sub3LinK_spec
  sub3Chain := sub3ChainK
  sub3Chain_spec := sub3ChainK_spec
  toom3Stage := toom3StageK
  toom3Stage_spec W n c₁ c₂ c₃ := toom3StageK_spec W n c₁ c₂ c₃ B.w_ge
  shlTop := shlTopK
  shlTop_spec := shlTopK_spec
  shr := shrK
  shr_spec := shrK_spec
  divExact := divExactK
  divExact_spec := divExactK_spec
  zeroInto := zeroIntoK
  zeroInto_spec := zeroIntoK_spec
  sum x xo xl y yo yl := sumK (R.zeros (xl + 1)) x xo xl y yo yl
  sum_spec x xo xl y yo yl hyl := sumK_spec _ x xo xl y yo yl hyl (R.size_zeros _)
    (R.val_get_zeros _)
  mid := B.mid
  mid_spec := B.mid_spec
  mulBase := B.mulBase
  mulBase_spec := B.mulBase_spec
  sqrBase := B.sqrBase
  sqrBase_spec := B.sqrBase_spec

end MPN.Toom
