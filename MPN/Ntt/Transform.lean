/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais, Kim Morrison
-/
module

public import MPN.Ntt.Word

/-!
# Number-theoretic transforms modulo one prime

The twiddle tables and the forward and inverse radix-4 transforms modulo one prime, in place in an
array of limbs. The transform is the reduction tree of `x^L - 1`: a block of length `2m` that holds
a polynomial modulo `x^(2m) - ζ²` is split into its residues modulo `x^m - ζ` and `x^m + ζ` by the
butterfly `(u, v) ↦ (u + ζ v, u - ζ v)`, with the twiddle `ζ` of block `j` at every level entry `j`
of one table. The inverse butterfly `(u, v) ↦ (u + v, (u - v) ζ⁻¹)` undoes a butterfly up to a
factor `2`. Residues are kept lazily reduced: below `4p` forward and below `2p` inverse.

From the transforms of Kim Morrison's draft of big numbers for Lean core (kim-em/lean4,
`bignum-refactor`), at any limb width.
-/

set_option linter.unusedSectionVars false

namespace MPN

namespace Ntt

variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L]

/-! ## Twiddle tables -/

/-- `t[s + j] := t[j] c` for `j < s`. -/
@[expose, specialize] public def twFill (p pinv c : L) (t : A) (hf : Fits t) (s : USize)
    (hs : s.toNat + s.toNat ≤ LA.size t) (j : USize) : A :=
  if h : j < s then
    have hj := USize.lt_iff_toNat_lt.mp h
    have e : (s + j).toNat = s.toNat + j.toNat := hf.add (by omega)
    twFill p pinv c (R.uset t (s + j) (red (A := A) p (mont (A := A) p pinv (R.uget t j (by omega)) c))
      (by omega)) (hf.uset ..) s (by rw [R.size_uset]; omega) (j + 1)
  else t
termination_by s.toNat - j.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[simp] public theorem size_twFill (p pinv c : L) (t : A) (hf s hs j) :
    LA.size (twFill p pinv c t hf s hs j) = LA.size t := by
  fun_induction twFill p pinv c t hf s hs j <;> simp_all +zetaDelta [R.size_uset]

public theorem fits_twFill (p pinv c : L) (t : A) (hf s hs j) :
    Fits (twFill p pinv c t hf s hs j) := by
  unfold Fits; rw [size_twFill]; exact hf

/--
Fills `t[s, 2s)` from `t[0, s)` for `s = 2^l, 2^(l+1), …` while `2s ≤ t.size`, with the factor
`w^(2^(e - l))` at `s = 2^l`.
-/
@[expose, specialize] public def twLoop (p pinv w : L) (e : Nat) (t : A) (hf : Fits t) (s : USize)
    (hs : 0 < s.toNat) (l : Nat) : A :=
  if h : s.toNat + s.toNat ≤ LA.size t then
    have e2 : (s + s).toNat = s.toNat + s.toNat := hf.add (by omega)
    twLoop p pinv w e (twFill p pinv (sqrN (A := A) p pinv w (e - l)) t hf s h 0)
      (fits_twFill ..) (s + s) (by omega) (l + 1)
  else t
termination_by LA.size t - s.toNat
decreasing_by rw [size_twFill]; omega

@[simp] public theorem size_twLoop (p pinv w : L) (e : Nat) (t : A) (hf s hs l) :
    LA.size (twLoop p pinv w e t hf s hs l) = LA.size t := by
  fun_induction twLoop p pinv w e t hf s hs l <;> simp_all

/--
The twiddle table of length `half = L / 2` for the root `wL` of order `L = 2^k` (Montgomery
forms): `t[0] = one`, `t[s + j] = t[j] wL^(L / 4s)`.
-/
@[inline, expose] public def twTable (p pinv one wL : L) (k : Nat) (half : USize)
    (h : half.toNat * 16 + 16 < USize.size) (h1 : 0 < half.toNat) : A :=
  twLoop p pinv wL (k - 2) (R.uset (R.zeros half.toNat) 0 one (by rw [R.size_zeros]; simp; omega))
    (by unfold Fits; rw [R.size_uset, R.size_zeros]; exact h) 1
    (by simp) 0

@[simp] public theorem size_twTable (p pinv one wL : L) (k : Nat) (half : USize) (h h1) :
    LA.size (twTable (A := A) p pinv one wL k half h h1) = half.toNat := by
  simp [twTable, R.size_uset, R.size_zeros]

/-! ## The forward transform -/

/-- Two forward levels on the entries `i0, i1, i2, i3` of a quarter, with the twiddle `z` of the
block and `z0`, `z1` of its halves. -/
@[inline, expose] public def fwdQuad (p pinv z z0 z1 : L) (a : A) (i0 i1 i2 i3 : USize)
    (h0 : i0.toNat < LA.size a) (h1 : i1.toNat < LA.size a) (h2 : i2.toNat < LA.size a)
    (h3 : i3.toNat < LA.size a) : A :=
  let p2 := R.add p p
  let u := red (A := A) p2 (R.uget a i0 h0)
  let v := mont (A := A) p pinv (R.uget a i2 h2) z
  let b0 := R.add u v
  let b2 := R.add (R.sub u v) p2
  let u' := red (A := A) p2 (R.uget a i1 h1)
  let v' := mont (A := A) p pinv (R.uget a i3 h3) z
  let b1 := R.add u' v'
  let b3 := R.add (R.sub u' v') p2
  let x := red (A := A) p2 b0
  let y := mont (A := A) p pinv b1 z0
  let x' := red (A := A) p2 b2
  let y' := mont (A := A) p pinv b3 z1
  let c₁ := R.uset a i0 (R.add x y) h0
  let c₂ := R.uset c₁ i1 (R.add (R.sub x y) p2) (by rw [R.size_uset]; exact h1)
  let c₃ := R.uset c₂ i2 (R.add x' y') (by rw [R.size_uset, R.size_uset]; exact h2)
  R.uset c₃ i3 (R.add (R.sub x' y') p2) (by rw [R.size_uset, R.size_uset, R.size_uset]; exact h3)

@[simp] public theorem size_fwdQuad (p pinv z z0 z1 : L) (a : A) (i0 i1 i2 i3 h0 h1 h2 h3) :
    LA.size (fwdQuad p pinv z z0 z1 a i0 i1 i2 i3 h0 h1 h2 h3) = LA.size a := by
  simp [fwdQuad, R.size_uset]

public theorem fits_fwdQuad (p pinv z z0 z1 : L) (a : A) (hf : Fits a) (i0 i1 i2 i3 h0 h1 h2 h3) :
    Fits (fwdQuad p pinv z z0 z1 a i0 i1 i2 i3 h0 h1 h2 h3) := by
  unfold Fits; rw [size_fwdQuad]; exact hf

/-- Undoes two levels on the entries `i0, i1, i2, i3` of a quarter. -/
@[inline, expose] public def invQuad (p pinv z z0 z1 : L) (a : A) (i0 i1 i2 i3 : USize)
    (h0 : i0.toNat < LA.size a) (h1 : i1.toNat < LA.size a) (h2 : i2.toNat < LA.size a)
    (h3 : i3.toNat < LA.size a) : A :=
  let p2 := R.add p p
  let c0 := R.uget a i0 h0
  let c1 := R.uget a i1 h1
  let c2 := R.uget a i2 h2
  let c3 := R.uget a i3 h3
  let b0 := red (A := A) p2 (R.add c0 c1)
  let b1 := mont (A := A) p pinv (R.add (R.sub c0 c1) p2) z0
  let b2 := red (A := A) p2 (R.add c2 c3)
  let b3 := mont (A := A) p pinv (R.add (R.sub c2 c3) p2) z1
  let d₁ := R.uset a i0 (red (A := A) p2 (R.add b0 b2)) h0
  let d₂ := R.uset d₁ i1 (red (A := A) p2 (R.add b1 b3)) (by rw [R.size_uset]; exact h1)
  let d₃ := R.uset d₂ i2 (mont (A := A) p pinv (R.add (R.sub b0 b2) p2) z)
    (by rw [R.size_uset, R.size_uset]; exact h2)
  R.uset d₃ i3 (mont (A := A) p pinv (R.add (R.sub b1 b3) p2) z)
    (by rw [R.size_uset, R.size_uset, R.size_uset]; exact h3)

@[simp] public theorem size_invQuad (p pinv z z0 z1 : L) (a : A) (i0 i1 i2 i3 h0 h1 h2 h3) :
    LA.size (invQuad p pinv z z0 z1 a i0 i1 i2 i3 h0 h1 h2 h3) = LA.size a := by
  simp [invQuad, R.size_uset]

public theorem fits_invQuad (p pinv z z0 z1 : L) (a : A) (hf : Fits a) (i0 i1 i2 i3 h0 h1 h2 h3) :
    Fits (invQuad p pinv z z0 z1 a i0 i1 i2 i3 h0 h1 h2 h3) := by
  unfold Fits; rw [size_invQuad]; exact hf


/-- The butterflies `(a[t], a[t + m]) ↦ (u + ζ v, u - ζ v)` for `t < hi`. -/
@[expose, specialize] public def fwdInner (p pinv z : L) (a : A) (hf : Fits a) (m hi : USize)
    (hm : hi.toNat + m.toNat ≤ LA.size a) (t : USize) : A :=
  if h : t < hi then
    have ht := USize.lt_iff_toNat_lt.mp h
    have e : (t + m).toNat = t.toNat + m.toNat := hf.add (by omega)
    let p2 := R.add p p
    let u := red (A := A) p2 (R.uget a t (by omega))
    let v := mont (A := A) p pinv (R.uget a (t + m) (by omega)) z
    let a₁ := R.uset a t (R.add u v) (by omega)
    fwdInner p pinv z (R.uset a₁ (t + m) (R.add (R.sub u v) p2) (by rw [R.size_uset]; omega))
      ((hf.uset ..).uset ..) m hi (by rw [R.size_uset, R.size_uset]; omega) (t + 1)
  else a
termination_by hi.toNat - t.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[simp] public theorem size_fwdInner (p pinv z : L) (a : A) (hf m hi hm t) :
    LA.size (fwdInner p pinv z a hf m hi hm t) = LA.size a := by
  fun_induction fwdInner p pinv z a hf m hi hm t <;> simp_all +zetaDelta [R.size_uset]

public theorem fits_fwdInner (p pinv z : L) (a : A) (hf m hi hm t) :
    Fits (fwdInner p pinv z a hf m hi hm t) := by
  unfold Fits; rw [size_fwdInner]; exact hf

/-- One level on the blocks of length `2m` from `base`, block `j` with `tw[j]`. -/
@[expose, specialize] public def fwdBlocks (p pinv : L) (a : A) (hf : Fits a) (tw : A)
    (htf : Fits tw) (m : USize) (hm : 0 < m.toNat) (hmn : m.toNat ≤ LA.size a) (base j : USize)
    (hb : base.toNat ≤ LA.size a) (_hj : j.toNat ≤ LA.size tw) : A :=
  if h : base + m + m ≤ usz a ∧ j < usz tw then
    have e : (base + m).toNat = base.toNat + m.toNat := hf.add (by omega)
    have e2 : (base + m + m).toNat = base.toNat + m.toNat + m.toNat := by
      rw [hf.add (by rw [e]; omega), e]
    have h1 : base.toNat + m.toNat + m.toNat ≤ LA.size a := by rw [← e2]; exact hf.le h.1
    have h2 : j.toNat < LA.size tw := htf.lt h.2
    fwdBlocks p pinv (fwdInner p pinv (R.uget tw j h2) a hf m (base + m) (by omega) base)
      (fits_fwdInner ..) tw htf m hm (by rw [size_fwdInner]; omega) (base + m + m) (j + 1)
      (by rw [size_fwdInner]; omega) (by rw [htf.succ (by omega)]; omega)
  else a
termination_by LA.size a - base.toNat
decreasing_by rw [size_fwdInner]; omega

@[simp] public theorem size_fwdBlocks (p pinv : L) (a : A) (hf tw htf m hm hmn base j hb hj) :
    LA.size (fwdBlocks p pinv a hf tw htf m hm hmn base j hb hj) = LA.size a := by
  fun_induction fwdBlocks p pinv a hf tw htf m hm hmn base j hb hj <;> simp_all

public theorem fits_fwdBlocks (p pinv : L) (a : A) (hf tw htf m hm hmn base j hb hj) :
    Fits (fwdBlocks p pinv a hf tw htf m hm hmn base j hb hj) := by
  unfold Fits; rw [size_fwdBlocks]; exact hf

/--
Two levels of butterflies on the quarters `a[t], a[t + h], a[t + 2h], a[t + 3h]` for `t < hi`,
with the twiddle `z` of the block and `z0`, `z1` of its halves.
-/
@[expose, specialize] public def fwd4Inner (p pinv z z0 z1 : L) (a : A) (hf : Fits a) (h hi : USize)
    (hh : hi.toNat + h.toNat + h.toNat + h.toNat ≤ LA.size a) (t : USize) : A :=
  if ht : t < hi then
    have ht := USize.lt_iff_toNat_lt.mp ht
    have e1 : (t + h).toNat = t.toNat + h.toNat := hf.add (by omega)
    have e2 : (t + h + h).toNat = t.toNat + h.toNat + h.toNat := by
      rw [hf.add (by rw [e1]; omega), e1]
    have e3 : (t + h + h + h).toNat = t.toNat + h.toNat + h.toNat + h.toNat := by
      rw [hf.add (by rw [e2]; omega), e2]
    fwd4Inner p pinv z z0 z1 (fwdQuad p pinv z z0 z1 a t (t + h) (t + h + h) (t + h + h + h)
      (by omega) (by omega) (by omega) (by omega)) (fits_fwdQuad _ _ _ _ _ _ hf ..) h hi
      (by rw [size_fwdQuad]; omega) (t + 1)
  else a
termination_by hi.toNat - t.toNat
decreasing_by rw [toNat_succ_of_lt ht]; omega

@[simp] public theorem size_fwd4Inner (p pinv z z0 z1 : L) (a : A) (hf h hi hh t) :
    LA.size (fwd4Inner p pinv z z0 z1 a hf h hi hh t) = LA.size a := by
  fun_induction fwd4Inner p pinv z z0 z1 a hf h hi hh t <;> simp_all

public theorem fits_fwd4Inner (p pinv z z0 z1 : L) (a : A) (hf h hi hh t) :
    Fits (fwd4Inner p pinv z z0 z1 a hf h hi hh t) := by
  unfold Fits; rw [size_fwd4Inner]; exact hf

/-- Two levels on the blocks of length `4h` from `base`, block `j`. -/
@[expose, specialize] public def fwd4Blocks (p pinv : L) (a : A) (hf : Fits a) (tw : A)
    (htf : Fits tw) (h : USize) (hh : 0 < h.toNat) (hhn : h.toNat ≤ LA.size a) (base j : USize)
    (hb : base.toNat ≤ LA.size a) (hj : j.toNat ≤ LA.size tw) : A :=
  if hc : base + h + h + h + h ≤ usz a ∧ j + j + 1 < usz tw then
    have e : (base + h).toNat = base.toNat + h.toNat := hf.add (by omega)
    have e2 : (base + h + h).toNat = base.toNat + h.toNat + h.toNat := by
      rw [hf.add (by rw [e]; omega), e]
    have e3 : (base + h + h + h).toNat = base.toNat + h.toNat + h.toNat + h.toNat := by
      rw [hf.add (by rw [e2]; omega), e2]
    have e4 : (base + h + h + h + h).toNat =
        base.toNat + h.toNat + h.toNat + h.toNat + h.toNat := by
      rw [hf.add (by rw [e3]; omega), e3]
    have h1 : base.toNat + h.toNat + h.toNat + h.toNat + h.toNat ≤ LA.size a := by
      rw [← e4]; exact hf.le hc.1
    have ej : (j + j).toNat = j.toNat + j.toNat := htf.add (by omega)
    have ej1 : (j + j + 1).toNat = j.toNat + j.toNat + 1 := by
      rw [toNat_succ_of_lt_size (by rw [ej]; unfold Fits at htf; omega), ej]
    have h2 : j.toNat + j.toNat + 1 < LA.size tw := by rw [← ej1]; exact htf.lt hc.2
    fwd4Blocks p pinv (fwd4Inner p pinv (R.uget tw j (by omega)) (R.uget tw (j + j) (by omega))
      (R.uget tw (j + j + 1) (by omega)) a hf h (base + h) (by omega) base) (fits_fwd4Inner ..)
      tw htf h hh (by rw [size_fwd4Inner]; omega) (base + h + h + h + h) (j + 1)
      (by rw [size_fwd4Inner]; omega) (by rw [htf.succ (by omega)]; omega)
  else a
termination_by LA.size a - base.toNat
decreasing_by rw [size_fwd4Inner]; omega

@[simp] public theorem size_fwd4Blocks (p pinv : L) (a : A) (hf tw htf h hh hhn base j hb hj) :
    LA.size (fwd4Blocks p pinv a hf tw htf h hh hhn base j hb hj) = LA.size a := by
  fun_induction fwd4Blocks p pinv a hf tw htf h hh hhn base j hb hj <;> simp_all

public theorem fits_fwd4Blocks (p pinv : L) (a : A) (hf tw htf h hh hhn base j hb hj) :
    Fits (fwd4Blocks p pinv a hf tw htf h hh hhn base j hb hj) := by
  unfold Fits; rw [size_fwd4Blocks]; exact hf

/-- The last two levels: blocks of length `4` from `t`, block `j`. -/
@[expose, specialize] public def fwd4Last (p pinv : L) (a : A) (hf : Fits a) (tw : A)
    (htf : Fits tw) (t j : USize) (ht : t.toNat ≤ LA.size a) (hj : j.toNat ≤ LA.size tw) : A :=
  if hc : t + 4 ≤ usz a ∧ j + j + 1 < usz tw then
    have e4' : (t + 4).toNat = t.toNat + 4 := by
      rw [hf.add (by rw [four_usize_toNat]; omega), four_usize_toNat]
    have ej' : (j + j).toNat = j.toNat + j.toNat := htf.add (by omega)
    have ej1' : (j + j + 1).toNat = j.toNat + j.toNat + 1 := by
      rw [toNat_succ_of_lt_size (by rw [ej']; unfold Fits at htf; omega), ej']
    have hb : t.toNat + 4 ≤ LA.size a ∧ j.toNat + j.toNat + 1 < LA.size tw :=
      ⟨by rw [← e4']; exact hf.le hc.1, by rw [← ej1']; exact htf.lt hc.2⟩
    have e1 : (t + 1).toNat = t.toNat + 1 := hf.succ (by omega)
    have e2 : (t + 1 + 1).toNat = t.toNat + 2 := by rw [hf.succ (by omega), e1]
    have e3 : (t + 1 + 1 + 1).toNat = t.toNat + 3 := by rw [hf.succ (by omega), e2]
    have e4 : (t + 1 + 1 + 1 + 1).toNat = t.toNat + 4 := by rw [hf.succ (by omega), e3]
    fwd4Last p pinv (fwdQuad p pinv (R.uget tw j (by omega)) (R.uget tw (j + j) (by omega))
      (R.uget tw (j + j + 1) (by omega)) a t (t + 1) (t + 1 + 1) (t + 1 + 1 + 1) (by omega)
      (by omega) (by omega) (by omega)) (fits_fwdQuad _ _ _ _ _ _ hf ..) tw htf (t + 1 + 1 + 1 + 1)
      (j + 1) (by rw [size_fwdQuad]; omega) (by rw [htf.succ (by omega)]; omega)
  else a
termination_by LA.size a - t.toNat
decreasing_by simp only [size_fwdQuad]; omega

@[simp] public theorem size_fwd4Last (p pinv : L) (a : A) (hf tw htf t j ht hj) :
    LA.size (fwd4Last p pinv a hf tw htf t j ht hj) = LA.size a := by
  fun_induction fwd4Last p pinv a hf tw htf t j ht hj <;> simp_all

/-- The levels with blocks of length at most `2m`, two at a time. -/
@[expose, specialize] public def fwdLevels (p pinv : L) (a : A) (hf : Fits a) (tw : A)
    (htf : Fits tw) (m : USize) : A :=
  if hmn : m.toNat ≤ LA.size a then
    if h2 : m = 2 then fwd4Last p pinv a hf tw htf 0 0 (by simp) (by simp)
    else if h1 : m = 1 then
      fwdBlocks p pinv a hf tw htf 1 (by simp) (by rw [← h1]; exact hmn) 0 0 (by simp) (by simp)
    else if hm : 2 < m.toNat then
      have e : (m >>> 1).toNat = m.toNat / 2 := usize_shr_toNat m 1 (by decide)
      have e2 : (m >>> 2).toNat = m.toNat / 4 := usize_shr_toNat m 2 (by decide)
      fwdLevels p pinv (fwd4Blocks p pinv a hf tw htf (m >>> 1) (by omega) (by omega) 0 0
        (by simp) (by simp)) (fits_fwd4Blocks ..) tw htf (m >>> 2)
    else a
  else a
termination_by m.toNat
decreasing_by omega

@[simp] public theorem size_fwdLevels (p pinv : L) (a : A) (hf tw htf m) :
    LA.size (fwdLevels p pinv a hf tw htf m) = LA.size a := by
  fun_induction fwdLevels p pinv a hf tw htf m <;> simp_all

/--
The levels with blocks of length at most `2m`, after one level on the blocks of length `2m` when
`one`: so that an odd number of levels ends in `fwd4Last` rather than in a level on blocks of `2`.
-/
@[inline, expose] public def fwdTop (p pinv : L) (a : A) (hf : Fits a) (tw : A) (htf : Fits tw)
    (m : USize) (one : Bool) : A :=
  if h : one = true ∧ 0 < m.toNat ∧ m.toNat ≤ LA.size a then
    fwdLevels p pinv (fwdBlocks p pinv a hf tw htf m h.2.1 h.2.2 0 0 (by simp) (by simp))
      (fits_fwdBlocks ..) tw htf (m >>> 1)
  else fwdLevels p pinv a hf tw htf m

@[simp] public theorem size_fwdTop (p pinv : L) (a : A) (hf tw htf m one) :
    LA.size (fwdTop p pinv a hf tw htf m one) = LA.size a := by
  simp only [fwdTop]; split <;> simp

/-! ## The inverse transform -/

/-- The inverse butterflies `(a[t], a[t + m]) ↦ (u + v, (u - v) ζ⁻¹)` for `t < hi`. -/
@[expose, specialize] public def invInner (p pinv z : L) (a : A) (hf : Fits a) (m hi : USize)
    (hm : hi.toNat + m.toNat ≤ LA.size a) (t : USize) : A :=
  if h : t < hi then
    have ht := USize.lt_iff_toNat_lt.mp h
    have e : (t + m).toNat = t.toNat + m.toNat := hf.add (by omega)
    let p2 := R.add p p
    let u := R.uget a t (by omega)
    let v := R.uget a (t + m) (by omega)
    let a₁ := R.uset a t (red (A := A) p2 (R.add u v)) (by omega)
    invInner p pinv z (R.uset a₁ (t + m) (mont (A := A) p pinv (R.add (R.sub u v) p2) z)
      (by rw [R.size_uset]; omega)) ((hf.uset ..).uset ..) m hi
      (by rw [R.size_uset, R.size_uset]; omega) (t + 1)
  else a
termination_by hi.toNat - t.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[simp] public theorem size_invInner (p pinv z : L) (a : A) (hf m hi hm t) :
    LA.size (invInner p pinv z a hf m hi hm t) = LA.size a := by
  fun_induction invInner p pinv z a hf m hi hm t <;> simp_all +zetaDelta [R.size_uset]

public theorem fits_invInner (p pinv z : L) (a : A) (hf m hi hm t) :
    Fits (invInner p pinv z a hf m hi hm t) := by
  unfold Fits; rw [size_invInner]; exact hf

/-- One inverse level on the blocks of length `2m` from `base`, block `j` with `tw[j]`. -/
@[expose, specialize] public def invBlocks (p pinv : L) (a : A) (hf : Fits a) (tw : A)
    (htf : Fits tw) (m : USize) (hm : 0 < m.toNat) (hmn : m.toNat ≤ LA.size a) (base j : USize)
    (hb : base.toNat ≤ LA.size a) (_hj : j.toNat ≤ LA.size tw) : A :=
  if h : base + m + m ≤ usz a ∧ j < usz tw then
    have e : (base + m).toNat = base.toNat + m.toNat := hf.add (by omega)
    have e2 : (base + m + m).toNat = base.toNat + m.toNat + m.toNat := by
      rw [hf.add (by rw [e]; omega), e]
    have h1 : base.toNat + m.toNat + m.toNat ≤ LA.size a := by rw [← e2]; exact hf.le h.1
    have h2 : j.toNat < LA.size tw := htf.lt h.2
    invBlocks p pinv (invInner p pinv (R.uget tw j h2) a hf m (base + m) (by omega) base)
      (fits_invInner ..) tw htf m hm (by rw [size_invInner]; omega) (base + m + m) (j + 1)
      (by rw [size_invInner]; omega) (by rw [htf.succ (by omega)]; omega)
  else a
termination_by LA.size a - base.toNat
decreasing_by rw [size_invInner]; omega

@[simp] public theorem size_invBlocks (p pinv : L) (a : A) (hf tw htf m hm hmn base j hb hj) :
    LA.size (invBlocks p pinv a hf tw htf m hm hmn base j hb hj) = LA.size a := by
  fun_induction invBlocks p pinv a hf tw htf m hm hmn base j hb hj <;> simp_all

/-- Undoes two levels on the quarters `a[t], a[t + h], a[t + 2h], a[t + 3h]` for `t < hi`. -/
@[expose, specialize] public def inv4Inner (p pinv z z0 z1 : L) (a : A) (hf : Fits a) (h hi : USize)
    (hh : hi.toNat + h.toNat + h.toNat + h.toNat ≤ LA.size a) (t : USize) : A :=
  if ht : t < hi then
    have ht := USize.lt_iff_toNat_lt.mp ht
    have e1 : (t + h).toNat = t.toNat + h.toNat := hf.add (by omega)
    have e2 : (t + h + h).toNat = t.toNat + h.toNat + h.toNat := by
      rw [hf.add (by rw [e1]; omega), e1]
    have e3 : (t + h + h + h).toNat = t.toNat + h.toNat + h.toNat + h.toNat := by
      rw [hf.add (by rw [e2]; omega), e2]
    inv4Inner p pinv z z0 z1 (invQuad p pinv z z0 z1 a t (t + h) (t + h + h) (t + h + h + h)
      (by omega) (by omega) (by omega) (by omega)) (fits_invQuad _ _ _ _ _ _ hf ..) h hi
      (by rw [size_invQuad]; omega) (t + 1)
  else a
termination_by hi.toNat - t.toNat
decreasing_by rw [toNat_succ_of_lt ht]; omega

@[simp] public theorem size_inv4Inner (p pinv z z0 z1 : L) (a : A) (hf h hi hh t) :
    LA.size (inv4Inner p pinv z z0 z1 a hf h hi hh t) = LA.size a := by
  fun_induction inv4Inner p pinv z z0 z1 a hf h hi hh t <;> simp_all

public theorem fits_inv4Inner (p pinv z z0 z1 : L) (a : A) (hf h hi hh t) :
    Fits (inv4Inner p pinv z z0 z1 a hf h hi hh t) := by
  unfold Fits; rw [size_inv4Inner]; exact hf

/-- Undoes two levels on the blocks of length `4h` from `base`, block `j`. -/
@[expose, specialize] public def inv4Blocks (p pinv : L) (a : A) (hf : Fits a) (tw : A)
    (htf : Fits tw) (h : USize) (hh : 0 < h.toNat) (hhn : h.toNat ≤ LA.size a) (base j : USize)
    (hb : base.toNat ≤ LA.size a) (hj : j.toNat ≤ LA.size tw) : A :=
  if hc : base + h + h + h + h ≤ usz a ∧ j + j + 1 < usz tw then
    have e : (base + h).toNat = base.toNat + h.toNat := hf.add (by omega)
    have e2 : (base + h + h).toNat = base.toNat + h.toNat + h.toNat := by
      rw [hf.add (by rw [e]; omega), e]
    have e3 : (base + h + h + h).toNat = base.toNat + h.toNat + h.toNat + h.toNat := by
      rw [hf.add (by rw [e2]; omega), e2]
    have e4 : (base + h + h + h + h).toNat =
        base.toNat + h.toNat + h.toNat + h.toNat + h.toNat := by
      rw [hf.add (by rw [e3]; omega), e3]
    have h1 : base.toNat + h.toNat + h.toNat + h.toNat + h.toNat ≤ LA.size a := by
      rw [← e4]; exact hf.le hc.1
    have ej : (j + j).toNat = j.toNat + j.toNat := htf.add (by omega)
    have ej1 : (j + j + 1).toNat = j.toNat + j.toNat + 1 := by
      rw [toNat_succ_of_lt_size (by rw [ej]; unfold Fits at htf; omega), ej]
    have h2 : j.toNat + j.toNat + 1 < LA.size tw := by rw [← ej1]; exact htf.lt hc.2
    inv4Blocks p pinv (inv4Inner p pinv (R.uget tw j (by omega)) (R.uget tw (j + j) (by omega))
      (R.uget tw (j + j + 1) (by omega)) a hf h (base + h) (by omega) base) (fits_inv4Inner ..)
      tw htf h hh (by rw [size_inv4Inner]; omega) (base + h + h + h + h) (j + 1)
      (by rw [size_inv4Inner]; omega) (by rw [htf.succ (by omega)]; omega)
  else a
termination_by LA.size a - base.toNat
decreasing_by rw [size_inv4Inner]; omega

@[simp] public theorem size_inv4Blocks (p pinv : L) (a : A) (hf tw htf h hh hhn base j hb hj) :
    LA.size (inv4Blocks p pinv a hf tw htf h hh hhn base j hb hj) = LA.size a := by
  fun_induction inv4Blocks p pinv a hf tw htf h hh hhn base j hb hj <;> simp_all

public theorem fits_inv4Blocks (p pinv : L) (a : A) (hf tw htf h hh hhn base j hb hj) :
    Fits (inv4Blocks p pinv a hf tw htf h hh hhn base j hb hj) := by
  unfold Fits; rw [size_inv4Blocks]; exact hf

/-- Undoes the first two levels: blocks of length `4` from `t`, block `j`. -/
@[expose, specialize] public def inv4First (p pinv : L) (a : A) (hf : Fits a) (tw : A)
    (htf : Fits tw) (t j : USize) (ht : t.toNat ≤ LA.size a) (hj : j.toNat ≤ LA.size tw) : A :=
  if hc : t + 4 ≤ usz a ∧ j + j + 1 < usz tw then
    have e4' : (t + 4).toNat = t.toNat + 4 := by
      rw [hf.add (by rw [four_usize_toNat]; omega), four_usize_toNat]
    have ej' : (j + j).toNat = j.toNat + j.toNat := htf.add (by omega)
    have ej1' : (j + j + 1).toNat = j.toNat + j.toNat + 1 := by
      rw [toNat_succ_of_lt_size (by rw [ej']; unfold Fits at htf; omega), ej']
    have hb : t.toNat + 4 ≤ LA.size a ∧ j.toNat + j.toNat + 1 < LA.size tw :=
      ⟨by rw [← e4']; exact hf.le hc.1, by rw [← ej1']; exact htf.lt hc.2⟩
    have e1 : (t + 1).toNat = t.toNat + 1 := hf.succ (by omega)
    have e2 : (t + 1 + 1).toNat = t.toNat + 2 := by rw [hf.succ (by omega), e1]
    have e3 : (t + 1 + 1 + 1).toNat = t.toNat + 3 := by rw [hf.succ (by omega), e2]
    have e4 : (t + 1 + 1 + 1 + 1).toNat = t.toNat + 4 := by rw [hf.succ (by omega), e3]
    inv4First p pinv (invQuad p pinv (R.uget tw j (by omega)) (R.uget tw (j + j) (by omega))
      (R.uget tw (j + j + 1) (by omega)) a t (t + 1) (t + 1 + 1) (t + 1 + 1 + 1) (by omega)
      (by omega) (by omega) (by omega)) (fits_invQuad _ _ _ _ _ _ hf ..) tw htf (t + 1 + 1 + 1 + 1)
      (j + 1) (by rw [size_invQuad]; omega) (by rw [htf.succ (by omega)]; omega)
  else a
termination_by LA.size a - t.toNat
decreasing_by simp only [size_invQuad]; omega

@[simp] public theorem size_inv4First (p pinv : L) (a : A) (hf tw htf t j ht hj) :
    LA.size (inv4First p pinv a hf tw htf t j ht hj) = LA.size a := by
  fun_induction inv4First p pinv a hf tw htf t j ht hj <;> simp_all

public theorem fits_inv4First (p pinv : L) (a : A) (hf tw htf t j ht hj) :
    Fits (inv4First p pinv a hf tw htf t j ht hj) := by
  unfold Fits; rw [size_inv4First]; exact hf

/-- Undoes the levels with blocks of length more than `m`, two at a time, from `m = 1`. -/
@[expose, specialize] public def invLevels (p pinv : L) (a : A) (hf : Fits a) (tw : A)
    (htf : Fits tw) (m : USize) (hm : 0 < m.toNat) : A :=
  if h4 : m.toNat + m.toNat + m.toNat + m.toNat ≤ LA.size a then
    have e2 : (m + m).toNat = m.toNat + m.toNat := hf.add (by omega)
    have e3 : (m + m + m).toNat = m.toNat + m.toNat + m.toNat := by
      rw [hf.add (by rw [e2]; omega), e2]
    have e4 : (m + m + m + m).toNat = m.toNat + m.toNat + m.toNat + m.toNat := by
      rw [hf.add (by rw [e3]; omega), e3]
    invLevels p pinv (if m = 1 then inv4First p pinv a hf tw htf 0 0 (by simp) (by simp)
      else inv4Blocks p pinv a hf tw htf m hm (by omega) 0 0 (by simp) (by simp))
      (by split <;> simp [fits_inv4First, fits_inv4Blocks]) tw htf (m + m + m + m) (by omega)
  else if h2 : m.toNat + m.toNat ≤ LA.size a then
    invBlocks p pinv a hf tw htf m hm (by omega) 0 0 (by simp) (by simp)
  else a
termination_by LA.size a - m.toNat
decreasing_by split <;> simp only [size_inv4First, size_inv4Blocks] <;> omega

@[simp] public theorem size_invLevels (p pinv : L) (a : A) (hf tw htf m hm) :
    LA.size (invLevels p pinv a hf tw htf m hm) = LA.size a := by
  fun_induction invLevels p pinv a hf tw htf m hm <;> (try split) <;> simp_all

/--
Undoes the levels with blocks of length more than `m` and at most `top`, two at a time, from
`m = 1`.
-/
@[expose, specialize] public def invLevelsTo (p pinv : L) (a : A) (hf : Fits a) (tw : A)
    (htf : Fits tw) (top : Nat) (m : USize) (hm : 0 < m.toNat) : A :=
  if h4 : m.toNat + m.toNat + m.toNat + m.toNat ≤ LA.size a ∧
      m.toNat + m.toNat + m.toNat + m.toNat ≤ top then
    have e2 : (m + m).toNat = m.toNat + m.toNat := hf.add (by omega)
    have e3 : (m + m + m).toNat = m.toNat + m.toNat + m.toNat := by
      rw [hf.add (by rw [e2]; omega), e2]
    have e4 : (m + m + m + m).toNat = m.toNat + m.toNat + m.toNat + m.toNat := by
      rw [hf.add (by rw [e3]; omega), e3]
    invLevelsTo p pinv (if m = 1 then inv4First p pinv a hf tw htf 0 0 (by simp) (by simp)
      else inv4Blocks p pinv a hf tw htf m hm (by omega) 0 0 (by simp) (by simp))
      (by split <;> simp [fits_inv4First, fits_inv4Blocks]) tw htf top (m + m + m + m) (by omega)
  else if h2 : m.toNat + m.toNat ≤ LA.size a ∧ m.toNat + m.toNat ≤ top then
    invBlocks p pinv a hf tw htf m hm (by omega) 0 0 (by simp) (by simp)
  else a
termination_by LA.size a - m.toNat
decreasing_by split <;> simp only [size_inv4First, size_inv4Blocks] <;> omega

@[simp] public theorem size_invLevelsTo (p pinv : L) (a : A) (hf tw htf top m hm) :
    LA.size (invLevelsTo p pinv a hf tw htf top m hm) = LA.size a := by
  fun_induction invLevelsTo p pinv a hf tw htf top m hm <;> (try split) <;> simp_all

end Ntt

end MPN
