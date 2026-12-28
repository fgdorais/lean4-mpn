/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Toom.Mul
public import MPN.FFT.Kernels
public import MPN.Ntt.Cyc

/-!
# Choosing a product

The products and squares of both widths, written into a window of an array like GMP's `mpn_mul`
and `mpn_sqr`, choosing the algorithm by the sizes with the thresholds of a `MulConfig`:

* `mul` puts the longer operand first; `mulU` splits a longer operand that is at least twice as
  long as a shorter one of at least `mulUnbalanced` limbs into pieces of the size of the shorter
  (`mulChunked`), unless the shorter one has `mulChunkMax` limbs and the longer one is in the
  range of the FFT for unbalanced operands; `mulBal` multiplies by the number-theoretic transforms
  of the width (`nttMulW`, `NttOps`) from `mulNTT` limbs in the smaller operand, while they suit
  the sizes, then by the FFT (`fftMulW`) from
  `mulFFT` limbs in the larger operand, or `mulFFTUnbal` when they differ by `3 : 2` or more,
  when the smaller one has `mulFFTMin` limbs, and by the Toom methods otherwise (`Toom.mulToom`),
  which go down to Karatsuba and the base case of the width (`ToomBase`);
* `sqr` squares by the transforms from `sqrNTT` limbs, by the FFT (`fftSqrW`) from `sqrFFT` limbs,
  and by the Toom methods otherwise;
* `mulModW`, the product modulo `β^N - 1` of Barrett's division, takes the cyclic transforms of
  the width (`nttMulCycW`, `Ntt.nttMulCyc`) from `mulModNTT` limbs, with their own `N`
  (`modSizeW`), and otherwise the FFT's wrapped product (`fftMulModW`).

The FFT has `2ᵏ` pieces for the least `k` with `4ᵏ ≥ c T`, `T` the size of the product and `c`
the factor `fftKFactor` of the width, and multiplies its pointwise products by the FFT itself
from `mulFFT` and `sqrFFT` limbs, `fftDepth` levels deep, and by the Toom methods below
(`mulPD`, `sqrPD`). Each function writes the limbs of its window only, and its window holds the
product, whatever the thresholds.
-/

namespace MPN.Dispatch

open LimbArray Toom FFT

/-- The thresholds of the choice of a product or a square, beyond those of the Toom methods. -/
public structure MulConfig extends Toom.Config where
  /-- The size of the larger operand from which multiplication uses the FFT. -/
  mulFFT : Nat
  /--
  The size of the larger operand from which multiplication uses the FFT when the operands differ
  by `3 : 2` or more, where the Toom methods are slower.
  -/
  mulFFTUnbal : Nat
  /--
  The size of the smaller operand below which multiplication does not use the FFT, whose cost
  follows the total size, where that of schoolbook grows with the smaller operand.
  -/
  mulFFTMin : Nat
  /--
  The size of the smaller operand from which multiplication splits a larger operand that is at
  least twice as long into pieces of the size of the smaller one.
  -/
  mulUnbalanced : Nat
  /-- The pieces need at least one limb. -/
  one_le_mulUnbalanced : 1 ≤ mulUnbalanced := by decide
  /--
  The size of the smaller operand from which multiplication no longer splits the larger operand
  when that one is in the range of the FFT, since one FFT on the whole product is faster.
  -/
  mulChunkMax : Nat
  /-- The size from which squaring uses the FFT. -/
  sqrFFT : Nat
  /--
  The size of the smaller operand from which multiplication of operands of comparable sizes uses
  the number-theoretic transforms, before the FFT.
  -/
  mulNTT : Nat
  /-- The size from which squaring uses the number-theoretic transforms, before the FFT. -/
  sqrNTT : Nat
  /--
  The size `n` from which products modulo `β^N - 1` (Barrett's division) use the cyclic
  number-theoretic transforms, with their own `N ≥ n`, instead of the FFT.
  -/
  mulModNTT : Nat
  /-- The factor `c` of the number of pieces of the FFT: `2ᵏ` for the least `k` with `4ᵏ ≥ c T`. -/
  fftKFactor : Nat
  deriving Repr

/-- The number of pieces, `2ᵏ`, of an FFT on `T` limbs: the least `k` with `4ᵏ ≥ c T`. -/
public def fftK (c T : Nat) : Nat := min 30 ((Nat.log2 (c * T - 1) + 2) / 2)

variable {A L : Type} [LA : LimbArray A L] [W : WordArray A L] [F : WordFolds A L]
  [B : ToomBase A L]

/-! ## The pointwise products of the FFT -/

/-- The pointwise products of the FFT: the Toom methods into `P`. -/
@[expose] public def mulP (cfg : Toom.Config) (P arr : A) (x y n : Nat) : A :=
  Toom.mulToom cfg P 0 arr x (n + 1) arr y (n + 1)

public theorem isMulP (cfg : Toom.Config) (n : Nat) : FFTOps.IsMulP (mulP (A := A) cfg) n := by
  intro P arr x y hP _ _ _ _
  obtain ⟨⟨s₁, -⟩, s₂⟩ := Toom.mulToom_spec cfg P 0 arr x (n + 1) arr y (n + 1) (by lia)
  rw [show n + 1 + (n + 1) = 2 * n + 2 by lia] at s₂
  exact ⟨s₁.trans hP, s₂⟩

/-- The pointwise squares of the FFT: the Toom squares into `P`. -/
@[expose] public def sqrP (cfg : Toom.Config) (P arr : A) (x n : Nat) : A :=
  Toom.sqrToom cfg P 0 arr x (n + 1)

public theorem isSqrP (cfg : Toom.Config) (n : Nat) : FFTOps.IsSqrP (sqrP (A := A) cfg) n := by
  intro P arr x hP _ _ _
  obtain ⟨⟨s₁, -⟩, s₂⟩ := Toom.sqrToom_spec cfg P 0 arr x (n + 1) (by lia)
  rw [show n + 1 + (n + 1) = 2 * n + 2 by lia] at s₂
  exact ⟨s₁.trans hP, s₂⟩

/--
The depth of the FFT's recursion on its pointwise products: an FFT's residues of `n + 1` limbs
have about `0.6 √T` limbs for a product of `T` limbs, so two levels reach products far beyond
memory.
-/
public def fftDepth : Nat := 2

/--
The pointwise products of an FFT with `d` levels of recursion below it, like GMP's `mpn_mul_fft`
on its residues: the full product of two residues of `n + 1` limbs by the FFT itself, from
`mulFFT` limbs, with `d - 1` levels below it, reduced afterwards like the Toom products; the Toom
methods (`mulP`) at depth `0`, below `mulFFT` limbs, or when the parameters do not suit the sizes.
GMP multiplies its residues modulo `2ᴺ + 1` directly, by a negacyclic transform of half the size;
the full product costs about twice that, so the threshold is `mulFFT` itself.
-/
@[expose] public def mulPD (cfg : MulConfig) : Nat → A → A → Nat → Nat → Nat → A
  | 0, P, arr, x, y, n => mulP cfg.toConfig P arr x y n
  | d + 1, P, arr, x, y, n =>
    if cfg.mulFFT ≤ n + 1 then
      let k := fftK cfg.fftKFactor (2 * n + 2)
      let p := FFTOps.fftParams LA.w (2 * n + 2) k
      if FFTOps.FFTCheck P 0 (2 * n + 2) arr x (n + 1) arr y (n + 1) k p.1 p.2 then
        FFTOps.fftMulAt (mulPD cfg d) P 0 arr x (n + 1) arr y (n + 1) k p.1 p.2
      else mulP cfg.toConfig P arr x y n
    else mulP cfg.toConfig P arr x y n

public theorem isMulPD (cfg : MulConfig) :
    ∀ (d n : Nat), FFTOps.IsMulP (mulPD (A := A) cfg d) n
  | 0, n => isMulP cfg.toConfig n
  | d + 1, n => by
    intro P arr x y hP hPS hS hx hy
    simp only [mulPD]
    split
    · split
      · rename_i h
        obtain ⟨s₁, -, s₃⟩ := FFTOps.fftMulAt_spec (mulPD cfg d) P 0 arr x (n + 1) arr y (n + 1)
          _ _ _ (FFTOps.FFTCheck.params h) (isMulPD cfg d _)
        rw [show n + 1 + (n + 1) = 2 * n + 2 by lia] at s₃
        exact ⟨s₁.trans hP, s₃⟩
      · exact isMulP cfg.toConfig n P arr x y hP hPS hS hx hy
    · exact isMulP cfg.toConfig n P arr x y hP hPS hS hx hy

/--
The pointwise squares of an FFT with `d` levels of recursion below it: the square of a residue of
`n + 1` limbs by the FFT itself from `sqrFFT` limbs, with `d - 1` levels below it, and the Toom
squares (`sqrP`) otherwise.
-/
@[expose] public def sqrPD (cfg : MulConfig) : Nat → A → A → Nat → Nat → A
  | 0, P, arr, x, n => sqrP cfg.toConfig P arr x n
  | d + 1, P, arr, x, n =>
    if cfg.sqrFFT ≤ n + 1 then
      let k := fftK cfg.fftKFactor (2 * n + 2)
      let p := FFTOps.fftParams LA.w (2 * n + 2) k
      if FFTOps.FFTCheck P 0 (2 * n + 2) arr x (n + 1) arr x (n + 1) k p.1 p.2 then
        FFTOps.fftSqrAt (sqrPD cfg d) P 0 arr x (n + 1) k p.1 p.2
      else sqrP cfg.toConfig P arr x n
    else sqrP cfg.toConfig P arr x n

public theorem isSqrPD (cfg : MulConfig) :
    ∀ (d n : Nat), FFTOps.IsSqrP (sqrPD (A := A) cfg d) n
  | 0, n => isSqrP cfg.toConfig n
  | d + 1, n => by
    intro P arr x hP hPS hS hx
    simp only [sqrPD]
    split
    · split
      · rename_i h
        obtain ⟨s₁, -, s₃⟩ := FFTOps.fftSqrAt_spec (sqrPD cfg d) P 0 arr x (n + 1) _ _ _
          (FFTOps.FFTCheck.params h) (isSqrPD cfg d _)
        rw [show n + 1 + (n + 1) = 2 * n + 2 by lia] at s₃
        exact ⟨s₁.trans hP, s₃⟩
      · exact isSqrP cfg.toConfig n P arr x hP hPS hS hx
    · exact isSqrP cfg.toConfig n P arr x hP hPS hS hx

/-! ## The FFT -/

/--
`A B` into the `al + bl` limbs of `d` from `o` on, by the FFT with `2ᵏ` pieces, or by the Toom
methods when the parameters of `fftParams` do not suit the sizes.
-/
@[expose] public def fftMulW (cfg : MulConfig) (d : A) (o : Nat) (a : A) (ao al : Nat) (b : A)
    (bo bl k : Nat) : A :=
  let p := FFTOps.fftParams LA.w (al + bl) k
  if FFTOps.FFTCheck d o (al + bl) a ao al b bo bl k p.1 p.2 then
    FFTOps.fftMulAt (mulPD cfg fftDepth) d o a ao al b bo bl k p.1 p.2
  else Toom.mulToom cfg.toConfig d o a ao al b bo bl

public theorem fftMulW_spec (cfg : MulConfig) (d : A) (o : Nat) (a : A) (ao al : Nat) (b : A)
    (bo bl k : Nat) (hd : o + (al + bl) ≤ LA.size d) :
    Writes (fftMulW cfg d o a ao al b bo bl k) d o (al + bl) ∧
      valAt (fftMulW cfg d o a ao al b bo bl k) o (al + bl) = valAt a ao al * valAt b bo bl := by
  unfold fftMulW
  dsimp only
  split
  · rename_i h
    obtain ⟨s₁, s₂, s₃⟩ := FFTOps.fftMulAt_spec (mulPD cfg fftDepth) _ _ _ _ _ _ _ _ k _ _
      (FFTOps.FFTCheck.params h) (isMulPD _ _ _)
    exact ⟨⟨s₁, s₂⟩, s₃⟩
  · exact Toom.mulToom_spec _ _ _ _ _ _ _ _ _ hd

/--
`A²` into the `al + al` limbs of `d` from `o` on, by the FFT with `2ᵏ` pieces, or by the Toom
methods when the parameters of `fftParams` do not suit the size.
-/
@[expose] public def fftSqrW (cfg : MulConfig) (d : A) (o : Nat) (a : A) (ao al k : Nat) : A :=
  let p := FFTOps.fftParams LA.w (al + al) k
  if FFTOps.FFTCheck d o (al + al) a ao al a ao al k p.1 p.2 then
    FFTOps.fftSqrAt (sqrPD cfg fftDepth) d o a ao al k p.1 p.2
  else Toom.sqrToom cfg.toConfig d o a ao al

public theorem fftSqrW_spec (cfg : MulConfig) (d : A) (o : Nat) (a : A) (ao al k : Nat)
    (hd : o + (al + al) ≤ LA.size d) :
    Writes (fftSqrW cfg d o a ao al k) d o (al + al) ∧
      valAt (fftSqrW cfg d o a ao al k) o (al + al) = valAt a ao al * valAt a ao al := by
  unfold fftSqrW
  dsimp only
  split
  · rename_i h
    obtain ⟨s₁, s₂, s₃⟩ := FFTOps.fftSqrAt_spec (sqrPD cfg fftDepth) _ _ _ _ _ k _ _
      (FFTOps.FFTCheck.params h) (isSqrPD _ _ _)
    exact ⟨⟨s₁, s₂⟩, s₃⟩
  · exact Toom.sqrToom_spec _ _ _ _ _ _ hd

/-! ## The number-theoretic transforms -/

omit W F B in
/-- Two windows with the same limbs have the same value. -/
private theorem valAt_shift' {a b : A} {lo lo' : Nat} :
    (n : Nat) → (∀ i, i < n → LA.get a (lo + i) = LA.get b (lo' + i)) →
      valAt a lo n = valAt b lo' n
  | 0, _ => by simp
  | n + 1, h => by
    have h0 := h 0 (by lia)
    simp only [Nat.add_zero] at h0
    rw [valAt_succ, valAt_succ, h0, valAt_shift' (lo := lo + 1) (lo' := lo' + 1) n fun i hi => by
      have := h (i + 1) (by lia)
      rwa [show lo + (i + 1) = lo + 1 + i by lia, show lo' + (i + 1) = lo' + 1 + i by lia] at this]

variable [N : NttOps A L]

/--
`A B` into the `al + bl` limbs of `d` from `o` on, by the number-theoretic transforms of `NttOps`
(`Ntt.nttMul`, the square when `sq`), or `none` when they do not suit the sizes.
-/
@[expose] public def nttMulW (d : A) (o : Nat) (a : A) (ao al : Nat) (b : A) (bo bl : Nat)
    (sq : Bool) : Option A :=
  if h : 0 < al ∧ 0 < bl ∧ ao + al ≤ LA.size a ∧ LA.size a * 16 + 16 < USize.size ∧ bo + bl ≤ LA.size b ∧
      LA.size b * 16 + 16 < USize.size then
    have ha : ao.toUSize.toNat + al.toUSize.toNat ≤ LA.size a := by
      have := h.2.2.2.1
      rw [USize.toNat_ofNat_of_lt' (by lia), USize.toNat_ofNat_of_lt' (by lia)]; exact h.2.2.1
    have hb : bo.toUSize.toNat + bl.toUSize.toNat ≤ LA.size b := by
      have := h.2.2.2.2.2
      rw [USize.toNat_ofNat_of_lt' (by lia), USize.toNat_ofNat_of_lt' (by lia)]; exact h.2.2.2.2.1
    match Ntt.nttMul a ao.toUSize al.toUSize ha h.2.2.2.1 b bo.toUSize bl.toUSize hb h.2.2.2.2.2 sq
    with
    | some r => some (W.copyIn d o r 0 (al + bl))
    | none => none
  else none

omit F B in
public theorem nttMulW_spec (d : A) (o : Nat) (a : A) (ao al : Nat) (b : A) (bo bl : Nat)
    (sq : Bool) (r : A) (hd : o + (al + bl) ≤ LA.size d)
    (hsq : sq = true → al = bl ∧ valAt a ao al = valAt b bo bl)
    (h : nttMulW d o a ao al b bo bl sq = some r) :
    Writes r d o (al + bl) ∧ valAt r o (al + bl) = valAt a ao al * valAt b bo bl := by
  unfold nttMulW at h
  split at h
  · rename_i hc
    obtain ⟨h0a, h0b, hsa, hfa, hsb, hfb⟩ := hc
    have e1 : ao.toUSize.toNat = ao := USize.toNat_ofNat_of_lt' (by lia)
    have e2 : al.toUSize.toNat = al := USize.toNat_ofNat_of_lt' (by lia)
    have e3 : bo.toUSize.toNat = bo := USize.toNat_ofNat_of_lt' (by lia)
    have e4 : bl.toUSize.toNat = bl := USize.toNat_ofNat_of_lt' (by lia)
    dsimp only at h
    split at h
    · rename_i res hres
      cases h
      obtain ⟨s₁, s₂⟩ := Ntt.nttMul_spec _ _ _ _ _ _ _ _ _ _ _ res (by rw [e2]; exact h0a)
        (by rw [e4]; exact h0b) (fun hs => by
          obtain ⟨q₁, q₂⟩ := hsq hs
          refine ⟨by rw [q₁], ?_⟩
          rw [e1, e2, e3, e4]; exact q₂) hres
      rw [e2, e4] at s₁; rw [e1, e2, e3, e4] at s₂
      have hs : 0 + (al + bl) ≤ LA.size res := by lia
      refine ⟨⟨W.size_copyIn _ _ _ _ _ hd, fun i hi => ?_⟩, ?_⟩
      · rw [W.get_copyIn _ _ _ _ _ _ hd hs, ite_eq_right (by lia)]
      · rw [← s₂, Ntt.vall, s₁]
        refine valAt_shift' _ fun i hi => ?_
        rw [W.get_copyIn _ _ _ _ _ _ hd hs, ite_eq_left (by lia)]
        congr 1; lia
    · cases h
  · cases h

/-! ## Products of comparable sizes -/

/--
`A B` into the `al + bl` limbs of `d` from `o` on, for operands of comparable sizes: by the FFT
from `mulFFT` limbs in the larger operand, or `mulFFTUnbal` when they differ by `3 : 2` or more,
when the smaller one has `mulFFTMin` limbs, and by the Toom methods otherwise.
-/
@[expose] public def mulBal (cfg : MulConfig) (d : A) (o : Nat) (a : A) (ao al : Nat) (b : A)
    (bo bl : Nat) : A :=
  let r := if cfg.mulNTT ≤ min al bl then nttMulW d o a ao al b bo bl false else none
  match r with
  | some r => r
  | none =>
    if (cfg.mulFFT ≤ max al bl ∨ cfg.mulFFTUnbal ≤ max al bl ∧ 3 * min al bl ≤ 2 * max al bl) ∧
        cfg.mulFFTMin ≤ min al bl then
      fftMulW cfg d o a ao al b bo bl (fftK cfg.fftKFactor (al + bl))
    else Toom.mulToom cfg.toConfig d o a ao al b bo bl

public theorem mulBal_spec (cfg : MulConfig) (d : A) (o : Nat) (a : A) (ao al : Nat) (b : A)
    (bo bl : Nat) (hd : o + (al + bl) ≤ LA.size d) :
    Writes (mulBal cfg d o a ao al b bo bl) d o (al + bl) ∧
      valAt (mulBal cfg d o a ao al b bo bl) o (al + bl) = valAt a ao al * valAt b bo bl := by
  unfold mulBal
  dsimp only
  split
  · rename_i r h
    split at h
    · exact nttMulW_spec _ _ _ _ _ _ _ _ _ _ hd (by simp) h
    · cases h
  · split
    · exact fftMulW_spec _ _ _ _ _ _ _ _ _ _ hd
    · exact Toom.mulToom_spec _ _ _ _ _ _ _ _ _ hd

/-! ## Unbalanced products -/

/--
The products of pieces `i` to `i + cnt - 1` of `A`, of `c` limbs, by `B`, each by `mulBal` into
a new array, added to the region of `T` limbs at `rs` of `arr`, piece `j` from limb `j c` on.
-/
@[expose] public def chunkLoop (cfg : MulConfig) (T c rs : Nat) (a : A) (ao al : Nat) (b : A)
    (bo bl : Nat) : A → Nat → Nat → A
  | arr, _, 0 => arr
  | arr, i, cnt + 1 =>
    let pl := min c (al - i * c)
    let P := mulBal cfg (W.zeros (pl + bl)) 0 a (ao + i * c) pl b bo bl
    chunkLoop cfg T c rs a ao al b bo bl (WordArray.addCoefK arr rs T (i * c) P 0 (pl + bl))
      (i + 1) cnt

set_option maxHeartbeats 400000 in
public theorem chunkLoop_spec (cfg : MulConfig) (T c rs : Nat) (a : A) (ao al : Nat) (b : A)
    (bo bl : Nat) (hab : al + bl ≤ T) (hTS : T < USize.size) (cnt : Nat) :
    ∀ arr i, LA.size arr < USize.size → rs + T ≤ LA.size arr → (i + cnt) * c < al + c →
      valAt arr rs T + sumRange (fun j => 2 ^ (LA.w * ((i + j) * c)) *
        (FFTOps.piece a ao al c (i + j) * valAt b bo bl)) cnt < 2 ^ (LA.w * T) →
      Writes (chunkLoop cfg T c rs a ao al b bo bl arr i cnt) arr rs T ∧
      valAt (chunkLoop cfg T c rs a ao al b bo bl arr i cnt) rs T = valAt arr rs T +
        sumRange (fun j => 2 ^ (LA.w * ((i + j) * c)) *
          (FFTOps.piece a ao al c (i + j) * valAt b bo bl)) cnt := by
  induction cnt with
  | zero => intro arr i _ _ _ _; exact ⟨Writes.refl .., by simp [chunkLoop, sumRange]⟩
  | succ cnt ih =>
    intro arr i hS hT hcov hsum
    rw [sumRange_succ_left] at hsum ⊢
    simp only [Nat.add_zero] at hsum ⊢
    have hs' : sumRange (fun j => 2 ^ (LA.w * ((i + (j + 1)) * c)) *
        (FFTOps.piece a ao al c (i + (j + 1)) * valAt b bo bl)) cnt = sumRange (fun j =>
          2 ^ (LA.w * ((i + 1 + j) * c)) * (FFTOps.piece a ao al c (i + 1 + j) * valAt b bo bl))
          cnt :=
      sumRange_congr fun j _ => by rw [show i + (j + 1) = i + 1 + j by lia]
    rw [hs'] at hsum ⊢
    rw [chunkLoop]; dsimp only
    -- The product of piece `i` by `B`.
    have hpl : min c (al - i * c) ≤ al := Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _)
    obtain ⟨⟨p₁, -⟩, p₂⟩ := mulBal_spec cfg (W.zeros (min c (al - i * c) + bl)) 0 a (ao + i * c)
      (min c (al - i * c)) b bo bl (by rw [W.size_zeros]; lia)
    rw [W.size_zeros] at p₁
    have p₂' : valAt (mulBal cfg (W.zeros (min c (al - i * c) + bl)) 0 a (ao + i * c)
        (min c (al - i * c)) b bo bl) 0 (min c (al - i * c) + bl) =
          FFTOps.piece a ao al c i * valAt b bo bl := p₂
    generalize mulBal cfg (W.zeros (min c (al - i * c) + bl)) 0 a (ao + i * c)
      (min c (al - i * c)) b bo bl = P at p₁ p₂'
    -- Added from limb `i c` on.
    obtain ⟨c₁, c₂, c₃⟩ := WordArray.addCoefK_spec arr rs T (i * c) P 0 (min c (al - i * c) + bl)
      hS hT (by
        have := Nat.mul_le_mul_right c (show i ≤ i + (cnt + 1) by lia)
        lia) (by rw [p₁]; lia) (by rw [p₁]; lia) (by rw [p₂']; lia)
    rw [p₂'] at c₃
    generalize WordArray.addCoefK arr rs T (i * c) P 0 (min c (al - i * c) + bl) = X at c₁ c₂ c₃
    obtain ⟨⟨i₁, i₂⟩, i₃⟩ := ih X (i + 1) (by rw [c₁]; exact hS) (by rw [c₁]; exact hT)
      (by rw [show i + 1 + cnt = i + (cnt + 1) by lia]; exact hcov) (by rw [c₃]; lia)
    refine ⟨⟨i₁.trans c₁, fun t ht => (i₂ t ht).trans (c₂ t ht)⟩, ?_⟩
    rw [i₃, c₃]
    lia

/--
`A B` for `bl ≤ al`, by `mulBal` on the pieces of `A` of `bl` limbs, the products added into the
zeroed window, like GMP's `mpn_mul` on unbalanced operands.
-/
@[expose] public def mulChunked (cfg : MulConfig) (d : A) (o : Nat) (a : A) (ao al : Nat) (b : A)
    (bo bl : Nat) : A :=
  chunkLoop cfg (al + bl) bl o a ao al b bo bl (WordArray.zeroIntoK d o (al + bl)) 0
    ((al + bl - 1) / bl)

public theorem mulChunked_spec (cfg : MulConfig) (d : A) (o : Nat) (a : A) (ao al : Nat) (b : A)
    (bo bl : Nat) (hb : 0 < bl) (hd : o + (al + bl) ≤ LA.size d) (hS : LA.size d < USize.size) :
    Writes (mulChunked cfg d o a ao al b bo bl) d o (al + bl) ∧
      valAt (mulChunked cfg d o a ao al b bo bl) o (al + bl) = valAt a ao al * valAt b bo bl := by
  -- The number of pieces covers `A`, and no more.
  generalize hL : (al + bl - 1) / bl = L
  have hL₁ : al ≤ L * bl := by
    have h₁ := Nat.div_add_mod (al + bl - 1) bl
    have h₂ := Nat.mod_lt (al + bl - 1) hb
    rw [hL, Nat.mul_comm] at h₁
    lia
  have hL₂ : L * bl < al + bl := by
    rw [← hL]
    exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by lia)
  -- The sum of the products of the pieces is `A B`.
  have hab : sumRange (fun j => 2 ^ (LA.w * ((0 + j) * bl)) *
      (FFTOps.piece a ao al bl (0 + j) * valAt b bo bl)) L = valAt a ao al * valAt b bo bl := by
    rw [← FFTOps.polyVal_pieces a ao al bl L hL₁,
      polyVal_eq_sumRange _ _ L (by rw [FFTOps.length_pieces]; exact Nat.le_refl _),
      sumRange_mul_right]
    exact sumRange_congr fun j hj => by
      rw [FFTOps.getD_pieces, ite_eq_left hj, Nat.zero_add, ← Nat.pow_mul,
        show LA.w * bl * j = LA.w * (j * bl) by rw [Nat.mul_assoc, Nat.mul_comm bl j]]
      grind
  have hablt : valAt a ao al * valAt b bo bl < 2 ^ (LA.w * (al + bl)) := by
    rw [Nat.mul_add, Nat.pow_add]
    exact Nat.mul_lt_mul'' (valAt_lt ..) (valAt_lt ..)
  -- Zeroing the window, and adding the products.
  obtain ⟨⟨z₁, z₂⟩, z₃⟩ := WordArray.zeroIntoK_spec d o (al + bl) hd
  unfold mulChunked
  rw [hL]
  generalize WordArray.zeroIntoK d o (al + bl) = R₀ at z₁ z₂ z₃
  obtain ⟨⟨c₁, c₂⟩, c₃⟩ := chunkLoop_spec cfg (al + bl) bl o a ao al b bo bl (Nat.le_refl _)
    (by lia) L R₀ 0 (by rw [z₁]; exact hS) (by rw [z₁]; exact hd) (by lia)
    (by rw [z₃, Nat.zero_add, hab]; exact hablt)
  refine ⟨⟨c₁.trans z₁, fun i hi => (c₂ i hi).trans (z₂ i hi)⟩, ?_⟩
  rw [c₃, z₃, Nat.zero_add, hab]

/-! ## Products -/

/-- `mul` for `bl ≤ al`. -/
@[expose] public def mulU (cfg : MulConfig) (d : A) (o : Nat) (a : A) (ao al : Nat) (b : A)
    (bo bl : Nat) : A :=
  if cfg.mulUnbalanced ≤ bl ∧ 2 * bl ≤ al ∧ (bl < cfg.mulChunkMax ∨ al < cfg.mulFFTUnbal) ∧
      o + (al + bl) ≤ LA.size d ∧ LA.size d < USize.size then
    mulChunked cfg d o a ao al b bo bl
  else mulBal cfg d o a ao al b bo bl

public theorem mulU_spec (cfg : MulConfig) (d : A) (o : Nat) (a : A) (ao al : Nat) (b : A)
    (bo bl : Nat) (hd : o + (al + bl) ≤ LA.size d) :
    Writes (mulU cfg d o a ao al b bo bl) d o (al + bl) ∧
      valAt (mulU cfg d o a ao al b bo bl) o (al + bl) = valAt a ao al * valAt b bo bl := by
  unfold mulU
  split
  · rename_i h
    have := cfg.one_le_mulUnbalanced
    exact mulChunked_spec _ _ _ _ _ _ _ _ _ (by lia) hd h.2.2.2.2
  · exact mulBal_spec _ _ _ _ _ _ _ _ _ hd

/--
`A B` into the `al + bl` limbs of `d` from `o` on, with the longer operand first: `mulChunked`
when the longer one has at least twice the limbs of the shorter, which has at least
`mulUnbalanced` limbs, and fewer than `mulChunkMax` unless the longer one is below `mulFFTUnbal`;
`mulBal` otherwise.
-/
@[expose] public def mul (cfg : MulConfig) (d : A) (o : Nat) (a : A) (ao al : Nat) (b : A)
    (bo bl : Nat) : A :=
  if bl ≤ al then mulU cfg d o a ao al b bo bl else mulU cfg d o b bo bl a ao al

public theorem mul_spec (cfg : MulConfig) (d : A) (o : Nat) (a : A) (ao al : Nat) (b : A)
    (bo bl : Nat) (hd : o + (al + bl) ≤ LA.size d) :
    Writes (mul cfg d o a ao al b bo bl) d o (al + bl) ∧
      valAt (mul cfg d o a ao al b bo bl) o (al + bl) = valAt a ao al * valAt b bo bl := by
  unfold mul
  split
  · exact mulU_spec _ _ _ _ _ _ _ _ _ hd
  · obtain ⟨s₁, s₂⟩ := mulU_spec cfg d o b bo bl a ao al (by lia)
    rw [Nat.add_comm bl al, Nat.mul_comm] at s₂
    rw [Nat.add_comm bl al] at s₁
    exact ⟨s₁, s₂⟩

/--
`A²` into the `al + al` limbs of `d` from `o` on: by the number-theoretic transforms from `sqrNTT`
limbs, and by the FFT from `sqrFFT` limbs.
-/
@[expose] public def sqr (cfg : MulConfig) (d : A) (o : Nat) (a : A) (ao al : Nat) : A :=
  let r := if cfg.sqrNTT ≤ al then nttMulW d o a ao al a ao al true else none
  match r with
  | some r => r
  | none =>
    if cfg.sqrFFT ≤ al then fftSqrW cfg d o a ao al (fftK cfg.fftKFactor (al + al))
    else Toom.sqrToom cfg.toConfig d o a ao al

public theorem sqr_spec (cfg : MulConfig) (d : A) (o : Nat) (a : A) (ao al : Nat)
    (hd : o + (al + al) ≤ LA.size d) :
    Writes (sqr cfg d o a ao al) d o (al + al) ∧
      valAt (sqr cfg d o a ao al) o (al + al) = valAt a ao al * valAt a ao al := by
  unfold sqr
  dsimp only
  split
  · rename_i r h
    split at h
    · exact nttMulW_spec _ _ _ _ _ _ _ _ _ _ hd (fun _ => ⟨rfl, rfl⟩) h
    · cases h
  · split
    · exact fftSqrW_spec _ _ _ _ _ _ _ hd
    · exact Toom.sqrToom_spec _ _ _ _ _ _ hd

/-! ## Products modulo `β^N - 1` -/

/--
The size `N` of the modulus `β^N - 1` of `mulModW` for products of `n` limbs: `n` rounded up to a
multiple of the `2ᵏ` pieces of an FFT on `n` limbs.
-/
@[expose] public def modSize (c n : Nat) : Nat :=
  (n + 2 ^ fftK c n - 1) / 2 ^ fftK c n * 2 ^ fftK c n

public theorem le_modSize (c n : Nat) : n ≤ modSize c n := by
  rw [modSize]
  have h₀ : 0 < 2 ^ fftK c n := Nat.two_pow_pos _
  generalize 2 ^ fftK c n = P at *
  have h₁ := Nat.div_add_mod (n + P - 1) P
  have h₂ := Nat.mod_lt (n + P - 1) h₀
  rw [Nat.mul_comm] at h₁
  lia

/--
`A B` modulo `β^N - 1` for `N = modSize c n`, up to a multiple, in a fresh array: by the FFT's
wrapped product (`FFTOps.fftMulModAt`) when the product is longer than the modulus, and otherwise by
`mul`, since it would not wrap.
-/
@[expose] public def fftMulModW (cfg : MulConfig) (n : Nat) (a : A) (ao al : Nat) (b : A)
    (bo bl : Nat) : A :=
  let k := fftK cfg.fftKFactor n
  let m := (n + 2 ^ k - 1) / 2 ^ k
  if m * 2 ^ k < al + bl then
    -- The window of the FFT, allocated only when the product wraps.
    let nn := FFTOps.fftModN LA.w k m
    let r := W.zeros (m * 2 ^ k + nn + 1)
    if FFTOps.FFTModCheck r 0 (m * 2 ^ k + nn + 1) a ao al b bo bl k m nn then
      FFTOps.fftMulModAt (mulPD cfg fftDepth) r 0 a ao al b bo bl k m nn
    else mul cfg (W.zeros (al + bl)) 0 a ao al b bo bl
  else mul cfg (W.zeros (al + bl)) 0 a ao al b bo bl

public theorem valAt_mul_fresh (cfg : MulConfig) (a : A) (ao al : Nat) (b : A) (bo bl : Nat) :
    valAt (mul cfg (W.zeros (al + bl)) 0 a ao al b bo bl) 0
      (LA.size (mul cfg (W.zeros (al + bl)) 0 a ao al b bo bl)) =
        valAt a ao al * valAt b bo bl := by
  obtain ⟨⟨s₁, -⟩, e⟩ := mul_spec cfg (W.zeros (al + bl)) 0 a ao al b bo bl
    (by rw [W.size_zeros]; lia)
  rw [s₁, W.size_zeros, e]

public theorem fftMulModW_spec (cfg : MulConfig) (n : Nat) (a : A) (ao al : Nat) (b : A)
    (bo bl : Nat) :
    valAt (fftMulModW cfg n a ao al b bo bl) 0 (LA.size (fftMulModW cfg n a ao al b bo bl)) %
        (2 ^ (LA.w * modSize cfg.fftKFactor n) - 1) =
      valAt a ao al * valAt b bo bl % (2 ^ (LA.w * modSize cfg.fftKFactor n) - 1) := by
  have hmul := valAt_mul_fresh cfg a ao al b bo bl
  unfold fftMulModW modSize
  dsimp only
  split
  · split
    · rename_i h
      obtain ⟨s₁, -, e⟩ := FFTOps.fftMulModAt_spec (mulPD cfg fftDepth) _ _ _ _ _ _ _ _ _ _ _
        (FFTOps.FFTModCheck.params h) (isMulPD _ _ _)
      rw [s₁, W.size_zeros]
      exact e
    · rw [hmul]
  · rw [hmul]

/--
The parameters `(r, k, bits)` of the cyclic transforms (`Ntt.nttMulCyc`) for products modulo
`β^N - 1` of `n` limbs, from `mulModNTT` limbs, when there are some with `N ≥ n`.
-/
@[expose] public def cycParams (cfg : MulConfig) (n : Nat) : Option (Nat × Nat × Nat) :=
  if cfg.mulModNTT ≤ n then
    let p := Ntt.nttCycParams A n
    if p.1 ≠ 0 ∧ n ≤ Ntt.cycLimbs A p.2.1 p.2.2 then some p else none
  else none

/--
The size `N` of the modulus `β^N - 1` of `mulModW` for products of `n` limbs: that of the cyclic
transforms, `bits 2^k / w`, when they apply, and otherwise `modSize` of the FFT.
-/
@[expose] public def modSizeW (cfg : MulConfig) (n : Nat) : Nat :=
  match cycParams (A := A) cfg n with
  | some p => Ntt.cycLimbs A p.2.1 p.2.2
  | none => modSize cfg.fftKFactor n

omit F B in
public theorem le_modSizeW (cfg : MulConfig) (n : Nat) : n ≤ modSizeW (A := A) cfg n := by
  unfold modSizeW
  split
  · rename_i p hp
    unfold cycParams at hp
    split at hp
    · dsimp only at hp
      split at hp
      · rename_i h; cases hp; exact h.2
      · cases hp
    · cases hp
  · exact le_modSize ..

/--
`A B` modulo `2^(bits 2^k) - 1` by the cyclic transforms, in a fresh array, or `none` when they do
not suit the sizes.
-/
@[expose] public def nttMulCycW (a : A) (ao al : Nat) (b : A) (bo bl : Nat) (r k bits : Nat) :
    Option A :=
  if h : ao + al ≤ LA.size a ∧ LA.size a * 16 + 16 < USize.size ∧ bo + bl ≤ LA.size b ∧
      LA.size b * 16 + 16 < USize.size then
    have ha : ao.toUSize.toNat + al.toUSize.toNat ≤ LA.size a := by
      have := h.2.1
      rw [USize.toNat_ofNat_of_lt' (by lia), USize.toNat_ofNat_of_lt' (by lia)]; exact h.1
    have hb : bo.toUSize.toNat + bl.toUSize.toNat ≤ LA.size b := by
      have := h.2.2.2
      rw [USize.toNat_ofNat_of_lt' (by lia), USize.toNat_ofNat_of_lt' (by lia)]; exact h.2.2.1
    Ntt.nttMulCyc a ao.toUSize al.toUSize ha h.2.1 b bo.toUSize bl.toUSize hb h.2.2.2 r k bits
  else none

omit F B in
public theorem nttMulCycW_spec (a : A) (ao al : Nat) (b : A) (bo bl : Nat) (r k bits : Nat)
    (res : A) (h : nttMulCycW a ao al b bo bl r k bits = some res) :
    valAt res 0 (LA.size res) % (2 ^ (LA.w * Ntt.cycLimbs A k bits) - 1) =
      valAt a ao al * valAt b bo bl % (2 ^ (LA.w * Ntt.cycLimbs A k bits) - 1) := by
  unfold nttMulCycW at h
  split at h
  · rename_i hc
    obtain ⟨hsa, hfa, hsb, hfb⟩ := hc
    have e1 : ao.toUSize.toNat = ao := USize.toNat_ofNat_of_lt' (by lia)
    have e2 : al.toUSize.toNat = al := USize.toNat_ofNat_of_lt' (by lia)
    have e3 : bo.toUSize.toNat = bo := USize.toNat_ofNat_of_lt' (by lia)
    have e4 : bl.toUSize.toNat = bl := USize.toNat_ofNat_of_lt' (by lia)
    have := Ntt.nttMulCyc_spec _ _ _ _ _ _ _ _ _ _ _ _ _ res h
    rw [e1, e2, e3, e4] at this
    exact this
  · cases h

/--
`A B` modulo `β^N - 1` for `N = modSizeW cfg n`, up to a multiple, in a fresh array: by the cyclic
transforms from `mulModNTT` limbs, else by the FFT (`fftMulModW`), and by `mul` when the product
would not wrap. Barrett's division takes its products this way (`NatOps.mulMod`).
-/
@[expose] public def mulModW (cfg : MulConfig) (n : Nat) (a : A) (ao al : Nat) (b : A)
    (bo bl : Nat) : A :=
  match cycParams (A := A) cfg n with
  | some (r, k, bits) =>
    if Ntt.cycLimbs A k bits < al + bl then
      match nttMulCycW a ao al b bo bl r k bits with
      | some res => res
      | none => mul cfg (W.zeros (al + bl)) 0 a ao al b bo bl
    else mul cfg (W.zeros (al + bl)) 0 a ao al b bo bl
  | none => fftMulModW cfg n a ao al b bo bl

public theorem mulModW_spec (cfg : MulConfig) (n : Nat) (a : A) (ao al : Nat) (b : A)
    (bo bl : Nat) :
    valAt (mulModW cfg n a ao al b bo bl) 0 (LA.size (mulModW cfg n a ao al b bo bl)) %
        (2 ^ (LA.w * modSizeW (A := A) cfg n) - 1) =
      valAt a ao al * valAt b bo bl % (2 ^ (LA.w * modSizeW (A := A) cfg n) - 1) := by
  have hmul := valAt_mul_fresh cfg a ao al b bo bl
  unfold mulModW modSizeW
  rcases hp : cycParams (A := A) cfg n with _ | ⟨r, k, bits⟩
  · exact fftMulModW_spec cfg n a ao al b bo bl
  · dsimp only
    split
    · split
      · rename_i res hres
        exact nttMulCycW_spec a ao al b bo bl r k bits res hres
      · rw [hmul]
    · rw [hmul]

end MPN.Dispatch
