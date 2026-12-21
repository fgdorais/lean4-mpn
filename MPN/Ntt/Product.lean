/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais, Kim Morrison
-/
module

public import MPN.Ntt.Transform
public import MPN.Ntt.Table

/-!
# Products by number-theoretic transforms

Products of large numbers by cyclic convolution modulo three or four primes (`NttOps`),
recombined by the Chinese remainder theorem.

The operands are cut into `cnt` coefficients of `bits` bits. Modulo each prime, both coefficient
sequences are transformed by a radix-4 transform of length `2^k` (`MPN.Ntt.Transform`), multiplied
pointwise, and transformed back; the pointwise products absorb the factor `2^k` and the Montgomery
factors. For lengths between powers of two there is a truncated transform of length `3 Q`,
`Q = 2^(k-2)`: the residues modulo `x^Q - 1`, `x^Q + 1` and `x^Q - i` for `i` a square root of
`-1` (`split3Loop`, `crt3Loop`). The residues are turned into the digits of the coefficients in the
mixed radix of the primes by Garner's algorithm, and the product is summed from them by Horner's
rule over the primes.

The coefficient size is chosen so that the coefficients of the product are below the product of
the primes, and the length, `2^k` or `3 2^(k-2)`, and the number of primes so that the work
`r L (k + 4)` is least.

From the products by transforms of Kim Morrison's draft of big numbers for Lean core
(kim-em/lean4, `bignum-refactor`), at any limb width.
-/

set_option linter.unusedSectionVars false

namespace MPN

namespace Ntt

/-! ## Sizes -/

/-- The bound on the bytes of the buffers of the transforms: `2^(numBits - 4)`. -/
@[inline, expose] public def maxBytes : Nat :=
  if System.Platform.numBits = 64 then 2 ^ 60 else 2 ^ 28

public theorem maxBytes_lt : maxBytes * 8 < USize.size := by
  have : USize.size = 2 ^ System.Platform.numBits := rfl
  rcases System.Platform.numBits_eq with h | h <;> simp [maxBytes, this, h]

public theorem maxBytes_ge : 2 ^ 28 ≤ maxBytes := by
  rcases System.Platform.numBits_eq with h | h <;> simp [maxBytes, h]

variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L] [N : NttOps A L]

public theorem fits_of_maxBytes {a : A} (h : LA.size a * 8 ≤ maxBytes) : Fits a := by
  have := maxBytes_lt; have := maxBytes_ge; unfold Fits; omega

public theorem fits_zeros {n : Nat} (h : n * 8 ≤ maxBytes) : Fits (R.zeros (A := A) n) :=
  fits_of_maxBytes (by rw [R.size_zeros]; exact h)

/-! ## Coefficients -/

/-- Limb `w` of `x[xo, xo + nx)`, or `0` past it. -/
@[inline, expose] public def wordAt (x : A) (xo nx : USize) (hx : xo.toNat + nx.toNat ≤ LA.size x)
    (hxf : Fits x) (w : USize) : L :=
  if h : w < nx then
    R.uget x (xo + w) (by
      have := USize.lt_iff_toNat_lt.mp h
      rw [hxf.add (by omega)]; omega)
  else R.zero

/-- The low `b` bits, for `0 < b ≤ w`. -/
@[inline, expose] public def lowBits (x : L) (b : USize) : L :=
  R.land x (R.shr (R.sub R.zero R.one) (R.ofUSize (R.wU - b)))

/--
The coefficient of `bits ≤ w + lgMin` bits at bit `pos` of `x[xo, xo + nx)`, as the Montgomery
form `c 2⁻ʷ` modulo `p`, below `2p`.
-/
@[inline, expose] public def coeffAt (p pinv : L) (x : A) (xo nx : USize)
    (hx : xo.toNat + nx.toNat ≤ LA.size x) (hxf : Fits x) (bits pos : USize) : L :=
  let w := pos / R.wU
  let sh := R.ofUSize (pos % R.wU)
  let x0 := wordAt x xo nx hx hxf w
  let x1 := wordAt x xo nx hx hxf (w + 1)
  let w1 := R.ofUSize (R.wU - 1)
  let lo := R.lor (R.shr x0 sh) (R.shl (R.shl x1 R.one) (R.sub w1 sh))
  if bits ≤ R.wU then redc (A := A) p pinv R.zero (lowBits (A := A) lo bits)
  else
    let x2 := wordAt x xo nx hx hxf (w + 2)
    let mid := R.lor (R.shr x1 sh) (R.shl (R.shl x2 R.one) (R.sub w1 sh))
    redc (A := A) p pinv (lowBits (A := A) mid (bits - R.wU)) lo

/-- Stores coefficient `c` at index `i < 2 half` through the first level of the transform. -/
@[inline, expose] public def splitStep (p c : L) (out : A) (hof : Fits out) (half i : USize)
    (hout : half.toNat + half.toNat ≤ LA.size out) (hi : i.toNat < half.toNat + half.toNat) : A :=
  if hl : i < half then
    have hl := USize.lt_iff_toNat_lt.mp hl
    have e : (i + half).toNat = i.toNat + half.toNat := hof.add (by omega)
    R.uset (R.uset out i c (by omega)) (i + half) c (by rw [R.size_uset]; omega)
  else
    have hl := not_lt_toNat hl
    have e : (i - half).toNat = i.toNat - half.toNat :=
      USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr hl)
    let o := R.uget out (i - half) (by omega)
    R.uset (R.uset out (i - half) (R.add o c) (by omega)) i (R.add (R.add (R.sub o c) p) p)
      (by rw [R.size_uset]; omega)

@[simp] public theorem size_splitStep (p c : L) (out : A) (hof half i hout hi) :
    LA.size (splitStep p c out hof half i hout hi) = LA.size out := by
  simp only [splitStep]; split <;> simp [R.size_uset]

/--
Coefficients `i ≤ c < cnt` of `x[xo, xo + nx)` into `out` of length `2 half`, through the first
level of the transform: `out[c] = out[c + half] = a_c` for `c < half`, then
`out[c - half] += a_c` and `out[c] := out[c - half] - a_c`.
-/
@[expose, specialize] public def splitLoop (p pinv : L) (x : A) (xo nx : USize)
    (hx : xo.toNat + nx.toNat ≤ LA.size x) (hxf : Fits x) (bits bw cnt half : USize) (out : A)
    (hof : Fits out) (hout : half.toNat + half.toNat ≤ LA.size out) (i pos : USize) : A :=
  if h : i < cnt ∧ i < half + half then
    have e : (half + half).toNat = half.toNat + half.toNat := hof.add (by omega)
    have h2 : i.toNat < half.toNat + half.toNat := by rw [← e]; exact USize.lt_iff_toNat_lt.mp h.2
    splitLoop p pinv x xo nx hx hxf bits bw cnt half
      (splitStep p (coeffAt p pinv x xo nx hx hxf bits pos) out hof half i hout h2)
      (by unfold Fits; rw [size_splitStep]; exact hof) (by rw [size_splitStep]; omega) (i + 1)
      (pos + bw)
  else out
termination_by cnt.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h.1]; have := USize.lt_iff_toNat_lt.mp h.1; omega

@[simp] public theorem size_splitLoop (p pinv : L) (x : A) (xo nx hx hxf bits bw cnt half out hof
    hout i pos) :
    LA.size (splitLoop p pinv x xo nx hx hxf bits bw cnt half out hof hout i pos) = LA.size out := by
  fun_induction splitLoop p pinv x xo nx hx hxf bits bw cnt half out hof hout i pos <;> simp_all

/-! ## Pointwise products -/

/-- `a[i] := a[i] b[i] K` (Montgomery) for `i < a.size`. -/
@[expose, specialize] public def pointMul (p pinv K : L) (a : A) (hf : Fits a) (b : A)
    (hab : LA.size a ≤ LA.size b) (i : USize) : A :=
  if hu : i < usz a then
    have h : i.toNat < LA.size a := hf.lt hu
    let p2 := R.add p p
    let c := mont (A := A) p pinv (red (A := A) p2 (mont (A := A) p pinv
      (red (A := A) p2 (R.uget a i h)) (red (A := A) p2 (R.uget b i (by omega))))) K
    pointMul p pinv K (R.uset a i c h) (hf.uset ..) b (by rw [R.size_uset]; omega) (i + 1)
  else a
termination_by LA.size a - i.toNat
decreasing_by rw [R.size_uset, hf.succ (by omega)]; omega

@[simp] public theorem size_pointMul (p pinv K : L) (a : A) (hf b hab i) :
    LA.size (pointMul p pinv K a hf b hab i) = LA.size a := by
  fun_induction pointMul p pinv K a hf b hab i <;> simp_all +zetaDelta [R.size_uset]

/-- `a[i] := a[i]² K` (Montgomery) for `i < a.size`. -/
@[expose, specialize] public def pointSqr (p pinv K : L) (a : A) (hf : Fits a) (i : USize) : A :=
  if hu : i < usz a then
    have h : i.toNat < LA.size a := hf.lt hu
    let p2 := R.add p p
    let x := red (A := A) p2 (R.uget a i h)
    pointSqr p pinv K (R.uset a i (mont (A := A) p pinv (red (A := A) p2 (mont (A := A) p pinv x x))
      K) h) (hf.uset ..) (i + 1)
  else a
termination_by LA.size a - i.toNat
decreasing_by rw [R.size_uset, hf.succ (by omega)]; omega

@[simp] public theorem size_pointSqr (p pinv K : L) (a : A) (hf i) :
    LA.size (pointSqr p pinv K a hf i) = LA.size a := by
  fun_induction pointSqr p pinv K a hf i <;> simp_all +zetaDelta [R.size_uset]

/-! ## The constants of one prime -/

/-- The Montgomery form of `1` modulo `p_i`, `2ʷ mod p_i`. -/
@[inline, expose] public def monOne (i : Nat) : L :=
  red (A := A) (N.P i) (mont (A := A) (N.P i) (N.Pinv i) R.one (N.R2 i))

/-- The factor `2^(4w) 2^-k` of the pointwise products modulo `p_i` for length `2^k`. -/
@[inline, expose] public def pointK (i k : Nat) : L :=
  let p := N.P i
  let pinv := N.Pinv i
  let r2 := N.R2 i
  let linv := R.sub p (R.shr (R.sub p R.one) (R.ofUSize k.toUSize))
  let r3 := red (A := A) p (mont (A := A) p pinv r2 r2)
  let r4 := red (A := A) p (mont (A := A) p pinv r3 r2)
  let r5 := red (A := A) p (mont (A := A) p pinv r4 r2)
  red (A := A) p (mont (A := A) p pinv r5 linv)

/-! ## The convolution modulo one prime -/

public theorem half_fits {half : USize} (hL : half.toNat * 16 ≤ maxBytes) :
    half.toNat * 16 + 16 < USize.size := by
  have := maxBytes_lt; have := maxBytes_ge; omega

/--
The cyclic convolution of length `L = 2^k` of the coefficients of `x` and `y` (of `x` itself
when `sq`) modulo `p_i`: `L` residues below `2p_i`.
-/
@[inline, expose] public def convPrime (i : Nat) (x : A) (xo nx : USize)
    (hx : xo.toNat + nx.toNat ≤ LA.size x) (hxf : Fits x) (y : A) (yo ny : USize)
    (hy : yo.toNat + ny.toNat ≤ LA.size y) (hyf : Fits y) (sq : Bool) (bits bw cx cy : USize)
    (k : Nat) (half : USize) (hL : half.toNat * 16 ≤ maxBytes) (h1 : 0 < half.toNat) : A :=
  let p := N.P i
  let pinv := N.Pinv i
  let one := monOne (A := A) i
  let wL := sqrN (A := A) p pinv (N.W i) (N.maxK - k)
  let wLi := sqrN (A := A) p pinv (N.Wi i) (N.maxK - k)
  let tw := twTable (A := A) p pinv one wL k half (half_fits hL) h1
  let twi := twTable (A := A) p pinv one wLi k half (half_fits hL) h1
  have htf : Fits tw := by unfold Fits tw; rw [size_twTable]; exact half_fits hL
  have htif : Fits twi := by unfold Fits twi; rw [size_twTable]; exact half_fits hL
  let K := pointK (A := A) i k
  have e2 : (half + half).toNat = half.toNat + half.toNat :=
    toNat_add_of_lt_size (by have := maxBytes_lt; omega)
  have hz : (half + half).toNat * 8 ≤ maxBytes := by omega
  have hzn : half.toNat + half.toNat ≤ LA.size (R.zeros (A := A) (half + half).toNat) := by
    rw [R.size_zeros, e2]; exact Nat.le_refl _
  let fa := fwdTop p pinv (splitLoop p pinv x xo nx hx hxf bits bw cx half
    (R.zeros (half + half).toNat) (fits_zeros hz) hzn 0 0)
    (by unfold Fits; rw [size_splitLoop, R.size_zeros]; have := maxBytes_lt; omega) tw htf
    (half >>> 1) (k % 2 == 0)
  have hfa : Fits fa := by
    unfold Fits fa; rw [size_fwdTop, size_splitLoop, R.size_zeros]; have := maxBytes_lt; omega
  let fa' :=
    if sq then pointSqr p pinv K fa hfa 0
    else
      let fb := fwdTop p pinv (splitLoop p pinv y yo ny hy hyf bits bw cy half
        (R.zeros (half + half).toNat) (fits_zeros hz) hzn 0 0)
        (by unfold Fits; rw [size_splitLoop, R.size_zeros]; have := maxBytes_lt; omega) tw htf
        (half >>> 1) (k % 2 == 0)
      pointMul p pinv K fa hfa fb (by simp only [fa, fb, size_fwdTop, size_splitLoop]; omega) 0
  invLevels p pinv fa' (by
    unfold Fits fa'; split <;> simp only [size_pointSqr, size_pointMul] <;> exact hfa) twi htif 1
    (by simp)

/-! ## Truncated transforms

A product with at most `3 L / 4` coefficients is determined by its residues modulo `x^Q - 1`,
`x^Q + 1` and `x^Q - i` for `Q = L / 4` and `i = ζ 1`, a square root of `-1`: the blocks `0`, `1`
and `2` of length `Q` of the transform of length `L` after two levels. The truncated transform
computes these three residues of each operand directly, then the levels below them, the pointwise
products and the inverse levels up to blocks of length `Q`, and recombines the three residues of
the product.
-/

/--
The coefficients `t`, `Q + t` and `2Q + t` of `bits` bits of `x[xo, xo + nx)`, at the bits `pos`,
`pos + qb` and `pos + 2 qb`, into `out[t]`, `out[Q + t]` and `out[2Q + t]` as their contributions
to the residues modulo `x^Q - 1`, `x^Q + 1` and `x^Q - i` (Montgomery form `iw`), for `t < Q`.
-/
@[expose, specialize] public def split3Loop (p pinv iw : L) (x : A) (xo nx : USize)
    (hx : xo.toNat + nx.toNat ≤ LA.size x) (hxf : Fits x) (bits bw Q qb : USize) (out : A)
    (hof : Fits out) (hout : Q.toNat + Q.toNat + Q.toNat ≤ LA.size out) (t pos : USize) : A :=
  if h : t < Q then
    have ht := USize.lt_iff_toNat_lt.mp h
    have e1 : (Q + t).toNat = Q.toNat + t.toNat := hof.add (by omega)
    have e0 : (Q + Q).toNat = Q.toNat + Q.toNat := hof.add (by omega)
    have e2 : (Q + Q + t).toNat = Q.toNat + Q.toNat + t.toNat := by
      rw [hof.add (by rw [e0]; omega), e0]
    let p2 := R.add p p
    let c0 := coeffAt p pinv x xo nx hx hxf bits pos
    let c1 := coeffAt p pinv x xo nx hx hxf bits (pos + qb)
    let c2 := coeffAt p pinv x xo nx hx hxf bits (pos + qb + qb)
    let e := red (A := A) p2 (R.add c0 c2)
    let f := red (A := A) p2 (R.add (R.sub c0 c2) p2)
    let m := mont (A := A) p pinv c1 iw
    split3Loop p pinv iw x xo nx hx hxf bits bw Q qb
      (R.uset (R.uset (R.uset out t (R.add e c1) (by omega)) (Q + t) (R.add (R.sub e c1) p2)
        (by rw [R.size_uset]; omega)) (Q + Q + t) (R.add f m) (by rw [R.size_uset, R.size_uset]; omega))
      (((hof.uset ..).uset ..).uset ..) (by rw [R.size_uset, R.size_uset, R.size_uset]; omega)
      (t + 1) (pos + bw)
  else out
termination_by Q.toNat - t.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[simp] public theorem size_split3Loop (p pinv iw : L) (x : A) (xo nx hx hxf bits bw Q qb out hof
    hout t pos) :
    LA.size (split3Loop p pinv iw x xo nx hx hxf bits bw Q qb out hof hout t pos) =
      LA.size out := by
  fun_induction split3Loop p pinv iw x xo nx hx hxf bits bw Q qb out hof hout t pos <;>
    simp_all +zetaDelta [R.size_uset]

/--
The coefficients `t`, `Q + t` and `2Q + t` of a polynomial of degree below `3Q` from a quarter of
its residues modulo `x^Q - 1`, `x^Q + 1` and `x^Q - i` at `a[t]`, `a[Q + t]` and `a[2Q + t]`, for
`t < Q`, reduced below `2p`.
-/
@[expose, specialize] public def crt3Loop (p pinv iw : L) (a : A) (hf : Fits a) (Q : USize)
    (ha : Q.toNat + Q.toNat + Q.toNat ≤ LA.size a) (t : USize) : A :=
  if h : t < Q then
    have ht := USize.lt_iff_toNat_lt.mp h
    have e1 : (Q + t).toNat = Q.toNat + t.toNat := hf.add (by omega)
    have e0 : (Q + Q).toNat = Q.toNat + Q.toNat := hf.add (by omega)
    have e2 : (Q + Q + t).toNat = Q.toNat + Q.toNat + t.toNat := by
      rw [hf.add (by rw [e0]; omega), e0]
    let p2 := R.add p p
    let r0 := R.uget a t (by omega)
    let r1 := R.uget a (Q + t) (by omega)
    let r2 := R.uget a (Q + Q + t) (by omega)
    let s := red (A := A) p2 (R.add r0 r1)
    let d := red (A := A) p2 (R.add (R.sub r0 r1) p2)
    let id := mont (A := A) p pinv d iw
    let w := red (A := A) p2 (R.add r2 r2)
    let u := red (A := A) p2 (R.add s w)
    let v := red (A := A) p2 (R.add (R.sub s w) p2)
    crt3Loop p pinv iw
      (R.uset (R.uset (R.uset a t (red (A := A) p2 (R.add (R.sub u id) p2)) (by omega)) (Q + t)
        (red (A := A) p2 (R.add d d)) (by rw [R.size_uset]; omega)) (Q + Q + t)
        (red (A := A) p2 (R.add v id)) (by rw [R.size_uset, R.size_uset]; omega))
      (((hf.uset ..).uset ..).uset ..) Q (by rw [R.size_uset, R.size_uset, R.size_uset]; omega)
      (t + 1)
  else a
termination_by Q.toNat - t.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[simp] public theorem size_crt3Loop (p pinv iw : L) (a : A) (hf Q ha t) :
    LA.size (crt3Loop p pinv iw a hf Q ha t) = LA.size a := by
  fun_induction crt3Loop p pinv iw a hf Q ha t <;> simp_all +zetaDelta [R.size_uset]

/--
The convolution of `convPrime` for at most `3 Q` coefficients of the product, `Q = 2^(k-2)`, by the
truncated transform: `3 Q` residues below `2p_i`.
-/
@[inline, expose] public def convPrime3 (i : Nat) (x : A) (xo nx : USize)
    (hx : xo.toNat + nx.toNat ≤ LA.size x) (hxf : Fits x) (y : A) (yo ny : USize)
    (hy : yo.toNat + ny.toNat ≤ LA.size y) (hyf : Fits y) (sq : Bool) (bits bw : USize) (k : Nat)
    (half : USize) (hL : half.toNat * 16 ≤ maxBytes) (h1 : 1 < half.toNat) : A :=
  let p := N.P i
  let pinv := N.Pinv i
  let one := monOne (A := A) i
  let wL := sqrN (A := A) p pinv (N.W i) (N.maxK - k)
  let wLi := sqrN (A := A) p pinv (N.Wi i) (N.maxK - k)
  let tw := twTable (A := A) p pinv one wL k half (half_fits hL) (by omega)
  let twi := twTable (A := A) p pinv one wLi k half (half_fits hL) (by omega)
  have htf : Fits tw := by unfold Fits tw; rw [size_twTable]; exact half_fits hL
  have htif : Fits twi := by unfold Fits twi; rw [size_twTable]; exact half_fits hL
  let iw := if h : (1 : USize).toNat < LA.size tw then R.uget tw 1 h else R.zero
  let K := pointK (A := A) i k
  let Q := half >>> 1
  have eQ : Q.toNat = half.toNat / 2 := usize_shr_toNat half 1 (by decide)
  have e2 : (Q + Q).toNat = Q.toNat + Q.toNat :=
    toNat_add_of_lt_size (by have := maxBytes_lt; omega)
  have e3 : (Q + Q + Q).toNat = Q.toNat + Q.toNat + Q.toNat := by
    rw [toNat_add_of_lt_size (by have := maxBytes_lt; omega), e2]
  have hz : (Q + Q + Q).toNat * 8 ≤ maxBytes := by omega
  have hzn : Q.toNat + Q.toNat + Q.toNat ≤ LA.size (R.zeros (A := A) (Q + Q + Q).toNat) := by
    rw [R.size_zeros, e3]; exact Nat.le_refl _
  have hzf : Fits (R.zeros (A := A) (Q + Q + Q).toNat) := fits_zeros hz
  let qb := Q * bw
  let fa := fwdTop p pinv (split3Loop p pinv iw x xo nx hx hxf bits bw Q qb
    (R.zeros (Q + Q + Q).toNat) hzf hzn 0 0)
    (by unfold Fits; rw [size_split3Loop]; exact hzf) tw htf (Q >>> 1) (k % 2 == 1)
  have hfa : Fits fa := by unfold Fits fa; rw [size_fwdTop, size_split3Loop]; exact hzf
  let fa' :=
    if sq then pointSqr p pinv K fa hfa 0
    else
      let fb := fwdTop p pinv (split3Loop p pinv iw y yo ny hy hyf bits bw Q qb
        (R.zeros (Q + Q + Q).toNat) hzf hzn 0 0)
        (by unfold Fits; rw [size_split3Loop]; exact hzf) tw htf (Q >>> 1) (k % 2 == 1)
      pointMul p pinv K fa hfa fb (by simp only [fa, fb, size_fwdTop, size_split3Loop]; omega) 0
  have hfa' : Fits fa' := by
    unfold Fits fa'; split <;> simp only [size_pointSqr, size_pointMul] <;> exact hfa
  let g := invLevelsTo p pinv fa' hfa' twi htif Q.toNat 1 (by simp)
  if h : Q.toNat + Q.toNat + Q.toNat ≤ LA.size g then
    crt3Loop p pinv iw g (by unfold Fits g; rw [size_invLevelsTo]; exact hfa') Q h 0
  else g

/-! ## Recombination

The residues of coefficient `c` modulo the primes are `res[i L + c]`. Garner's algorithm turns
them in place into the digits `v_i` of the coefficient in the mixed radix `p_0, p_1, …`:
`v_i = (res_i - Σ_{j<i} v_j p_0 ⋯ p_(j-1)) (p_0 ⋯ p_(i-1))⁻¹` modulo `p_i`. The product is then
`Σ_i p_0 ⋯ p_(i-1) V_i` with `V_i = Σ_c v_i[c] 2^(bits c)`, by Horner's rule from the top, modulo
`2^(w n)`.
-/

/-- `a[o + t] := a[o + t]` reduced below `p`, from below `2p`, for `t < L`. -/
@[expose, specialize] public def reduceLoop (p : L) (a : A) (hf : Fits a) (o L' : USize)
    (h : o.toNat + L'.toNat ≤ LA.size a) (t : USize) : A :=
  if ht : t < L' then
    have ht := USize.lt_iff_toNat_lt.mp ht
    have e : (o + t).toNat = o.toNat + t.toNat := hf.add (by omega)
    reduceLoop p (R.uset a (o + t) (red (A := A) p (red (A := A) (R.add p p)
      (R.uget a (o + t) (by omega)))) (by omega)) (hf.uset ..) o L' (by rw [R.size_uset]; omega)
      (t + 1)
  else a
termination_by L'.toNat - t.toNat
decreasing_by rw [toNat_succ_of_lt ht]; omega

@[simp] public theorem size_reduceLoop (p : L) (a : A) (hf o L' h t) :
    LA.size (reduceLoop p a hf o L' h t) = LA.size a := by
  fun_induction reduceLoop p a hf o L' h t <;> simp_all [R.size_uset]

/-- `a[d + t] := a[d + t] - a[s + t] M` modulo `p` (Montgomery), reduced, for `t < L`. -/
@[expose, specialize] public def garnerSub (p pinv M : L) (a : A) (hf : Fits a) (d s L' : USize)
    (hd : d.toNat + L'.toNat ≤ LA.size a) (hs : s.toNat + L'.toNat ≤ LA.size a) (t : USize) : A :=
  if ht : t < L' then
    have ht := USize.lt_iff_toNat_lt.mp ht
    have e : (d + t).toNat = d.toNat + t.toNat := hf.add (by omega)
    have e' : (s + t).toNat = s.toNat + t.toNat := hf.add (by omega)
    let x := R.uget a (d + t) (by omega)
    let y := red (A := A) p (mont (A := A) p pinv (R.uget a (s + t) (by omega)) M)
    garnerSub p pinv M (R.uset a (d + t) (red (A := A) p (R.sub (R.add x p) y)) (by omega))
      (hf.uset ..) d s L' (by rw [R.size_uset]; omega) (by rw [R.size_uset]; omega) (t + 1)
  else a
termination_by L'.toNat - t.toNat
decreasing_by rw [toNat_succ_of_lt ht]; omega

@[simp] public theorem size_garnerSub (p pinv M : L) (a : A) (hf d s L' hd hs t) :
    LA.size (garnerSub p pinv M a hf d s L' hd hs t) = LA.size a := by
  fun_induction garnerSub p pinv M a hf d s L' hd hs t <;> simp_all +zetaDelta [R.size_uset]

/-- `a[d + t] := a[d + t] Q` (Montgomery), reduced, for `t < L`. -/
@[expose, specialize] public def garnerScale (p pinv Q : L) (a : A) (hf : Fits a) (d L' : USize)
    (hd : d.toNat + L'.toNat ≤ LA.size a) (t : USize) : A :=
  if ht : t < L' then
    have ht := USize.lt_iff_toNat_lt.mp ht
    have e : (d + t).toNat = d.toNat + t.toNat := hf.add (by omega)
    garnerScale p pinv Q (R.uset a (d + t) (red (A := A) p (mont (A := A) p pinv
      (R.uget a (d + t) (by omega)) Q)) (by omega)) (hf.uset ..) d L' (by rw [R.size_uset]; omega)
      (t + 1)
  else a
termination_by L'.toNat - t.toNat
decreasing_by rw [toNat_succ_of_lt ht]; omega

@[simp] public theorem size_garnerScale (p pinv Q : L) (a : A) (hf d L' hd t) :
    LA.size (garnerScale p pinv Q a hf d L' hd t) = LA.size a := by
  fun_induction garnerScale p pinv Q a hf d L' hd t <;> simp_all [R.size_uset]

/-- The Garner digits modulo `p_i`: subtracts the digits `j ≤ l < i`, then scales. -/
@[expose, specialize] public def garnerPrime (a : A) (hf : Fits a) (L' : USize) (i j : Nat) : A :=
  if j < i then
    let d := USize.ofNat i * L'
    let s := USize.ofNat j * L'
    if h : d.toNat + L'.toNat ≤ LA.size a ∧ s.toNat + L'.toNat ≤ LA.size a then
      garnerPrime (garnerSub (N.P i) (N.Pinv i) (N.GM i j) a hf d s L' h.1 h.2 0)
        (by unfold Fits; rw [size_garnerSub]; exact hf) L' i (j + 1)
    else a
  else
    let d := USize.ofNat i * L'
    if h : d.toNat + L'.toNat ≤ LA.size a then garnerScale (N.P i) (N.Pinv i) (N.GQ i) a hf d L' h 0
    else a
termination_by i - j

@[simp] public theorem size_garnerPrime (a : A) (hf L' i j) :
    LA.size (garnerPrime a hf L' i j) = LA.size a := by
  fun_induction garnerPrime a hf L' i j <;> simp_all

/-- Reduces the residues modulo `p_i` below `p_i`. -/
@[inline, expose] public def reduceAt (a : A) (hf : Fits a) (L' : USize) (i : Nat) : A :=
  if h : (USize.ofNat i * L').toNat + L'.toNat ≤ LA.size a then
    reduceLoop (N.P i) a hf (USize.ofNat i * L') L' h 0
  else a

@[simp] public theorem size_reduceAt (a : A) (hf L' i) :
    LA.size (reduceAt a hf L' i) = LA.size a := by
  simp only [reduceAt]; split <;> simp

/-- Reduces the residues modulo `p_i` and turns them into Garner digits. -/
@[inline, expose] public def garnerStep (a : A) (hf : Fits a) (L' : USize) (i : Nat) : A :=
  if i = 0 then reduceAt a hf L' i
  else garnerPrime (reduceAt a hf L' i) (by unfold Fits; rw [size_reduceAt]; exact hf) L' i 0

@[simp] public theorem size_garnerStep (a : A) (hf L' i) :
    LA.size (garnerStep a hf L' i) = LA.size a := by
  simp only [garnerStep]; split <;> simp

/-- The Garner digits modulo `p_i, …, p_(r-1)`. -/
@[expose, specialize] public def garnerAll (a : A) (hf : Fits a) (L' : USize) (r i : Nat) : A :=
  if i < r then
    garnerAll (garnerStep a hf L' i) (by unfold Fits; rw [size_garnerStep]; exact hf) L' r (i + 1)
  else a
termination_by r - i

@[simp] public theorem size_garnerAll (a : A) (hf L' r i) :
    LA.size (garnerAll a hf L' r i) = LA.size a := by
  fun_induction garnerAll a hf L' r i <;> simp_all

/-- `xw[j, n) := xw[j, n) p + carry`, modulo `2^(w (n - j))`. -/
@[expose, specialize] public def mulAddW (p : L) (xw : A) (hf : Fits xw) (j : USize) (carry : L) : A :=
  if h : j < usz xw then
    have hj : j.toNat < LA.size xw := hf.lt h
    let m := R.mulAdd2 (R.uget xw j hj) p carry R.zero
    mulAddW p (R.uset xw j m.1 hj) (hf.uset ..) (j + 1) m.2
  else xw
termination_by LA.size xw - j.toNat
decreasing_by rw [R.size_uset, hf.succ (by omega)]; omega

@[simp] public theorem size_mulAddW (p : L) (xw : A) (hf j carry) :
    LA.size (mulAddW p xw hf j carry) = LA.size xw := by
  fun_induction mulAddW p xw hf j carry <;> simp_all +zetaDelta [R.size_uset]

/-- `out[o, n) += carry`, modulo `2^(w (n - o))`. -/
@[expose, specialize] public def carryLoop (out : A) (hf : Fits out) (o : USize) (carry : L) : A :=
  if R.isZero carry then out
  else if h : o < usz out then
    have ho : o.toNat < LA.size out := hf.lt h
    let s := R.add (R.uget out o ho) carry
    carryLoop (R.uset out o s ho) (hf.uset ..) (o + 1) (R.ofBool (R.ltB s carry))
  else out
termination_by LA.size out - o.toNat
decreasing_by rw [R.size_uset, hf.succ (by omega)]; omega

@[simp] public theorem size_carryLoop (out : A) (hf o carry) :
    LA.size (carryLoop out hf o carry) = LA.size out := by
  fun_induction carryLoop out hf o carry <;> simp_all +zetaDelta [R.size_uset]

/-- `out += lo 2^(w v) + hi 2^(w (v + 1))`, modulo `2^(w n)`. -/
@[inline, expose] public def addTwo (out : A) (hf : Fits out) (v : USize) (lo hi : L) : A :=
  if h : v < usz out then
    have hv : v.toNat < LA.size out := hf.lt h
    let q := R.addC (R.uget out v hv) lo R.zero
    let out' := R.uset out v q.1 hv
    if h1 : v + 1 < usz out' then
      have hv1 : (v + 1).toNat < LA.size out' := (hf.uset ..).lt h1
      let q' := R.addC (R.uget out' (v + 1) hv1) hi q.2
      carryLoop (R.uset out' (v + 1) q'.1 hv1) ((hf.uset ..).uset ..) (v + 1 + 1) q'.2
    else out'
  else out

@[simp] public theorem size_addTwo (out : A) (hf v lo hi) :
    LA.size (addTwo out hf v lo hi) = LA.size out := by
  simp only [addTwo]; split <;> (try split) <;> simp [R.size_uset]

/--
`out += Σ_{i ≤ c < cnt} a[o + c] 2^(pos + bw (c - i))`, modulo `2^(w n)`, for digits below
`2^(w - 1)`.
-/
@[expose, specialize] public def packAdd (out : A) (hof : Fits out) (a : A) (hf : Fits a)
    (o cnt bw : USize) (h : o.toNat + cnt.toNat ≤ LA.size a) (c pos : USize) : A :=
  if hc : c < cnt then
    have hc := USize.lt_iff_toNat_lt.mp hc
    have e : (o + c).toNat = o.toNat + c.toNat := hf.add (by omega)
    let d := R.uget a (o + c) (by omega)
    let sh := R.ofUSize (pos % R.wU)
    let w1 := R.ofUSize (R.wU - 1)
    packAdd (addTwo out hof (pos / R.wU) (R.shl d sh) (R.shr (R.shr d R.one) (R.sub w1 sh)))
      (by unfold Fits; rw [size_addTwo]; exact hof) a hf o cnt bw h (c + 1) (pos + bw)
  else out
termination_by cnt.toNat - c.toNat
decreasing_by rw [toNat_succ_of_lt hc]; omega

@[simp] public theorem size_packAdd (out : A) (hof a hf o cnt bw h c pos) :
    LA.size (packAdd out hof a hf o cnt bw h c pos) = LA.size out := by
  fun_induction packAdd out hof a hf o cnt bw h c pos <;> simp_all

/-- One step of Horner's rule: `out := out p_i + V_i`. -/
@[inline, expose] public def hornerStep (a : A) (hf : Fits a) (L' cnt bw : USize) (out : A)
    (hof : Fits out) (i : Nat) : A :=
  if h : (USize.ofNat i * L').toNat + cnt.toNat ≤ LA.size a then
    packAdd (mulAddW (N.P i) out hof 0 R.zero) (by unfold Fits; rw [size_mulAddW]; exact hof) a hf
      (USize.ofNat i * L') cnt bw h 0 0
  else mulAddW (N.P i) out hof 0 R.zero

@[simp] public theorem size_hornerStep (a : A) (hf L' cnt bw out hof i) :
    LA.size (hornerStep a hf L' cnt bw out hof i) = LA.size out := by
  simp only [hornerStep]; split <;> simp

/-- Horner's rule over the primes `i - 1, …, 0`: `out := out p_l + V_l`. -/
@[expose, specialize] public def hornerAll (a : A) (hf : Fits a) (L' cnt bw : USize) (out : A)
    (hof : Fits out) : Nat → A
  | 0 => out
  | i + 1 =>
    hornerAll a hf L' cnt bw (hornerStep a hf L' cnt bw out hof i)
      (by unfold Fits; rw [size_hornerStep]; exact hof) i

@[simp] public theorem size_hornerAll (a : A) (hf L' cnt bw out hof i) :
    LA.size (hornerAll a hf L' cnt bw out hof i) = LA.size out := by
  induction i generalizing out with
  | zero => rfl
  | succ i ih => simp only [hornerAll]; rw [ih, size_hornerStep]

/-! ## Parameters -/

/-- `⌈log₂ n⌉`. -/
@[inline, expose] public def clog2 (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- The number of coefficients of `bits` bits of `n` limbs of `w` bits. -/
@[inline, expose] public def nttCount (w n bits : Nat) : Nat := (w * n + bits - 1) / bits

variable (A) in
/--
Whether `r` primes, length `2^k` and `bits`-bit coefficients fit a product of `na` and `nb` limbs.
The length is a shift, which does not allocate while it is small, unlike `2 ^ k`.
-/
@[inline, expose] public def nttFits (na nb r k bits : Nat) : Bool :=
  3 ≤ r && r ≤ N.count && 2 ≤ k && k ≤ N.maxK && 0 < bits && bits ≤ LA.w + N.lgMin &&
    nttCount LA.w na bits + nttCount LA.w nb bits ≤ (1 <<< k) + 1 &&
    2 * bits + clog2 (nttCount LA.w nb bits) + 1 ≤ N.lgProd * r

variable (A) in
/-- The least number of primes, from `3`, for which `bits`-bit coefficients fit, or `0`. -/
@[inline, expose] public def nttPrimesFor (na nb k bits : Nat) : Nat :=
  if nttFits A na nb 3 k bits then 3 else if nttFits A na nb 4 k bits then 4 else 0

variable (A) in
/--
Whether `r` primes, the truncated transform of length `3 2^(k-2)` and `bits`-bit coefficients fit
a product of `na` and `nb` limbs.
-/
@[inline, expose] public def ntt3Fits (na nb r k bits : Nat) : Bool :=
  3 ≤ r && r ≤ N.count && 4 ≤ k && k ≤ N.maxK && 0 < bits && bits ≤ LA.w + N.lgMin &&
    nttCount LA.w na bits + nttCount LA.w nb bits ≤ 3 * (1 <<< (k - 2)) + 1 &&
    2 * bits + clog2 (nttCount LA.w nb bits) + 1 ≤ N.lgProd * r

variable (A) in
/-- The least number of primes, from `3`, for which the truncated transform fits, or `0`. -/
@[inline, expose] public def ntt3PrimesFor (na nb k bits : Nat) : Nat :=
  if ntt3Fits A na nb 3 k bits then 3 else if ntt3Fits A na nb 4 k bits then 4 else 0

/--
The work `r M (k + 4)` of `r` primes and the transform length `M`: `3 2^(k-2)` if `tr`, else `2^k`.
It is a `UInt64`, at most `4 2^32 36 < 2^40` for `k ≤ 32`, so that no big `Nat` arises on 32-bit
platforms.
-/
@[inline, expose] public def nttWork (r k : Nat) (tr : Bool) : UInt64 :=
  r.toUInt64 * (if tr then 3 <<< (k - 2).toUInt64 else 1 <<< k.toUInt64) * (k + 4).toUInt64

variable (A) in
/--
`⌈s / (L - 1)⌉`, the coefficient size of `nttSearch` for `s` bits and length `L`, or `0` if it is
too large, so that it is a small `Nat`.
-/
@[inline, expose] public def nttBits (s L : UInt64) : Nat :=
  let b := (s + L - 2) / (L - 1)
  if b.toNat ≤ LA.w + N.lgMin then b.toNat else 0

variable (A) in
/--
The search over the lengths `2^k` and `3 2^(k-2)`, for `k ≤ maxK` and `2^(k+6) ≤ maxBytes`, for the
least work `r M (k + 4)` of `r` primes and length `M`. The lengths, the bit count `s = w (na + nb)`
and the work are `UInt64`s, and `na`, `nb`, `k` and the coefficient sizes small, so that no step
creates a big `Nat`, on 32-bit platforms too.
-/
@[expose] public def nttSearch (na nb : Nat) (s : UInt64) (k : Nat) (best : Nat × Nat × Nat × Bool)
    (cost : UInt64) : Nat × Nat × Nat × Bool :=
  let L' : UInt64 := 1 <<< k.toUInt64
  if k ≤ N.maxK ∧ L' * 64 ≤ maxBytes.toUInt64 then
    let bits := nttBits A s L'
    let r := nttPrimesFor A na nb k bits
    let c := nttWork r k false
    let bits3 := nttBits A s (3 <<< (k - 2).toUInt64)
    let r3 := ntt3PrimesFor A na nb k bits3
    let c3 := nttWork r3 k true
    -- the recursion under the conditions, so that the kernel does not unfold it for symbolic sizes
    if r ≠ 0 ∧ (cost = 0 ∨ c < cost) then
      if 4 ≤ k ∧ r3 ≠ 0 ∧ (c = 0 ∨ c3 < c) then nttSearch na nb s (k + 1) (r3, k, bits3, true) c3
      else nttSearch na nb s (k + 1) (r, k, bits, false) c
    else if 4 ≤ k ∧ r3 ≠ 0 ∧ (cost = 0 ∨ c3 < cost) then
      nttSearch na nb s (k + 1) (r3, k, bits3, true) c3
    else nttSearch na nb s (k + 1) best cost
  else best
termination_by 33 - k
decreasing_by all_goals have := N.maxK_le; omega

variable (A) in
/--
`(r, k, bits, tr)`: the parameters for a product of `na` and `nb` limbs, by the truncated transform
of length `3 2^(k-2)` if `tr`, else by the transform of length `2^k`; `r = 0` if there are none or
`16 (na + nb) > maxBytes`, which keeps `w na` and `w nb` small.
-/
@[inline, expose] public def nttParams (na nb : Nat) : Nat × Nat × Nat × Bool :=
  if (na + nb) * 16 ≤ maxBytes ∧ N.count ≠ 0 then
    nttSearch A na nb (LA.w.toUInt64 * (na + nb).toUInt64) 2 (0, 0, 0, false) 0
  else (0, 0, 0, false)

/-! ## The product -/

/-- `res` with `src` copied in at `o`, if it fits. -/
@[inline, expose] public def copyAt (res src : A) (o : USize) : A :=
  if o.toNat + LA.size src ≤ LA.size res then R.copyIn res o.toNat src 0 (LA.size src) else res

@[simp] public theorem size_copyAt (res src : A) (o : USize) :
    LA.size (copyAt res src o) = LA.size res := by
  simp only [copyAt]; split
  · rw [R.size_copyIn _ _ _ _ _ (by assumption)]
  · rfl

/-- The residues modulo `p_i`, …, `p_(r-1)` into `res` at `i L`. -/
@[expose, specialize] public def convAll (x : A) (xo nx : USize)
    (hx : xo.toNat + nx.toNat ≤ LA.size x) (hxf : Fits x) (y : A) (yo ny : USize)
    (hy : yo.toNat + ny.toNat ≤ LA.size y) (hyf : Fits y) (sq : Bool) (bits bw cx cy : USize)
    (k : Nat) (half : USize) (hL : half.toNat * 16 ≤ maxBytes) (h1 : 0 < half.toNat) (r : Nat)
    (res : A) : Nat → A
  | 0 => res
  | i + 1 =>
    convAll x xo nx hx hxf y yo ny hy hyf sq bits bw cx cy k half hL h1 r
      (copyAt res (convPrime (r - (i + 1)) x xo nx hx hxf y yo ny hy hyf sq bits bw cx cy k half hL
        h1) (USize.ofNat (r - (i + 1)) * (half + half))) i

@[simp] public theorem size_convAll (x : A) (xo nx hx hxf y yo ny hy hyf sq bits bw cx cy k half hL
    h1 r res i) :
    LA.size (convAll x xo nx hx hxf y yo ny hy hyf sq bits bw cx cy k half hL h1 r res i) =
      LA.size res := by
  induction i generalizing res with
  | zero => rfl
  | succ i ih => simp only [convAll]; rw [ih, size_copyAt]

/-- The residues modulo `p_i`, …, `p_(r-1)` into `res` at `i L3`, by the truncated transform. -/
@[expose, specialize] public def convAll3 (x : A) (xo nx : USize)
    (hx : xo.toNat + nx.toNat ≤ LA.size x) (hxf : Fits x) (y : A) (yo ny : USize)
    (hy : yo.toNat + ny.toNat ≤ LA.size y) (hyf : Fits y) (sq : Bool) (bits bw : USize) (k : Nat)
    (half : USize) (hL : half.toNat * 16 ≤ maxBytes) (h1 : 1 < half.toNat) (r : Nat) (L3 : USize)
    (res : A) : Nat → A
  | 0 => res
  | i + 1 =>
    convAll3 x xo nx hx hxf y yo ny hy hyf sq bits bw k half hL h1 r L3
      (copyAt res (convPrime3 (r - (i + 1)) x xo nx hx hxf y yo ny hy hyf sq bits bw k half hL h1)
        (USize.ofNat (r - (i + 1)) * L3)) i

@[simp] public theorem size_convAll3 (x : A) (xo nx hx hxf y yo ny hy hyf sq bits bw k half hL h1 r
    L3 res i) :
    LA.size (convAll3 x xo nx hx hxf y yo ny hy hyf sq bits bw k half hL h1 r L3 res i) =
      LA.size res := by
  induction i generalizing res with
  | zero => rfl
  | succ i ih => simp only [convAll3]; rw [ih, size_copyAt]

public theorem toNat_toUInt64_of_lt (k : Nat) (h : k < 2 ^ 64) : k.toUInt64.toNat = k :=
  UInt64.toNat_ofNat_of_lt' h

/-- `2^k` as a `USize`, for `k < numBits`. -/
@[inline, expose] public def pow2USize (k : Nat) : USize := (1 : USize) <<< k.toUSize

public theorem pow2USize_toNat (k : Nat) (h : 2 ^ k < USize.size) :
    (pow2USize k).toNat = 2 ^ k := by
  have hk : k < System.Platform.numBits := by
    have : USize.size = 2 ^ System.Platform.numBits := rfl
    rw [this] at h; exact (Nat.pow_lt_pow_iff_right (by decide)).mp h
  have hk' : k < USize.size := by
    have := Nat.lt_two_pow_self (n := System.Platform.numBits)
    have : USize.size = 2 ^ System.Platform.numBits := rfl
    omega
  rw [pow2USize, USize.toNat_shiftLeft, USize.toNat_ofNat_of_lt' hk', USize.toNat_one,
    Nat.mod_eq_of_lt (a := k) (by omega), Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt h]

/--
The product of `x[xo, xo + nx)` and `y[yo, yo + ny)` (of `x` with itself when `sq`) by the
transforms, in `nx + ny` limbs, or `none` if the sizes are out of range.
-/
@[expose] public def nttMul (x : A) (xo nx : USize) (hx : xo.toNat + nx.toNat ≤ LA.size x)
    (hxf : Fits x) (y : A) (yo ny : USize) (hy : yo.toNat + ny.toNat ≤ LA.size y) (hyf : Fits y)
    (sq : Bool) : Option A :=
  let (r, k, b, tr) := nttParams A nx.toNat ny.toNat
  let cx := nttCount LA.w nx.toNat b
  let cy := nttCount LA.w ny.toNat b
  if tr then
    if h : ntt3Fits A nx.toNat ny.toNat r k b ∧ 2 ^ k * r * 16 ≤ maxBytes ∧
        (nx.toNat + ny.toNat) * 8 ≤ maxBytes then
      have hr : 0 < r := by simp only [ntt3Fits, Bool.and_eq_true, decide_eq_true_eq] at h; omega
      have hk4 : 4 ≤ k := by simp only [ntt3Fits, Bool.and_eq_true, decide_eq_true_eq] at h; omega
      have hk : 2 ^ (k - 1) * 16 ≤ maxBytes := by
        have : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        have : 2 ^ k * 16 ≤ 2 ^ k * r * 16 :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hr)
        omega
      have hsz : 2 ^ (k - 1) < USize.size := by have := maxBytes_lt; omega
      let half := pow2USize (k - 1)
      have ehalf : half.toNat = 2 ^ (k - 1) := pow2USize_toNat (k - 1) hsz
      have h1 : 1 < half.toNat := by rw [ehalf]; exact Nat.one_lt_two_pow (by omega)
      let L3 := 3 * pow2USize (k - 2)
      let res := convAll3 x xo nx hx hxf y yo ny hy hyf sq b.toUSize b.toUSize k half
        (by rw [ehalf]; exact hk) h1 r L3 (R.zeros (2 ^ k * r)) r
      have hres : Fits res := by
        unfold Fits res; rw [size_convAll3, R.size_zeros]; have := maxBytes_lt; omega
      have hn : Fits (R.zeros (A := A) (nx.toNat + ny.toNat)) := fits_zeros h.2.2
      some (hornerAll (garnerAll res hres L3 r 0) (by unfold Fits; rw [size_garnerAll]; exact hres)
        L3 (cx + cy - 1).toUSize b.toUSize (R.zeros (nx.toNat + ny.toNat)) hn r)
    else none
  else
    if h : nttFits A nx.toNat ny.toNat r k b ∧ 2 ^ k * r * 16 ≤ maxBytes ∧
        (nx.toNat + ny.toNat) * 8 ≤ maxBytes then
      have hr : 0 < r := by simp only [nttFits, Bool.and_eq_true, decide_eq_true_eq] at h; omega
      have hk2 : 2 ≤ k := by simp only [nttFits, Bool.and_eq_true, decide_eq_true_eq] at h; omega
      have hk : 2 ^ (k - 1) * 16 ≤ maxBytes := by
        have : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        have : 2 ^ k * 16 ≤ 2 ^ k * r * 16 :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hr)
        omega
      have hsz : 2 ^ (k - 1) < USize.size := by have := maxBytes_lt; omega
      let half := pow2USize (k - 1)
      have ehalf : half.toNat = 2 ^ (k - 1) := pow2USize_toNat (k - 1) hsz
      have h1 : 0 < half.toNat := by rw [ehalf]; exact Nat.two_pow_pos _
      let L' := half + half
      let res := convAll x xo nx hx hxf y yo ny hy hyf sq b.toUSize b.toUSize cx.toUSize cy.toUSize
        k half (by rw [ehalf]; exact hk) h1 r (R.zeros (2 ^ k * r)) r
      have hres : Fits res := by
        unfold Fits res; rw [size_convAll, R.size_zeros]; have := maxBytes_lt; omega
      have hn : Fits (R.zeros (A := A) (nx.toNat + ny.toNat)) := fits_zeros h.2.2
      some (hornerAll (garnerAll res hres L' r 0) (by unfold Fits; rw [size_garnerAll]; exact hres)
        L' (cx + cy - 1).toUSize b.toUSize (R.zeros (nx.toNat + ny.toNat)) hn r)
    else none

end Ntt

end MPN
