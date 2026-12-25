/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Generic.Sqrt
public import MPN.SqrtSmall
public import MPN.Div.Basecase
public import MPN.Toom.Mul

/-!
# The square root in place

`sqrtRemIn cfg t t₂ x` is `(⌊√X⌋, X - ⌊√X⌋²)` for the limbs `X` of `x`, by the recursion of
P. Zimmermann, *Karatsuba Square Root* (INRIA research report 3805, 1999), as Algorithm 1.12
(`SqrtRem`) of R. P. Brent and P. Zimmermann, *Modern Computer Arithmetic* (2010) states it, on
three arrays that it allocates once: the number, which becomes the remainder, the root, and a
scratch array for the division and the square.

For `N` of `2 n` limbs with `β^(2n) ≤ 4 N`, with `l = ⌊n / 2⌋`, `h = n - l` and `B = βˡ`,
`N = N₁ B² + a₁ B + a₀`, the recursion (`sqrtRemRec`):

* takes the root `s'` of the top `2 h` limbs `N₁` into the top `h` limbs of the root, and their
  remainder `r' ≤ 2 s'` in place of their low `h + 1` limbs;
* reads `X = r' B + a₁`, which is then `n + 1` limbs of the number from limb `l`, into the scratch
  array, halved: `Y = ⌊X / 2⌋` has `n` limbs. Its top `h` limbs are at most `s'`, and `s'` is
  taken off them once when they equal it, which makes the quotient `q = ⌊X / (2 s')⌋` exactly `B`.
  Otherwise the schoolbook division in place (`Schoolbook.loopN`, by `s'`, whose top bit is set)
  leaves `q = ⌊Y / s'⌋` in limbs `h` to `n - 1` of the scratch array and `Y mod s'` below;
* writes `q` below `s'` in the root, and `u = X mod 2 s' = 2 (Y mod s') + (X mod 2)` above `a₀` in
  the number, which then holds `U = u B + a₀` in `n + 1` limbs;
* squares `q` into the scratch array and takes it off `U`, which is the remainder of
  `s = s' B + q` unless `U < q²`; then the root is `s - 1` and its remainder `U + 2 s - 1 - q²`.

The base is `n ≤ 2`, on words (`MPN.WordArray.fixRoot`, `sqrtRemShifted`). The top level
(`sqrtRemIn`) shifts `X` left by an even number `2 c` of bits into `2 n` limbs with
`β^(2n) ≤ 4 N`, and shifts back: with `S = s 2ᶜ + s₀` the root of `N = X 4ᶜ` and `R` its
remainder, `X - s² = (R + s₀ S + s₀ (S - s₀)) / 4ᶜ`, for a limb `s₀ < 2ᶜ`: two passes of a product
by a limb, where the remainder from `X` would take a square.

The operations are the in-place passes of `MPN.Toom.ToomOps` on windows, the schoolbook division
of `MPN.Div.Basecase`, and the squares of `MPN.Toom.Mul`, all for limbs of any width. This file
was written from the two references above and the code of this library alone.
-/

namespace MPN.SqrtIn

open LimbArray WordArray Toom

variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L] [F : WordFolds A L]
  [T : ToomOps A L]

/-! ## Limbs and windows -/

variable (A) in
/-- The array of the one limb `1`, read only. -/
@[inline, expose] public def oneA : A := SqrtSmall.setW (R.zeros 1) 0 R.one

variable (A) in
/--
Whether the `n` limbs of `a` from `ao` are below the `n` limbs of `b` from `bo`, from the top limb
down.
-/
@[expose, specialize] public def ltAt (a : A) (ao : Nat) (b : A) (bo : Nat) : Nat → Bool
  | 0 => false
  | n + 1 =>
    let x := LA.get a (ao + n)
    let y := LA.get b (bo + n)
    if R.eqB x y then ltAt a ao b bo n else R.ltB x y

variable (A) in
/--
`q = ⌊Y / V⌋` and `Y mod V` for the `i + n` limbs `Y` of `w` from `0` and the `n` limbs `V` of `v`
from `vo`, with `Y < V βⁱ` and the top bit of `V` set: the remainder in limbs `0` to `n - 1` of
`w` and the quotient in limbs `n` to `n + i - 1`, by `Schoolbook.loopN` in place.
-/
@[inline, expose] public def divIn (t t₂ : USize) (w v : A) (vo n i : Nat) : A :=
  if h : vo + n ≤ LA.size v ∧ vo + n < USize.size ∧ 2 ≤ n ∧ n < USize.size ∧ i < USize.size then
    Schoolbook.loopN A t t₂ w v vo.toUSize n.toUSize
      ⟨by rw [Nat.toUSize_eq, Nat.toUSize_eq, USize.toNat_ofNat_of_lt' (by lia),
          USize.toNat_ofNat_of_lt' (by lia)]; lia,
        by rw [Nat.toUSize_eq, Nat.toUSize_eq, USize.toNat_ofNat_of_lt' (by lia),
          USize.toNat_ofNat_of_lt' (by lia)]; lia⟩
      (by rw [Nat.toUSize_eq, USize.toNat_ofNat_of_lt' (by lia)]; lia) i.toUSize
  else
    writeNat (writeNat w 0 n (valAt w 0 (i + n) % valAt v vo n)) n i
      (valAt w 0 (i + n) / valAt v vo n)

/-! ## The recursion -/

variable (A) in
/--
The base, `n ≤ 2`: the root of the `2 n` limbs `N` of `a` from `ao` into the `n` limbs of `s` from
`so`, and `N - ⌊√N⌋²` into the `n + 1` limbs of `a` from `ao`.
-/
@[inline, expose] public def sqrtRemBase (a : A) (ao : Nat) (s : A) (so n : Nat) : A × A :=
  let x₀ := LA.get a ao
  let x₁ := LA.get a (ao + 1)
  if n ≤ 1 then
    let p := fixRoot A R.zero x₁ x₀ R.zero (sqrt2W A x₁ x₀)
    (SqrtSmall.setW (SqrtSmall.setW a ao p.2.2.1) (ao + 1) p.2.2.2.1, SqrtSmall.setW s so p.2.1)
  else
    let x₂ := LA.get a (ao + 2)
    let p := sqrtRemShifted A (LA.get a (ao + 3)) x₂ x₁ x₀ 0 0 x₂ x₁ x₀
    (SqrtSmall.setW (SqrtSmall.setW (SqrtSmall.setW a ao p.2.2.1) (ao + 1) p.2.2.2.1) (ao + 2)
        p.2.2.2.2,
      SqrtSmall.setW (SqrtSmall.setW s so p.2.1) (so + 1) p.1)

/--
The remainder and the root from `U` in the `n + 1` limbs of `a` from `ao`, `q²` in the `n + 1`
limbs of `w` from `0`, and `s = s' B + q` in the `n` limbs of `r` from `so`, as `s' B + q₀` with
`q = B` when `top` and `q₀ = 0`, else `q = q₀`: `U - q²` and `s` when `q² ≤ U`; otherwise
`U + 2 (s - 1) + 1 - q²` and `s - 1`, whose low `l` limbs are `B - 1` when `top`, else `q₀ - 1`.
When `top`, `q² ≤ U` cannot happen: the root would be `(s' + 1) B`, whose square exceeds
`N < (N₁ + 1) B² ≤ (s' + 1)² B²`.
-/
@[inline, expose] public def fixRem (a : A) (ao : Nat) (r : A) (so : Nat) (w : A) (n l : Nat)
    (top : Bool) : A × A :=
  if ltAt A a ao w 0 (n + 1) then
    let r := if top then writeNat r so l (2 ^ (LA.w * l) - 1) else T.subInto r so l (oneA A) 0 1
    let a := T.addInto a ao (n + 1) r so n
    let a := T.addInto a ao (n + 1) r so n
    let a := T.addInto a ao (n + 1) (oneA A) 0 1
    (T.subInto a ao (n + 1) w 0 (n + 1), r)
  else (T.subInto a ao (n + 1) w 0 (n + 1), r)

variable (A) in
/--
The square root and its remainder in place, for `N` of `2 n` limbs of `a` from `ao` with
`β^(2n) ≤ 4 N`: the root into the `n` limbs of `s` from `so`, the remainder into the `n + 1` limbs
of `a` from `ao`, and `w`, of at least `n + 1` limbs, for scratch.
-/
@[expose, specialize] public def sqrtRemRec (cfg : Config) (t t₂ : USize) (a : A) (ao : Nat)
    (s : A) (so : Nat) (w : A) (n : Nat) : A × A × A :=
  if n ≤ 2 then
    let p := sqrtRemBase A a ao s so n
    (p.1, p.2, w)
  else
    let l := n / 2
    let h := n - l
    let p := sqrtRemRec cfg t t₂ a (ao + 2 * l) s (so + l) w h
    let a := p.1
    let s := p.2.1
    -- `Y = ⌊X / 2⌋` for `X = r' B + a₁`.
    let b := R.isZero (R.land (LA.get a (ao + l)) R.one)
    let w := R.copyIn p.2.2 0 a (ao + l) (n + 1)
    let w := T.shr w 0 (n + 1) 1
    -- `q = B` when the top of `Y` is `s'`; else `q = ⌊Y / s'⌋`.
    let top := !ltAt A w l s (so + l) h
    let w := if top then T.subInto w l h s (so + l) h else w
    let w := divIn A t t₂ w s (so + l) h l
    let s := R.copyIn s so w h l
    -- `U = u B + a₀` for `u = 2 (Y mod s') + (X mod 2)`.
    let a := R.copyIn a (ao + l) w 0 h
    let a := SqrtSmall.setW a (ao + n) R.zero
    let a := T.addInto a (ao + l) (h + 1) w 0 h
    let a := if b then a else SqrtSmall.setW a (ao + l) (R.add (LA.get a (ao + l)) R.one)
    -- `q²` into the `n + 1` limbs of `w`.
    let w := if top then SqrtSmall.setW (T.zeroInto w 0 (n + 1)) (2 * l) R.one
      else Toom.sqrToom cfg (T.zeroInto w (2 * l) (n + 1 - 2 * l)) 0 s so l
    let p := fixRem a ao s so w n l top
    (p.1, p.2, w)
termination_by n
decreasing_by lia

/-! ## The top level -/

variable (A) in
/-- The number of limbs of `x` below `m` without the zero limbs on top. -/
@[expose, specialize] public def topSize (x : A) : Nat → Nat
  | 0 => 0
  | m + 1 => if R.isZero (LA.get x m) then topSize x m else m + 1

variable (A) in
/--
`(⌊√X⌋, X - ⌊√X⌋²)` for the limbs `X` of `x`, by `sqrtRemRec` on `N = X 4ᶜ` of `2 n` limbs,
`β^(2n) ≤ 4 N`, and shifted back; the root in `n` limbs and the remainder in `n + 1` limbs.
-/
@[expose] public def sqrtRemIn (cfg : Config) (t t₂ : USize) (x : A) : A × A :=
  let m := topSize A x (LA.size x)
  if m = 0 then (R.zeros 1, R.zeros 1)
  else
    let n := (m + 1) / 2
    -- `2 c` leading zero bits of `X` in `2 n` limbs, `2 c = k w + e`.
    let c := (LA.w * (2 * n - m) + (LA.w - 1 - R.log2 (LA.get x (m - 1)))) / 2
    let k := 2 * c / LA.w
    let e := 2 * c % LA.w
    let a := R.zeros (2 * n + 1)
    let a := if e = 0 then R.copyIn a k x 0 m
      else T.shr (R.copyIn a (k + 1) x 0 m) k (m + 1) (LA.w - e)
    let p := sqrtRemRec A cfg t t₂ a 0 (R.zeros n) 0 (R.zeros (n + 1)) n
    let a := p.1
    let s := p.2.1
    if c = 0 then (s, Schoolbook.popTo (n + 1) a)
    else
      -- `R + s₀ S + s₀ (S - s₀)`, then `/ 4ᶜ`, and `S / 2ᶜ`.
      let s₀ := R.land (LA.get s 0) (R.sub (R.shl R.one (R.ofUSize c.toUSize)) R.one)
      let a := SqrtSmall.setW a (n + 1) R.zero
      let a := T.addMulInto a 0 (n + 2) s 0 n (LA.val s₀)
      let s := SqrtSmall.setW s 0 (R.sub (LA.get s 0) s₀)
      let a := T.addMulInto a 0 (n + 2) s 0 n (LA.val s₀)
      let s := T.shr s 0 n c
      if k = 0 then (s, Schoolbook.popTo (n + 2) (T.shr a 0 (n + 2) e))
      else (s, R.extract (if e = 0 then a else T.shr a 1 (n + 1) e) 1 (n + 2))

end MPN.SqrtIn
