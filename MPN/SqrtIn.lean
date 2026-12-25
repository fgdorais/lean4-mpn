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
  if h : vo + n ≤ LA.size v ∧ vo + n < USize.size ∧ 2 ≤ n ∧ n < USize.size ∧ i < USize.size ∧
      LA.size w < USize.size then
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

/-! ## Proofs: limbs and windows -/

omit LA in
/-- Two numbers with low parts below `P`: the comparison of `x + P X` and `y + P Y`. -/
private theorem lt_split {x y X Y P : Nat} (hx : x < P) (hy : y < P) :
    x + P * X < y + P * Y ↔ X < Y ∨ (X = Y ∧ x < y) := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy X Y with e | e | e
    · exact .inl e
    · subst e; exact .inr ⟨rfl, by lia⟩
    · have := Nat.mul_le_mul_left P (show Y + 1 ≤ X from e)
      rw [Nat.mul_add, Nat.mul_one] at this; lia
  · rintro (e | ⟨rfl, e⟩)
    · have := Nat.mul_le_mul_left P (show X + 1 ≤ Y from e)
      rw [Nat.mul_add, Nat.mul_one] at this; lia
    · lia

omit F T in
public theorem ltAt_iff (a : A) (ao : Nat) (b : A) (bo : Nat) (n : Nat) :
    ltAt A a ao b bo n = true ↔ valAt a ao n < valAt b bo n := by
  induction n with
  | zero => simp [ltAt]
  | succ n ih =>
    rw [ltAt, valAt_add a ao n 1, valAt_add b bo n 1, valAt_one, valAt_one,
      lt_split (valAt_lt ..) (valAt_lt ..)]
    dsimp only
    split
    · rename_i he
      rw [R.eqB_iff] at he
      rw [ih, he]
      constructor
      · intro h; exact .inr ⟨rfl, h⟩
      · rintro (h | ⟨-, h⟩)
        · exact absurd h (Nat.lt_irrefl _)
        · exact h
    · rename_i he
      rw [R.eqB_iff] at he
      rw [R.ltB_iff]
      constructor
      · intro h; exact .inl h
      · rintro (h | ⟨h, -⟩)
        · exact h
        · exact absurd h he

omit LA in
/-- The quotient and the remainder from `V Q + ρ = Y` with `ρ < V`. -/
private theorem divMod_of {V Q ρ Y : Nat} (h : V * Q + ρ = Y) (hρ : ρ < V) :
    Q = Y / V ∧ ρ = Y % V := by
  subst h
  have hV : 0 < V := by lia
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hV, Nat.div_eq_of_lt hρ, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ]

omit LA in
private theorem toNat_toUSize' {n : Nat} (h : n < USize.size) : n.toUSize.toNat = n := by
  rw [Nat.toUSize_eq, USize.toNat_ofNat_of_lt' h]

omit T in
/-- The quotient and the remainder of `divIn`. -/
public theorem divIn_spec (t t₂ : USize) (w v : A) (vo n i : Nat) (hn : 2 ≤ n)
    (hw : i + n ≤ LA.size w) (hV : 0 < valAt v vo n)
    (hY : valAt w 0 (i + n) < valAt v vo n * 2 ^ (LA.w * i)) :
    LA.size (divIn A t t₂ w v vo n i) = LA.size w ∧
      valAt (divIn A t t₂ w v vo n i) 0 n = valAt w 0 (i + n) % valAt v vo n ∧
      valAt (divIn A t t₂ w v vo n i) n i = valAt w 0 (i + n) / valAt v vo n := by
  unfold divIn
  split
  · rename_i h
    have e₁ := toNat_toUSize' (n := vo) (by lia)
    have e₂ := toNat_toUSize' (n := n) h.2.2.2.1
    have e₃ := toNat_toUSize' (n := i) h.2.2.2.2.1
    obtain ⟨l₁, l₂, l₃⟩ := Schoolbook.loopN_spec t t₂ w v vo.toUSize n.toUSize _
      (by rw [e₂]; exact hn) i.toUSize (by rw [e₂, e₃]; exact hw) h.2.2.2.2.2 (by rw [e₁, e₂]; exact hV)
      (by rw [e₁, e₂, e₃]; exact hY)
    simp only [e₁, e₂, e₃] at l₂ l₃
    obtain ⟨d₁, d₂⟩ := divMod_of l₂ l₃
    exact ⟨l₁, d₂, d₁⟩
  · refine ⟨by rw [size_writeNat, size_writeNat], ?_, ?_⟩
    · rw [valAt_congr (a := writeNat (writeNat w 0 n (valAt w 0 (i + n) % valAt v vo n)) n i
          (valAt w 0 (i + n) / valAt v vo n))
        (b := writeNat w 0 n (valAt w 0 (i + n) % valAt v vo n)) n
        (fun j _ hj => get_writeNat _ _ _ _ _ (.inl (by lia))),
        valAt_writeNat _ _ _ _ (by lia), Nat.mod_eq_of_lt]
      exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hV) (Nat.le_of_lt (valAt_lt ..))
    · rw [valAt_writeNat _ _ _ _ (by rw [size_writeNat]; lia), Nat.mod_eq_of_lt]
      exact (Nat.div_lt_iff_lt_mul hV).2 (by rw [Nat.mul_comm]; exact hY)


/-! ## Proofs: the base -/

omit F T in
/-- Two limbs written by `setW`. -/
public theorem setW2_spec (a : A) (i : Nat) (x y : L) (h : i + 2 ≤ LA.size a) :
    Writes (SqrtSmall.setW (SqrtSmall.setW a i x) (i + 1) y) a i 2 ∧
      valAt (SqrtSmall.setW (SqrtSmall.setW a i x) (i + 1) y) i 2 =
        LA.val x + 2 ^ LA.w * LA.val y := by
  obtain ⟨w₁, v₁⟩ := SqrtSmall.setW_spec a i x (by lia)
  obtain ⟨w₂, v₂⟩ := SqrtSmall.setW_spec (SqrtSmall.setW a i x) (i + 1) y (by rw [w₁.1]; lia)
  refine ⟨(w₂.mono (by lia) (by lia)).trans (w₁.mono (by lia) (by lia)), ?_⟩
  rw [valAt_succ, valAt_one, ← valAt_one, ← valAt_one (lo := i + 1), v₂,
    w₂.valAt_eq (.inl (by lia)), v₁]

omit F T in
/-- Three limbs written by `setW`. -/
public theorem setW3_spec (a : A) (i : Nat) (x y z : L) (h : i + 3 ≤ LA.size a) :
    Writes (SqrtSmall.setW (SqrtSmall.setW (SqrtSmall.setW a i x) (i + 1) y) (i + 2) z) a i 3 ∧
      valAt (SqrtSmall.setW (SqrtSmall.setW (SqrtSmall.setW a i x) (i + 1) y) (i + 2) z) i 3 =
        LA.val x + 2 ^ LA.w * LA.val y + 2 ^ LA.w * 2 ^ LA.w * LA.val z := by
  obtain ⟨w₁, v₁⟩ := setW2_spec a i x y (by lia)
  obtain ⟨w₂, v₂⟩ := SqrtSmall.setW_spec (SqrtSmall.setW (SqrtSmall.setW a i x) (i + 1) y) (i + 2) z
    (by rw [w₁.1]; lia)
  refine ⟨(w₂.mono (by lia) (by lia)).trans (w₁.mono (by lia) (by lia)), ?_⟩
  rw [valAt_add _ i 2 1, valAt_one, ← valAt_one, v₂, w₂.valAt_eq (.inl (by lia)), v₁,
    Nat.pow_mul, Nat.pow_two]

omit F T in
/-- The base: one or two limbs of root. -/
public theorem sqrtRemBase_spec (a : A) (ao : Nat) (s : A) (so n : Nat) (hn : 1 ≤ n) (hn₂ : n ≤ 2)
    (ha : ao + 2 * n ≤ LA.size a) (hs : so + n ≤ LA.size s)
    (hnorm : 2 ^ (LA.w * (2 * n)) ≤ 4 * valAt a ao (2 * n)) :
    Writes (sqrtRemBase A a ao s so n).1 a ao (n + 1) ∧ Writes (sqrtRemBase A a ao s so n).2 s so n ∧
      valAt (sqrtRemBase A a ao s so n).2 so n = Nat.sqrt (valAt a ao (2 * n)) ∧
      valAt (sqrtRemBase A a ao s so n).1 ao (n + 1) =
        valAt a ao (2 * n) - Nat.sqrt (valAt a ao (2 * n)) * Nat.sqrt (valAt a ao (2 * n)) := by
  have hB := four_le (R := R)
  have l₀ := LA.val_lt (LA.get a ao); have l₁ := LA.val_lt (LA.get a (ao + 1))
  have l₂ := LA.val_lt (LA.get a (ao + 2)); have l₃ := LA.val_lt (LA.get a (ao + 3))
  have hN := valAt_lt a ao (2 * n)
  unfold sqrtRemBase
  dsimp only
  split
  · rename_i h1
    have hn1 : n = 1 := by lia
    subst hn1
    have hv : valAt a ao (2 * 1) = LA.val (LA.get a ao) + 2 ^ LA.w * LA.val (LA.get a (ao + 1)) := by
      rw [valAt_succ, valAt_one]
    have hβ2 : 2 ^ (LA.w * (2 * 1)) = 2 ^ LA.w * 2 ^ LA.w := by
      rw [Nat.mul_one, Nat.pow_mul, Nat.pow_two]
    rw [hv, hβ2] at hN
    rw [hv]
    generalize hp : fixRoot A R.zero (LA.get a (ao + 1)) (LA.get a ao) R.zero
      (sqrt2W A (LA.get a (ao + 1)) (LA.get a ao)) = p
    obtain ⟨f₁, f₂⟩ := hp ▸ fixRoot_spec (A := A) R.zero (LA.get a (ao + 1)) (LA.get a ao) R.zero
      (sqrt2W A (LA.get a (ao + 1)) (LA.get a ao))
      (LA.val (LA.get a ao) + 2 ^ LA.w * LA.val (LA.get a (ao + 1)))
      (by
        simp only [R.val_zero, Nat.mul_zero, Nat.add_zero]
        exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hN (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))))
      (.inl (by rw [R.val_zero, Nat.zero_mul, Nat.zero_add, val_sqrt2W]; congr 1; lia))
    generalize LA.val (LA.get a ao) + 2 ^ LA.w * LA.val (LA.get a (ao + 1)) = N at *
    have hr := sqrt_lt_of (N := N) (P := 2 ^ LA.w) hN
    have hrem := sqrt_rem_le N
    have hp1 : LA.val p.1 = 0 := by
      rcases Nat.eq_zero_or_pos (LA.val p.1) with e | e
      · exact e
      · have := Nat.mul_le_mul_right (2 ^ LA.w) e; lia
    have hp4 : LA.val p.2.2.2.2 = 0 := by
      rcases Nat.eq_zero_or_pos (LA.val p.2.2.2.2) with e | e
      · exact e
      · have := Nat.mul_le_mul_left (2 ^ LA.w * 2 ^ LA.w) e
        have := Nat.mul_le_mul_right (2 ^ LA.w) (show 4 ≤ 2 ^ LA.w from hB)
        lia
    obtain ⟨w₁, v₁⟩ := setW2_spec a ao p.2.2.1 p.2.2.2.1 (by lia)
    obtain ⟨w₂, v₂⟩ := SqrtSmall.setW_spec s so p.2.1 (by lia)
    refine ⟨w₁, w₂, by rw [v₂]; lia, by rw [v₁]; lia⟩
  · rename_i h1
    have hn2 : n = 2 := by lia
    subst hn2
    have hv : valAt a ao (2 * 2) = (((LA.val (LA.get a (ao + 3)) * 2 ^ LA.w +
        LA.val (LA.get a (ao + 2))) * 2 ^ LA.w + LA.val (LA.get a (ao + 1))) * 2 ^ LA.w +
        LA.val (LA.get a ao)) := by
      rw [valAt_succ, valAt_succ, valAt_succ, valAt_one]
      simp only [Nat.add_assoc]
      grind
    rw [hv] at hN hnorm ⊢
    generalize hp : sqrtRemShifted A (LA.get a (ao + 3)) (LA.get a (ao + 2)) (LA.get a (ao + 1))
      (LA.get a ao) 0 0 (LA.get a (ao + 2)) (LA.get a (ao + 1)) (LA.get a ao) = p
    have hB4 : 2 ^ (LA.w * (2 * 2)) = 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w := by
      rw [show LA.w * (2 * 2) = LA.w + LA.w + LA.w + LA.w by lia, Nat.pow_add, Nat.pow_add,
        Nat.pow_add]
    rw [hB4] at hN hnorm
    obtain ⟨f₁, f₂⟩ := hp ▸ sqrtRemShifted_spec (A := A) (LA.get a (ao + 3)) (LA.get a (ao + 2))
      (LA.get a (ao + 1)) (LA.get a ao) 0 0 (LA.get a (ao + 2)) (LA.get a (ao + 1)) (LA.get a ao)
      (((LA.val (LA.get a (ao + 3)) * 2 ^ LA.w + LA.val (LA.get a (ao + 2))) * 2 ^ LA.w +
        LA.val (LA.get a (ao + 1))) * 2 ^ LA.w + LA.val (LA.get a ao))
      (by have := R.w_ge; lia) (by have := R.w_ge; lia) (by simpa using hN) (by simpa using hnorm)
      (by simp)
      (by
        have e : (((LA.val (LA.get a (ao + 3)) * 2 ^ LA.w + LA.val (LA.get a (ao + 2))) * 2 ^ LA.w +
            LA.val (LA.get a (ao + 1))) * 2 ^ LA.w + LA.val (LA.get a ao)) =
            (LA.val (LA.get a ao) + 2 ^ LA.w * LA.val (LA.get a (ao + 1)) +
              2 ^ LA.w * 2 ^ LA.w * LA.val (LA.get a (ao + 2))) +
              (2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w) * LA.val (LA.get a (ao + 3)) := by grind
        rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
        have := Nat.mul_le_mul_left (2 ^ LA.w) (show LA.val (LA.get a (ao + 1)) + 1 ≤ 2 ^ LA.w by lia)
        have := Nat.mul_le_mul_left (2 ^ LA.w * 2 ^ LA.w)
          (show LA.val (LA.get a (ao + 2)) + 1 ≤ 2 ^ LA.w by lia)
        lia)
    obtain ⟨w₁, v₁⟩ := setW3_spec a ao p.2.2.1 p.2.2.2.1 p.2.2.2.2 (by lia)
    obtain ⟨w₂, v₂⟩ := setW2_spec s so p.2.1 p.1 (by lia)
    refine ⟨w₁, w₂, by rw [v₂, ← f₁]; lia, by rw [v₁, f₂]⟩


/-! ## Proofs: windows -/

omit F T in
public theorem copyIn_spec (d : A) (o : Nat) (x : A) (xo n : Nat) (h₁ : o + n ≤ LA.size d)
    (h₂ : xo + n ≤ LA.size x) :
    Writes (R.copyIn d o x xo n) d o n ∧ valAt (R.copyIn d o x xo n) o n = valAt x xo n := by
  refine ⟨⟨R.size_copyIn _ _ _ _ _ h₁, fun i hi => ?_⟩, ?_⟩
  · rw [R.get_copyIn _ _ _ _ _ _ h₁ h₂]
    split
    · rename_i hc; exact absurd hc (by lia)
    · rfl
  · refine valAt_congr_shift n o xo fun i hi => ?_
    rw [R.get_copyIn _ _ _ _ _ _ h₁ h₂]
    split
    · rw [Nat.add_sub_cancel_left]
    · rename_i hc; exact absurd ⟨by lia, by lia⟩ hc

omit F T in
/-- A window whose low limb `setW` replaces. -/
public theorem setW_low (a : A) (lo k : Nat) (x : L) (h : lo < LA.size a) :
    valAt (SqrtSmall.setW a lo x) lo (k + 1) = LA.val x + 2 ^ LA.w * valAt a (lo + 1) k := by
  obtain ⟨w₁, v₁⟩ := SqrtSmall.setW_spec a lo x h
  rw [valAt_succ, ← valAt_one, v₁, w₁.valAt_eq (.inr (Nat.le_refl _))]

omit R F T in
/-- The limbs of a zero window are zero. -/
public theorem get_zero_of_valAt {a : A} {lo n i : Nat} (h : valAt a lo n = 0) (h₁ : lo ≤ i)
    (h₂ : i < lo + n) : LA.val (LA.get a i) = 0 := by
  rw [show n = (i - lo) + (1 + (n - (i - lo) - 1)) by lia, valAt_add, valAt_add,
    show lo + (i - lo) = i by lia, valAt_one] at h
  have := Nat.two_pow_pos (LA.w * (i - lo))
  rcases Nat.eq_zero_or_pos (LA.val (LA.get a i)) with e | e
  · exact e
  · have : 0 < 2 ^ (LA.w * (i - lo)) * (LA.val (LA.get a i) + 2 ^ (LA.w * 1) *
        valAt a (i + 1) (n - (i - lo) - 1)) := Nat.mul_pos this (by lia)
    lia

omit F in
/-- `B²` for `B = β^l`, in `n + 1 > 2 l` limbs. -/
public theorem valAt_sqB (w : A) (n l : Nat) (hl : 2 * l ≤ n) (hw : n + 1 ≤ LA.size w) :
    Writes (SqrtSmall.setW (T.zeroInto w 0 (n + 1)) (2 * l) R.one) w 0 (n + 1) ∧
      valAt (SqrtSmall.setW (T.zeroInto w 0 (n + 1)) (2 * l) R.one) 0 (n + 1) =
        2 ^ (LA.w * l) * 2 ^ (LA.w * l) := by
  obtain ⟨z₁, z₂⟩ := T.zeroInto_spec w 0 (n + 1) (by lia)
  obtain ⟨w₁, v₁⟩ := SqrtSmall.setW_spec (T.zeroInto w 0 (n + 1)) (2 * l) R.one (by rw [z₁.1]; lia)
  refine ⟨(w₁.mono (by lia) (by lia)).trans z₁, ?_⟩
  have hz : ∀ i, i < n + 1 → LA.val (LA.get (T.zeroInto w 0 (n + 1)) i) = 0 := by
    intro i hi
    exact get_zero_of_valAt z₂ (Nat.zero_le _) (by lia)
  generalize SqrtSmall.setW (T.zeroInto w 0 (n + 1)) (2 * l) R.one = W at w₁ v₁ ⊢
  rw [show n + 1 = 2 * l + ((n - 2 * l) + 1) by lia, valAt_add, Nat.zero_add,
    w₁.valAt_eq (.inl (by lia)), valAt_eq_zero _ (fun i _ hi => hz i (by lia)), Nat.zero_add,
    Nat.add_comm (n - 2 * l), valAt_add W (2 * l) 1 (n - 2 * l), v₁, R.val_one,
    w₁.valAt_eq (.inr (Nat.le_refl _)), valAt_eq_zero _ (fun i h₁ hi => hz i (by lia)),
    Nat.mul_zero, Nat.add_zero, Nat.mul_one, ← Nat.pow_add]
  congr 1; lia

/-! ## Proofs: the correction -/

omit F T in
public theorem valAt_oneA : valAt (oneA A) 0 1 = 1 ∧ LA.size (oneA A) = 1 := by
  obtain ⟨w₁, v₁⟩ := SqrtSmall.setW_spec (R.zeros 1) 0 R.one (by rw [R.size_zeros]; lia)
  exact ⟨by rw [oneA, v₁, R.val_one], by rw [oneA, w₁.1, R.size_zeros]⟩

omit F in
/--
`fixRem` on values: `σ` is the root `s' B + q`, which `r` holds as `σ - B` when `top` (with zero
low limbs), else as `σ`.
-/
public theorem fixRem_spec (a : A) (ao : Nat) (r : A) (so : Nat) (w : A) (n l : Nat) (top : Bool)
    (σ : Nat) (ha : ao + (n + 1) ≤ LA.size a) (hr : so + n ≤ LA.size r)
    (hl : l ≤ n) (hσ : σ = valAt r so n + (if top then 2 ^ (LA.w * l) else 0))
    (hlow : if top then valAt r so l = 0 else 1 ≤ valAt r so l ∨ valAt w 0 (n + 1) ≤ valAt a ao (n + 1))
    (hσn : σ ≤ 2 ^ (LA.w * n)) (hU : valAt a ao (n + 1) < 2 * 2 ^ (LA.w * n))
    (htop : top = true → valAt a ao (n + 1) < valAt w 0 (n + 1))
    (hQ : valAt w 0 (n + 1) ≤ valAt a ao (n + 1) + 2 * σ - 1) :
    Writes (fixRem a ao r so w n l top).1 a ao (n + 1) ∧ Writes (fixRem a ao r so w n l top).2 r so n ∧
      (valAt w 0 (n + 1) ≤ valAt a ao (n + 1) →
        valAt (fixRem a ao r so w n l top).2 so n = σ ∧
          valAt (fixRem a ao r so w n l top).1 ao (n + 1) = valAt a ao (n + 1) - valAt w 0 (n + 1)) ∧
      (valAt a ao (n + 1) < valAt w 0 (n + 1) →
        valAt (fixRem a ao r so w n l top).2 so n = σ - 1 ∧
          valAt (fixRem a ao r so w n l top).1 ao (n + 1) =
            valAt a ao (n + 1) + 2 * (σ - 1) + 1 - valAt w 0 (n + 1)) := by
  have hB := four_le (R := R)
  obtain ⟨o₁, o₂⟩ := valAt_oneA (A := A)
  have hβn : 4 * 2 ^ (LA.w * n) ≤ 2 ^ (LA.w * (n + 1)) := by
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm 4]; exact Nat.mul_le_mul_left _ hB
  have hsplit : ∀ x : A, valAt x so n = valAt x so l + 2 ^ (LA.w * l) * valAt x (so + l) (n - l) := by
    intro x; rw [← valAt_add, Nat.add_sub_cancel' hl]
  unfold fixRem
  split
  · rename_i hlt
    rw [ltAt_iff] at hlt
    -- The root goes down by one.
    have hlowF : top = false → 1 ≤ valAt r so l := by
      intro ht
      simp only [ht, ite_false, Bool.false_eq_true] at hlow
      rcases hlow with h | h
      · exact h
      · lia
    have hr₁ : ∃ r₁ : A, Writes r₁ r so n ∧ valAt r₁ so n = σ - 1 ∧
        (if top then writeNat r so l (2 ^ (LA.w * l) - 1) else T.subInto r so l (oneA A) 0 1) = r₁ := by
      refine ⟨_, ?_, ?_, rfl⟩
      · split
        · exact (writes_writeNat ..).mono (by lia) (by lia)
        · rename_i ht
          exact ((T.subInto_spec r so l (oneA A) 0 1 (by lia)
            (by rw [o₁]; exact hlowF (by simpa using ht))).1).mono (by lia) (by lia)
      · rw [hsplit]
        split
        · rename_i ht
          simp only [ht, ite_true] at hσ hlow
          have e := (writes_writeNat r so l (2 ^ (LA.w * l) - 1)).valAt_eq
            (lo := so + l) (n := n - l) (.inr (Nat.le_refl _))
          rw [e, valAt_writeNat _ _ _ _ (by lia), Nat.mod_eq_of_lt (by have := Nat.two_pow_pos (LA.w * l); lia),
            hσ, hsplit r, hlow]
          have := Nat.two_pow_pos (LA.w * l); lia
        · rename_i ht
          have hlow' := hlowF (by simpa using ht)
          simp only [ht, ite_false, Bool.false_eq_true] at hσ
          obtain ⟨s₁, s₂⟩ := T.subInto_spec r so l (oneA A) 0 1 (by lia) (by rw [o₁]; exact hlow')
          rw [s₂, s₁.valAt_eq (lo := so + l) (n := n - l) (.inr (Nat.le_refl _)), o₁, hσ, hsplit r]
          lia
    obtain ⟨r₁, rw₁, rv₁, re₁⟩ := hr₁
    simp only [re₁]
    have hσ1 : σ - 1 < 2 ^ (LA.w * n) := by lia
    obtain ⟨a₁, av₁⟩ := T.addInto_spec a ao (n + 1) r₁ so n ha (by rw [rv₁]; lia)
    obtain ⟨a₂, av₂⟩ := T.addInto_spec _ ao (n + 1) r₁ so n (by rw [a₁.1]; exact ha)
      (by rw [av₁, rv₁]; lia)
    obtain ⟨a₃, av₃⟩ := T.addInto_spec _ ao (n + 1) (oneA A) 0 1 (by rw [a₂.1, a₁.1]; exact ha)
      (by rw [av₂, av₁, rv₁, o₁]; lia)
    obtain ⟨a₄, av₄⟩ := T.subInto_spec _ ao (n + 1) w 0 (n + 1)
      (by rw [a₃.1, a₂.1, a₁.1]; exact ha) (by rw [av₃, av₂, av₁, rv₁, o₁]; lia)
    refine ⟨a₄.trans (a₃.trans (a₂.trans a₁)), rw₁, fun h => absurd h (by lia), fun _ => ⟨rv₁, ?_⟩⟩
    rw [av₄, av₃, av₂, av₁, rv₁, o₁]
    lia
  · rename_i hge
    rw [ltAt_iff] at hge
    have hnt : top = false := by
      cases top
      · rfl
      · exact absurd (htop rfl) hge
    simp only [hnt, ite_false, Bool.false_eq_true, Nat.add_zero] at hσ
    obtain ⟨a₁, av₁⟩ := T.subInto_spec a ao (n + 1) w 0 (n + 1) ha (by lia)
    exact ⟨a₁, Writes.refl .., fun _ => ⟨hσ.symm, av₁⟩, fun h => absurd h hge⟩

/-! ## Proofs: the step -/

omit LA in
/-- The quotient and the remainder of `X` by `2 t` from those of `⌊X / 2⌋ - top t B` by `t`. -/
public theorem step_arith {B t X Y Q ρ : Nat} (top : Bool) (ht : 0 < t) (hY : Y = X / 2)
    (htop : top = true → t * B ≤ Y)
    (hQ : Q = (Y - (if top then t * B else 0)) / t) (hρ : ρ = (Y - (if top then t * B else 0)) % t) :
    (if top then B else 0) + Q = X / (2 * t) ∧ 2 * ρ + X % 2 = X % (2 * t) := by
  have h2 := Nat.div_add_mod X 2
  have hm := Nat.mod_lt X (show 0 < 2 by decide)
  generalize hY' : Y - (if top then t * B else 0) = Y' at hQ hρ
  have hd := Nat.div_add_mod Y' t
  have hr := Nat.mod_lt Y' ht
  rw [← hQ, ← hρ] at hd
  rw [← hρ] at hr
  have e : X = 2 * t * ((if top then B else 0) + Q) + (2 * ρ + X % 2) := by
    cases top
    · simp only [Bool.false_eq_true, ite_false, Nat.sub_zero] at hY' ⊢
      subst hY'; rw [← hY] at h2; rw [← hd] at h2
      rw [Nat.zero_add]; grind
    · simp only [ite_true] at hY' ⊢
      have := htop rfl
      have e₁ : Y = t * B + Y' := by lia
      rw [← hY, e₁, ← hd] at h2
      grind
  obtain ⟨d₁, d₂⟩ := divMod_of e.symm (by lia)
  exact ⟨d₁, d₂⟩

/-! ## Proofs: the recursion -/

omit LA in
/-- The normalization passes to the top part: `β^(2n) ≤ 4 N` with `β^(2n) = β^(2h) B²` and
`N < (N₁ + 1) B²` give `β^(2h) ≤ 4 N₁`, as `4` divides `β^(2h)`. -/
private theorem norm_top {P B N N₁ : Nat} (hP : 4 ∣ P) (hB : 0 < B) (hN : P * (B * B) ≤ 4 * N)
    (hN₁ : N < (N₁ + 1) * (B * B)) : P ≤ 4 * N₁ := by
  obtain ⟨K, rfl⟩ := hP
  have hBB : 0 < B * B := Nat.mul_pos hB hB
  have : K * (B * B) < (N₁ + 1) * (B * B) := by
    have := Nat.mul_assoc 4 K (B * B); lia
  have := Nat.lt_of_mul_lt_mul_right this
  lia

private theorem four_dvd_pow (w h : Nat) (hw : 1 ≤ w) (hh : 1 ≤ h) : 4 ∣ 2 ^ (w * (2 * h)) := by
  refine ⟨2 ^ (w * (2 * h) - 2), ?_⟩
  have := Nat.mul_le_mul hw (show 2 ≤ 2 * h by lia)
  rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; lia

set_option maxHeartbeats 1000000 in
/-- The recursion: the root, the remainder, and the limbs it writes. -/
public theorem sqrtRemRec_spec (cfg : Config) (t t₂ : USize) (n : Nat) :
    ∀ (a : A) (ao : Nat) (s : A) (so : Nat) (w : A), 1 ≤ n → ao + 2 * n ≤ LA.size a →
      so + n ≤ LA.size s → n + 1 ≤ LA.size w →
      2 ^ (LA.w * (2 * n)) ≤ 4 * valAt a ao (2 * n) →
      Writes (sqrtRemRec A cfg t t₂ a ao s so w n).1 a ao (2 * n) ∧
        Writes (sqrtRemRec A cfg t t₂ a ao s so w n).2.1 s so n ∧
        LA.size (sqrtRemRec A cfg t t₂ a ao s so w n).2.2 = LA.size w ∧
        valAt (sqrtRemRec A cfg t t₂ a ao s so w n).2.1 so n = Nat.sqrt (valAt a ao (2 * n)) ∧
        valAt (sqrtRemRec A cfg t t₂ a ao s so w n).1 ao (n + 1) =
          valAt a ao (2 * n) - Nat.sqrt (valAt a ao (2 * n)) * Nat.sqrt (valAt a ao (2 * n)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro a ao s so w hn ha hs hw hnorm
  have hβ := four_le (R := R)
  rw [sqrtRemRec]
  split
  · rename_i h2
    obtain ⟨b₁, b₂, b₃, b₄⟩ := sqrtRemBase_spec a ao s so n hn h2 ha hs hnorm
    exact ⟨b₁.mono (by lia) (by lia), b₂, rfl, b₃, b₄⟩
  · rename_i h2
    dsimp only
    generalize hl : n / 2 = l
    generalize hh : n - l = h
    have hl1 : 1 ≤ l := by lia
    have hlh : l ≤ h := by lia
    have hh2 : 2 ≤ h := by lia
    have hnlh : n = l + h := by lia
    -- `B = βˡ` and the parts of `N`.
    generalize hB : 2 ^ (LA.w * l) = B
    have hB0 : 0 < B := by rw [← hB]; exact Nat.two_pow_pos _
    have hBh : B ≤ 2 ^ (LA.w * h) := by rw [← hB]; exact Nat.pow_le_pow_right (by decide) (by
      exact Nat.mul_le_mul_left _ hlh)
    have hBn : 2 ^ (LA.w * n) = 2 ^ (LA.w * h) * B := by
      rw [← hB, ← Nat.pow_add]; congr 1; rw [hnlh]; lia
    generalize ha₀ : valAt a ao l = a₀
    generalize ha₁ : valAt a (ao + l) l = a₁'
    generalize hN₁ : valAt a (ao + 2 * l) (2 * h) = N₁
    have hNs : valAt a ao (2 * n) = a₀ + B * (a₁' + B * N₁) := by
      rw [show 2 * n = l + (l + 2 * h) by lia, valAt_add, valAt_add, ← ha₀, ← ha₁, ← hN₁, hB,
        show ao + l + l = ao + 2 * l by lia]
    have ha₀B : a₀ < B := by rw [← ha₀, ← hB]; exact valAt_lt ..
    have ha₁B : a₁' < B := by rw [← ha₁, ← hB]; exact valAt_lt ..
    have hN₁lt : N₁ < 2 ^ (LA.w * h) * 2 ^ (LA.w * h) := by
      rw [← hN₁, ← Nat.pow_add, show LA.w * h + LA.w * h = LA.w * (2 * h) by lia]; exact valAt_lt ..
    have hnorm₁ : 2 ^ (LA.w * (2 * h)) ≤ 4 * N₁ := by
      refine norm_top (B := B) (N := valAt a ao (2 * n)) (four_dvd_pow _ _ LA.w_pos (by lia)) hB0 ?_ ?_
      · rw [← Nat.mul_assoc, show 2 ^ (LA.w * (2 * h)) * B * B = 2 ^ (LA.w * (2 * n)) by
          rw [show LA.w * (2 * n) = LA.w * (2 * h) + LA.w * l + LA.w * l by rw [hnlh]; lia,
            Nat.pow_add, Nat.pow_add, hB]]
        exact hnorm
      · rw [hNs]
        have := Nat.mul_le_mul_left B (show a₁' + 1 ≤ B from ha₁B)
        have e : (N₁ + 1) * (B * B) = B * B * N₁ + B * B := by grind
        have e' : B * (a₁' + B * N₁) = B * a₁' + B * B * N₁ := by grind
        lia
    -- The root `t` of the top part and its remainder.
    obtain ⟨i₁, i₂, i₃, i₄, i₅⟩ := ih h (by lia) a (ao + 2 * l) s (so + l) w (by lia) (by lia)
      (by lia) (by lia) (by rw [hN₁]; exact hnorm₁)
    rw [hN₁] at i₄ i₅
    generalize sqrtRemRec A cfg t t₂ a (ao + 2 * l) s (so + l) w h = p at i₁ i₂ i₃ i₄ i₅
    generalize ht : Nat.sqrt N₁ = τ at i₄ i₅
    have hτ1 := Nat.sqrt_le N₁
    have hτ2 := Nat.lt_succ_sqrt N₁
    rw [ht] at hτ1 hτ2
    simp only [Nat.succ_eq_add_one] at hτ2
    have hτh : τ < 2 ^ (LA.w * h) := by rw [← ht]; exact sqrt_lt_of hN₁lt
    have hBτ : B ≤ 2 * τ := by
      -- `β^h / 2 ≤ τ`.
      obtain ⟨K, hK⟩ : ∃ K, 2 ^ (LA.w * h) = 2 * K :=
        ⟨2 ^ (LA.w * h - 1), by rw [← Nat.pow_succ']; congr 1; have := Nat.mul_le_mul LA.w_pos (show 1 ≤ h by lia); lia⟩
      have : K ≤ τ := by
        rw [← ht]; apply le_sqrt_of
        rw [show LA.w * (2 * h) = LA.w * h + LA.w * h by lia, Nat.pow_add, hK] at hnorm₁
        have : 2 * K * (2 * K) = 4 * (K * K) := by grind
        lia
      lia
    have hτ0 : 0 < τ := by lia
    have hrτ : N₁ - τ * τ ≤ 2 * τ := by rw [← ht]; exact sqrt_rem_le N₁
    -- The limbs below the top part keep their values.
    have hpa₀ : valAt p.1 ao l = a₀ := by rw [← ha₀]; exact i₁.valAt_eq (.inl (by lia))
    have hpa₁ : valAt p.1 (ao + l) l = a₁' := by rw [← ha₁]; exact i₁.valAt_eq (.inl (by lia))
    have hsz₁ : LA.size p.1 = LA.size a := i₁.1
    have hss₁ : LA.size p.2.1 = LA.size s := i₂.1
    -- `X = a₁ + B r'`, read into the scratch array and halved.
    generalize hX : a₁' + B * (N₁ - τ * τ) = X
    have hXv : valAt p.1 (ao + l) (n + 1) = X := by
      rw [show n + 1 = l + (h + 1) by lia, valAt_add, hpa₁, hB, show ao + l + l = ao + 2 * l by lia,
        i₅, ← hX]
    have hXlt : X < 2 * 2 ^ (LA.w * n) := by
      rw [← hX, hBn]
      have := Nat.mul_le_mul_left B (show N₁ - τ * τ + 1 ≤ 2 * 2 ^ (LA.w * h) - 1 by lia)
      have : B * (2 * 2 ^ (LA.w * h) - 1) + B = 2 * (2 ^ (LA.w * h) * B) := by
        rw [Nat.mul_sub, Nat.mul_one]; have := Nat.mul_le_mul_left B (show 1 ≤ 2 * 2 ^ (LA.w * h) by lia); grind
      rw [Nat.mul_add, Nat.mul_one] at *
      lia
    obtain ⟨c₁, c₂⟩ := copyIn_spec p.2.2 0 p.1 (ao + l) (n + 1) (by rw [i₃]; lia) (by rw [hsz₁]; lia)
    rw [hXv] at c₂
    obtain ⟨d₁, d₂⟩ := T.shr_spec (R.copyIn p.2.2 0 p.1 (ao + l) (n + 1)) 0 (n + 1) 1
      (by rw [c₁.1, i₃]; lia) (by decide) (by have := R.w_ge; lia)
    rw [c₂, Nat.pow_one] at d₂
    generalize hW₁ : T.shr (R.copyIn p.2.2 0 p.1 (ao + l) (n + 1)) 0 (n + 1) 1 = W₁ at d₁ d₂
    have hsW₁ : LA.size W₁ = LA.size w := by rw [d₁.1, c₁.1, i₃]
    generalize hY : X / 2 = Y at d₂
    have hYn : Y < 2 ^ (LA.w * n) := by lia
    have hYv : valAt W₁ 0 n = Y := by
      rw [valAt_mod W₁ 0 (Nat.le_succ n), d₂, Nat.mod_eq_of_lt hYn]
    have hYs : Y = valAt W₁ 0 l + B * valAt W₁ l h := by
      rw [← hYv, hnlh, valAt_add, Nat.zero_add, hB]
    have hYlo : valAt W₁ 0 l < B := by rw [← hB]; exact valAt_lt ..
    have hYτ : Y < (τ + 1) * B := by
      have : 2 * Y ≤ X := by lia
      rw [← hX] at this
      have := Nat.mul_le_mul_left B hrτ
      rw [Nat.add_mul, Nat.one_mul]; grind
    have hYhi : valAt W₁ l h ≤ τ := by
      rcases Nat.lt_or_ge τ (valAt W₁ l h) with e | e
      · have := Nat.mul_le_mul_left B (show τ + 1 ≤ valAt W₁ l h from e)
        rw [Nat.add_mul, Nat.one_mul] at hYτ; grind
      · exact e
    -- `top` when the top of `Y` is `τ`.
    generalize htop : (!ltAt A W₁ l p.2.1 (so + l) h) = top
    have htop' : top = true ↔ valAt W₁ l h = τ := by
      rw [← htop, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ltAt_iff, i₄]; lia
    -- Take `τ B` off `Y` when `top`.
    have hW₂ : ∃ W₂ : A, (if top then T.subInto W₁ l h p.2.1 (so + l) h else W₁) = W₂ ∧
        LA.size W₂ = LA.size w ∧ valAt W₂ 0 (l + h) = Y - (if top then τ * B else 0) := by
      refine ⟨_, rfl, ?_, ?_⟩
      · split
        · rw [(T.subInto_spec W₁ l h p.2.1 (so + l) h (by rw [hsW₁]; lia) (by rw [i₄]; lia)).1.1, hsW₁]
        · exact hsW₁
      · split
        · rename_i ht'
          obtain ⟨e₁, e₂⟩ := T.subInto_spec W₁ l h p.2.1 (so + l) h (by rw [hsW₁]; lia) (by rw [i₄]; lia)
          rw [valAt_add, Nat.zero_add, e₂, e₁.valAt_eq (.inl (by lia)), i₄, hB,
            htop'.1 ht', Nat.sub_self, Nat.mul_zero, Nat.add_zero, hYs, htop'.1 ht']
          lia
        · rw [Nat.sub_zero, ← hnlh, hYv]
    obtain ⟨W₂, hW₂e, hW₂s, hW₂v⟩ := hW₂
    rw [hW₂e]
    have hY'lt : valAt W₂ 0 (l + h) < valAt p.2.1 (so + l) h * 2 ^ (LA.w * l) := by
      rw [hW₂v, i₄, hB]
      split
      · rename_i ht'
        rw [hYs, htop'.1 ht']
        have := Nat.mul_le_mul_right B (show 1 ≤ τ by lia)
        lia
      · rename_i ht'
        have : valAt W₁ l h < τ := by
          rcases Nat.lt_or_ge (valAt W₁ l h) τ with e | e
          · exact e
          · exact absurd (htop'.2 (by lia)) ht'
        rw [Nat.sub_zero, hYs]
        have := Nat.mul_le_mul_left B (show valAt W₁ l h + 1 ≤ τ from this)
        rw [Nat.mul_add, Nat.mul_one] at this
        grind
    -- The division by `τ`.
    obtain ⟨e₁, e₂, e₃⟩ := divIn_spec t t₂ W₂ p.2.1 (so + l) h l hh2 (by rw [hW₂s]; lia)
      (by rw [i₄]; exact hτ0) hY'lt
    rw [hW₂v, i₄] at e₂ e₃
    generalize divIn A t t₂ W₂ p.2.1 (so + l) h l = W₃ at e₁ e₂ e₃
    rw [hW₂s] at e₁
    generalize hρ : (Y - (if top then τ * B else 0)) % τ = ρ at e₂
    generalize hQ : (Y - (if top then τ * B else 0)) / τ = Q at e₃
    obtain ⟨k₁, k₂⟩ := step_arith (B := B) (X := X) top hτ0 hY.symm
      (fun ht' => by rw [hYs, htop'.1 ht']; grind) hQ.symm hρ.symm
    have hρτ : ρ < τ := by rw [← hρ]; exact Nat.mod_lt _ hτ0
    -- Zimmermann's step on values.
    have hsplit : valAt a ao (2 * n) = N₁ * B * B + a₁' * B + a₀ := by rw [hNs]; grind
    obtain ⟨z₁, z₂⟩ := karatsuba_sqrt (B := B) (N' := N₁) (a₁ := a₁') (a₀ := a₀) (t := τ)
      (q := X / (2 * τ)) (u := X % (2 * τ)) ht.symm ha₁B ha₀B hBτ
      (by rw [← hX]; congr 1; grind) (by rw [← hX]; congr 1; grind)
    have hqB : X / (2 * τ) ≤ B := by
      rw [← hX, show a₁' + B * (N₁ - τ * τ) = (N₁ - τ * τ) * B + a₁' by grind]
      exact karatsuba_q_le ht.symm ha₁B hBτ
    have hQ0 : top = true → Q = 0 := by
      intro ht'; simp only [ht', ↓reduceIte] at k₁; lia
    rw [← hsplit] at z₁ z₂
    -- The root: `Q` below `τ`.
    obtain ⟨f₁, f₂⟩ := copyIn_spec p.2.1 so W₃ h l (by rw [hss₁]; omega) (by rw [e₁]; omega)
    rw [e₃] at f₂
    generalize R.copyIn p.2.1 so W₃ h l = S₂ at f₁ f₂
    have hS₂ : valAt S₂ so n = Q + B * τ := by
      rw [hnlh, valAt_add, f₂, f₁.valAt_eq (.inr (Nat.le_refl _)), i₄, hB]
    have hsS₂ : LA.size S₂ = LA.size s := by rw [f₁.1, hss₁]
    -- `U = a₀ + B u` in the number.
    generalize hb : R.isZero (R.land (LA.get p.1 (ao + l)) R.one) = b
    have hbX : b = true ↔ X % 2 = 0 := by
      rw [← hb, R.isZero_iff, R.val_land, R.val_one, Nat.and_one_is_mod]
      have : X % 2 = LA.val (LA.get p.1 (ao + l)) % 2 := by
        rw [← hXv, valAt_succ, show 2 ^ LA.w = 2 * 2 ^ (LA.w - 1) by
          rw [← Nat.pow_succ']; congr 1; have := LA.w_pos; lia, Nat.mul_assoc,
          Nat.add_mul_mod_self_left]
      rw [this]
    obtain ⟨g₁, g₂⟩ := copyIn_spec p.1 (ao + l) W₃ 0 h (by rw [hsz₁]; lia) (by rw [e₁]; lia)
    rw [e₂] at g₂
    generalize R.copyIn p.1 (ao + l) W₃ 0 h = A₂ at g₁ g₂
    obtain ⟨g₃, g₄⟩ := SqrtSmall.setW_spec A₂ (ao + n) R.zero (by rw [g₁.1, hsz₁]; lia)
    generalize SqrtSmall.setW A₂ (ao + n) R.zero = A₃ at g₃ g₄
    have hA₃ : valAt A₃ (ao + l) (h + 1) = ρ := by
      rw [valAt_add, g₃.valAt_eq (.inl (by lia)), g₂, show ao + l + h = ao + n by lia, g₄,
        R.val_zero]
      simp
    have hρh : ρ < 2 ^ (LA.w * h) := by lia
    obtain ⟨g₅, g₆⟩ := T.addInto_spec A₃ (ao + l) (h + 1) W₃ 0 h (by rw [g₃.1, g₁.1, hsz₁]; lia)
      (by
        rw [hA₃, e₂, Nat.mul_succ, Nat.pow_add]
        have := Nat.mul_le_mul_left (2 ^ (LA.w * h)) (show 2 ≤ 2 ^ LA.w by lia)
        lia)
    rw [hA₃, e₂] at g₆
    generalize T.addInto A₃ (ao + l) (h + 1) W₃ 0 h = A₄ at g₅ g₆
    have hsA₄ : LA.size A₄ = LA.size a := by rw [g₅.1, g₃.1, g₁.1, hsz₁]
    have hA₅ : ∃ A₅ : A, (if b = true then A₄
        else SqrtSmall.setW A₄ (ao + l) (R.add (LA.get A₄ (ao + l)) R.one)) = A₅ ∧
        Writes A₅ A₄ (ao + l) 1 ∧ valAt A₅ (ao + l) (h + 1) = 2 * ρ + X % 2 := by
      refine ⟨_, rfl, ?_, ?_⟩
      · split
        · exact Writes.refl ..
        · exact (SqrtSmall.setW_spec A₄ (ao + l) _ (by rw [hsA₄]; lia)).1
      · split
        · rename_i hb'
          rw [g₆, hbX.1 hb']; lia
        · rename_i hb'
          have hX1 : X % 2 = 1 := by
            have := Nat.mod_lt X (show 0 < 2 by decide)
            have : X % 2 ≠ 0 := fun e => hb' (hbX.2 e)
            lia
          have hx := valAt_succ A₄ (ao + l) h
          rw [g₆] at hx
          have hβ2 : 2 ^ LA.w = 2 * 2 ^ (LA.w - 1) := by
            rw [← Nat.pow_succ']; congr 1; have := LA.w_pos; lia
          have hxl := LA.val_lt (LA.get A₄ (ao + l))
          have hxe : LA.val (LA.get A₄ (ao + l)) % 2 = 0 := by
            have : (ρ + ρ) % 2 = 0 := by lia
            rw [hx, hβ2, Nat.mul_assoc, Nat.add_mul_mod_self_left] at this; exact this
          rw [setW_low _ _ _ _ (by rw [hsA₄]; lia), R.val_add, R.val_one,
            Nat.mod_eq_of_lt (by lia), hX1]
          lia
    obtain ⟨A₅, hA₅e, g₇, g₈⟩ := hA₅
    rw [hA₅e]
    have hsA₅ : LA.size A₅ = LA.size a := by rw [g₇.1, hsA₄]
    have hU : valAt A₅ ao (n + 1) = X % (2 * τ) * B + a₀ := by
      rw [show n + 1 = l + (h + 1) by lia, valAt_add, g₈, k₂, hB,
        g₇.valAt_eq (.inl (by lia)), g₅.valAt_eq (.inl (by lia)), g₃.valAt_eq (.inl (by lia)),
        g₁.valAt_eq (.inl (by lia)), hpa₀]
      grind
    -- `q²` in the scratch array.
    have hW₄ : ∃ W₄ : A, (if top = true then
        SqrtSmall.setW (T.zeroInto W₃ 0 (n + 1)) (2 * l) R.one
        else Toom.sqrToom cfg (T.zeroInto W₃ (2 * l) (n + 1 - 2 * l)) 0 S₂ so l) = W₄ ∧
        LA.size W₄ = LA.size w ∧ valAt W₄ 0 (n + 1) = X / (2 * τ) * (X / (2 * τ)) := by
      refine ⟨_, rfl, ?_⟩
      split
      · rename_i ht'
        obtain ⟨q₁, q₂⟩ := valAt_sqB W₃ n l (by lia) (by rw [e₁]; lia)
        refine ⟨by rw [q₁.1, e₁], ?_⟩
        rw [q₂, ← k₁, hQ0 ht', hB]
        simp [ht']
      · rename_i ht'
        obtain ⟨z₃, z₄⟩ := T.zeroInto_spec W₃ (2 * l) (n + 1 - 2 * l) (by rw [e₁]; lia)
        obtain ⟨q₁, q₂⟩ := Toom.sqrToom_spec cfg (T.zeroInto W₃ (2 * l) (n + 1 - 2 * l)) 0 S₂ so l
          (by rw [z₃.1, e₁]; lia)
        refine ⟨by rw [q₁.1, z₃.1, e₁], ?_⟩
        generalize Toom.sqrToom cfg (T.zeroInto W₃ (2 * l) (n + 1 - 2 * l)) 0 S₂ so l = W₅ at q₁ q₂
        rw [show n + 1 = (l + l) + (n + 1 - 2 * l) by lia, valAt_add, Nat.zero_add, q₂, f₂,
          q₁.valAt_eq (.inr (by lia)), show l + l = 2 * l by lia, z₄, Nat.mul_zero, Nat.add_zero,
          ← k₁]
        simp at ht'
        simp [ht']
    obtain ⟨W₄, hW₄e, hW₄s, hW₄v⟩ := hW₄
    rw [hW₄e]
    -- The correction.
    have hσ : τ * B + X / (2 * τ) = valAt S₂ so n + (if top = true then 2 ^ (LA.w * l) else 0) := by
      rw [hS₂, ← k₁, hB]
      cases top <;> simp <;> lia
    have hτB : τ * B + X / (2 * τ) ≤ 2 ^ (LA.w * n) := by
      rw [hBn]
      have := Nat.mul_le_mul_right B (show τ + 1 ≤ 2 ^ (LA.w * h) by lia)
      rw [Nat.add_mul, Nat.one_mul] at this
      lia
    have hUlt : valAt A₅ ao (n + 1) < 2 * 2 ^ (LA.w * n) := by
      rw [hU, hBn]
      have := Nat.mod_lt X (show 0 < 2 * τ by lia)
      have := Nat.mul_le_mul_right B (show X % (2 * τ) + 1 ≤ 2 * 2 ^ (LA.w * h) - 1 by lia)
      have e : (2 * 2 ^ (LA.w * h) - 1) * B + B = 2 * (2 ^ (LA.w * h) * B) := by
        rw [Nat.sub_mul, Nat.one_mul]
        have := Nat.mul_le_mul_right B (show 1 ≤ 2 * 2 ^ (LA.w * h) by lia)
        grind
      rw [Nat.add_mul, Nat.one_mul] at this
      lia
    have hgt : X % (2 * τ) * B + a₀ < X / (2 * τ) * (X / (2 * τ)) →
        valAt a ao (2 * n) - (τ * B + X / (2 * τ) - 1) * (τ * B + X / (2 * τ) - 1) =
          X % (2 * τ) * B + a₀ + (2 * (τ * B + X / (2 * τ)) - 1) - X / (2 * τ) * (X / (2 * τ)) ∧
        Nat.sqrt (valAt a ao (2 * n)) = τ * B + X / (2 * τ) - 1 ∧ 1 ≤ X / (2 * τ) ∧
        X / (2 * τ) * (X / (2 * τ)) ≤ X % (2 * τ) * B + a₀ + (2 * (τ * B + X / (2 * τ)) - 1) := by
      intro hlt
      obtain ⟨y₁, y₂, y₃, y₄⟩ := z₂ (by grind)
      exact ⟨by rw [y₂], by rw [y₁], y₃, by grind⟩
    have hTop : top = true → X % (2 * τ) * B + a₀ < X / (2 * τ) * (X / (2 * τ)) := by
      intro ht'
      refine Nat.lt_of_not_le fun hle => ?_
      obtain ⟨y₁, -⟩ := z₁ (by grind)
      have hq : X / (2 * τ) = B := by have := hQ0 ht'; simp only [ht', ↓reduceIte] at k₁; lia
      rw [hq] at y₁
      -- `N < (N₁ + 1) B² ≤ (τ + 1)² B²`.
      have hlt : valAt a ao (2 * n) < (τ * B + B) * (τ * B + B) := by
        rw [hsplit]
        have := Nat.mul_le_mul_left (B * B) (show N₁ + 1 ≤ (τ + 1) * (τ + 1) by lia)
        have := Nat.mul_le_mul_left B (show a₁' + 1 ≤ B from ha₁B)
        have e : (τ * B + B) * (τ * B + B) = B * B * ((τ + 1) * (τ + 1)) := by grind
        have e' : N₁ * B * B + a₁' * B + a₀ < B * B * (N₁ + 1) := by grind
        lia
      have := sqrt_lt_of hlt
      lia
    obtain ⟨x₁, x₂, x₃, x₄⟩ := fixRem_spec A₅ ao S₂ so W₄ n l top (τ * B + X / (2 * τ))
      (by rw [hsA₅]; lia) (by rw [hsS₂]; lia) (by lia) hσ
      (by
        split
        · rename_i ht'; rw [f₂, hQ0 ht']
        · rename_i ht'
          rw [f₂, hW₄v, hU]
          rcases Nat.lt_or_ge (X % (2 * τ) * B + a₀) (X / (2 * τ) * (X / (2 * τ))) with e | e
          · left; have := (hgt e).2.2.1; simp at ht'; simp only [ht', Bool.false_eq_true, ↓reduceIte] at k₁; lia
          · right; exact e)
      hτB hUlt (by rw [hW₄v, hU]; exact hTop)
      (by
        rw [hW₄v, hU]
        rcases Nat.lt_or_ge (X % (2 * τ) * B + a₀) (X / (2 * τ) * (X / (2 * τ))) with e | e
        · have := (hgt e).2.2.2; have := Nat.mul_pos hτ0 hB0; lia
        · have := Nat.mul_pos hτ0 hB0; lia)
    rw [hW₄v, hU] at x₃ x₄
    refine ⟨?_, ?_, hW₄s, ?_, ?_⟩
    · exact (x₁.mono (by lia) (by lia)).trans ((g₇.mono (by lia) (by lia)).trans
        ((g₅.mono (by lia) (by lia)).trans ((g₃.mono (by lia) (by lia)).trans
          ((g₁.mono (by lia) (by lia)).trans (i₁.mono (by lia) (by lia))))))
    · exact x₂.trans ((f₁.mono (by lia) (by lia)).trans (i₂.mono (by lia) (by lia)))
    · rcases Nat.lt_or_ge (X % (2 * τ) * B + a₀) (X / (2 * τ) * (X / (2 * τ))) with e | e
      · rw [(x₄ e).1, (hgt e).2.1]
      · rw [(x₃ e).1, (z₁ e).1]
    · rcases Nat.lt_or_ge (X % (2 * τ) * B + a₀) (X / (2 * τ) * (X / (2 * τ))) with e | e
      · rw [(x₄ e).2, (hgt e).2.1, (hgt e).1]
        have := (hgt e).2.2.1
        lia
      · rw [(x₃ e).2, (z₁ e).1, (z₁ e).2]

/-! ## Proofs: the top level -/

omit F T in
public theorem topSize_spec (x : A) (m : Nat) :
    topSize A x m ≤ m ∧ valAt x 0 (topSize A x m) = valAt x 0 m ∧
      (0 < topSize A x m → LA.val (LA.get x (topSize A x m - 1)) ≠ 0) := by
  induction m with
  | zero => simp [topSize]
  | succ m ih =>
    rw [topSize]
    split
    · rename_i hz
      rw [R.isZero_iff] at hz
      refine ⟨by lia, ?_, ih.2.2⟩
      rw [ih.2.1, valAt_add x 0 m 1, valAt_one, Nat.zero_add, hz]; simp
    · rename_i hz
      rw [R.isZero_iff] at hz
      exact ⟨Nat.le_refl _, rfl, fun _ => hz⟩

omit F T in
/-- The zero array. -/
public theorem valAt_zeros (n lo k : Nat) : valAt (R.zeros n) lo k = 0 :=
  valAt_eq_zero k fun i _ _ => R.val_get_zeros n i

omit F in
/-- `X βᵏ 2ᵉ` in `2 n + 1` limbs from zeros, for `k + m ≤ 2 n` and `e < w`. -/
public theorem place_spec (x : A) (m n k e : Nat) (hm : m ≤ LA.size x) (hkm : k + m ≤ 2 * n)
    (he : e < LA.w) :
    LA.size (if e = 0 then R.copyIn (R.zeros (2 * n + 1)) k x 0 m
      else T.shr (R.copyIn (R.zeros (2 * n + 1)) (k + 1) x 0 m) k (m + 1) (LA.w - e)) = 2 * n + 1 ∧
    valAt (if e = 0 then R.copyIn (R.zeros (2 * n + 1)) k x 0 m
      else T.shr (R.copyIn (R.zeros (2 * n + 1)) (k + 1) x 0 m) k (m + 1) (LA.w - e)) 0
        (2 * n + 1) = valAt x 0 m * 2 ^ (LA.w * k + e) := by
  have hz := R.size_zeros (2 * n + 1)
  split
  · rename_i he0
    obtain ⟨c₁, c₂⟩ := copyIn_spec (R.zeros (2 * n + 1)) k x 0 m (by lia) (by lia)
    refine ⟨by rw [c₁.1, hz], ?_⟩
    generalize R.copyIn (R.zeros (2 * n + 1)) k x 0 m = C at c₁ c₂ ⊢
    rw [show 2 * n + 1 = k + (m + (2 * n + 1 - k - m)) by lia, valAt_add, valAt_add, Nat.zero_add,
      c₁.valAt_eq (.inl (by lia)), c₂, c₁.valAt_eq (.inr (Nat.le_refl _)), valAt_zeros,
      valAt_zeros, he0, Nat.add_zero]
    simp [Nat.mul_comm]
  · rename_i he0
    obtain ⟨c₁, c₂⟩ := copyIn_spec (R.zeros (2 * n + 1)) (k + 1) x 0 m (by lia) (by lia)
    obtain ⟨d₁, d₂⟩ := T.shr_spec (R.copyIn (R.zeros (2 * n + 1)) (k + 1) x 0 m) k (m + 1) (LA.w - e)
      (by rw [c₁.1, hz]; lia) (by lia) (by lia)
    refine ⟨by rw [d₁.1, c₁.1, hz], ?_⟩
    have hW : valAt (R.copyIn (R.zeros (2 * n + 1)) (k + 1) x 0 m) k (m + 1) =
        2 ^ LA.w * valAt x 0 m := by
      rw [Nat.add_comm m 1, valAt_add, valAt_one, ← valAt_one, c₁.valAt_eq (.inl (by lia)),
        valAt_zeros, c₂, Nat.mul_one, Nat.zero_add]
    generalize T.shr (R.copyIn (R.zeros (2 * n + 1)) (k + 1) x 0 m) k (m + 1) (LA.w - e) = D at d₁ d₂ ⊢
    generalize R.copyIn (R.zeros (2 * n + 1)) (k + 1) x 0 m = C at c₁ c₂ d₁ d₂ hW ⊢
    rw [show 2 * n + 1 = k + ((m + 1) + (2 * n - k - m)) by lia, valAt_add, valAt_add, Nat.zero_add,
      d₁.valAt_eq (.inl (by lia)), c₁.valAt_eq (.inl (by lia)), valAt_zeros,
      d₁.valAt_eq (.inr (Nat.le_refl _)), c₁.valAt_eq (.inr (by lia)), valAt_zeros, d₂, hW,
      show 2 ^ LA.w = 2 ^ e * 2 ^ (LA.w - e) by rw [← Nat.pow_add]; congr 1; lia,
      show 2 ^ e * 2 ^ (LA.w - e) * valAt x 0 m = (2 ^ e * valAt x 0 m) * 2 ^ (LA.w - e) by grind,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.pow_add]
    simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero]
    grind

omit LA in
/-- The normalization: `N = X 4ᶜ` of `2 n` limbs with `β^(2n) ≤ 4 N`. -/
public theorem norm_bounds (w m X g : Nat) (hw : 2 ≤ w) (hm : 1 ≤ m) (hg : g ≠ 0) (hgw : g < 2 ^ w)
    (hX₁ : g * 2 ^ (w * (m - 1)) ≤ X) (hX₂ : X < (g + 1) * 2 ^ (w * (m - 1))) :
    X * 2 ^ (2 * ((w * (2 * ((m + 1) / 2) - m) + (w - 1 - g.log2)) / 2)) <
        2 ^ (w * (2 * ((m + 1) / 2))) ∧
      2 ^ (w * (2 * ((m + 1) / 2))) ≤
        4 * (X * 2 ^ (2 * ((w * (2 * ((m + 1) / 2) - m) + (w - 1 - g.log2)) / 2))) ∧
      2 * ((w * (2 * ((m + 1) / 2) - m) + (w - 1 - g.log2)) / 2) < 2 * w ∧
      2 * ((w * (2 * ((m + 1) / 2) - m) + (w - 1 - g.log2)) / 2) / w + m ≤ 2 * ((m + 1) / 2) := by
  generalize hn : (m + 1) / 2 = n
  generalize hL : g.log2 = L
  have hL₁ : 2 ^ L ≤ g := by rw [← hL]; exact Nat.log2_self_le hg
  have hL₂ : g < 2 ^ (L + 1) := by rw [← hL]; exact Nat.lt_log2_self
  have hLw : L < w := by
    rcases Nat.lt_or_ge L w with h | h
    · exact h
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) h; lia
  have hd : 2 * n - m = 0 ∨ 2 * n - m = 1 := by lia
  generalize hz : w * (2 * n - m) + (w - 1 - L) = z
  have hz₂ : z < 2 * w := by rcases hd with e | e <;> rw [e] at hz <;> simp at hz <;> lia
  have e₁ : w * (2 * n) = w * (m - 1) + w * (2 * n - m) + w := by
    rw [← Nat.mul_add, ← Nat.mul_succ]; congr 1; lia
  have hc₁ : 2 * (z / 2) ≤ z := Nat.mul_div_le z 2
  have hc₂ : z ≤ 2 * (z / 2) + 1 := by lia
  generalize z / 2 = c at hc₁ hc₂ ⊢
  have hP := Nat.two_pow_pos (w * (m - 1))
  refine ⟨?_, ?_, by lia, ?_⟩
  · -- `X 2^(2c) < 2^(w (m - 1) + L + 1 + 2 c) ≤ 2^(2 n w)`.
    have h₁ : X < 2 ^ (w * (m - 1) + L + 1) := by
      rw [Nat.pow_add, Nat.pow_add, Nat.mul_assoc, ← Nat.pow_succ, Nat.mul_comm]
      have := Nat.mul_le_mul_right (2 ^ (w * (m - 1))) (show g + 1 ≤ 2 ^ (L + 1) from hL₂)
      lia
    calc X * 2 ^ (2 * c) < 2 ^ (w * (m - 1) + L + 1) * 2 ^ (2 * c) :=
          Nat.mul_lt_mul_of_pos_right h₁ (Nat.two_pow_pos _)
      _ = 2 ^ (w * (m - 1) + L + 1 + 2 * c) := by rw [← Nat.pow_add]
      _ ≤ 2 ^ (w * (2 * n)) := Nat.pow_le_pow_right (by decide) (by rw [e₁]; lia)
  · have h₁ : 2 ^ (w * (m - 1) + L) ≤ X := by
      rw [Nat.pow_add, Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_le_mul_right _ hL₁) hX₁
    calc 2 ^ (w * (2 * n)) ≤ 2 ^ (w * (m - 1) + L + 2 * c + 2) :=
          Nat.pow_le_pow_right (by decide) (by rw [e₁]; lia)
      _ = 4 * (2 ^ (w * (m - 1) + L) * 2 ^ (2 * c)) := by
          rw [Nat.pow_add, Nat.pow_add]; grind
      _ ≤ 4 * (X * 2 ^ (2 * c)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ h₁)
  · rcases hd with e | e
    · rw [e, Nat.mul_zero, Nat.zero_add] at hz
      rw [Nat.div_eq_of_lt (by lia)]; lia
    · have : 2 * c / w ≤ 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by lia)]; lia
      lia

omit LA in
/-- Back from `N = X 4ᶜ`: with `S = s 2ᶜ + s₀` the root of `N` and `R` its remainder,
`(R + s₀ S + s₀ (S - s₀)) / 4ᶜ = X - s²`. -/
public theorem rem_back (X c S R : Nat) (hS : S * S ≤ X * 2 ^ (2 * c))
    (hR : R = X * 2 ^ (2 * c) - S * S) :
    (R + S % 2 ^ c * S + S % 2 ^ c * (S - S % 2 ^ c)) / 2 ^ (2 * c) =
      X - S / 2 ^ c * (S / 2 ^ c) := by
  have hd := Nat.div_add_mod S (2 ^ c)
  have hP := Nat.two_pow_pos c
  have hPP : 2 ^ (2 * c) = 2 ^ c * 2 ^ c := by rw [← Nat.pow_add]; congr 1; lia
  generalize S / 2 ^ c = s at *
  generalize S % 2 ^ c = s₀ at *
  generalize 2 ^ c = P at *
  rw [hPP] at hS hR ⊢
  subst hd hR
  have e₁ : (P * s + s₀) * (P * s + s₀) = s * s * (P * P) + (2 * s₀ * s * P + s₀ * s₀) := by grind
  have e₂ : P * s + s₀ - s₀ = P * s := by lia
  rw [e₂]
  have hss : s * s ≤ X := by
    rw [e₁] at hS
    have : s * s * (P * P) ≤ X * (P * P) := by lia
    exact Nat.le_of_mul_le_mul_right this (Nat.mul_pos hP hP)
  have e₃ : X * (P * P) - (P * s + s₀) * (P * s + s₀) + s₀ * (P * s + s₀) + s₀ * (P * s) =
      (X - s * s) * (P * P) := by
    rw [e₁, Nat.sub_mul]
    have : s * s * (P * P) ≤ X * (P * P) := Nat.mul_le_mul_right _ hss
    have e₄ : s₀ * (P * s + s₀) + s₀ * (P * s) = 2 * s₀ * s * P + s₀ * s₀ := by grind
    rw [Nat.add_assoc, e₄]
    lia
  rw [e₃, Nat.mul_div_cancel _ (Nat.mul_pos hP hP)]

omit F T in
/-- The low `c` bits of a limb, by a mask. -/
private theorem val_mask (x : L) (c : Nat) (hc : c < LA.w) :
    LA.val (R.land x (R.sub (R.shl R.one (R.ofUSize c.toUSize)) R.one)) = LA.val x % 2 ^ c := by
  have hwU : LA.w < USize.size := by rw [← R.toNat_wU]; exact USize.toNat_lt_size _
  have hcw : c < 2 ^ LA.w := Nat.lt_trans hc Nat.lt_two_pow_self
  have h₁ : LA.val (R.ofUSize c.toUSize) = c := by
    rw [R.val_ofUSize, Nat.toUSize_eq, USize.toNat_ofNat_of_lt' (by lia), Nat.mod_eq_of_lt hcw]
  have hcB : 2 ^ c < 2 ^ LA.w := Nat.pow_lt_pow_right (by decide) hc
  have h₂ : LA.val (R.shl R.one (R.ofUSize c.toUSize)) = 2 ^ c := by
    rw [R.val_shl, R.val_one, h₁, Nat.mod_eq_of_lt hc, Nat.one_mul, Nat.mod_eq_of_lt hcB]
  have h₃ : LA.val (R.sub (R.shl R.one (R.ofUSize c.toUSize)) R.one) = 2 ^ c - 1 := by
    rw [R.val_sub, h₂, R.val_one]
    have := Nat.two_pow_pos c
    rw [show 2 ^ c + (2 ^ LA.w - 1) = (2 ^ c - 1) + 2 ^ LA.w * 1 by lia, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by lia)]
  rw [R.val_land, h₃, Nat.and_two_pow_sub_one_eq_mod]

/-- `sqrtRemIn`: the root and the remainder of the limbs of `x`. -/
public theorem sqrtRemIn_spec (cfg : Config) (t t₂ : USize) (x : A) :
    valAt (sqrtRemIn A cfg t t₂ x).1 0 (LA.size (sqrtRemIn A cfg t t₂ x).1) =
        Nat.sqrt (valAt x 0 (LA.size x)) ∧
      valAt (sqrtRemIn A cfg t t₂ x).2 0 (LA.size (sqrtRemIn A cfg t t₂ x).2) =
        valAt x 0 (LA.size x) - Nat.sqrt (valAt x 0 (LA.size x)) * Nat.sqrt (valAt x 0 (LA.size x)) := by
  have hβ := four_le (R := R)
  obtain ⟨ts₁, ts₂, ts₃⟩ := topSize_spec x (LA.size x)
  unfold sqrtRemIn
  dsimp only
  rw [← ts₂]
  generalize topSize A x (LA.size x) = m at ts₁ ts₃ ⊢
  split
  · rename_i hm
    subst hm
    have h0 : Nat.sqrt 0 = 0 := by
      have := Nat.sqrt_le 0
      rcases Nat.eq_zero_or_pos (Nat.sqrt 0) with h | h
      · exact h
      · have := Nat.mul_pos h h; lia
    simp [valAt_zeros, h0]
  · rename_i hm
    have hm1 : 1 ≤ m := by lia
    have hg := ts₃ (by lia)
    rw [R.log2_eq]
    -- The bounds of `X` from its top limb.
    generalize hX : valAt x 0 m = X
    have hXs : X = valAt x 0 (m - 1) + 2 ^ (LA.w * (m - 1)) * LA.val (LA.get x (m - 1)) := by
      rw [← hX, show m = (m - 1) + 1 by lia, valAt_add, valAt_one, Nat.zero_add, Nat.add_sub_cancel]
    have hlow := valAt_lt x 0 (m - 1)
    obtain ⟨b₁, b₂, b₃, b₄⟩ := norm_bounds LA.w m X (LA.val (LA.get x (m - 1))) R.w_ge hm1 hg
      (LA.val_lt _) (by rw [hXs]; grind) (by rw [hXs, Nat.add_mul, Nat.one_mul]; grind)
    generalize (m + 1) / 2 = n at b₁ b₂ b₃ b₄ ⊢
    generalize (LA.w * (2 * n - m) + (LA.w - 1 - (LA.val (LA.get x (m - 1))).log2)) / 2 = c
      at b₁ b₂ b₃ b₄ ⊢
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with e | e
      · subst e; simp at b₄; lia
      · exact e
    have hc : LA.w * (2 * c / LA.w) + 2 * c % LA.w = 2 * c := Nat.div_add_mod _ _
    have hk1 : 2 * c / LA.w ≤ 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred LA.w_pos]; lia
    obtain ⟨p₁, p₂⟩ := place_spec x m n (2 * c / LA.w) (2 * c % LA.w) ts₁ b₄
      (Nat.mod_lt _ LA.w_pos)
    rw [hX, hc] at p₂
    generalize (if 2 * c % LA.w = 0 then R.copyIn (R.zeros (2 * n + 1)) (2 * c / LA.w) x 0 m
      else T.shr (R.copyIn (R.zeros (2 * n + 1)) (2 * c / LA.w + 1) x 0 m) (2 * c / LA.w) (m + 1)
        (LA.w - 2 * c % LA.w)) = a₀ at p₁ p₂ ⊢
    generalize hN : X * 2 ^ (2 * c) = N at b₁ b₂ p₂
    have hNv : valAt a₀ 0 (2 * n) = N := by
      rw [valAt_mod a₀ 0 (Nat.le_succ (2 * n)), p₂, Nat.mod_eq_of_lt b₁]
    obtain ⟨r₁, r₂, -, r₄, r₅⟩ := sqrtRemRec_spec cfg t t₂ n a₀ 0 (R.zeros n) 0 (R.zeros (n + 1)) hn1
      (by lia) (by rw [R.size_zeros]; lia) (by rw [R.size_zeros]; lia) (by rw [hNv]; exact b₂)
    rw [hNv] at r₄ r₅
    generalize sqrtRemRec A cfg t t₂ a₀ 0 (R.zeros n) 0 (R.zeros (n + 1)) n = p at r₁ r₂ r₄ r₅
    have hs₁ : LA.size p.2.1 = n := by rw [r₂.1, R.size_zeros]
    have ha₁ : LA.size p.1 = 2 * n + 1 := by rw [r₁.1, p₁]
    generalize hS : Nat.sqrt N = S at r₄ r₅
    have hSN : S * S ≤ N := by rw [← hS]; exact Nat.sqrt_le N
    have hSn : S < 2 ^ (LA.w * n) := by
      rw [← hS]; apply sqrt_lt_of
      rw [← Nat.pow_add, show LA.w * n + LA.w * n = LA.w * (2 * n) by lia]; exact b₁
    have hRS : N - S * S ≤ 2 * S := by rw [← hS]; exact sqrt_rem_le N
    have hroot : S / 2 ^ c = Nat.sqrt X := by rw [← hS, ← hN]; exact sqrt_mul_four_pow X c
    split
    · rename_i hc0
      subst hc0
      rw [Nat.mul_zero, Nat.pow_zero, Nat.mul_one] at hN
      subst hN
      obtain ⟨o₁, o₂⟩ := Schoolbook.popTo_spec (n + 1) p.1
      refine ⟨by rw [hs₁, r₄, ← hS], ?_⟩
      rw [o₁, ha₁, show min (n + 1) (2 * n + 1) = n + 1 by lia,
        valAt_congr (b := p.1) (n + 1) (fun i _ hi => o₂ i (by lia)), r₅, hS]
    · rename_i hc0
      have hcw : c < LA.w := by lia
      have hcB : 2 ^ c ≤ 2 ^ LA.w := Nat.pow_le_pow_right (by decide) (by lia)
      -- `s₀ = S mod 2ᶜ`.
      have hg₀ : S % 2 ^ c = LA.val (LA.get p.2.1 0) % 2 ^ c := by
        rw [← r₄, show n = (n - 1) + 1 by lia, valAt_succ,
          show 2 ^ LA.w = 2 ^ c * 2 ^ (LA.w - c) by rw [← Nat.pow_add]; congr 1; lia, Nat.mul_assoc,
          Nat.add_mul_mod_self_left]
      rw [val_mask _ _ hcw, ← hg₀]
      generalize hs₀ : S % 2 ^ c = s₀
      have hs₀c : s₀ < 2 ^ c := by rw [← hs₀]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      have hs₀S : s₀ ≤ S := by rw [← hs₀]; exact Nat.mod_le _ _
      -- The remainder, then `+ s₀ S`.
      obtain ⟨u₁, u₂⟩ := SqrtSmall.setW_spec p.1 (n + 1) R.zero (by lia)
      have hu : valAt (SqrtSmall.setW p.1 (n + 1) R.zero) 0 (n + 2) = N - S * S := by
        rw [valAt_add _ 0 (n + 1) 1, Nat.zero_add, u₂, u₁.valAt_eq (.inl (by lia)), r₅, R.val_zero]
        simp
      generalize SqrtSmall.setW p.1 (n + 1) R.zero = a₁ at u₁ u₂ hu
      have hP2 : 2 ^ (LA.w * (n + 2)) = 2 ^ (LA.w * n) * (2 ^ LA.w * 2 ^ LA.w) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; lia
      have hbig : N - S * S + S * s₀ + S * s₀ < 2 ^ (LA.w * (n + 2)) := by
        rw [hP2]
        have := Nat.mul_le_mul (Nat.le_of_lt hSn) (show s₀ ≤ 2 ^ LA.w by lia)
        have := Nat.mul_le_mul_left (2 ^ LA.w * 2 ^ LA.w) (show 1 ≤ 2 ^ (LA.w * n) from Nat.two_pow_pos _)
        have : 4 * 2 ^ (LA.w * n) * 2 ^ LA.w ≤ 2 ^ (LA.w * n) * (2 ^ LA.w * 2 ^ LA.w) := by
          rw [Nat.mul_comm 4, Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hβ)
        have : 2 ^ (LA.w * n) ≤ 2 ^ (LA.w * n) * 2 ^ LA.w := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
        lia
      obtain ⟨m₁, m₂⟩ := T.addMulInto_spec a₁ 0 (n + 2) p.2.1 0 n s₀ (by rw [u₁.1, ha₁]; lia)
        (by lia) (by rw [hu, r₄]; lia)
      rw [hu, r₄] at m₂
      generalize T.addMulInto a₁ 0 (n + 2) p.2.1 0 n s₀ = a₂ at m₁ m₂
      -- `S - s₀`, then `+ s₀ (S - s₀)`.
      have hl₀ : s₀ ≤ LA.val (LA.get p.2.1 0) := by
        rw [← hs₀, hg₀]; exact Nat.mod_le _ _
      have hv₀ := LA.val_lt (LA.get p.2.1 0)
      have hsub : LA.val (R.sub (LA.get p.2.1 0) (R.land (LA.get p.2.1 0)
          (R.sub (R.shl R.one (R.ofUSize c.toUSize)) R.one))) = LA.val (LA.get p.2.1 0) - s₀ := by
        rw [R.val_sub, val_mask _ _ hcw, ← hg₀, hs₀,
          show LA.val (LA.get p.2.1 0) + (2 ^ LA.w - s₀) = (LA.val (LA.get p.2.1 0) - s₀) + 2 ^ LA.w * 1
            by lia, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by lia)]
      have hS₁ : valAt (SqrtSmall.setW p.2.1 0 (R.sub (LA.get p.2.1 0) (R.land (LA.get p.2.1 0)
          (R.sub (R.shl R.one (R.ofUSize c.toUSize)) R.one)))) 0 n = S - s₀ := by
        have hvs := valAt_succ p.2.1 0 (n - 1)
        rw [show n - 1 + 1 = n by lia] at hvs
        rw [show n = (n - 1) + 1 by lia, setW_low _ _ _ _ (by lia), hsub, ← r₄, hvs]
        lia
      have hsS₁ := (SqrtSmall.setW_spec p.2.1 0 (R.sub (LA.get p.2.1 0) (R.land (LA.get p.2.1 0)
          (R.sub (R.shl R.one (R.ofUSize c.toUSize)) R.one))) (by lia)).1.1
      generalize SqrtSmall.setW p.2.1 0 (R.sub (LA.get p.2.1 0) (R.land (LA.get p.2.1 0)
          (R.sub (R.shl R.one (R.ofUSize c.toUSize)) R.one))) = S₁ at hS₁ hsS₁
      obtain ⟨m₃, m₄⟩ := T.addMulInto_spec a₂ 0 (n + 2) S₁ 0 n s₀ (by rw [m₁.1, u₁.1, ha₁]; lia)
        (by lia) (by rw [m₂, hS₁]; have := Nat.mul_le_mul_right s₀ (Nat.sub_le S s₀); lia)
      rw [m₂, hS₁] at m₄
      generalize T.addMulInto a₂ 0 (n + 2) S₁ 0 n s₀ = a₃ at m₃ m₄
      have ha₃ : LA.size a₃ = 2 * n + 1 := by rw [m₃.1, m₁.1, u₁.1, ha₁]
      have hT : (N - S * S + S * s₀ + (S - s₀) * s₀) / 2 ^ (2 * c) =
          X - Nat.sqrt X * Nat.sqrt X := by
        rw [← hroot, ← rem_back X c S (N - S * S) (by rw [hN]; exact hSN) (by rw [hN]), hs₀]
        congr 1; grind
      rw [← hT]
      generalize N - S * S + S * s₀ + (S - s₀) * s₀ = TT at m₄ hT ⊢
      -- The root, shifted back.
      obtain ⟨h₁, h₂⟩ := T.shr_spec S₁ 0 n c (by rw [hsS₁, hs₁]; lia) (by lia) hcw
      have hroot' : valAt (T.shr S₁ 0 n c) 0 (LA.size (T.shr S₁ 0 n c)) = Nat.sqrt X := by
        rw [h₁.1, hsS₁, hs₁, h₂, hS₁, ← hroot, ← hs₀]
        have := Nat.div_add_mod S (2 ^ c)
        rw [Nat.sub_eq_of_eq_add (show S = 2 ^ c * (S / 2 ^ c) + S % 2 ^ c by lia),
          Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
      split
      · refine ⟨hroot', ?_⟩
        · rename_i hk0
          rw [hk0, Nat.mul_zero, Nat.zero_add] at hc
          obtain ⟨y₁, y₂⟩ := T.shr_spec a₃ 0 (n + 2) (2 * c % LA.w) (by rw [ha₃]; lia) (by lia)
            (Nat.mod_lt _ LA.w_pos)
          obtain ⟨o₁, o₂⟩ := Schoolbook.popTo_spec (n + 2) (T.shr a₃ 0 (n + 2) (2 * c % LA.w))
          rw [o₁, y₁.1, ha₃, show min (n + 2) (2 * n + 1) = n + 2 by lia,
            valAt_congr (b := T.shr a₃ 0 (n + 2) (2 * c % LA.w)) (n + 2) (fun i _ hi => o₂ i (by lia)),
            y₂, m₄, hc]
      · refine ⟨hroot', ?_⟩
        · rename_i hk0
          have hk : 2 * c / LA.w = 1 := by lia
          rw [hk, Nat.mul_one] at hc
          have hlimb : valAt a₃ 1 (n + 1) = TT / 2 ^ LA.w := by
            rw [← m₄, valAt_succ a₃ 0 (n + 1), Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
              Nat.div_eq_of_lt (LA.val_lt _), Nat.zero_add]
          have hext : ∀ D : A, LA.size D = 2 * n + 1 →
              valAt (R.extract D 1 (n + 2)) 0 (LA.size (R.extract D 1 (n + 2))) = valAt D 1 (n + 1) := by
            intro D hD
            have hsz : LA.size (R.extract D 1 (n + 2)) = n + 1 := by
              rw [R.size_extract, hD]; lia
            rw [hsz]
            exact valAt_congr_shift (n + 1) 0 1 fun i hi => by
              rw [R.get_extract _ _ _ _ (by rw [hsz]; lia)]; congr 1; lia
          split
          · rename_i he0
            rw [hext a₃ ha₃, hlimb, ← hc, he0, Nat.add_zero]
          · rename_i he0
            obtain ⟨y₁, y₂⟩ := T.shr_spec a₃ 1 (n + 1) (2 * c % LA.w) (by rw [ha₃]; lia) (by lia)
              (Nat.mod_lt _ LA.w_pos)
            rw [hext _ (by rw [y₁.1, ha₃]), y₂, hlimb, Nat.div_div_eq_div_mul, ← Nat.pow_add, hc]

end MPN.SqrtIn
