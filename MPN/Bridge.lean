/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Natural
public import MPN.LehmerStep
public import MPN.Generic.Sqrt
public import MPN.Generic.HGCD
public import MPN.Generic.GcdExt
public import MPN.Generic.PowMod
public import MPN.Generic.Lucas

/-!
# From `GNat` to `NatOps` and back

A width runs the base-generic algorithms of `MPN.Generic` on an instance `NatOps α` of its own,
and its numbers are `GNat A`. A `Bridge A α` is that instance with the conversions: `toO` from
the limbs of a number to `α`, and `ofO` from `α` back to a number, which trims. Over a bridge:

* `sqrtZ`, the square root by Zimmermann's recursion (`NatOps.sqrtTopAux`, GMP's `mpn_sqrtrem`)
  on `x 4ᶜ` of `2 n` limbs with `β^(2n) ≤ 4 x 4ᶜ`, shifted back by `c` bits, with the base case
  `newtonBase`: a width's own for short numbers, and Newton's iteration (`GNat.sqrtNewton`) above;
* `sqrtRem`, any square root with its remainder;
* `hgcd`, one reduction by half-gcd of the top third of the limbs (`NatOps.hgcdReduceP`);
* `gcdExt`, the extended greatest common divisor (`NatOps.gcdExt`);
* `powMod`, modular powers (`NatOps.powModO`);

and `lehmer`, Lehmer's step (`LehmerStep.lehmerStep`) on the limbs of two numbers.
-/

namespace MPN

/-- The instance of `NatOps` of a width and its conversions from and to `GNat A`. -/
public structure Bridge (A : Type) [C : NatLimbs A] (α : Type) where
  /-- The operations of the width. -/
  o : NatOps α
  /-- The bits of a limb. -/
  w : Nat
  B_eq : o.B = 2 ^ w
  one_le_w : 1 ≤ w
  /-- The limbs of a number as an operand. -/
  toO : A → α
  val_toO : ∀ a, o.val (toO a) = C.val a
  /-- A result as a number. -/
  ofO : α → GNat A
  toNat_ofO : ∀ x, (ofO x).toNat = o.val x

namespace Bridge

variable {A : Type} [C : NatLimbs A] {α : Type} (b : Bridge A α)

/-! ## Square root -/

/--
`(⌊√N⌋, N - ⌊√N⌋²)`, the base case of Zimmermann's recursion: by `small` when `useSmall` takes `N`,
and by Newton's iteration otherwise.
-/
@[inline] public def newtonBase (small : α → α × α) (useSmall : α → Bool) (N : α) : α × α :=
  if useSmall N then small N
  else
    let S := b.toO (GNat.sqrtNewton (b.ofO N)).limbs
    (S, b.o.sub N (b.o.sqr S))

public theorem newtonBase_spec (small : α → α × α) (useSmall : α → Bool)
    (hsmall : ∀ N, useSmall N = true →
      b.o.val (small N).1 = _root_.Nat.sqrt (b.o.val N) ∧
        b.o.val (small N).2 = b.o.val N - _root_.Nat.sqrt (b.o.val N) * _root_.Nat.sqrt (b.o.val N))
    (N : α) :
    b.o.val (b.newtonBase small useSmall N).1 = _root_.Nat.sqrt (b.o.val N) ∧
      b.o.val (b.newtonBase small useSmall N).2 =
        b.o.val N - _root_.Nat.sqrt (b.o.val N) * _root_.Nat.sqrt (b.o.val N) := by
  unfold newtonBase
  split
  · rename_i h
    exact hsmall N h
  · have hS : b.o.val (b.toO (GNat.sqrtNewton (b.ofO N)).limbs) = _root_.Nat.sqrt (b.o.val N) := by
      rw [b.val_toO, GNat.val_limbs, GNat.toNat_sqrtNewton, b.toNat_ofO]
    refine ⟨hS, ?_⟩
    dsimp only
    rw [b.o.val_sub _ _ (by rw [b.o.val_sqr, hS]; exact Nat.sqrt_le _), b.o.val_sqr, hS]

/--
`⌊√x⌋` for `x ≠ 0` by Zimmermann's recursion (`NatOps.sqrtTopAux`, without the remainder at the
top) on `N = x 4ᶜ` of `2 n` limbs
with `β^(2n) ≤ 4 N`, then `⌊√N⌋ / 2ᶜ`, with `base` for roots of up to `T` limbs.
-/
@[inline] public def sqrtZ (base : α → α × α) (T : Nat) (x : GNat A) : GNat A :=
  let L := GNat.log2 x
  let n := L / (2 * b.w) + 1
  let c := (2 * b.w * n - 1 - L) / 2
  let S := b.o.sqrtTopAux base T (b.toO (GNat.shiftLeft x (2 * c)).limbs) n
  GNat.shiftRight (b.ofO S) c

/-- `N = X 4ᶜ` has at most `2 n` limbs of `w` bits and `β^(2n) ≤ 4 N`, for the `n` and `c` of
`sqrtZ`. -/
private theorem sqrtZ_bounds (w X : Nat) (hw : 1 ≤ w) (hx : X ≠ 0) :
    X * 2 ^ (2 * ((2 * w * (X.log2 / (2 * w) + 1) - 1 - X.log2) / 2)) <
        2 ^ (2 * w * (X.log2 / (2 * w) + 1)) ∧
      2 ^ (2 * w * (X.log2 / (2 * w) + 1)) ≤
        4 * (X * 2 ^ (2 * ((2 * w * (X.log2 / (2 * w) + 1) - 1 - X.log2) / 2))) := by
  have hlo : 2 ^ X.log2 ≤ X := Nat.log2_self_le hx
  have hhi : X < 2 ^ (X.log2 + 1) := Nat.lt_log2_self
  have hM := Nat.lt_mul_div_succ X.log2 (show 0 < 2 * w by lia)
  generalize X.log2 = L at *
  generalize 2 * w * (L / (2 * w) + 1) = M at *
  generalize hc : (M - 1 - L) / 2 = c
  have hc₁ : M - 2 ≤ L + 2 * c := by lia
  have hc₂ : L + 2 * c + 1 ≤ M := by lia
  constructor
  · calc X * 2 ^ (2 * c) < 2 ^ (L + 1) * 2 ^ (2 * c) :=
          Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _)
      _ = 2 ^ (L + 2 * c + 1) := by rw [← Nat.pow_add]; congr 1; lia
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hc₂
  · calc 2 ^ M ≤ 2 ^ (L + 2 * c + 2) := Nat.pow_le_pow_right (by decide) (by lia)
      _ = 4 * (2 ^ L * 2 ^ (2 * c)) := by
          rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_add, ← Nat.pow_add]; congr 1; lia
      _ ≤ 4 * (X * 2 ^ (2 * c)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlo)

public theorem toNat_sqrtZ (base : α → α × α) (T : Nat)
    (hbase : ∀ N n, 1 ≤ n → (n ≤ T ∨ n ≤ 1) → b.o.val N < b.o.B ^ (2 * n) →
      b.o.B ^ (2 * n) ≤ 4 * b.o.val N →
      b.o.val (base N).1 = _root_.Nat.sqrt (b.o.val N) ∧
        b.o.val (base N).2 = b.o.val N - _root_.Nat.sqrt (b.o.val N) * _root_.Nat.sqrt (b.o.val N))
    (x : GNat A) (hx : x.toNat ≠ 0) :
    (b.sqrtZ base T x).toNat = _root_.Nat.sqrt x.toNat := by
  obtain ⟨h₁, h₂⟩ := sqrtZ_bounds b.w x.toNat b.one_le_w hx
  have hB2 : 2 ∣ b.o.B := ⟨2 ^ (b.w - 1), by
    rw [b.B_eq, ← Nat.pow_succ']; congr 1; have := b.one_le_w; lia⟩
  unfold sqrtZ
  dsimp only
  rw [GNat.log2_eq]
  generalize x.toNat.log2 / (2 * b.w) + 1 = n at h₁ h₂ ⊢
  generalize (2 * b.w * n - 1 - x.toNat.log2) / 2 = c at h₁ h₂ ⊢
  have hNv : b.o.val (b.toO (GNat.shiftLeft x (2 * c)).limbs) = x.toNat * 2 ^ (2 * c) := by
    rw [b.val_toO, GNat.val_limbs, GNat.toNat_shiftLeft]
  have hBn : b.o.B ^ (2 * n) = 2 ^ (2 * b.w * n) := by
    rw [b.B_eq, ← Nat.pow_mul]; congr 1; lia
  have hn : 1 ≤ n := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h] at h₁
    have := Nat.le_mul_of_pos_right x.toNat (Nat.two_pow_pos (2 * c))
    simp at h₁; lia
  have i₃ := b.o.sqrtTopAux_spec base T hbase hB2 n _ hn
    (by rw [hNv, hBn]; exact h₁) (by rw [hNv, hBn]; exact h₂)
  rw [GNat.toNat_shiftRight, b.toNat_ofO, i₃, hNv, sqrt_mul_four_pow]

/--
`(⌊√x⌋, x - ⌊√x⌋²)` for `x ≠ 0` as `sqrtZ`, with the remainder from the recursion's: when `c = 0`,
`N = x` and the recursion's remainder is `x`'s; otherwise, with `S = s 2ᶜ + s₀` the root of
`N = x 4ᶜ` and `R = N - S²`, `x - s² = (R + 2 s s₀ 2ᶜ + s₀²) / 4ᶜ`, a product by `s₀ < 2ᶜ` instead
of the square of the root, as in GMP's `mpn_sqrtrem`, for roots of `RT` limbs or more, and
`x - s²` below, where the square costs less than the passes of the other.
-/
@[inline] public def sqrtRemZ (base : α → α × α) (T RT : Nat) (x : GNat A) :
    GNat A × GNat A :=
  let L := GNat.log2 x
  let n := L / (2 * b.w) + 1
  let c := (2 * b.w * n - 1 - L) / 2
  let p := b.o.sqrtRemAux base T (b.toO (GNat.shiftLeft x (2 * c)).limbs) n
  let S := b.ofO p.1
  let R := b.ofO p.2
  if c = 0 then (S, R)
  else
    let s := GNat.shiftRight S c
    if n < RT then (s, GNat.sub x (GNat.sqr s))
    else
      let s₀ := GNat.sub S (GNat.shiftLeft s c)
      (s, GNat.shiftRight (GNat.add (GNat.add R (GNat.shiftLeft (GNat.mul s s₀) (c + 1)))
        (GNat.sqr s₀)) (2 * c))

/-- The remainder of a root, renormalized: `(R + 2 s s₀ 2ᶜ + s₀²) / 4ᶜ = x - s²`. -/
private theorem rem_renorm (x c S R : Nat) (hS : S * S ≤ x * 2 ^ (2 * c))
    (hR : R = x * 2 ^ (2 * c) - S * S) :
    (R + S / 2 ^ c * (S - S / 2 ^ c * 2 ^ c) * 2 ^ (c + 1) +
        (S - S / 2 ^ c * 2 ^ c) * (S - S / 2 ^ c * 2 ^ c)) / 2 ^ (2 * c) =
      x - S / 2 ^ c * (S / 2 ^ c) := by
  have hd := Nat.div_add_mod S (2 ^ c)
  have hm : S - S / 2 ^ c * 2 ^ c = S % 2 ^ c := by
    rw [Nat.mul_comm]; lia
  rw [hm]
  have hP : 2 ^ (2 * c) = 2 ^ c * 2 ^ c := by rw [← Nat.pow_add]; congr 1; lia
  have hP1 : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [Nat.pow_succ]; lia
  rw [hP, hP1]
  rw [hP] at hS hR
  have hP0 : 0 < 2 ^ c := Nat.two_pow_pos c
  generalize S / 2 ^ c = s at *
  generalize S % 2 ^ c = s₀ at *
  generalize 2 ^ c = P at *
  subst hd hR
  -- `R + 2 s s₀ P + s₀² = (x - s²) P²`.
  have e : x * (P * P) - (P * s + s₀) * (P * s + s₀) + s * s₀ * (2 * P) + s₀ * s₀ =
      (x - s * s) * (P * P) := by
    have h1 : (P * s + s₀) * (P * s + s₀) = s * s * (P * P) + s * s₀ * (2 * P) + s₀ * s₀ := by
      grind
    rw [h1] at hS ⊢
    have h2 : (x - s * s) * (P * P) = x * (P * P) - s * s * (P * P) := Nat.sub_mul ..
    lia
  rw [e]
  exact Nat.mul_div_cancel _ (Nat.mul_pos hP0 hP0)

public theorem toNat_sqrtRemZ (base : α → α × α) (T RT : Nat)
    (hbase : ∀ N n, 1 ≤ n → (n ≤ T ∨ n ≤ 1) → b.o.val N < b.o.B ^ (2 * n) →
      b.o.B ^ (2 * n) ≤ 4 * b.o.val N →
      b.o.val (base N).1 = _root_.Nat.sqrt (b.o.val N) ∧
        b.o.val (base N).2 = b.o.val N - _root_.Nat.sqrt (b.o.val N) * _root_.Nat.sqrt (b.o.val N))
    (x : GNat A) (hx : x.toNat ≠ 0) :
    (b.sqrtRemZ base T RT x).1.toNat = _root_.Nat.sqrt x.toNat ∧
      (b.sqrtRemZ base T RT x).2.toNat =
        x.toNat - _root_.Nat.sqrt x.toNat * _root_.Nat.sqrt x.toNat := by
  obtain ⟨h₁, h₂⟩ := sqrtZ_bounds b.w x.toNat b.one_le_w hx
  have hB2 : 2 ∣ b.o.B := ⟨2 ^ (b.w - 1), by
    rw [b.B_eq, ← Nat.pow_succ']; congr 1; have := b.one_le_w; lia⟩
  unfold sqrtRemZ
  dsimp only
  rw [GNat.log2_eq]
  generalize x.toNat.log2 / (2 * b.w) + 1 = n at h₁ h₂ ⊢
  generalize (2 * b.w * n - 1 - x.toNat.log2) / 2 = c at h₁ h₂ ⊢
  have hNv : b.o.val (b.toO (GNat.shiftLeft x (2 * c)).limbs) = x.toNat * 2 ^ (2 * c) := by
    rw [b.val_toO, GNat.val_limbs, GNat.toNat_shiftLeft]
  have hBn : b.o.B ^ (2 * n) = 2 ^ (2 * b.w * n) := by
    rw [b.B_eq, ← Nat.pow_mul]; congr 1; lia
  have hn : 1 ≤ n := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h] at h₁
    have := Nat.le_mul_of_pos_right x.toNat (Nat.two_pow_pos (2 * c))
    simp at h₁; lia
  obtain ⟨i₃, i₄⟩ := b.o.sqrtRemAux_spec base T hbase hB2 n _ hn
    (by rw [hNv, hBn]; exact h₁) (by rw [hNv, hBn]; exact h₂)
  rw [hNv] at i₃ i₄
  generalize b.o.sqrtRemAux base T (b.toO (GNat.shiftLeft x (2 * c)).limbs) n = p at i₃ i₄
  have hS : (b.ofO p.1).toNat = _root_.Nat.sqrt (x.toNat * 2 ^ (2 * c)) := by
    rw [b.toNat_ofO, i₃]
  have hR : (b.ofO p.2).toNat =
      x.toNat * 2 ^ (2 * c) - _root_.Nat.sqrt (x.toNat * 2 ^ (2 * c)) *
        _root_.Nat.sqrt (x.toNat * 2 ^ (2 * c)) := by
    rw [b.toNat_ofO, i₄]
  generalize b.ofO p.1 = S at hS ⊢
  generalize b.ofO p.2 = R at hR ⊢
  split
  · rename_i hc
    subst hc
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one] at hS hR
    exact ⟨hS, hR⟩
  · have hroot := sqrt_mul_four_pow x.toNat c
    split
    · simp only [GNat.toNat_shiftRight, GNat.toNat_sub, GNat.toNat_sqr, hS, hroot, and_self]
    simp only [GNat.toNat_shiftRight, GNat.toNat_add, GNat.toNat_shiftLeft, GNat.toNat_mul,
      GNat.toNat_sub, GNat.toNat_sqr, hS, hR]
    rw [hroot]
    refine ⟨rfl, ?_⟩
    have h := rem_renorm x.toNat c (_root_.Nat.sqrt (x.toNat * 2 ^ (2 * c))) _
      (Nat.sqrt_le _) rfl
    rw [hroot] at h
    rw [← h]

/-- `(⌊√x⌋, x - ⌊√x⌋²)` from a square root `sqrt`. -/
@[inline] public def sqrtRem (sqrt : GNat A → GNat A) (x : GNat A) : GNat A × GNat A :=
  let s := sqrt x
  (s, GNat.sub x (GNat.sqr s))

public theorem toNat_sqrtRem (sqrt : GNat A → GNat A)
    (h : ∀ x, (sqrt x).toNat = _root_.Nat.sqrt x.toNat) (x : GNat A) :
    (sqrtRem sqrt x).1.toNat = _root_.Nat.sqrt x.toNat ∧
      (sqrtRem sqrt x).2.toNat = x.toNat - _root_.Nat.sqrt x.toNat * _root_.Nat.sqrt x.toNat := by
  simp [sqrtRem, h]

/-! ## Greatest common divisor -/

/--
One reduction of `x ≥ y` by half-gcd of its top third (`NatOps.hgcdReduceP`) with `base` up to `T`
limbs.
-/
@[inline] public def hgcd (base : Nat → α → α → Mat2 α × α × α) (T : Nat) (x y : GNat A) :
    GNat A × GNat A :=
  let p := b.o.hgcdReduceP base T (b.toO x.limbs) (b.toO y.limbs)
  (b.ofO p.1, b.ofO p.2)

public theorem gcd_hgcd (base : Nat → α → α → Mat2 α × α × α)
    (hbase : ∀ s a b', b.o.HgcdOK a b' (base s a b')) (T : Nat) (x y : GNat A) :
    _root_.Nat.gcd (b.hgcd base T x y).1.toNat (b.hgcd base T x y).2.toNat =
      _root_.Nat.gcd x.toNat y.toNat := by
  simp only [hgcd, b.toNat_ofO]
  rw [b.o.gcd_hgcdReduceP base hbase T, b.val_toO, b.val_toO, GNat.val_limbs, GNat.val_limbs]

/--
`(g, s, neg)` with `g = gcd(x, y)` and `±s x ≡ g (mod y)`, the sign `-` when `neg`
(`NatOps.gcdExt`), with `base` up to `T` limbs and `natTail` on one limb; on words directly, by
`NatOps.natGcdExt`.
-/
@[inline] public def gcdExt (base : Nat → α → α → Mat2 α × α × α) (T : Nat) (x y : GNat A) :
    GNat A × GNat A × Bool :=
  match x, y with
  | .small u, .small v =>
    let r := NatOps.natGcdExt u.toNat v.toNat
    (GNat.ofNat r.1, GNat.ofNat r.2.1, r.2.2)
  | _, _ =>
    let r := b.o.gcdExt base T (b.o.natTail (fun n => b.toO (GNat.ofNat n).limbs)
      (fun a => (b.ofO a).toNat)) (b.toO x.limbs) (b.toO y.limbs)
    (b.ofO r.1, b.ofO r.2.1, r.2.2)

public theorem gcdExt_spec (base : Nat → α → α → Mat2 α × α × α)
    (hbase : ∀ s a b', b.o.HgcdOK a b' (base s a b')) (T : Nat) (x y : GNat A) :
    (b.gcdExt base T x y).1.toNat = _root_.Nat.gcd x.toNat y.toNat ∧
      ((y.toNat : Int) ∣ ((b.gcdExt base T x y).1.toNat : Int) -
        (if (b.gcdExt base T x y).2.2 then -1 else 1) * (b.gcdExt base T x y).2.1.toNat *
          x.toNat) := by
  have h := b.o.gcdExt_spec base hbase T _
    (b.o.natTail_ok _ (fun n => by rw [b.val_toO, GNat.val_limbs, GNat.toNat_ofNat])
      _ (fun a => b.toNat_ofO a)) (b.toO x.limbs) (b.toO y.limbs)
  simp only [b.val_toO, GNat.val_limbs] at h
  unfold gcdExt
  split
  · rename_i u v
    have h' := NatOps.natGcdExt_spec u.toNat v.toNat
    simp only [GNat.toNat_ofNat, GNat.toNat_small]
    exact h'
  · rw [b.toNat_ofO, b.toNat_ofO]
    exact h

/-! ## Modular powers -/

/--
`xᵉ mod m`: on words by `NatOps.natPowMod`; otherwise in Montgomery's form (`NatOps.powMont`) when
`mkMont` gives Montgomery's multiplication modulo `m`, and by `NatOps.powModO` when it does not.
-/
@[inline] public def powMod (mkMont : (m : α) → Option (b.o.MontMul m)) (x : GNat A) (e : Nat)
    (m : GNat A) : GNat A :=
  match m with
  | .small v => GNat.ofNat (NatOps.natPowMod x.toNat e v.toNat)
  | _ =>
    let mo := b.toO m.limbs
    match mkMont mo with
    | some rd =>
      bif b.o.le mo b.o.one then b.ofO (b.o.powModO (b.toO x.limbs) e mo)
      else b.ofO (b.o.powMont (b.toO x.limbs) e mo rd)
    | none => b.ofO (b.o.powModO (b.toO x.limbs) e mo)

public theorem toNat_powMod (mkMont : (m : α) → Option (b.o.MontMul m)) (x : GNat A) (e : Nat)
    (m : GNat A) (hm : 0 < m.toNat) :
    (b.powMod mkMont x e m).toNat = x.toNat ^ e % m.toNat := by
  have hO : ∀ y : GNat A, b.o.val (b.toO y.limbs) = y.toNat := fun y => by
    rw [b.val_toO, GNat.val_limbs]
  unfold powMod
  split
  · rename_i v
    rw [GNat.toNat_ofNat, NatOps.natPowMod_spec _ _ _ (by rwa [GNat.toNat_small] at hm),
      GNat.toNat_small]
  · dsimp only
    split
    · rename_i rd _
      cases h : b.o.le (b.toO m.limbs) b.o.one
      · rw [Bool.cond_false, b.toNat_ofO, b.o.val_powMont _ _ _ _ (by
          have : ¬ b.o.val (b.toO m.limbs) ≤ b.o.val b.o.one := fun h' => by
            rw [← b.o.le_iff, h] at h'; contradiction
          rw [b.o.val_one] at this; lia), hO, hO]
      · rw [Bool.cond_true, b.toNat_ofO, b.o.val_powModO _ _ _ (by rwa [hO]), hO, hO]
    · rw [b.toNat_ofO, b.o.val_powModO _ _ _ (by rwa [hO]), hO, hO]

/-! ## Lucas sequences -/

/-- `(V_d, V_(d+1), Qᵈ) mod n` in Montgomery's form (`NatOps.lucasV`), when `mkMont` gives
Montgomery's multiplication modulo `n` and `n` has several limbs. -/
@[inline] public def lucasV (mkMont : (m : α) → Option (b.o.MontMul m)) (n : GNat A) (Q : Int)
    (d : Nat) :
    Option (GNat A × GNat A × GNat A) :=
  match n with
  | .small _ => none
  | _ =>
    let mo := b.toO n.limbs
    match mkMont mo with
    | some mm =>
      bif b.o.le mo b.o.one then none else
        let r := b.o.lucasV mo mm Q d
        some (b.ofO r.1, b.ofO r.2.1, b.ofO r.2.2)
    | none => none

public theorem lucasV_spec (mkMont : (m : α) → Option (b.o.MontMul m)) (n : GNat A) (Q : Int)
    (d : Nat) (r : GNat A × GNat A × GNat A) (h : b.lucasV mkMont n Q d = some r)
    (hn : n.toNat % 2 = 1) :
    (r.1.toNat : Int) = (Prime.lucas 1 Q d).2 % n.toNat ∧
      (r.2.1.toNat : Int) = (Prime.lucas 1 Q (d + 1)).2 % n.toNat ∧
      (r.2.2.toNat : Int) = Q ^ d % n.toNat := by
  have hO : ∀ y : GNat A, b.o.val (b.toO y.limbs) = y.toNat := fun y => by
    rw [b.val_toO, GNat.val_limbs]
  unfold lucasV at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · rename_i mm _
      cases hle : b.o.le (b.toO n.limbs) b.o.one
      · rw [hle, Bool.cond_false] at h
        cases h
        have h1 : 1 < n.toNat := by
          have : ¬ b.o.val (b.toO n.limbs) ≤ b.o.val b.o.one := fun h' => by
            rw [← b.o.le_iff, hle] at h'; contradiction
          rw [b.o.val_one, hO] at this; lia
        have := b.o.val_lucasV _ mm Q d (by rw [hO]; exact h1)
          (by
            rw [hO, b.B_eq]
            have h2 : Nat.Coprime 2 n.toNat := by
              rw [Nat.Coprime, Nat.gcd_rec, hn]; rfl
            exact Nat.Coprime.pow_left _ (Nat.Coprime.pow_left _ h2))
        simp only [b.toNat_ofO, hO] at this ⊢
        exact this
      · rw [hle, Bool.cond_true] at h; cases h
    · cases h

end Bridge

/-! ## Lehmer's step -/

section Lehmer

variable {A L : Type} [N : NatLimbs A] [LA : LimbArray A L] [R : WordArray A L]
  [F : WordFolds A L] [C : LinCombOps A L] [O : LehmerOps A L]

/--
Lehmer's step on the limbs of `x ≥ y` (`LehmerStep.lehmerStep`), the results, trimmed as
`LehmerOps` trims, by `ofA`.
-/
@[inline] public def Bridge.lehmer (ofA : (a : A) → O.trimmed a = true → GNat A) (x y : GNat A) :
    Option (GNat A × GNat A) :=
  match h : LehmerStep.lehmerStep x.limbs y.limbs with
  | some p => some (ofA p.1 (LehmerStep.lehmerStep_spec _ _ p h).2.1,
      ofA p.2 (LehmerStep.lehmerStep_spec _ _ p h).2.2)
  | none => none

public theorem Bridge.gcd_lehmer (ofA : (a : A) → O.trimmed a = true → GNat A)
    (hof : ∀ a h, (ofA a h).toNat = LehmerStep.vA a) (hv : ∀ a, LehmerStep.vA a = N.val a)
    (x y : GNat A) (p : GNat A × GNat A) (h : Bridge.lehmer ofA x y = some p) :
    _root_.Nat.gcd p.1.toNat p.2.toNat = _root_.Nat.gcd x.toNat y.toNat := by
  unfold Bridge.lehmer at h
  split at h
  · rename_i q hq
    rw [Option.some.injEq] at h
    subst h
    have e := (LehmerStep.lehmerStep_spec _ _ q hq).1
    rw [hv x.limbs, hv y.limbs, GNat.val_limbs, GNat.val_limbs] at e
    simp only [hof]
    exact e
  · exact absurd h (by simp)

end Lehmer

end MPN
