/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais, Kim Morrison
-/
module

public import MPN.WordArray

/-!
# Arithmetic modulo the transform primes

Montgomery multiplication modulo a prime `p < 2ʷ⁻²` on limbs of `w` bits, for the
number-theoretic transforms (`MPN.Ntt`): `redc p pinv hi lo` is `(hi 2ʷ + lo) 2⁻ʷ` modulo `p`, in
`(0, 2p)`, for `hi < p` and `p pinv = 1` modulo `2ʷ`, and `mont p pinv a b` is `a b 2⁻ʷ`, for
`a b < 2ʷ p`. `fp p x` is the residue of `x` in `Fin p`, where the transforms are specified.

From the transforms of Kim Morrison's draft of big numbers for Lean core (kim-em/lean4,
`bignum-refactor`), at any limb width.
-/

namespace MPN

namespace Ntt

/-! ## The residue map -/

/-- The residue of `x` modulo `p`. -/
@[expose] public def fp (p : Nat) [NeZero p] (x : Nat) : Fin p := Fin.ofNat p x

section
variable {p : Nat} [NeZero p]

@[simp] public theorem fp_val (x : Nat) : (fp p x).val = x % p := by simp [fp, Fin.val_ofNat]

public theorem fp_eq_iff (x y : Nat) : fp p x = fp p y ↔ x % p = y % p := by
  simp [Fin.ext_iff]

public theorem fp_add (x y : Nat) : fp p (x + y) = fp p x + fp p y := by
  apply Fin.ext; simp [Fin.val_add, Nat.add_mod]

public theorem fp_mul (x y : Nat) : fp p (x * y) = fp p x * fp p y := by
  apply Fin.ext; simp [Fin.val_mul, Nat.mul_mod]

public theorem fp_self : fp p p = 0 := by apply Fin.ext; simp

public theorem fp_zero : fp p 0 = 0 := by apply Fin.ext; simp

public theorem fp_one : fp p 1 = 1 := rfl

public theorem fp_sub (x y : Nat) (h : y ≤ x) : fp p (x - y) = fp p x - fp p y := by
  have : fp p x = fp p (x - y) + fp p y := by rw [← fp_add, Nat.sub_add_cancel h]
  rw [this]; grind

public theorem fp_add_mul_self (x k : Nat) : fp p (x + k * p) = fp p x := by
  rw [fp_add, fp_mul, fp_self]; grind

public theorem fp_mod (x : Nat) : fp p (x % p) = fp p x := by
  rw [fp_eq_iff, Nat.mod_mod]

public theorem fp_pow (x e : Nat) : fp p (x ^ e) = fp p x ^ e := by
  induction e with
  | zero => simp [fp_one]
  | succ e ih => rw [Nat.pow_succ, fp_mul, ih]; grind

public theorem fp_eq_of_lt {x y : Nat} (hx : x < p) (hy : y < p) (h : fp p x = fp p y) :
    x = y := by
  rw [fp_eq_iff, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h; exact h

end

public theorem sub_mul_mod (x c p : Nat) (h : c * p ≤ x) : (x - c * p) % p = x % p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_mod_self_right]

/-! ## Word arithmetic -/

section
variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L]

/-- `x - q` if `q ≤ x`, else `x`. -/
@[inline, expose] public def red (q x : L) : L := if R.ltB x q then x else R.sub x q

/-- The Montgomery reduction `(hi 2ʷ + lo) 2⁻ʷ` modulo `p`, in `(0, 2p)`, for `hi < p`. -/
@[inline, expose] public def redc (p pinv hi lo : L) : L :=
  R.add (R.sub hi (R.mulh (R.mul lo pinv) p)) p

/--
The Montgomery product `a b 2⁻ʷ` modulo `p`, in `(0, 2p)`, for `a b < 2ʷ p`, where
`p pinv = 1` modulo `2ʷ`.
-/
@[inline, expose] public def mont (p pinv a b : L) : L := redc (A := A) p pinv (R.mulh a b) (R.mul a b)

/-- `x ^ (2^e)` for Montgomery forms, reduced. -/
@[expose] public def sqrN (p pinv x : L) : Nat → L
  | 0 => x
  | e + 1 => sqrN p pinv (red (A := A) p (mont (A := A) p pinv x x)) e

public theorem val_red (q x : L) :
    LA.val (red (A := A) q x) = if LA.val q ≤ LA.val x then LA.val x - LA.val q else LA.val x := by
  simp only [red]
  split
  · rename_i h
    rw [R.ltB_iff] at h
    rw [ite_eq_right (by lia)]
  · rename_i h
    rw [R.ltB_iff] at h
    have := LA.val_lt x; have := LA.val_lt q
    rw [ite_eq_left (by lia), R.val_sub, show LA.val x + (2 ^ LA.w - LA.val q) =
      (LA.val x - LA.val q) + 2 ^ LA.w * 1 by lia, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by lia)]

public theorem red_lt (q x : L) (h : LA.val x < 2 * LA.val q) : LA.val (red (A := A) q x) < LA.val q := by
  rw [val_red]; split <;> lia

public theorem red_le (q x : L) : LA.val (red (A := A) q x) ≤ LA.val x := by
  rw [val_red]; split <;> lia

public theorem fp_red {p : Nat} [NeZero p] (q x : L) (hq : LA.val q = p) :
    fp p (LA.val (red (A := A) q x)) = fp p (LA.val x) := by
  rw [val_red]; split
  · rw [fp_eq_iff, show LA.val q = 1 * p by lia, sub_mul_mod _ _ _ (by lia)]
  · rfl

public theorem fp_red2 {p : Nat} [NeZero p] (q x : L) (hq : LA.val q = 2 * p) :
    fp p (LA.val (red (A := A) q x)) = fp p (LA.val x) := by
  rw [val_red]; split
  · rw [fp_eq_iff, hq, sub_mul_mod _ _ _ (by lia)]
  · rfl

/-- Montgomery reduction: `(hi 2ʷ + lo) 2⁻ʷ` modulo `p`, in `(0, 2p)`. -/
public theorem redc_spec (p pinv hi lo : L) (hp : 4 * LA.val p ≤ 2 ^ LA.w) (hp0 : 0 < LA.val p)
    (hinv : LA.val p * LA.val pinv % 2 ^ LA.w = 1) (hhi : LA.val hi < LA.val p) :
    LA.val (redc (A := A) p pinv hi lo) < 2 * LA.val p ∧
      LA.val (redc (A := A) p pinv hi lo) * 2 ^ LA.w + LA.val (R.mul lo pinv) * LA.val p =
        LA.val hi * 2 ^ LA.w + LA.val lo + LA.val p * 2 ^ LA.w := by
  simp only [redc]
  generalize hm : R.mul lo pinv = m
  have hW : 0 < 2 ^ LA.w := Nat.two_pow_pos _
  have hmp : LA.val m * LA.val p % 2 ^ LA.w = LA.val lo := by
    rw [← hm, R.val_mul, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod, Nat.mul_comm (LA.val pinv),
      hinv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (LA.val_lt lo)]
  have hmh := R.val_mulh m p
  have hml : LA.val m * LA.val p = (LA.val m * LA.val p / 2 ^ LA.w) * 2 ^ LA.w + LA.val lo := by
    rw [← hmp]; have := Nat.div_add_mod (LA.val m * LA.val p) (2 ^ LA.w); lia
  have hmlt : LA.val m * LA.val p / 2 ^ LA.w < LA.val p := by
    have := LA.val_lt m
    rw [Nat.div_lt_iff_lt_mul hW]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this hp0)
      (Nat.le_of_eq (Nat.mul_comm _ _))
  generalize LA.val m * LA.val p / 2 ^ LA.w = h at hmh hml hmlt
  have e1 : LA.val (R.add (R.sub hi (R.mulh m p)) p) = LA.val hi + LA.val p - h := by
    rw [R.val_add, R.val_sub, hmh]
    have := LA.val_lt hi
    have := LA.val_lt p
    rw [Nat.mod_add_mod, show LA.val hi + (2 ^ LA.w - h) + LA.val p =
      (LA.val hi + LA.val p - h) + 2 ^ LA.w * 1 by lia, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by lia)]
  rw [e1]
  refine ⟨by lia, ?_⟩
  rw [hml]
  have : h ≤ LA.val hi + LA.val p := by lia
  rw [Nat.sub_mul, Nat.add_mul]
  have : h * 2 ^ LA.w ≤ LA.val hi * 2 ^ LA.w + LA.val p * 2 ^ LA.w := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ this
  lia

public theorem mont_eq_redc (p pinv a b : L) :
    mont (A := A) p pinv a b = redc (A := A) p pinv (R.mulh a b) (R.mul a b) := rfl

public theorem mulh_lt (a b p : L) (h : LA.val a * LA.val b < 2 ^ LA.w * LA.val p) :
    LA.val (R.mulh a b) < LA.val p := by
  rw [R.val_mulh, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; lia

public theorem mulh_lo (a b : L) :
    LA.val (R.mulh a b) * 2 ^ LA.w + LA.val (R.mul a b) = LA.val a * LA.val b := by
  rw [R.val_mulh, R.val_mul]; have := Nat.div_add_mod (LA.val a * LA.val b) (2 ^ LA.w); lia

/-! ## Montgomery arithmetic in `Fin p` -/

variable (A) in
/-- The facts about a prime that the transforms use: `4 p ≤ 2ʷ`, `2 < p` and `p pinv = 1`. -/
public structure NttPrime (p pinv : L) : Prop where
  lt : 4 * LA.val p ≤ 2 ^ LA.w
  pos : 2 < LA.val p
  inv : LA.val p * LA.val pinv % 2 ^ LA.w = 1

section
variable {p pinv : L} (hP : NttPrime A p pinv)
include hP

public theorem NttPrime.redc_lt (hi lo : L) (hhi : LA.val hi < LA.val p) :
    LA.val (redc (A := A) p pinv hi lo) < 2 * LA.val p :=
  (redc_spec p pinv hi lo hP.lt (by have := hP.pos; lia) hP.inv hhi).1

public theorem NttPrime.fp_redc [NeZero (LA.val p)] (hi lo : L) (hhi : LA.val hi < LA.val p) :
    fp (LA.val p) (LA.val (redc (A := A) p pinv hi lo)) * fp (LA.val p) (2 ^ LA.w) =
      fp (LA.val p) (LA.val hi * 2 ^ LA.w + LA.val lo) := by
  have := (redc_spec p pinv hi lo hP.lt (by have := hP.pos; lia) hP.inv hhi).2
  have h := congrArg (fp (LA.val p)) this
  simp only [fp_add, fp_mul, fp_self] at h ⊢
  grind

public theorem NttPrime.mont_lt (a b : L) (hab : LA.val a * LA.val b < 2 ^ LA.w * LA.val p) :
    LA.val (mont (A := A) p pinv a b) < 2 * LA.val p := by
  rw [mont_eq_redc]; exact hP.redc_lt _ _ (mulh_lt a b p hab)

public theorem NttPrime.fp_mont [NeZero (LA.val p)] (a b : L)
    (hab : LA.val a * LA.val b < 2 ^ LA.w * LA.val p) :
    fp (LA.val p) (LA.val (mont (A := A) p pinv a b)) * fp (LA.val p) (2 ^ LA.w) =
      fp (LA.val p) (LA.val a) * fp (LA.val p) (LA.val b) := by
  rw [mont_eq_redc, hP.fp_redc _ _ (mulh_lt a b p hab), mulh_lo, fp_mul]

end

end

end Ntt

end MPN
