/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais, Kim Morrison
-/
module

public import MPN.Ntt.Alg

/-!
# Butterflies on words, and the residue model of arrays

`dg a y` is the value of limb `y` of `a`, `Sz a n` says that the `USize` `n` is the size of `a`
with room for the index arithmetic of the loops, and `Sem q B a f` that the limbs of `a` are below
`B` with residues `f`. `mv p pinv x` is the value of a word `x` in Montgomery form. The
butterflies of the transforms, on residues below `4p` forward and `2p` inverse, are specified
here. From the proofs of Kim Morrison's draft of big numbers for Lean core.
-/

set_option linter.unusedSectionVars false

namespace MPN

namespace Ntt

/-! ## Indices -/

public theorem toNat_succ_of_lt {i n : USize} (h : i < n) : (i + 1).toNat = i.toNat + 1 := by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := USize.toNat_lt_size n
  rw [USize.toNat_add, USize.toNat_one, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]

public theorem toNat_succ_of_lt_size {x : USize} (h : x.toNat + 1 < USize.size) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [USize.toNat_add, USize.toNat_one, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt h]

public theorem not_lt_toNat {i n : USize} (h : ¬ i < n) : n.toNat ≤ i.toNat := by
  have : ¬ i.toNat < n.toNat := fun h' => h (USize.lt_iff_toNat_lt.mpr h')
  omega

public theorem toNat_add_of_lt_size {i j : USize} (h : i.toNat + j.toNat < USize.size) :
    (i + j).toNat = i.toNat + j.toNat := by
  rw [USize.toNat_add, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt h]

public theorem usize_lit_toNat (k : Nat) (h : k < 2 ^ 32) : (OfNat.ofNat k : USize).toNat = k :=
  USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le h USize.le_size)

public theorem two_usize_toNat : (2 : USize).toNat = 2 := usize_lit_toNat 2 (by decide)

public theorem four_usize_toNat : (4 : USize).toNat = 4 := usize_lit_toNat 4 (by decide)

public theorem usize_shr_toNat (m : USize) (k : Nat) (hk : k < 32) :
    (m >>> (OfNat.ofNat k : USize)).toNat = m.toNat / 2 ^ k := by
  have : (OfNat.ofNat k : USize).toNat % System.Platform.numBits = k := by
    rw [usize_lit_toNat k (by
      have : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hk
      have := Nat.lt_two_pow_self (n := k); lia)]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> exact Nat.mod_eq_of_lt (by lia)
  rw [USize.toNat_shiftRight, this, Nat.shiftRight_eq_div_pow]

section
variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L]

/-! ## Arrays -/

/-- The value of limb `y` of `a`. -/
@[expose] public def dg (a : A) (y : Nat) : Nat := LA.val (LA.get a y)

/-- The size of `a`, as a `USize`. -/
@[inline, expose] public def usz (a : A) : USize := (LA.size a).toUSize

/-- `a` leaves room for the index arithmetic of the loops: sums of a few indices below sixteen
times its size do not wrap. -/
@[expose] public def Fits (a : A) : Prop := LA.size a * 16 + 16 < USize.size

public theorem Fits.uset {a : A} (h : Fits a) (i : USize) (v : L) (hi) : Fits (R.uset a i v hi) := by
  rw [Fits, R.size_uset]; exact h

public theorem Fits.usz_toNat {a : A} (h : Fits a) : (usz a).toNat = LA.size a := by
  unfold usz; exact USize.toNat_ofNat_of_lt' (by unfold Fits at h; omega)

public theorem Fits.add {a : A} (h : Fits a) {x y : USize}
    (hxy : x.toNat + y.toNat ≤ LA.size a * 8 + 16) : (x + y).toNat = x.toNat + y.toNat :=
  toNat_add_of_lt_size (by unfold Fits at h; omega)

public theorem Fits.le {a : A} (h : Fits a) {x : USize} (hx : x ≤ usz a) : x.toNat ≤ LA.size a := by
  rw [← h.usz_toNat]; exact USize.le_iff_toNat_le.mp hx

public theorem Fits.lt {a : A} (h : Fits a) {x : USize} (hx : x < usz a) : x.toNat < LA.size a := by
  rw [← h.usz_toNat]; exact USize.lt_iff_toNat_lt.mp hx

public theorem Fits.succ {a : A} (h : Fits a) {x : USize} (hx : x.toNat ≤ LA.size a) :
    (x + 1).toNat = x.toNat + 1 :=
  toNat_succ_of_lt_size (by unfold Fits at h; omega)

public theorem Fits.size_lt {a : A} (h : Fits a) : LA.size a * 16 + 16 < USize.size := h

public theorem val_uget (a : A) (i : USize) (h : i.toNat < LA.size a) :
    LA.val (R.uget a i h) = dg a i.toNat := by
  rw [R.uget_eq, dg]

public theorem dg_uset (a : A) (i : USize) (v : L) (h : i.toNat < LA.size a) (j : Nat) :
    dg (R.uset a i v h) j = if i.toNat = j then LA.val v else dg a j := by
  rw [dg, R.get_uset]; split <;> rfl

public theorem dg_zeros (n y : Nat) : dg (R.zeros n) y = 0 := R.val_get_zeros n y

public theorem dg_lt (a : A) (y : Nat) : dg a y < 2 ^ LA.w := LA.val_lt _

/-! ## The residue model -/

/-- Function update. -/
@[expose] public def upd {α : Type} (f : Nat → α) (i : Nat) (c : α) (y : Nat) : α :=
  if y = i then c else f y

/-- The limbs of `a` are below `B` and have residues `f`. -/
@[expose] public def Sem (q : Nat) [NeZero q] (B : Nat) (a : A) (f : Nat → Fin q) : Prop :=
  ∀ y, y < LA.size a → dg a y < B ∧ fp q (dg a y) = f y

public theorem Sem.congr {q : Nat} [NeZero q] {B : Nat} {a : A} {f g : Nat → Fin q}
    (h : Sem q B a f) (hfg : ∀ y, y < LA.size a → f y = g y) : Sem q B a g :=
  fun y hy => ⟨(h y hy).1, (h y hy).2.trans (hfg y hy)⟩

public theorem Sem.mono {q : Nat} [NeZero q] {B B' : Nat} {a : A} {f : Nat → Fin q}
    (h : Sem q B a f) (hB : B ≤ B') : Sem q B' a f :=
  fun y hy => ⟨Nat.lt_of_lt_of_le (h y hy).1 hB, (h y hy).2⟩

public theorem Sem.set {q : Nat} [NeZero q] {B : Nat} {a : A} {f : Nat → Fin q}
    (h : Sem q B a f) (i : USize) (hi : i.toNat < LA.size a) (v : L) (c : Fin q)
    (hv : LA.val v < B) (hc : fp q (LA.val v) = c) :
    Sem q B (R.uset a i v hi) (upd f i.toNat c) := by
  intro y hy
  rw [R.size_uset] at hy
  rw [dg_uset]; simp only [upd]
  split
  · rename_i e; rw [ite_eq_left e.symm]; exact ⟨hv, hc⟩
  · rename_i e; rw [ite_eq_right (Ne.symm e)]; exact h y hy

public theorem Sem.val_lt {q : Nat} [NeZero q] {B : Nat} {a : A} {f : Nat → Fin q}
    (h : Sem q B a f) (i : USize) (hi : i.toNat < LA.size a) : LA.val (R.uget a i hi) < B := by
  rw [val_uget]; exact (h _ hi).1

public theorem Sem.fp_get {q : Nat} [NeZero q] {B : Nat} {a : A} {f : Nat → Fin q}
    (h : Sem q B a f) (i : USize) (hi : i.toNat < LA.size a) :
    fp q (LA.val (R.uget a i hi)) = f i.toNat := by
  rw [val_uget]; exact (h _ hi).2

public theorem Sem.fp_get' {q : Nat} [NeZero q] {B : Nat} {a : A} {f : Nat → Fin q}
    (h : Sem q B a f) (i : USize) (hi : i.toNat < LA.size a) (x : Nat) (e : i.toNat = x) :
    fp q (LA.val (R.uget a i hi)) = f x := by
  rw [h.fp_get, e]

public theorem Sem.zeros (q : Nat) [NeZero q] (B : Nat) (hB : 0 < B) (k : Nat) :
    Sem q B (R.zeros k) (fun _ => 0) := by
  intro y _
  rw [dg_zeros]; exact ⟨hB, fp_zero⟩

variable (A) in
/-- `2⁻ʷ` modulo `p`. -/
@[expose] public def rinv (p pinv : L) [NeZero (LA.val p)] : Fin (LA.val p) :=
  - fp (LA.val p) (LA.val p * LA.val pinv / 2 ^ LA.w)

variable (A) in
/-- The value of a word in Montgomery form. -/
@[expose] public def mv (p pinv : L) [NeZero (LA.val p)] (x : Nat) : Fin (LA.val p) :=
  fp (LA.val p) x * rinv A p pinv

/-- The sum of two words below `2ʷ`, without wrapping. -/
public theorem val_add_of_lt (x y : L) (h : LA.val x + LA.val y < 2 ^ LA.w) :
    LA.val (R.add x y) = LA.val x + LA.val y := by
  rw [R.val_add, Nat.mod_eq_of_lt h]

section
variable {p pinv : L} (hP : NttPrime A p pinv) [NeZero (LA.val p)]
include hP

public theorem NttPrime.r_rinv : fp (LA.val p) (2 ^ LA.w) * rinv A p pinv = 1 := by
  have h := Nat.div_add_mod (LA.val p * LA.val pinv) (2 ^ LA.w)
  rw [hP.inv] at h
  have h2 := congrArg (fp (LA.val p)) h
  simp only [fp_add, fp_mul, fp_one] at h2
  have h0 : fp (LA.val p) (LA.val p) = 0 := fp_self
  rw [h0] at h2
  simp only [rinv]
  grind

public theorem NttPrime.mv_mont (a b : L) (hab : LA.val a * LA.val b < 2 ^ LA.w * LA.val p) :
    fp (LA.val p) (LA.val (mont (A := A) p pinv a b)) =
      fp (LA.val p) (LA.val a) * mv A p pinv (LA.val b) := by
  have h := hP.fp_mont a b hab
  have hr := hP.r_rinv
  simp only [mv]
  have : fp (LA.val p) (LA.val (mont (A := A) p pinv a b)) =
      fp (LA.val p) (LA.val (mont (A := A) p pinv a b)) * fp (LA.val p) (2 ^ LA.w) *
        rinv A p pinv := by
    rw [Lean.Grind.Semiring.mul_assoc, hr]; grind
  rw [this, h]; grind

public theorem NttPrime.mv_redc (hi lo : L) (hhi : LA.val hi < LA.val p) :
    fp (LA.val p) (LA.val (redc (A := A) p pinv hi lo)) =
      mv A p pinv (LA.val hi * 2 ^ LA.w + LA.val lo) := by
  have h := hP.fp_redc hi lo hhi
  have hr := hP.r_rinv
  simp only [mv]
  rw [← h]
  rw [Lean.Grind.Semiring.mul_assoc, hr]; grind

public theorem NttPrime.p_lt : LA.val p < 2 ^ LA.w := LA.val_lt p

public theorem NttPrime.p2_val : LA.val (R.add p p) = 2 * LA.val p := by
  have := hP.lt; have := hP.pos; rw [R.val_add, Nat.mod_eq_of_lt (a := LA.val p + LA.val p) (by lia)]; lia

public theorem NttPrime.red2_lt (x : L) (hx : LA.val x < 4 * LA.val p) :
    LA.val (red (A := A) (R.add p p) x) < 2 * LA.val p := by
  have := red_lt (A := A) (R.add p p) x (by rw [hP.p2_val]; lia); rwa [hP.p2_val] at this

public theorem NttPrime.fp_red2' (x : L) :
    fp (LA.val p) (LA.val (red (A := A) (R.add p p) x)) = fp (LA.val p) (LA.val x) :=
  fp_red2 _ _ hP.p2_val

public theorem NttPrime.redp_lt (x : L) (hx : LA.val x < 2 * LA.val p) :
    LA.val (red (A := A) p x) < LA.val p := red_lt p x hx

public theorem NttPrime.fp_redp (x : L) :
    fp (LA.val p) (LA.val (red (A := A) p x)) = fp (LA.val p) (LA.val x) :=
  fp_red _ _ rfl

public theorem NttPrime.mont_lt_p (a b : L) (ha : LA.val a < 4 * LA.val p)
    (hb : LA.val b < LA.val p) : LA.val a * LA.val b < 2 ^ LA.w * LA.val p := by
  have := hP.lt
  have : LA.val a * LA.val b ≤ LA.val a * LA.val p := Nat.mul_le_mul_left _ (by lia)
  have : LA.val a * LA.val p < 2 ^ LA.w * LA.val p :=
    Nat.mul_lt_mul_of_pos_right (by lia) (by have := hP.pos; lia)
  lia

/-- `x - y + 2p`, for `y < 2p` and `x + 2p < 2ʷ`, without wrapping. -/
public theorem NttPrime.val_subAdd (x y : L) (hy : LA.val y ≤ 2 * LA.val p)
    (hx : LA.val x + 2 * LA.val p < 2 ^ LA.w) :
    LA.val (R.add (R.sub x y) (R.add p p)) = LA.val x + 2 * LA.val p - LA.val y := by
  have := LA.val_lt x; have := LA.val_lt y
  rw [R.val_add, R.val_sub, hP.p2_val, Nat.mod_add_mod,
    show LA.val x + (2 ^ LA.w - LA.val y) + 2 * LA.val p =
      (LA.val x + 2 * LA.val p - LA.val y) + 2 ^ LA.w * 1 by lia,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by lia)]

/-! ### Forward butterflies, on residues below `4p`, with twiddles below `p` -/

public theorem NttPrime.bfLo (u v z : L) (hu : LA.val u < 4 * LA.val p)
    (hv : LA.val v < 4 * LA.val p) (hz : LA.val z < LA.val p) :
    LA.val (R.add (red (A := A) (R.add p p) u) (mont (A := A) p pinv v z)) < 4 * LA.val p ∧
      fp (LA.val p) (LA.val (R.add (red (A := A) (R.add p p) u) (mont (A := A) p pinv v z))) =
        fp (LA.val p) (LA.val u) + mv A p pinv (LA.val z) * fp (LA.val p) (LA.val v) := by
  have hlt := hP.lt
  have := hP.pos
  have hb := hP.mont_lt_p v z hv hz
  have h1 := hP.red2_lt u hu
  have h2 := hP.mont_lt v z hb
  have e := val_add_of_lt (A := A) (red (A := A) (R.add p p) u) (mont (A := A) p pinv v z) (by lia)
  refine ⟨by lia, ?_⟩
  rw [e, fp_add, hP.fp_red2', hP.mv_mont v z hb]; grind

public theorem NttPrime.bfHi (u v z : L) (hu : LA.val u < 4 * LA.val p)
    (hv : LA.val v < 4 * LA.val p) (hz : LA.val z < LA.val p) :
    LA.val (R.add (R.sub (red (A := A) (R.add p p) u) (mont (A := A) p pinv v z)) (R.add p p)) <
        4 * LA.val p ∧
      fp (LA.val p) (LA.val (R.add (R.sub (red (A := A) (R.add p p) u)
        (mont (A := A) p pinv v z)) (R.add p p))) =
        fp (LA.val p) (LA.val u) - mv A p pinv (LA.val z) * fp (LA.val p) (LA.val v) := by
  have hlt := hP.lt
  have := hP.pos
  have hb := hP.mont_lt_p v z hv hz
  have h1 := hP.red2_lt u hu
  have h2 := hP.mont_lt v z hb
  have e := hP.val_subAdd (red (A := A) (R.add p p) u) (mont (A := A) p pinv v z) (by lia)
    (by lia)
  refine ⟨by lia, ?_⟩
  rw [e, fp_sub _ _ (by lia), fp_add, hP.fp_red2', hP.mv_mont v z hb,
    show 2 * LA.val p = LA.val p + LA.val p by lia, fp_add, fp_self]; grind

/-! ### Inverse butterflies, on residues below `2p` -/

public theorem NttPrime.ibLo (u v : L) (hu : LA.val u < 2 * LA.val p)
    (hv : LA.val v < 2 * LA.val p) :
    LA.val (red (A := A) (R.add p p) (R.add u v)) < 2 * LA.val p ∧
      fp (LA.val p) (LA.val (red (A := A) (R.add p p) (R.add u v))) =
        fp (LA.val p) (LA.val u) + fp (LA.val p) (LA.val v) := by
  have hlt := hP.lt
  have := hP.pos
  have e := val_add_of_lt (A := A) u v (by lia)
  refine ⟨hP.red2_lt _ (by lia), ?_⟩
  rw [hP.fp_red2', e, fp_add]

public theorem NttPrime.ibHi (u v z : L) (hu : LA.val u < 2 * LA.val p)
    (hv : LA.val v < 2 * LA.val p) (hz : LA.val z < LA.val p) :
    LA.val (mont (A := A) p pinv (R.add (R.sub u v) (R.add p p)) z) < 2 * LA.val p ∧
      fp (LA.val p) (LA.val (mont (A := A) p pinv (R.add (R.sub u v) (R.add p p)) z)) =
        (fp (LA.val p) (LA.val u) - fp (LA.val p) (LA.val v)) * mv A p pinv (LA.val z) := by
  have hlt := hP.lt
  have := hP.pos
  have e := hP.val_subAdd u v (by lia) (by lia)
  have hb := hP.mont_lt_p (R.add (R.sub u v) (R.add p p)) z (by rw [e]; lia) hz
  refine ⟨hP.mont_lt _ _ hb, ?_⟩
  rw [hP.mv_mont _ _ hb, e, fp_sub _ _ (by lia), fp_add,
    show 2 * LA.val p = LA.val p + LA.val p by lia, fp_add, fp_self]; grind

end

end

end Ntt

end MPN
