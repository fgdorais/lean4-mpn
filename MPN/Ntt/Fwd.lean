/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais, Kim Morrison
-/
module

public import MPN.Ntt.Transform

/-!
# The forward transform loops compute the levels

From the proofs of Kim Morrison's draft of big numbers for Lean core.
-/

set_option linter.unusedSectionVars false

namespace MPN

namespace Ntt

variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L]

section
variable {p pinv : L} (hP : NttPrime A p pinv) [NeZero (LA.val p)]
include hP

public theorem fwdInner_sem (z : L) (hz : LA.val z < LA.val p) (a : A) (hf : Fits a) (m hi : USize)
    (hm) (t : USize) : ∀ (f : Nat → Fin (LA.val p)) (_hS : Sem (LA.val p) (4 * LA.val p) a f)
    (_ht : t.toNat ≤ hi.toNat) (_hd : hi.toNat ≤ t.toNat + m.toNat),
    Sem (LA.val p) (4 * LA.val p) (fwdInner p pinv z a hf m hi hm t) (fun y =>
      if t.toNat ≤ y ∧ y < hi.toNat then f y + mv A p pinv (LA.val z) * f (y + m.toNat)
      else if t.toNat + m.toNat ≤ y ∧ y < hi.toNat + m.toNat then
        f (y - m.toNat) - mv A p pinv (LA.val z) * f y
      else f y) := by
  fun_induction fwdInner p pinv z a hf m hi hm t with
  | case1 a hf hm t h ht e p2 u v a₁ ih =>
    intro f hS ht hd
    have hsucc := toNat_succ_of_lt h
    have b1 := hP.bfLo (R.uget a t (by omega)) (R.uget a (t + m) (by omega)) z (hS.val_lt _ _)
      (hS.val_lt _ _) hz
    have b2 := hP.bfHi (R.uget a t (by omega)) (R.uget a (t + m) (by omega)) z (hS.val_lt _ _)
      (hS.val_lt _ _) hz
    rw [hS.fp_get, hS.fp_get] at b1 b2
    have ef : f (t + m).toNat = f (t.toNat + m.toNat) := by rw [e]
    rw [ef] at b1 b2
    have hS2 := (hS.set t (by omega) _ _ b1.1 b1.2).set (t + m) (by rw [R.size_uset]; omega) _ _
      b2.1 b2.2
    refine (ih _ hS2 (by omega) (by omega)).congr fun y hy => ?_
    simp only [upd, e, hsucc]
    by_cases h1 : y = t.toNat
    · subst h1; grind
    by_cases h2 : y = t.toNat + m.toNat
    · subst h2; grind
    grind
  | case2 a hf hm t h =>
    intro f hS ht hd
    have := not_lt_toNat h
    exact hS.congr fun y _ => by grind

end

public theorem blk_divmod (j B y : Nat) (h1 : j * B ≤ y) (h2 : y < j * B + B) :
    y / B = j ∧ y % B = y - j * B := by
  have hB : 0 < B := by omega
  have e : y = (y - j * B) + B * j := by rw [Nat.mul_comm B j]; omega
  constructor
  · rw [e, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  · rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega

/-- The twiddles `mv tw[j]`. -/
@[expose] public def twv (p pinv : L) [NeZero (LA.val p)] (tw : A) (j : Nat) : Fin (LA.val p) :=
  mv A p pinv (dg tw j)

/-- The twiddles are below `p`. -/
@[expose] public def TwB (p : L) (tw : A) : Prop := ∀ j, j < LA.size tw → dg tw j < LA.val p

public theorem TwB.get_lt {p : L} {tw : A} (h : TwB p tw) (j : USize) (hj : j.toNat < LA.size tw) :
    LA.val (R.uget tw j hj) < LA.val p := by
  rw [val_uget]; exact h _ hj

public theorem twv_uget {p pinv : L} [NeZero (LA.val p)] {tw : A} {zf : Nat → Fin (LA.val p)}
    (hzt : ∀ j, j < LA.size tw → twv p pinv tw j = zf j) (j : USize) (hj : j.toNat < LA.size tw)
    (x : Nat) (e : j.toNat = x) : mv A p pinv (LA.val (R.uget tw j hj)) = zf x := by
  rw [val_uget, ← e]; exact hzt _ hj

section
variable {p pinv : L} (hP : NttPrime A p pinv) [NeZero (LA.val p)]
include hP

public theorem fwdBlocks_sem (a : A) (hf : Fits a) (tw : A) (htf : Fits tw) (m : USize) (hm hmn)
    (base j : USize) (hb hj) (htw : TwB p tw) (zf : Nat → Fin (LA.val p))
    (hzt : ∀ j, j < LA.size tw → twv p pinv tw j = zf j) (hdiv : LA.size a % (2 * m.toNat) = 0)
    (hn : LA.size a / (2 * m.toNat) ≤ LA.size tw) :
    ∀ (f : Nat → Fin (LA.val p)), base.toNat = j.toNat * (2 * m.toNat) →
    Sem (LA.val p) (4 * LA.val p) a
      (fun y => if y < base.toNat then lvlF zf (2 * m.toNat) f y else f y) →
    Sem (LA.val p) (4 * LA.val p) (fwdBlocks p pinv a hf tw htf m hm hmn base j hb hj)
      (lvlF zf (2 * m.toNat) f) := by
  fun_induction fwdBlocks p pinv a hf tw htf m hm hmn base j hb hj with
  | case1 a hf hmn base j hb hj h e e2 h1 h2 ih =>
    intro f hbase hS
    have hI := fwdInner_sem hP (R.uget tw j h2) (htw.get_lt _ _) a hf m (base + m) (by omega) base _
      hS (by omega) (by omega)
    have hj1 : (j + 1).toNat = j.toNat + 1 := htf.succ (by omega)
    refine ih (by simp only [size_fwdInner]; exact hdiv) (by simp only [size_fwdInner]; exact hn) f
      (by rw [e2, hj1, hbase, Nat.add_mul]; omega) (hI.congr fun y hy => ?_)
    rw [e] at *
    rw [twv_uget hzt j h2 _ rfl]
    simp only [lvlF, show 2 * m.toNat / 2 = m.toNat by omega]
    by_cases hy1 : y < base.toNat
    · simp only [hy1, ite_true]; grind
    by_cases hy2 : y < base.toNat + m.toNat + m.toNat
    · obtain ⟨d1, d2⟩ := blk_divmod j.toNat (2 * m.toNat) y (by omega) (by omega)
      simp only [d1, d2]
      grind
    · grind
  | case2 a hf hmn base j hb hj h =>
    intro f hbase hS
    have hbn : base.toNat = LA.size a := by
      refine Nat.le_antisymm hb (Nat.not_lt.mp fun hlt => h ?_)
      have hm2 : 0 < 2 * m.toNat := by omega
      obtain ⟨N, hN⟩ : ∃ N, LA.size a = N * (2 * m.toNat) := ⟨LA.size a / (2 * m.toNat), by
        have := Nat.div_add_mod (LA.size a) (2 * m.toNat); rw [hdiv] at this
        rw [Nat.mul_comm]; omega⟩
      have hjN : j.toNat < N := by
        rw [hbase, hN] at hlt; exact Nat.lt_of_mul_lt_mul_right hlt
      have hNd : LA.size a / (2 * m.toNat) = N := by rw [hN, Nat.mul_div_cancel _ hm2]
      have hle : (j.toNat + 1) * (2 * m.toNat) ≤ N * (2 * m.toNat) := Nat.mul_le_mul_right _ hjN
      rw [Nat.add_mul] at hle
      have e : (base + m).toNat = base.toNat + m.toNat := hf.add (by omega)
      have e2 : (base + m + m).toNat = base.toNat + m.toNat + m.toNat := by
        rw [hf.add (by rw [e]; omega), e]
      exact ⟨USize.le_iff_toNat_le.mpr (by rw [e2, hf.usz_toNat]; omega),
        USize.lt_iff_toNat_lt.mpr (by rw [htf.usz_toNat]; omega)⟩
    exact hS.congr fun y hy => by rw [hbn]; simp only [hy, ite_true]

end

/-- Two forward levels on the quarter `x, x + h, x + 2h, x + 3h`: entry `s`. -/
@[expose] public def fwdQ {q : Nat} (z z0 z1 : Fin q) (f : Nat → Fin q) (h x s : Nat) : Fin q :=
  let b0 := f x + z * f (x + 2 * h)
  let b2 := f x - z * f (x + 2 * h)
  let b1 := f (x + h) + z * f (x + 3 * h)
  let b3 := f (x + h) - z * f (x + 3 * h)
  if s = 0 then b0 + z0 * b1 else if s = 1 then b0 - z0 * b1 else if s = 2 then b2 + z1 * b3
  else b2 - z1 * b3

/-- `f` with the quarter at `x` replaced by the two levels. -/
@[expose] public def quadF {q : Nat} (z z0 z1 : Fin q) (f : Nat → Fin q) (h x y : Nat) : Fin q :=
  if y = x then fwdQ z z0 z1 f h x 0 else if y = x + h then fwdQ z z0 z1 f h x 1
  else if y = x + 2 * h then fwdQ z z0 z1 f h x 2 else if y = x + 3 * h then fwdQ z z0 z1 f h x 3
  else f y

public theorem fwdQ_congr {q : Nat} (z z0 z1 : Fin q) (f g : Nat → Fin q) (h x s : Nat)
    (e0 : f x = g x) (e1 : f (x + h) = g (x + h)) (e2 : f (x + 2 * h) = g (x + 2 * h))
    (e3 : f (x + 3 * h) = g (x + 3 * h)) : fwdQ z z0 z1 f h x s = fwdQ z z0 z1 g h x s := by
  simp only [fwdQ, e0, e1, e2, e3]

section
variable {p pinv : L} (hP : NttPrime A p pinv) [NeZero (LA.val p)]
include hP

/-- One step of two forward levels on four entries. -/
public theorem fwdQuad_sem (z z0 z1 : L) (hz : LA.val z < LA.val p) (hz0 : LA.val z0 < LA.val p)
    (hz1 : LA.val z1 < LA.val p) (a : A) (f : Nat → Fin (LA.val p))
    (hS : Sem (LA.val p) (4 * LA.val p) a f) (i0 i1 i2 i3 : USize) (h0 h1 h2 h3) (x h : Nat)
    (e0 : i0.toNat = x) (e1 : i1.toNat = x + h) (e2 : i2.toNat = x + 2 * h)
    (e3 : i3.toNat = x + 3 * h) (hh : 0 < h) :
    Sem (LA.val p) (4 * LA.val p) (fwdQuad p pinv z z0 z1 a i0 i1 i2 i3 h0 h1 h2 h3)
      (quadF (mv A p pinv (LA.val z)) (mv A p pinv (LA.val z0)) (mv A p pinv (LA.val z1)) f h x) := by
  have g0 := hS.val_lt i0 h0; have g1 := hS.val_lt i1 h1
  have g2 := hS.val_lt i2 h2; have g3 := hS.val_lt i3 h3
  have f0 := hS.fp_get' i0 h0 _ e0; have f1 := hS.fp_get' i1 h1 _ e1
  have f2 := hS.fp_get' i2 h2 _ e2; have f3 := hS.fp_get' i3 h3 _ e3
  have b0 := hP.bfLo _ _ z g0 g2 hz
  have b2 := hP.bfHi _ _ z g0 g2 hz
  have b1 := hP.bfLo _ _ z g1 g3 hz
  have b3 := hP.bfHi _ _ z g1 g3 hz
  have c0 := hP.bfLo _ _ z0 b0.1 b1.1 hz0
  have c1 := hP.bfHi _ _ z0 b0.1 b1.1 hz0
  have c2 := hP.bfLo _ _ z1 b2.1 b3.1 hz1
  have c3 := hP.bfHi _ _ z1 b2.1 b3.1 hz1
  have hS2 := (((hS.set i0 h0 _ _ c0.1 c0.2).set i1 (by rw [R.size_uset]; exact h1) _ _ c1.1
    c1.2).set i2 (by rw [R.size_uset, R.size_uset]; exact h2) _ _ c2.1 c2.2).set i3
    (by rw [R.size_uset, R.size_uset, R.size_uset]; exact h3) _ _ c3.1 c3.2
  refine hS2.congr fun y _ => ?_
  simp only [upd, quadF, fwdQ, e0, e1, e2, e3]
  rw [b0.2, b1.2, b2.2, b3.2, f0, f1, f2, f3]
  by_cases y0 : y = x
  · subst y0; grind
  by_cases y1 : y = x + h
  · subst y1; grind
  by_cases y2 : y = x + 2 * h
  · subst y2; grind
  by_cases y3 : y = x + 3 * h
  · subst y3; grind
  grind

public theorem fwd4Inner_sem (z z0 z1 : L) (hz : LA.val z < LA.val p) (hz0 : LA.val z0 < LA.val p)
    (hz1 : LA.val z1 < LA.val p) (a : A) (hf : Fits a) (h hi : USize) (hh) (t : USize) :
    ∀ (f : Nat → Fin (LA.val p)), Sem (LA.val p) (4 * LA.val p) a f → t.toNat ≤ hi.toNat →
    hi.toNat ≤ t.toNat + h.toNat →
    Sem (LA.val p) (4 * LA.val p) (fwd4Inner p pinv z z0 z1 a hf h hi hh t) (fun y =>
      if t.toNat ≤ y ∧ y < hi.toNat then
        fwdQ (mv A p pinv (LA.val z)) (mv A p pinv (LA.val z0)) (mv A p pinv (LA.val z1)) f h.toNat y 0
      else if t.toNat + h.toNat ≤ y ∧ y < hi.toNat + h.toNat then
        fwdQ (mv A p pinv (LA.val z)) (mv A p pinv (LA.val z0)) (mv A p pinv (LA.val z1)) f h.toNat
          (y - h.toNat) 1
      else if t.toNat + 2 * h.toNat ≤ y ∧ y < hi.toNat + 2 * h.toNat then
        fwdQ (mv A p pinv (LA.val z)) (mv A p pinv (LA.val z0)) (mv A p pinv (LA.val z1)) f h.toNat
          (y - 2 * h.toNat) 2
      else if t.toNat + 3 * h.toNat ≤ y ∧ y < hi.toNat + 3 * h.toNat then
        fwdQ (mv A p pinv (LA.val z)) (mv A p pinv (LA.val z0)) (mv A p pinv (LA.val z1)) f h.toNat
          (y - 3 * h.toNat) 3
      else f y) := by
  fun_induction fwd4Inner p pinv z z0 z1 a hf h hi hh t with
  | case1 a hf hh t ht ht' e1 e2 e3 ih =>
    intro f hS hti hd
    have hsucc := toNat_succ_of_lt ht
    have hQ := fwdQuad_sem hP z z0 z1 hz hz0 hz1 a f hS t (t + h) (t + h + h) (t + h + h + h)
      (by omega) (by omega) (by omega) (by omega) t.toNat h.toNat rfl e1 (by rw [e2]; omega)
      (by rw [e3]; omega) (by omega)
    refine (ih _ hQ (by omega) (by omega)).congr fun y hy => ?_
    have hQc : ∀ x' s, t.toNat + 1 ≤ x' → x' < hi.toNat →
        fwdQ (mv A p pinv (LA.val z)) (mv A p pinv (LA.val z0)) (mv A p pinv (LA.val z1))
          (quadF (mv A p pinv (LA.val z)) (mv A p pinv (LA.val z0)) (mv A p pinv (LA.val z1)) f
            h.toNat t.toNat) h.toNat x' s =
        fwdQ (mv A p pinv (LA.val z)) (mv A p pinv (LA.val z0)) (mv A p pinv (LA.val z1)) f h.toNat
          x' s := by
      intro x' s h1 h2
      apply fwdQ_congr <;> simp only [quadF] <;> grind
    rw [hsucc]
    by_cases r0 : t.toNat ≤ y ∧ y < hi.toNat
    · by_cases y0 : y = t.toNat
      · subst y0; simp only [quadF]; grind
      · grind
    by_cases r1 : t.toNat + h.toNat ≤ y ∧ y < hi.toNat + h.toNat
    · by_cases y0 : y = t.toNat + h.toNat
      · subst y0; simp only [quadF]; grind
      · have := hQc (y - h.toNat) 1 (by omega) (by omega); grind
    by_cases r2 : t.toNat + 2 * h.toNat ≤ y ∧ y < hi.toNat + 2 * h.toNat
    · by_cases y0 : y = t.toNat + 2 * h.toNat
      · subst y0; simp only [quadF]; grind
      · have := hQc (y - 2 * h.toNat) 2 (by omega) (by omega); grind
    by_cases r3 : t.toNat + 3 * h.toNat ≤ y ∧ y < hi.toNat + 3 * h.toNat
    · by_cases y0 : y = t.toNat + 3 * h.toNat
      · subst y0; simp only [quadF]; grind
      · have := hQc (y - 3 * h.toNat) 3 (by omega) (by omega); grind
    simp only [quadF]; grind
  | case2 a hf hh t ht =>
    intro f hS hti hd
    have := not_lt_toNat ht
    exact hS.congr fun y _ => by grind

end

public theorem lvlF_lo {q : Nat} (z : Nat → Fin q) (m j : Nat) (f : Nat → Fin q) (y : Nat)
    (h1 : j * (2 * m) ≤ y) (h2 : y < j * (2 * m) + m) :
    lvlF z (2 * m) f y = f y + z j * f (y + m) := by
  obtain ⟨d1, d2⟩ := blk_divmod j (2 * m) y h1 (by omega)
  simp only [lvlF, d1, d2, show 2 * m / 2 = m by omega, show y - j * (2 * m) < m by omega, ite_true]

public theorem lvlF_hi {q : Nat} (z : Nat → Fin q) (m j : Nat) (f : Nat → Fin q) (y : Nat)
    (h1 : j * (2 * m) + m ≤ y) (h2 : y < j * (2 * m) + 2 * m) :
    lvlF z (2 * m) f y = f (y - m) - z j * f y := by
  obtain ⟨d1, d2⟩ := blk_divmod j (2 * m) y (by omega) (by omega)
  simp only [lvlF, d1, d2, show 2 * m / 2 = m by omega, show ¬ y - j * (2 * m) < m by omega,
    ite_false]

/-- Two levels on a quarter of the block `j` of length `4h`. -/
public theorem lvl2_quarter {q : Nat} (z : Nat → Fin q) (f : Nat → Fin q) (h j x : Nat) (_hh : 0 < h)
    (h1 : j * (4 * h) ≤ x) (h2 : x < j * (4 * h) + h) (s : Nat) (hs : s < 4) :
    lvlF z (2 * h) (lvlF z (2 * (2 * h)) f) (x + s * h) =
      fwdQ (z j) (z (2 * j)) (z (2 * j + 1)) f h x s := by
  have e4 : j * (2 * (2 * h)) = j * (4 * h) := by rw [show 2 * (2 * h) = 4 * h by omega]
  have e2 : 2 * j * (2 * h) = j * (4 * h) := by grind
  have e2' : (2 * j + 1) * (2 * h) = j * (4 * h) + 2 * h := by rw [Nat.add_mul, e2, Nat.one_mul]
  generalize j * (4 * h) = base at e4 e2 e2' h1 h2
  simp only [fwdQ]
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl
  · rw [Nat.zero_mul, Nat.add_zero, lvlF_lo z h (2 * j) _ x (by omega) (by omega),
      lvlF_lo z (2 * h) j f x (by omega) (by omega),
      lvlF_lo z (2 * h) j f (x + h) (by omega) (by omega)]
    simp only [ite_true]
    rw [show x + h + 2 * h = x + 3 * h by omega]
  · rw [Nat.one_mul, lvlF_hi z h (2 * j) _ (x + h) (by omega) (by omega),
      Nat.add_sub_cancel, lvlF_lo z (2 * h) j f x (by omega) (by omega),
      lvlF_lo z (2 * h) j f (x + h) (by omega) (by omega)]
    simp only [show ¬ (1 = 0) by omega, ite_true, ite_false]
    rw [show x + h + 2 * h = x + 3 * h by omega]
  · rw [lvlF_lo z h (2 * j + 1) _ (x + 2 * h) (by omega) (by omega),
      lvlF_hi z (2 * h) j f (x + 2 * h) (by omega) (by omega),
      lvlF_hi z (2 * h) j f (x + 2 * h + h) (by omega) (by omega)]
    simp only [show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ite_true, ite_false]
    rw [show x + 2 * h - 2 * h = x by omega, show x + 2 * h + h - 2 * h = x + h by omega,
      show x + 2 * h + h = x + 3 * h by omega]
  · rw [lvlF_hi z h (2 * j + 1) _ (x + 3 * h) (by omega) (by omega),
      show x + 3 * h - h = x + 2 * h by omega,
      lvlF_hi z (2 * h) j f (x + 2 * h) (by omega) (by omega),
      lvlF_hi z (2 * h) j f (x + 3 * h) (by omega) (by omega)]
    simp only [show ¬ (3 = 0) by omega, show ¬ (3 = 1) by omega, show ¬ (3 = 2) by omega,
      ite_false]
    rw [show x + 2 * h - 2 * h = x by omega, show x + 3 * h - 2 * h = x + h by omega]

section
variable {p pinv : L} (hP : NttPrime A p pinv) [NeZero (LA.val p)]
include hP

public theorem fwd4Blocks_sem (a : A) (hf : Fits a) (tw : A) (htf : Fits tw) (h : USize) (hh hhn)
    (base j : USize) (hb hj) (htw : TwB p tw) (zf : Nat → Fin (LA.val p))
    (hzt : ∀ j, j < LA.size tw → twv p pinv tw j = zf j) (hdiv : LA.size a % (4 * h.toNat) = 0)
    (hn : 2 * (LA.size a / (4 * h.toNat)) ≤ LA.size tw) :
    ∀ (f : Nat → Fin (LA.val p)), base.toNat = j.toNat * (4 * h.toNat) →
    Sem (LA.val p) (4 * LA.val p) a (fun y => if y < base.toNat then
      lvlF zf (2 * h.toNat) (lvlF zf (2 * (2 * h.toNat)) f) y else f y) →
    Sem (LA.val p) (4 * LA.val p) (fwd4Blocks p pinv a hf tw htf h hh hhn base j hb hj)
      (lvlF zf (2 * h.toNat) (lvlF zf (2 * (2 * h.toNat)) f)) := by
  fun_induction fwd4Blocks p pinv a hf tw htf h hh hhn base j hb hj with
  | case1 a hf hhn base j hb hj hc e e2 e3 e4 h1 ej ej1 h2 ih =>
    intro f hbase hS
    have hI := fwd4Inner_sem hP (R.uget tw j (by omega)) (R.uget tw (j + j) (by omega))
      (R.uget tw (j + j + 1) (by omega)) (htw.get_lt _ _) (htw.get_lt _ _) (htw.get_lt _ _) a hf h
      (base + h) (by omega) base _ hS (by omega) (by omega)
    have hj1 : (j + 1).toNat = j.toNat + 1 := htf.succ (by omega)
    refine ih (by simp only [size_fwd4Inner]; exact hdiv) (by simp only [size_fwd4Inner]; exact hn) f
      (by rw [e4, hj1, hbase, Nat.add_mul]; omega) (hI.congr fun y hy => ?_)
    rw [e] at *
    rw [twv_uget hzt j _ _ rfl, twv_uget hzt (j + j) _ (2 * j.toNat) (by rw [ej]; omega),
      twv_uget hzt (j + j + 1) _ (2 * j.toNat + 1) (by rw [ej1]; omega)]
    have hq : ∀ x s, base.toNat ≤ x → x < base.toNat + h.toNat → s < 4 →
        fwdQ (zf j.toNat) (zf (2 * j.toNat)) (zf (2 * j.toNat + 1))
          (fun y => if y < base.toNat then
            lvlF zf (2 * h.toNat) (lvlF zf (2 * (2 * h.toNat)) f) y else f y)
          h.toNat x s =
        lvlF zf (2 * h.toNat) (lvlF zf (2 * (2 * h.toNat)) f) (x + s * h.toNat) := by
      intro x s hx1 hx2 hs
      rw [lvl2_quarter _ f h.toNat j.toNat x hh (by omega) (by omega) s hs]
      apply fwdQ_congr <;> simp only [ite_eq_right_iff] <;> intro <;> omega
    by_cases r0 : base.toNat ≤ y ∧ y < base.toNat + h.toNat
    · have := hq y 0 r0.1 r0.2 (by omega); simp only [Nat.zero_mul, Nat.add_zero] at this; grind
    by_cases r1 : base.toNat + h.toNat ≤ y ∧ y < base.toNat + h.toNat + h.toNat
    · have := hq (y - h.toNat) 1 (by omega) (by omega) (by omega)
      rw [show y - h.toNat + 1 * h.toNat = y by omega] at this; grind
    by_cases r2 : base.toNat + 2 * h.toNat ≤ y ∧ y < base.toNat + h.toNat + 2 * h.toNat
    · have := hq (y - 2 * h.toNat) 2 (by omega) (by omega) (by omega)
      rw [show y - 2 * h.toNat + 2 * h.toNat = y by omega] at this; grind
    by_cases r3 : base.toNat + 3 * h.toNat ≤ y ∧ y < base.toNat + h.toNat + 3 * h.toNat
    · have := hq (y - 3 * h.toNat) 3 (by omega) (by omega) (by omega)
      rw [show y - 3 * h.toNat + 3 * h.toNat = y by omega] at this; grind
    grind
  | case2 a hf hhn base j hb hj hc =>
    intro f hbase hS
    have hbn : base.toNat = LA.size a := by
      refine Nat.le_antisymm hb (Nat.not_lt.mp fun hlt => hc ?_)
      have hm2 : 0 < 4 * h.toNat := by omega
      obtain ⟨N, hN⟩ : ∃ N, LA.size a = N * (4 * h.toNat) := ⟨LA.size a / (4 * h.toNat), by
        have := Nat.div_add_mod (LA.size a) (4 * h.toNat); rw [hdiv] at this
        rw [Nat.mul_comm]; omega⟩
      have hjN : j.toNat < N := by
        rw [hbase, hN] at hlt; exact Nat.lt_of_mul_lt_mul_right hlt
      have hNd : LA.size a / (4 * h.toNat) = N := by rw [hN, Nat.mul_div_cancel _ hm2]
      have hle : (j.toNat + 1) * (4 * h.toNat) ≤ N * (4 * h.toNat) := Nat.mul_le_mul_right _ hjN
      rw [Nat.add_mul] at hle
      have e : (base + h).toNat = base.toNat + h.toNat := hf.add (by omega)
      have e2 : (base + h + h).toNat = base.toNat + h.toNat + h.toNat := by
        rw [hf.add (by rw [e]; omega), e]
      have e3 : (base + h + h + h).toNat = base.toNat + h.toNat + h.toNat + h.toNat := by
        rw [hf.add (by rw [e2]; omega), e2]
      have e4 : (base + h + h + h + h).toNat =
          base.toNat + h.toNat + h.toNat + h.toNat + h.toNat := by
        rw [hf.add (by rw [e3]; omega), e3]
      have ej : (j + j).toNat = j.toNat + j.toNat := htf.add (by omega)
      have ej1 : (j + j + 1).toNat = j.toNat + j.toNat + 1 := by
        rw [toNat_succ_of_lt_size (by rw [ej]; unfold Fits at htf; omega), ej]
      exact ⟨USize.le_iff_toNat_le.mpr (by rw [e4, hf.usz_toNat]; omega),
        USize.lt_iff_toNat_lt.mpr (by rw [htf.usz_toNat, ej1]; omega)⟩
    exact hS.congr fun y hy => by rw [hbn]; simp only [hy, ite_true]

public theorem fwd4Last_sem (a : A) (hf : Fits a) (tw : A) (htf : Fits tw) (t j : USize) (ht hj)
    (htw : TwB p tw) (zf : Nat → Fin (LA.val p))
    (hzt : ∀ j, j < LA.size tw → twv p pinv tw j = zf j) (hdiv : LA.size a % 4 = 0)
    (hn : 2 * (LA.size a / 4) ≤ LA.size tw) :
    ∀ (f : Nat → Fin (LA.val p)), t.toNat = j.toNat * 4 →
    Sem (LA.val p) (4 * LA.val p) a (fun y => if y < t.toNat then
      lvlF zf 2 (lvlF zf 4 f) y else f y) →
    Sem (LA.val p) (4 * LA.val p) (fwd4Last p pinv a hf tw htf t j ht hj)
      (lvlF zf 2 (lvlF zf 4 f)) := by
  fun_induction fwd4Last p pinv a hf tw htf t j ht hj with
  | case1 a hf t j ht hj hc e4' ej' ej1' hb e1 e2 e3 e4 ih =>
    intro f hbase hS
    have hQ := fwdQuad_sem hP (R.uget tw j (by omega)) (R.uget tw (j + j) (by omega))
      (R.uget tw (j + j + 1) (by omega)) (htw.get_lt _ _) (htw.get_lt _ _) (htw.get_lt _ _) a _ hS
      t (t + 1) (t + 1 + 1) (t + 1 + 1 + 1) (by omega) (by omega) (by omega) (by omega) t.toNat 1
      rfl e1 (by rw [e2]) (by rw [e3]) (by omega)
    have hj1 : (j + 1).toNat = j.toNat + 1 := htf.succ (by omega)
    refine ih (by simp only [size_fwdQuad]; exact hdiv) (by simp only [size_fwdQuad]; exact hn) f
      (by rw [e4, hj1, hbase]; omega) (hQ.congr fun y hy => ?_)
    rw [twv_uget hzt j _ _ rfl, twv_uget hzt (j + j) _ (2 * j.toNat) (by rw [ej']; omega),
      twv_uget hzt (j + j + 1) _ (2 * j.toNat + 1) (by rw [ej1']; omega)]
    have hq : ∀ s, s < 4 →
        fwdQ (zf j.toNat) (zf (2 * j.toNat)) (zf (2 * j.toNat + 1))
          (fun y => if y < t.toNat then lvlF zf 2 (lvlF zf 4 f) y else f y)
          1 t.toNat s =
        lvlF zf 2 (lvlF zf 4 f) (t.toNat + s) := by
      intro s hs
      have := lvl2_quarter zf f 1 j.toNat t.toNat (by omega) (by omega) (by omega) s hs
      simp only [Nat.mul_one] at this
      rw [this]
      apply fwdQ_congr <;> simp only [ite_eq_right_iff] <;> intro <;> omega
    simp only [quadF]
    by_cases y0 : y = t.toNat
    · have := hq 0 (by omega); rw [Nat.add_zero] at this; grind
    by_cases y1 : y = t.toNat + 1
    · have := hq 1 (by omega); grind
    by_cases y2 : y = t.toNat + 2 * 1
    · have := hq 2 (by omega); grind
    by_cases y3 : y = t.toNat + 3 * 1
    · have := hq 3 (by omega); grind
    grind
  | case2 a hf t j ht hj hc =>
    intro f hbase hS
    have hbn : t.toNat = LA.size a := by
      refine Nat.le_antisymm ht (Nat.not_lt.mp fun hlt => hc ?_)
      obtain ⟨N, hN⟩ : ∃ N, LA.size a = N * 4 := ⟨LA.size a / 4, by omega⟩
      have hNd : LA.size a / 4 = N := by omega
      have e4' : (t + 4).toNat = t.toNat + 4 := by
        rw [hf.add (by rw [four_usize_toNat]; omega), four_usize_toNat]
      have ej : (j + j).toNat = j.toNat + j.toNat := htf.add (by omega)
      have ej1 : (j + j + 1).toNat = j.toNat + j.toNat + 1 := by
        rw [toNat_succ_of_lt_size (by rw [ej]; unfold Fits at htf; omega), ej]
      exact ⟨USize.le_iff_toNat_le.mpr (by rw [e4', hf.usz_toNat]; omega),
        USize.lt_iff_toNat_lt.mpr (by rw [htf.usz_toNat, ej1]; omega)⟩
    exact hS.congr fun y hy => by rw [hbn]; simp only [hy, ite_true]

end

public theorem two_pow_half_eq (e : Nat) (k : Nat) (h : 2 ^ e / 2 = k) :
    (e = 0 ∧ k = 0) ∨ (0 < e ∧ 2 ^ e = 2 * k) := by
  cases e with
  | zero => left; simp at h; omega
  | succ e => right; rw [Nat.pow_succ] at h ⊢; omega

section
variable {p pinv : L} (hP : NttPrime A p pinv) [NeZero (LA.val p)]
include hP

public theorem fwdLevels_sem (a : A) (hf : Fits a) (tw : A) (htf : Fits tw) (m : USize)
    (htw : TwB p tw) (zf : Nat → Fin (LA.val p))
    (hzt : ∀ j, j < LA.size tw → twv p pinv tw j = zf j) (htn : LA.size a / 2 ≤ LA.size tw) :
    ∀ (e : Nat) (f : Nat → Fin (LA.val p)), m.toNat = 2 ^ e / 2 → LA.size a % 2 ^ e = 0 →
    Sem (LA.val p) (4 * LA.val p) a f →
    Sem (LA.val p) (4 * LA.val p) (fwdLevels p pinv a hf tw htf m) (fwdF zf e f) := by
  fun_induction fwdLevels p pinv a hf tw htf m with
  | case1 a hf hmn =>
    intro e f hm hdiv hS
    rw [two_usize_toNat] at hm
    rcases two_pow_half_eq e _ hm.symm with ⟨_, h⟩ | ⟨_, h⟩
    · omega
    have he : e = 2 := by
      rcases e with _ | _ | _ | e
      · simp at h
      · simp at h
      · rfl
      · rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ] at h; have := Nat.two_pow_pos e
        omega
    subst he
    have := fwd4Last_sem hP a hf tw htf 0 0 (by simp) (by simp) htw zf hzt (by simpa using hdiv)
      (by omega) f (by simp) (hS.congr fun y _ => by simp)
    simpa [fwdF] using this
  | case2 a hf hmn h2 =>
    intro e f hm hdiv hS
    have h1' : (1 : USize).toNat = 1 := by simp
    rw [h1'] at hm
    rcases two_pow_half_eq e _ hm.symm with ⟨_, h⟩ | ⟨he, h⟩
    · omega
    have he : e = 1 := by
      rcases e with _ | _ | e
      · simp at he
      · rfl
      · rw [Nat.pow_succ, Nat.pow_succ] at h; have := Nat.two_pow_pos e; omega
    subst he
    have := fwdBlocks_sem hP a hf tw htf 1 (by simp) hmn 0 0 (by simp) (by simp) htw zf hzt
      (by rw [h1']; simpa using hdiv) (by rw [h1']; omega) f (by simp)
      (hS.congr fun y _ => by simp)
    simp only [h1'] at this
    simpa [fwdF] using this
  | case3 a hf m hmn h2 h1 hm2 e1 e2 ih =>
    intro e f hm hdiv hS
    rcases two_pow_half_eq e _ hm.symm with ⟨_, h⟩ | ⟨he, h⟩
    · omega
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by
      rcases e with _ | _ | e
      · simp at he
      · simp at h; omega
      · omega⟩
    have hh : (m >>> 1).toNat = 2 ^ e' := by
      rw [e1]; rw [Nat.pow_succ, Nat.pow_succ] at h; omega
    have hB : 2 ^ (e' + 2) = 4 * (m >>> 1).toNat := by rw [hh, Nat.pow_succ, Nat.pow_succ]; omega
    have hb := fwd4Blocks_sem hP a hf tw htf (m >>> 1) (by omega) (by omega) 0 0 (by simp) (by simp)
      htw zf hzt (by rw [← hB]; exact hdiv) (by
        have : LA.size a / (4 * (m >>> 1).toNat) ≤ LA.size a / 4 :=
          Nat.div_le_div_left (by omega) (by omega)
        omega) f (by simp) (hS.congr fun y _ => by simp)
    have := ih (by simp only [size_fwd4Blocks]; exact htn) e' _ (by
        rw [e2]; rw [Nat.pow_succ, Nat.pow_succ] at h; omega)
      (by
        simp only [size_fwd4Blocks]
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega))
          (Nat.dvd_of_mod_eq_zero hdiv))) hb
    have e3 : 2 * (m >>> 1).toNat = 2 ^ (e' + 1) := by rw [hh, Nat.pow_succ]; omega
    have e4 : 2 * (2 * (m >>> 1).toNat) = 2 ^ (e' + 2) := by rw [hB]; omega
    rw [e4, e3] at this
    simpa [fwdF] using this
  | case4 a hf m hmn h2 h1 hm2 =>
    intro e f hm hdiv hS
    have h1' : m.toNat ≠ 1 := fun e => h1 (USize.toNat_inj.mp (by simpa using e))
    have h2' : m.toNat ≠ 2 := fun e => h2 (USize.toNat_inj.mp (by simpa using e))
    rcases two_pow_half_eq e _ hm.symm with ⟨rfl, _⟩ | ⟨_, h⟩
    · simpa [fwdF] using hS
    · omega
  | case5 a hf m hmn =>
    intro e f hm hdiv hS
    have hn0 : LA.size a = 0 := by
      rcases Nat.eq_zero_or_pos (LA.size a) with h | h
      · exact h
      · have := Nat.le_of_dvd h (Nat.dvd_of_mod_eq_zero hdiv)
        have : 2 ^ e / 2 ≤ 2 ^ e := Nat.div_le_self _ _
        omega
    intro y hy; omega

public theorem fwdTop_sem (a : A) (hf : Fits a) (tw : A) (htf : Fits tw) (m : USize) (one : Bool)
    (htw : TwB p tw) (zf : Nat → Fin (LA.val p))
    (hzt : ∀ j, j < LA.size tw → twv p pinv tw j = zf j) (htn : LA.size a / 2 ≤ LA.size tw) :
    ∀ (e : Nat) (f : Nat → Fin (LA.val p)), m.toNat = 2 ^ e / 2 → LA.size a % 2 ^ e = 0 →
    Sem (LA.val p) (4 * LA.val p) a f →
    Sem (LA.val p) (4 * LA.val p) (fwdTop p pinv a hf tw htf m one) (fwdF zf e f) := by
  intro e f hm hdiv hS
  unfold fwdTop
  split
  · next h =>
    rcases two_pow_half_eq e _ hm.symm with ⟨_, h0⟩ | ⟨he, h2⟩
    · omega
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have hb := fwdBlocks_sem hP a hf tw htf m h.2.1 h.2.2 0 0 (by simp) (by simp) htw zf hzt
      (by rw [← h2]; exact hdiv) (by
        have : LA.size a / (2 * m.toNat) ≤ LA.size a / 2 := Nat.div_le_div_left (by omega) (by omega)
        omega) f (by simp) (hS.congr fun y _ => by simp)
    have hsh : (m >>> 1).toNat = m.toNat / 2 := usize_shr_toNat m 1 (by decide)
    have := fwdLevels_sem hP _ (fits_fwdBlocks ..) tw htf (m >>> 1) htw zf hzt
      (by simp only [size_fwdBlocks]; exact htn) e' _
      (by rw [hsh, hm, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)])
      (by
        simp only [size_fwdBlocks]
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega))
          (Nat.dvd_of_mod_eq_zero hdiv))) hb
    rw [← h2] at this
    simpa [fwdF] using this
  · exact fwdLevels_sem hP a hf tw htf m htw zf hzt htn e f hm hdiv hS

end

end Ntt

end MPN
