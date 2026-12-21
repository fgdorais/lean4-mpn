/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais, Kim Morrison
-/
module

public import MPN.Ntt.Horner

/-!
# The truncated transform of length `3 2^(k-2)`

From the proofs of Kim Morrison's draft of big numbers for Lean core.
-/

set_option linter.unusedSectionVars false

namespace MPN

namespace Ntt

section
variable {q : Nat} [NeZero q]

/--
The residues modulo `x^Q - 1`, `x^Q + 1` and `x^Q - ι` of the coefficients `A` below `3Q`, from the
coefficients `t < i` of each block.
-/
@[expose] public def s3F (A : Nat → Fin q) (ι : Fin q) (Q i y : Nat) : Fin q :=
  if y < Q then (if y < i then A y + A (y + 2 * Q) + A (y + Q) else 0)
  else if y < 2 * Q then (if y - Q < i then A (y - Q) + A (y - Q + 2 * Q) - A (y - Q + Q) else 0)
  else (if y - 2 * Q < i then A (y - 2 * Q) - A (y - 2 * Q + 2 * Q) + A (y - 2 * Q + Q) * ι else 0)

public theorem s3F_eq (z : Nat → Fin q) (hz0 : z 0 = 1) (A : Nat → Fin q) (Q : Nat) (_hQ : 0 < Q)
    (hA : ∀ u, 3 * Q ≤ u → A u = 0) (y : Nat) (hy : y < 3 * Q) :
    s3F A (z 1) Q Q y = lvlF z (2 * Q) (lvlF z (4 * Q) A) y := by
  simp only [s3F, lvlF, show 2 * Q / 2 = Q by omega, show 4 * Q / 2 = 2 * Q by omega]
  by_cases h1 : y < Q
  · simp only [h1, ite_true, Nat.mod_eq_of_lt (show y < 2 * Q by omega),
      Nat.mod_eq_of_lt (show y < 4 * Q by omega), Nat.mod_eq_of_lt (show y + Q < 4 * Q by omega),
      show y < 2 * Q by omega, show y + Q < 2 * Q by omega, Nat.div_eq_of_lt (show y < 2 * Q by omega),
      Nat.div_eq_of_lt (show y < 4 * Q by omega), Nat.div_eq_of_lt (show y + Q < 4 * Q by omega), hz0]
    rw [hA (y + Q + 2 * Q) (by omega)]
    grind
  by_cases h2 : y < 2 * Q
  · simp only [h1, h2, ite_true, ite_false, Nat.mod_eq_of_lt (show y < 2 * Q by omega),
      Nat.mod_eq_of_lt (show y < 4 * Q by omega), Nat.mod_eq_of_lt (show y - Q < 4 * Q by omega),
      show y - Q < 2 * Q by omega, show y - Q < Q by omega,
      Nat.div_eq_of_lt (show y < 2 * Q by omega), Nat.div_eq_of_lt (show y < 4 * Q by omega),
      Nat.div_eq_of_lt (show y - Q < 4 * Q by omega), hz0]
    rw [hA (y + 2 * Q) (by omega), show y - Q + Q = y by omega]
    grind
  · obtain ⟨d1, d2⟩ := blk_divmod 1 (2 * Q) y (by omega) (by omega)
    simp only [h1, h2, ite_false, d1, d2, show y - 1 * (2 * Q) < Q by omega, ite_true,
      show y - 2 * Q < Q by omega, Nat.mod_eq_of_lt (show y < 4 * Q by omega),
      Nat.mod_eq_of_lt (show y + Q < 4 * Q by omega), Nat.div_eq_of_lt (show y < 4 * Q by omega),
      Nat.div_eq_of_lt (show y + Q < 4 * Q by omega), show ¬ y + Q < 2 * Q by omega, hz0]
    rw [show y - 2 * Q + 2 * Q = y by omega, show y + Q - 2 * Q = y - 2 * Q + Q by omega,
      hA (y + Q) (by omega)]
    grind

/-- The coefficients of a polynomial of degree below `3Q` from `R`, a multiple of `s3F`. -/
@[expose] public def crt0 (R : Nat → Fin q) (ι : Fin q) (Q t : Nat) : Fin q :=
  (R t + R (Q + t)) + (R (2 * Q + t) + R (2 * Q + t)) - (R t - R (Q + t)) * ι

@[expose] public def crt1 (R : Nat → Fin q) (Q t : Nat) : Fin q :=
  (R t - R (Q + t)) + (R t - R (Q + t))

@[expose] public def crt2 (R : Nat → Fin q) (ι : Fin q) (Q t : Nat) : Fin q :=
  ((R t + R (Q + t)) - (R (2 * Q + t) + R (2 * Q + t))) + (R t - R (Q + t)) * ι

/-- The state of the recombination after the coefficients `t < i` of each block. -/
@[expose] public def crtF (R : Nat → Fin q) (ι : Fin q) (Q i y : Nat) : Fin q :=
  if y < Q then (if y < i then crt0 R ι Q y else R y)
  else if y < 2 * Q then (if y - Q < i then crt1 R Q (y - Q) else R y)
  else (if y - 2 * Q < i then crt2 R ι Q (y - 2 * Q) else R y)

public theorem crtF_s3F (A : Nat → Fin q) (ι E : Fin q) (Q : Nat) (R : Nat → Fin q)
    (hR : ∀ y, y < 3 * Q → R y = E * s3F A ι Q Q y) (y : Nat) (hy : y < 3 * Q) :
    crtF R ι Q Q y = E * 2 * 2 * A y := by
  simp only [crtF]
  by_cases h1 : y < Q
  · simp only [h1, ite_true, crt0]
    rw [hR y (by omega), hR (Q + y) (by omega), hR (2 * Q + y) (by omega)]
    simp only [s3F, h1, ite_true, show ¬ Q + y < Q by omega, show Q + y < 2 * Q by omega,
      show ¬ 2 * Q + y < Q by omega, show ¬ 2 * Q + y < 2 * Q by omega, ite_false,
      show Q + y - Q = y by omega, show 2 * Q + y - 2 * Q = y by omega]
    grind
  by_cases h2 : y < 2 * Q
  · simp only [h1, h2, ite_true, ite_false, crt1, show y - Q < Q by omega]
    rw [hR (y - Q) (by omega), hR (Q + (y - Q)) (by omega)]
    simp only [s3F, show y - Q < Q by omega, ite_true, show ¬ Q + (y - Q) < Q by omega,
      show Q + (y - Q) < 2 * Q by omega, show Q + (y - Q) - Q = y - Q by omega, ite_false,
      show y - Q + Q = y by omega]
    grind
  · simp only [h1, h2, ite_false, crt2, show y - 2 * Q < Q by omega, ite_true]
    rw [hR (y - 2 * Q) (by omega), hR (Q + (y - 2 * Q)) (by omega),
      hR (2 * Q + (y - 2 * Q)) (by omega)]
    simp only [s3F, show y - 2 * Q < Q by omega, ite_true, show ¬ Q + (y - 2 * Q) < Q by omega,
      show Q + (y - 2 * Q) < 2 * Q by omega, show Q + (y - 2 * Q) - Q = y - 2 * Q by omega, ite_false,
      show ¬ 2 * Q + (y - 2 * Q) < Q by omega, show ¬ 2 * Q + (y - 2 * Q) < 2 * Q by omega,
      show 2 * Q + (y - 2 * Q) - 2 * Q = y - 2 * Q by omega, show y - 2 * Q + 2 * Q = y by omega]
    grind

end

public theorem pconv_zero_high {α : Type} [Lean.Grind.CommSemiring α] (A B : Nat → α) (n : Nat)
    (hA : ∀ t, n ≤ t → A t = 0) : ∀ m t, n + m ≤ t + 1 → pconv A B m t = 0 := by
  intro m
  induction m with
  | zero => intro t _; rfl
  | succ m ih =>
    intro t ht
    simp only [pconv, ih t (by omega)]
    rw [ite_eq_left (by omega), hA (t - m) (by omega)]
    grind

variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L] [N : NttOps A L]

section
variable {p pinv : L} (hP : NttPrime A p pinv) [NeZero (LA.val p)]
include hP

public theorem NttPrime.rsub (o c : L) (ho : LA.val o < 2 * LA.val p)
    (hc : LA.val c < 2 * LA.val p) :
    LA.val (R.add (R.sub o c) (R.add p p)) < 4 * LA.val p ∧
      fp (LA.val p) (LA.val (R.add (R.sub o c) (R.add p p))) =
        fp (LA.val p) (LA.val o) - fp (LA.val p) (LA.val c) := by
  have hlt := hP.lt
  have := LA.val_lt o; have := LA.val_lt c
  have e : LA.val (R.add (R.sub o c) (R.add p p)) = LA.val o + 2 * LA.val p - LA.val c := by
    have hs : LA.val (R.sub o c) = if LA.val c ≤ LA.val o then LA.val o - LA.val c
        else LA.val o + 2 ^ LA.w - LA.val c := by
      rw [R.val_sub]; split
      · rw [show LA.val o + (2 ^ LA.w - LA.val c) = LA.val o - LA.val c + 2 ^ LA.w by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [R.val_add, hs, hP.p2_val]; split
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show LA.val o + 2 ^ LA.w - LA.val c + 2 * LA.val p =
        LA.val o + 2 * LA.val p - LA.val c + 2 ^ LA.w by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, ?_⟩
  rw [e, fp_sub _ _ (by omega), show 2 * LA.val p = LA.val p + LA.val p by omega, ← Nat.add_assoc,
    fp_add, fp_add, fp_self]; grind

public theorem NttPrime.rsub2 (o c : L) (ho : LA.val o < 2 * LA.val p)
    (hc : LA.val c < 2 * LA.val p) :
    LA.val (red (A := A) (R.add p p) (R.add (R.sub o c) (R.add p p))) < 2 * LA.val p ∧
      fp (LA.val p) (LA.val (red (A := A) (R.add p p) (R.add (R.sub o c) (R.add p p)))) =
        fp (LA.val p) (LA.val o) - fp (LA.val p) (LA.val c) := by
  have h := hP.rsub o c ho hc
  exact ⟨hP.red2_lt _ h.1, by rw [← h.2]; exact hP.fp_red2' _⟩

variable (A) in
/-- The coefficient `u` of `b` bits of `X`, as a residue `c 2^-w`. -/
@[expose] public def cfA (p pinv : L) [NeZero (LA.val p)] (X b : Nat) (u : Nat) : Fin (LA.val p) :=
  mv A p pinv (X / 2 ^ (b * u) % 2 ^ b)

public theorem split3Loop_spec (iw : L) (hiw : LA.val iw < LA.val p) (x : A) (xo nx : USize)
    (hx hxf) (bits bw Q qb : USize)
    (hb0 : 0 < bits.toNat) (hb : bits.toNat ≤ LA.w + N.lgMin) (hpm : 2 ^ N.lgMin ≤ LA.val p)
    (hbw : bw.toNat = bits.toNat)
    (hqb : qb.toNat = Q.toNat * bw.toNat) (hsz : 3 * Q.toNat * bw.toNat < USize.size)
    (out : A) (hof hout) (t pos : USize) :
    LA.size out = 3 * Q.toNat → pos.toNat = bw.toNat * t.toNat → t.toNat ≤ Q.toNat →
    Sem (LA.val p) (4 * LA.val p) out
      (s3F (cfA A p pinv (LimbArray.valAt x xo.toNat nx.toNat) bits.toNat) (mv A p pinv (LA.val iw))
        Q.toNat t.toNat) →
    Sem (LA.val p) (4 * LA.val p) (split3Loop p pinv iw x xo nx hx hxf bits bw Q qb out hof hout t pos)
      (s3F (cfA A p pinv (LimbArray.valAt x xo.toNat nx.toNat) bits.toNat) (mv A p pinv (LA.val iw))
        Q.toNat Q.toNat) := by
  fun_induction split3Loop p pinv iw x xo nx hx hxf bits bw Q qb out hof hout t pos with
  | case1 out hof hout t pos h ht e1 e0 e2 p2 c0 c1 c2 e f m ih =>
    intro hn hpos hi hS
    have hlt := hP.lt
    have hbt : bw.toNat * t.toNat ≤ Q.toNat * bw.toNat := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    have hQb : 3 * Q.toNat * bw.toNat = 3 * (Q.toNat * bw.toNat) := Nat.mul_assoc ..
    have hcm : bw.toNat * Q.toNat = Q.toNat * bw.toNat := Nat.mul_comm ..
    have hcm2 : bits.toNat * (2 * Q.toNat) = 2 * (Q.toNat * bw.toNat) := by
      rw [← hbw, Nat.mul_comm, Nat.mul_assoc]
    have hq1 : (pos + qb).toNat = bits.toNat * (t.toNat + Q.toNat) := by
      rw [toNat_add_of_lt_size (by omega), hpos, hqb, hbw, Nat.mul_add, Nat.mul_comm Q.toNat]
    have hq2 : (pos + qb + qb).toNat = bits.toNat * (t.toNat + 2 * Q.toNat) := by
      rw [toNat_add_of_lt_size (by rw [hq1, hqb, ← hbw]; rw [Nat.mul_add]; omega), hq1, hqb, hbw,
        Nat.mul_add, Nat.mul_add]
      rw [← hbw] at hcm2 ⊢; omega
    have hc0 := coeffAt_spec hP x xo nx hx hxf bits pos hb0 hb hpm
    have hc1 := coeffAt_spec hP x xo nx hx hxf bits (pos + qb) hb0 hb hpm
    have hc2 := coeffAt_spec hP x xo nx hx hxf bits (pos + qb + qb) hb0 hb hpm
    rw [hpos, hbw] at hc0
    rw [hq1] at hc1
    rw [hq2] at hc2
    generalize hA : cfA A p pinv (LimbArray.valAt x xo.toNat nx.toNat) bits.toNat = F at hS ih ⊢
    have hA0 : fp (LA.val p) (LA.val c0) = F t.toNat := by rw [← hA]; exact hc0.2
    have hA1 : fp (LA.val p) (LA.val c1) = F (t.toNat + Q.toNat) := by rw [← hA]; exact hc1.2
    have hA2 : fp (LA.val p) (LA.val c2) = F (t.toNat + 2 * Q.toNat) := by rw [← hA]; exact hc2.2
    have ee := hP.ibLo c0 c2 hc0.1 hc2.1
    have ff := hP.rsub2 c0 c2 hc0.1 hc2.1
    have hmb := hP.mont_lt_2p c1 iw hc1.1 (by omega)
    have mm : LA.val m < 2 * LA.val p ∧
        fp (LA.val p) (LA.val m) = fp (LA.val p) (LA.val c1) * mv A p pinv (LA.val iw) :=
      ⟨hP.mont_lt _ _ hmb, hP.mv_mont _ _ hmb⟩
    have v0 := hP.addpp _ c1 ee.1 hc1.1
    have v1 := hP.rsub _ c1 ee.1 hc1.1
    have v2 := hP.addpp _ m ff.1 mm.1
    have hS3 := ((hS.set t (by omega) _ _ v0.1 rfl).set (Q + t) (by rw [R.size_uset]; omega) _ _
      v1.1 rfl).set (Q + Q + t) (by rw [R.size_uset, R.size_uset]; omega) _ _ v2.1 rfl
    have hi1 : (t + 1).toNat = t.toNat + 1 := toNat_succ_of_lt h
    refine ih (by rw [R.size_uset, R.size_uset, R.size_uset]; exact hn) ?_ (by rw [hi1]; omega)
      (hS3.congr fun y hy => ?_)
    · have hbt2 : bw.toNat * (t.toNat + 1) ≤ Q.toNat * bw.toNat := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_succ] at hbt2
      rw [toNat_add_of_lt_size (by omega), hpos, hi1, Nat.mul_succ]
    · rw [R.size_uset, R.size_uset, R.size_uset] at hy
      rw [v0.2, v1.2, v2.2, ee.2, ff.2, mm.2, hA0, hA1, hA2, e1, e2, hi1]
      simp only [upd]
      by_cases y2 : y = Q.toNat + Q.toNat + t.toNat
      · subst y2
        simp only [ite_true, s3F, show ¬ Q.toNat + Q.toNat + t.toNat < Q.toNat by omega,
          show ¬ Q.toNat + Q.toNat + t.toNat < 2 * Q.toNat by omega, ite_false,
          show Q.toNat + Q.toNat + t.toNat - 2 * Q.toNat = t.toNat by omega,
          show t.toNat < t.toNat + 1 by omega]
      by_cases y1 : y = Q.toNat + t.toNat
      · subst y1
        simp only [ite_true, y2, ite_false, s3F, show ¬ Q.toNat + t.toNat < Q.toNat by omega,
          show Q.toNat + t.toNat < 2 * Q.toNat by omega,
          show Q.toNat + t.toNat - Q.toNat = t.toNat by omega, show t.toNat < t.toNat + 1 by omega]
      by_cases y0 : y = t.toNat
      · subst y0
        simp only [ite_true, y2, y1, ite_false, s3F, ht, show t.toNat < t.toNat + 1 by omega]
      simp only [y0, y1, y2, ite_false, s3F]
      by_cases b1 : y < Q.toNat
      · simp only [b1, ite_true, show (y < t.toNat) = (y < t.toNat + 1) from propext (by omega)]
      by_cases b2 : y < 2 * Q.toNat
      · simp only [b1, b2, ite_true, ite_false,
          show (y - Q.toNat < t.toNat) = (y - Q.toNat < t.toNat + 1) from propext (by omega)]
      · simp only [b1, b2, ite_false,
          show (y - 2 * Q.toNat < t.toNat) = (y - 2 * Q.toNat < t.toNat + 1) from propext (by omega)]
  | case2 out hof hout t pos h =>
    intro hn hpos hi hS
    have : t.toNat = Q.toNat := by
      have := not_lt_toNat h; omega
    rw [this] at hS; exact hS

public theorem crt3Loop_spec (iw : L) (hiw : LA.val iw < LA.val p) (Rf : Nat → Fin (LA.val p))
    (a : A) (hf) (Q : USize) (ha) (t : USize) :
    LA.size a = 3 * Q.toNat → t.toNat ≤ Q.toNat →
    Sem (LA.val p) (2 * LA.val p) a (crtF Rf (mv A p pinv (LA.val iw)) Q.toNat t.toNat) →
    Sem (LA.val p) (2 * LA.val p) (crt3Loop p pinv iw a hf Q ha t)
      (crtF Rf (mv A p pinv (LA.val iw)) Q.toNat Q.toNat) := by
  fun_induction crt3Loop p pinv iw a hf Q ha t with
  | case1 a hf ha t h ht e1 e0 e2 p2 r0 r1 r2 s d id w u v ih =>
    intro hn hi hS
    have hlt := hP.lt
    have g0 : LA.val r0 < 2 * LA.val p ∧ fp (LA.val p) (LA.val r0) = Rf t.toNat := by
      refine ⟨hS.val_lt _ _, ?_⟩
      rw [hS.fp_get]; simp only [crtF, ht, ite_true, Nat.lt_irrefl, ite_false]
    have g1 : LA.val r1 < 2 * LA.val p ∧ fp (LA.val p) (LA.val r1) = Rf (Q.toNat + t.toNat) := by
      refine ⟨hS.val_lt _ _, ?_⟩
      rw [hS.fp_get, e1]
      simp only [crtF, show ¬ Q.toNat + t.toNat < Q.toNat by omega,
        show Q.toNat + t.toNat < 2 * Q.toNat by omega,
        show Q.toNat + t.toNat - Q.toNat = t.toNat by omega, Nat.lt_irrefl, ite_true, ite_false]
    have g2 : LA.val r2 < 2 * LA.val p ∧ fp (LA.val p) (LA.val r2) = Rf (2 * Q.toNat + t.toNat) := by
      refine ⟨hS.val_lt _ _, ?_⟩
      rw [hS.fp_get, e2, show Q.toNat + Q.toNat + t.toNat = 2 * Q.toNat + t.toNat by omega]
      simp only [crtF, show ¬ 2 * Q.toNat + t.toNat < Q.toNat by omega,
        show ¬ 2 * Q.toNat + t.toNat < 2 * Q.toNat by omega,
        show 2 * Q.toNat + t.toNat - 2 * Q.toNat = t.toNat by omega, Nat.lt_irrefl, ite_false]
    have hs := hP.ibLo r0 r1 g0.1 g1.1
    have hd := hP.rsub2 r0 r1 g0.1 g1.1
    have hmb := hP.mont_lt_2p d iw hd.1 (by omega)
    have hid : LA.val id < 2 * LA.val p ∧
        fp (LA.val p) (LA.val id) = fp (LA.val p) (LA.val d) * mv A p pinv (LA.val iw) :=
      ⟨hP.mont_lt _ _ hmb, hP.mv_mont _ _ hmb⟩
    have hw := hP.ibLo r2 r2 g2.1 g2.1
    have hu := hP.ibLo s w hs.1 hw.1
    have hv := hP.rsub2 s w hs.1 hw.1
    have o0 := hP.rsub2 u id hu.1 hid.1
    have o1 := hP.ibLo d d hd.1 hd.1
    have o2 := hP.ibLo v id hv.1 hid.1
    have hS3 := ((hS.set t (by omega) _ _ o0.1 rfl).set (Q + t) (by rw [R.size_uset]; omega) _ _
      o1.1 rfl).set (Q + Q + t) (by rw [R.size_uset, R.size_uset]; omega) _ _ o2.1 rfl
    have hi1 : (t + 1).toNat = t.toNat + 1 := toNat_succ_of_lt h
    refine ih (by rw [R.size_uset, R.size_uset, R.size_uset]; exact hn) (by rw [hi1]; omega)
      (hS3.congr fun y hy => ?_)
    rw [R.size_uset, R.size_uset, R.size_uset] at hy
    rw [o0.2, o1.2, o2.2, hu.2, hv.2, hid.2, hd.2, hs.2, hw.2, g0.2, g1.2, g2.2, e1, e2, hi1]
    simp only [upd]
    by_cases y2 : y = Q.toNat + Q.toNat + t.toNat
    · subst y2
      simp only [ite_true, crtF, crt2, show ¬ Q.toNat + Q.toNat + t.toNat < Q.toNat by omega,
        show ¬ Q.toNat + Q.toNat + t.toNat < 2 * Q.toNat by omega, ite_false,
        show Q.toNat + Q.toNat + t.toNat - 2 * Q.toNat = t.toNat by omega,
        show t.toNat < t.toNat + 1 by omega]
    by_cases y1 : y = Q.toNat + t.toNat
    · subst y1
      simp only [ite_true, y2, ite_false, crtF, crt1, show ¬ Q.toNat + t.toNat < Q.toNat by omega,
        show Q.toNat + t.toNat < 2 * Q.toNat by omega,
        show Q.toNat + t.toNat - Q.toNat = t.toNat by omega, show t.toNat < t.toNat + 1 by omega]
    by_cases y0 : y = t.toNat
    · subst y0
      simp only [ite_true, y2, y1, ite_false, crtF, crt0, ht, show t.toNat < t.toNat + 1 by omega]
    simp only [y0, y1, y2, ite_false, crtF]
    by_cases b1 : y < Q.toNat
    · simp only [b1, ite_true, show (y < t.toNat) = (y < t.toNat + 1) from propext (by omega)]
    by_cases b2 : y < 2 * Q.toNat
    · simp only [b1, b2, ite_true, ite_false,
        show (y - Q.toNat < t.toNat) = (y - Q.toNat < t.toNat + 1) from propext (by omega)]
    · simp only [b1, b2, ite_false,
        show (y - 2 * Q.toNat < t.toNat) = (y - 2 * Q.toNat < t.toNat + 1) from propext (by omega)]
  | case2 a hf ha t h =>
    intro hn hi hS
    have : t.toNat = Q.toNat := by
      have := not_lt_toNat h; omega
    rw [this] at hS; exact hS

end

public theorem fwdF_two {q : Nat} [NeZero q] (z : Nat → Fin q) (e j : Nat) (he : e = j + 2)
    (f : Nat → Fin q) :
    fwdF z e f = fwdF z j (lvlF z (2 ^ (j + 1)) (lvlF z (2 ^ (j + 2)) f)) := by
  subst he; rfl

public theorem cfA_eq {p pinv : L} [NeZero (LA.val p)] (X b c : Nat) (hX : X < 2 ^ (b * c)) :
    cfA A p pinv X b = cfv A p pinv X b c := by
  funext u
  simp only [cfA, cfv]
  split
  · rfl
  · rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (by omega)))), Nat.zero_mod]
    simp only [mv, fp_zero]; grind

/-- The forward transform of the coefficients evaluates them at the leaves. -/
public theorem fwd_ev {q : Nat} [NeZero q] (z : Nat → Fin q) (k : Nat) (hk : 1 ≤ k)
    (hz : TwOK z (2 ^ (k - 1))) (A : Nat → Fin q) (cnt : Nat) (hA : ∀ u, cnt ≤ u → A u = 0)
    (hc : cnt ≤ 2 ^ k) (l : Nat) (hl : l < 2 ^ k) :
    fwdF z k A l = pev A (kap z l) cnt := by
  have hk2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [show k = k - 1 + 1 by omega, Nat.pow_succ]; simp only [Nat.add_sub_cancel]; omega
  have hT := evInv_top z (2 * 2 ^ (k - 1)) A
  rw [← hk2] at hT
  have := fwdF_ev z (2 ^ (k - 1)) hz A k A (by rw [← hk2]; exact hT) l (by omega)
  rw [this, ev_eq_pev, ← hk2, show 2 ^ k = cnt + (2 ^ k - cnt) by omega, pev_zero_tail A _ cnt _ hA]

/--
Recombining the inverse transforms of the three residues gives `2^k` times the scaled linear
convolution.
-/
public theorem crtF_invF_pconv {q : Nat} [NeZero q] (z zi : Nat → Fin q) (hzi : ∀ j, z j * zi j = 1)
    (k : Nat) (hk4 : 4 ≤ k) (hz : TwOK z (2 ^ (k - 1))) (A B : Nat → Fin q) (cx cy : Nat)
    (hA : ∀ u, cx ≤ u → A u = 0) (hc : cx + cy ≤ 3 * 2 ^ (k - 2) + 1) (c d : Fin q) (t : Nat)
    (ht : t < 3 * 2 ^ (k - 2)) :
    crtF (invF zi (k - 2) (fun j => pev A (kap z j) cx * pev B (kap z j) cy * c * d)) (z 1)
      (2 ^ (k - 2)) (2 ^ (k - 2)) t = 2 ^ k * (pconv A B cy t * (c * d)) := by
  have hk2 : 3 * 2 ^ (k - 2) ≤ 2 ^ k := by
    rw [show 2 ^ k = 2 ^ (k - 2) * 2 * 2 by rw [← Nat.pow_succ, ← Nat.pow_succ]; congr 1; omega]
    omega
  have hF : ∀ u, 3 * 2 ^ (k - 2) ≤ u → pconv A B cy u * (c * d) = 0 := by
    intro u hu
    rw [pconv_zero_high _ _ cx hA cy u (by omega)]; grind
  have hR : ∀ w, w < 3 * 2 ^ (k - 2) →
      invF zi (k - 2) (fun j => pev A (kap z j) cx * pev B (kap z j) cy * c * d) w =
        2 ^ (k - 2) * s3F (fun t => pconv A B cy t * (c * d)) (z 1) (2 ^ (k - 2)) (2 ^ (k - 2)) w := by
    intro w hw
    rw [invF_congr_lt zi (3 * 2 ^ (k - 2)) (k - 2) (by simp) _ _
        (fun l hl => (fwdF_pconv_mul z k (by omega) hz A B cx cy hA (by omega) c d l
          (by omega)).symm) w hw,
      fwdF_two z k (k - 2) (by omega), invF_fwdF z zi hzi (k - 2) _ w,
      show 2 ^ (k - 2 + 1) = 2 * 2 ^ (k - 2) by rw [Nat.pow_succ]; omega,
      show 2 ^ (k - 2 + 2) = 4 * 2 ^ (k - 2) by rw [Nat.pow_succ, Nat.pow_succ]; omega,
      s3F_eq z hz.1 _ _ (Nat.two_pow_pos _) hF w hw]
  rw [crtF_s3F _ _ _ _ _ hR t ht]
  have h2k : (2 : Fin q) ^ (k - 2) * 2 * 2 = 2 ^ k := by
    rw [← fpow_succ, ← fpow_succ]; congr 1; omega
  rw [h2k]

section
variable {p pinv : L} (hP : NttPrime A p pinv) [NeZero (LA.val p)]
include hP

/-- The split into the three residues followed by the forward transforms of length `2^(k-2)`. -/
public theorem split3Fwd_sem (hpm : 2 ^ N.lgMin ≤ LA.val p) (k : Nat) (hk4 : 4 ≤ k) (Q : USize)
    (eQ : Q.toNat = 2 ^ (k - 2)) (tw : A) (htf : Fits tw) (htwB : TwB p tw)
    (htwn : LA.size tw = 2 ^ (k - 1))
    (zT : Nat → Fin (LA.val p)) (hzt : ∀ j, j < LA.size tw → twv p pinv tw j = zT j)
    (hz0 : zT 0 = 1)
    (iw : L) (hiw : LA.val iw < LA.val p) (hiwz : mv A p pinv (LA.val iw) = zT 1)
    (bits bw : USize) (hb0 : 0 < bits.toNat) (hb : bits.toNat ≤ LA.w + N.lgMin)
    (hbw : bw.toNat = bits.toNat) (hsz : 3 * Q.toNat * bw.toNat < USize.size)
    (hqb : (Q * bw).toNat = Q.toNat * bw.toNat) (hzf hzn)
    (hn : LA.size (R.zeros (A := A) (Q + Q + Q).toNat) = 3 * Q.toNat)
    (z : A) (zo nz : USize) (hzz hzf') (c : Nat) (hc : c ≤ 3 * 2 ^ (k - 2))
    (hZ : LimbArray.valAt z zo.toNat nz.toNat < 2 ^ (bits.toNat * c)) (hA) :
    LA.size (fwdTop p pinv (split3Loop p pinv iw z zo nz hzz hzf' bits bw Q (Q * bw)
      (R.zeros (Q + Q + Q).toNat) hzf hzn 0 0) hA tw htf (Q >>> 1) (k % 2 == 1)) =
        3 * 2 ^ (k - 2) ∧
    Sem (LA.val p) (4 * LA.val p)
      (fwdTop p pinv (split3Loop p pinv iw z zo nz hzz hzf' bits bw Q (Q * bw)
        (R.zeros (Q + Q + Q).toNat) hzf hzn 0 0) hA tw htf (Q >>> 1) (k % 2 == 1))
      (fwdF zT k (cfv A p pinv (LimbArray.valAt z zo.toNat nz.toNat) bits.toNat c)) := by
  have hQ2 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    rw [show k - 1 = k - 2 + 1 by omega, Nat.pow_succ]; omega
  have hsp := split3Loop_spec hP iw hiw z zo nz hzz hzf' bits bw Q (Q * bw) hb0 hb hpm
    hbw hqb hsz (R.zeros _) hzf hzn 0 0 hn (by simp) (by simp)
    ((Sem.zeros _ _ (by have := hP.pos; omega) _).congr fun y _ => by simp [s3F])
  rw [cfA_eq _ _ _ hZ, hiwz, eQ] at hsp
  have hsp2 : Sem (LA.val p) (4 * LA.val p) (split3Loop p pinv iw z zo nz hzz hzf' bits bw
      Q (Q * bw) (R.zeros _) hzf hzn 0 0) (lvlF zT (2 * 2 ^ (k - 2))
        (lvlF zT (4 * 2 ^ (k - 2)) (cfv A p pinv (LimbArray.valAt z zo.toNat nz.toNat)
          bits.toNat c))) :=
    hsp.congr fun y hy => by
    rw [size_split3Loop, hn, eQ] at hy
    exact s3F_eq zT hz0 _ _ (Nat.two_pow_pos _)
      (fun u hu => by simp only [cfv, show ¬ u < c by omega, ite_false]) y hy
  refine ⟨by simp only [size_fwdTop, size_split3Loop, hn, eQ], ?_⟩
  have := fwdTop_sem hP _ hA tw htf (Q >>> 1) (k % 2 == 1) htwB zT hzt
    (by rw [size_split3Loop, hn, htwn, eQ, hQ2]; omega) (k - 2) _
    (by rw [show Q >>> 1 = Q >>> (OfNat.ofNat 1 : USize) from rfl, usize_shr_toNat _ 1 (by decide),
      eQ])
    (by rw [size_split3Loop, hn, eQ]; simp) hsp2
  rw [fwdF_two zT k (k - 2) (by omega),
    show 2 ^ (k - 2 + 1) = 2 * 2 ^ (k - 2) by rw [Nat.pow_succ]; omega,
    show 2 ^ (k - 2 + 2) = 4 * 2 ^ (k - 2) by rw [Nat.pow_succ, Nat.pow_succ]; omega]
  exact this

/--
The inverse transforms of length `2^(k-2)` followed by the recombination of the three residues.
-/
public theorem crt3Inv_sem (k : Nat) (hk4 : 4 ≤ k) (Q : USize) (eQ : Q.toNat = 2 ^ (k - 2))
    (twi : A) (htif : Fits twi) (htwiB : TwB p twi) (htwin : LA.size twi = 2 ^ (k - 1))
    (zTi : Nat → Fin (LA.val p))
    (hzti : ∀ j, j < LA.size twi → twv p pinv twi j = zTi j) (iw : L) (hiw : LA.val iw < LA.val p)
    (ι : Fin (LA.val p)) (hiwz : mv A p pinv (LA.val iw) = ι) (P : A) (hPf hm hgf)
    (g g' : Nat → Fin (LA.val p))
    (hPn : LA.size P = 3 * 2 ^ (k - 2)) (hS : Sem (LA.val p) (2 * LA.val p) P g)
    (hg : ∀ l, l < 3 * 2 ^ (k - 2) → g l = g' l) :
    LA.size (if h : Q.toNat + Q.toNat + Q.toNat ≤
          LA.size (invLevelsTo p pinv P hPf twi htif Q.toNat 1 hm) then
        crt3Loop p pinv iw (invLevelsTo p pinv P hPf twi htif Q.toNat 1 hm) hgf Q h 0
      else invLevelsTo p pinv P hPf twi htif Q.toNat 1 hm) = 3 * 2 ^ (k - 2) ∧
    Sem (LA.val p) (2 * LA.val p)
      (if h : Q.toNat + Q.toNat + Q.toNat ≤
          LA.size (invLevelsTo p pinv P hPf twi htif Q.toNat 1 hm) then
        crt3Loop p pinv iw (invLevelsTo p pinv P hPf twi htif Q.toNat 1 hm) hgf Q h 0
      else invLevelsTo p pinv P hPf twi htif Q.toNat 1 hm)
      (crtF (invF zTi (k - 2) g') ι (2 ^ (k - 2)) (2 ^ (k - 2))) := by
  have hQ2 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    rw [show k - 1 = k - 2 + 1 by omega, Nat.pow_succ]; omega
  have hI := invLevelsTo_sem hP twi htif htwiB zTi hzti P hPf Q.toNat 1 hm
    (by rw [hPn, htwin, hQ2]; omega) 0 (k - 2) g (by simp) eQ (by rw [hPn]; simp)
    (by rw [hPn, eQ]; omega) (by omega) hS
  have hGn : LA.size (invLevelsTo p pinv P hPf twi htif Q.toNat 1 hm) = 3 * 2 ^ (k - 2) := by
    rw [size_invLevelsTo, hPn]
  have hcnd : Q.toNat + Q.toNat + Q.toNat ≤ LA.size (invLevelsTo p pinv P hPf twi htif Q.toNat 1 hm) := by
    rw [hGn, eQ]; omega
  rw [dite_eq_left hcnd]
  have hc := crt3Loop_spec hP iw hiw (invF zTi (k - 2) g') _ hgf Q hcnd 0 (by rw [hGn, eQ])
    (by simp)
    (hI.congr fun y hy => by
      rw [invF_congr_lt zTi (3 * 2 ^ (k - 2)) (k - 2) (by simp) g g' hg y
        (by rw [hGn] at hy; exact hy)]
      simp [crtF])
  exact ⟨by rw [size_crt3Loop, hGn], hc.congr fun y _ => by rw [hiwz, eQ]⟩

end

section
variable (i : Nat) (hi : i < N.count)
include hi

/--
`convPrime3` computes the recombined inverse transforms of the products of the evaluations of
the two coefficient functions, scaled by the constant of `convScale_spec`.
-/
public theorem convPrime3_sem (x : A) (xo nx : USize) (hx hxf) (y : A) (yo ny : USize) (hy hyf)
    (sq : Bool) (bits bw : USize) (k : Nat) (half : USize) (hL h1) (cx cy : Nat)
    (hk4 : 4 ≤ k) (hk : k ≤ N.maxK) (hhalf : half.toNat = 2 ^ (k - 1))
    (hb0 : 0 < bits.toNat) (hb : bits.toNat ≤ LA.w + N.lgMin) (hbw : bw.toNat = bits.toNat)
    (hsz : 3 * (half.toNat / 2) * bw.toNat < USize.size)
    (hcx : cx ≤ 3 * 2 ^ (k - 2)) (hcy : cy ≤ 3 * 2 ^ (k - 2))
    (hX : LimbArray.valAt x xo.toNat nx.toNat < 2 ^ (bits.toNat * cx))
    (hY : LimbArray.valAt y yo.toNat ny.toNat < 2 ^ (bits.toNat * cy))
    (hsq : sq = true → LimbArray.valAt x xo.toNat nx.toNat = LimbArray.valAt y yo.toNat ny.toNat ∧
      cx = cy) :
    LA.size (convPrime3 (A := A) i x xo nx hx hxf y yo ny hy hyf sq bits bw k half hL h1) =
      3 * 2 ^ (k - 2) ∧
    Sem (LA.val (N.P i)) (2 * LA.val (N.P i))
      (convPrime3 (A := A) i x xo nx hx hxf y yo ny hy hyf sq bits bw k half hL h1)
      (crtF (invF (twZ (A := A) i k (N.Wi i)) (k - 2) (fun j =>
        pev (cfv A (N.P i) (N.Pinv i) (LimbArray.valAt x xo.toNat nx.toNat) bits.toNat cx)
          (kap (twZ (A := A) i k (N.W i)) j) cx *
        pev (cfv A (N.P i) (N.Pinv i) (LimbArray.valAt y yo.toNat ny.toNat) bits.toNat cy)
          (kap (twZ (A := A) i k (N.W i)) j) cy *
        rinv A (N.P i) (N.Pinv i) * mv A (N.P i) (N.Pinv i) (LA.val (pointK (A := A) i k))))
        (twZ (A := A) i k (N.W i) 1) (2 ^ (k - 2)) (2 ^ (k - 2))) := by
  have hC := N.facts i hi
  have hP := hC.prime
  have hr := hP.r_rinv
  obtain ⟨hmr2, hr2, -, -⟩ := prime_fin (A := A) i hi
  have hp := hP.pos
  have hQ2 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    rw [show k - 1 = k - 2 + 1 by omega, Nat.pow_succ]; omega
  have eQ : (half >>> 1).toNat = 2 ^ (k - 2) := by
    rw [show half >>> 1 = half >>> (OfNat.ofNat 1 : USize) from rfl,
      usize_shr_toNat half 1 (by decide), hhalf, hQ2]; omega
  have hone := hP.mont_one (N.R2 i) hr2
  rw [hmr2, hr] at hone
  have hwL := hP.sqrN_spec (N.W i) hC.w_lt (N.maxK - k)
  have hwLi := hP.sqrN_spec (N.Wi i) hC.wi_lt (N.maxK - k)
  have h0 : 0 < half.toNat := by omega
  have htwS := twTable_spec hP (monOne (A := A) i) _ k half (half_fits hL) h0 (k - 1) hhalf
    hone.1 hone.2 hwL.1
  have htwiS := twTable_spec hP (monOne (A := A) i) _ k half (half_fits hL) h0 (k - 1) hhalf
    hone.1 hone.2 hwLi.1
  have hK := (convScale_spec (A := A) i hi k hk).1
  obtain ⟨hTw, -⟩ := convTw_spec (A := A) i hi k (by omega) hk
  have htwf : Fits (twTable (A := A) (N.P i) (N.Pinv i) (monOne (A := A) i)
      (sqrN (A := A) (N.P i) (N.Pinv i) (N.W i) (N.maxK - k)) k half (half_fits hL) h0) := by
    unfold Fits; rw [size_twTable]; exact half_fits hL
  have htwif : Fits (twTable (A := A) (N.P i) (N.Pinv i) (monOne (A := A) i)
      (sqrN (A := A) (N.P i) (N.Pinv i) (N.Wi i) (N.maxK - k)) k half (half_fits hL) h0) := by
    unfold Fits; rw [size_twTable]; exact half_fits hL
  have htwB : TwB (N.P i) (twTable (A := A) (N.P i) (N.Pinv i) (monOne (A := A) i)
      (sqrN (A := A) (N.P i) (N.Pinv i) (N.W i) (N.maxK - k)) k half (half_fits hL) h0) :=
    fun j hj => (htwS.2 j hj).1
  have hzt : ∀ j, j < LA.size (twTable (A := A) (N.P i) (N.Pinv i) (monOne (A := A) i)
      (sqrN (A := A) (N.P i) (N.Pinv i) (N.W i) (N.maxK - k)) k half (half_fits hL) h0) →
      twv (N.P i) (N.Pinv i) (twTable (A := A) (N.P i) (N.Pinv i) (monOne (A := A) i)
        (sqrN (A := A) (N.P i) (N.Pinv i) (N.W i) (N.maxK - k)) k half (half_fits hL) h0) j =
        twZ (A := A) i k (N.W i) j :=
    fun j hj => (htwS.2 j hj).2 (by rw [← hhalf, ← htwS.1]; exact hj)
  -- the square root of `-1`
  have h1tw : (1 : USize).toNat < LA.size (twTable (A := A) (N.P i) (N.Pinv i) (monOne (A := A) i)
      (sqrN (A := A) (N.P i) (N.Pinv i) (N.W i) (N.maxK - k)) k half (half_fits hL) h0) := by
    rw [htwS.1]; simp; omega
  have hiwv : LA.val (if h : (1 : USize).toNat < LA.size (twTable (A := A) (N.P i) (N.Pinv i)
        (monOne (A := A) i) (sqrN (A := A) (N.P i) (N.Pinv i) (N.W i) (N.maxK - k)) k half
          (half_fits hL) h0) then R.uget (twTable (A := A) (N.P i) (N.Pinv i)
        (monOne (A := A) i) (sqrN (A := A) (N.P i) (N.Pinv i) (N.W i) (N.maxK - k)) k half
          (half_fits hL) h0) 1 h else R.zero) < LA.val (N.P i) ∧
      mv A (N.P i) (N.Pinv i) (LA.val (if h : (1 : USize).toNat < LA.size (twTable (A := A)
        (N.P i) (N.Pinv i) (monOne (A := A) i) (sqrN (A := A) (N.P i) (N.Pinv i) (N.W i)
          (N.maxK - k)) k half (half_fits hL) h0) then R.uget (twTable (A := A) (N.P i) (N.Pinv i)
        (monOne (A := A) i) (sqrN (A := A) (N.P i) (N.Pinv i) (N.W i) (N.maxK - k)) k half
          (half_fits hL) h0) 1 h else R.zero)) = twZ (A := A) i k (N.W i) 1 := by
    rw [dite_eq_left h1tw, val_uget]
    simp only [USize.toNat_one]
    simp only [USize.toNat_one] at h1tw
    exact ⟨htwB _ h1tw, hzt 1 h1tw⟩
  -- sizes
  have e2 : (half >>> 1 + half >>> 1).toNat = (half >>> 1).toNat + (half >>> 1).toNat :=
    toNat_add_of_lt_size (by have := maxBytes_lt; omega)
  have e3 : (half >>> 1 + half >>> 1 + half >>> 1).toNat =
      (half >>> 1).toNat + (half >>> 1).toNat + (half >>> 1).toNat := by
    rw [toNat_add_of_lt_size (by have := maxBytes_lt; omega), e2]
  have hn : LA.size (R.zeros (A := A) (half >>> 1 + half >>> 1 + half >>> 1).toNat) =
      3 * (half >>> 1).toNat := by rw [R.size_zeros, e3]; omega
  have hsz' : 3 * (half >>> 1).toNat * bw.toNat < USize.size := by
    rw [eQ, ← Nat.div_eq_of_eq_mul_left (by decide) (show half.toNat = 2 ^ (k - 2) * 2 by
      rw [hhalf, hQ2, Nat.mul_comm])]; exact hsz
  have hqb : (half >>> 1 * bw).toNat = (half >>> 1).toNat * bw.toNat := by
    rw [USize.toNat_mul, Nat.mod_eq_of_lt (by rw [← USize.size_eq_two_pow]; rw [Nat.mul_assoc] at hsz'; omega)]
  have hfwd := split3Fwd_sem hP hC.big k hk4 _ eQ _ htwf htwB (by rw [htwS.1, hhalf]) _ hzt hTw.1
    _ hiwv.1 hiwv.2 bits bw hb0 hb hbw hsz' hqb
  have hev : ∀ (Z c : Nat), c ≤ 3 * 2 ^ (k - 2) → ∀ l, l < 2 ^ k →
      fwdF (twZ (A := A) i k (N.W i)) k (cfv A (N.P i) (N.Pinv i) Z bits.toNat c) l =
        pev (cfv A (N.P i) (N.Pinv i) Z bits.toNat c) (kap (twZ (A := A) i k (N.W i)) l) c := by
    intro Z c hc l hl
    have : 3 * 2 ^ (k - 2) ≤ 2 ^ k := by
      rw [show 2 ^ k = 2 ^ (k - 2) * 2 * 2 by rw [← Nat.pow_succ, ← Nat.pow_succ]; congr 1; omega]
      omega
    exact fwd_ev _ k (by omega) hTw _ c
      (fun u hu => by simp only [cfv, show ¬ u < c by omega, ite_false]) (by omega) l hl
  have hfin := crt3Inv_sem hP k hk4 (half >>> 1) eQ _ htwif (fun j hj => (htwiS.2 j hj).1)
    (by rw [htwiS.1, hhalf]) _ (fun j hj => (htwiS.2 j hj).2 (by rw [← hhalf, ← htwiS.1]; exact hj))
    _ hiwv.1 _ hiwv.2
  have h3 : 3 * 2 ^ (k - 2) ≤ 2 ^ k := by
    rw [show 2 ^ k = 2 ^ (k - 2) * 2 * 2 by rw [← Nat.pow_succ, ← Nat.pow_succ]; congr 1; omega]
    omega
  have hzf : Fits (R.zeros (A := A) (half >>> 1 + half >>> 1 + half >>> 1).toNat) :=
    fits_zeros (by rw [e3]; have := maxBytes_lt; omega)
  simp only [convPrime3]
  cases sq with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨hna, hfa⟩ := hfwd hzf (by rw [R.size_zeros, e3]; exact Nat.le_refl _) hn x xo nx hx hxf cx hcx hX
      (by unfold Fits; rw [size_split3Loop]; exact hzf)
    obtain ⟨hnb, hfb⟩ := hfwd hzf (by rw [R.size_zeros, e3]; exact Nat.le_refl _) hn y yo ny hy hyf cy hcy hY
      (by unfold Fits; rw [size_split3Loop]; exact hzf)
    have hpm := pointMul_sem hP _ hK _ _ hfb _ (by have := maxBytes_lt; unfold Fits; omega)
      (by omega) 0
      (fwdF (twZ (A := A) i k (N.W i)) k (cfv A (N.P i) (N.Pinv i)
        (LimbArray.valAt x xo.toNat nx.toNat) bits.toNat cx))
      (hfa.congr fun _ _ => by simp) (fun _ h _ => by simp at h)
    exact hfin _ _ _ _ _ _ (by simp only [size_pointMul]; exact hna) hpm
      (fun l hl => by rw [hev _ _ hcx l (by omega), hev _ _ hcy l (by omega)])
  | true =>
    obtain ⟨hXY, hc⟩ := hsq rfl
    simp only [ite_true]
    obtain ⟨hna, hfa⟩ := hfwd hzf (by rw [R.size_zeros, e3]; exact Nat.le_refl _) hn x xo nx hx hxf cx hcx hX
      (by unfold Fits; rw [size_split3Loop]; exact hzf)
    have hps := pointSqr_sem hP _ hK _ (by have := maxBytes_lt; unfold Fits; omega) 0
      (fwdF (twZ (A := A) i k (N.W i)) k (cfv A (N.P i) (N.Pinv i)
        (LimbArray.valAt x xo.toNat nx.toNat) bits.toNat cx))
      (hfa.congr fun _ _ => by simp) (fun _ h _ => by simp at h)
    refine hfin _ _ _ _ _ _ (by simp only [size_pointSqr]; exact hna) hps (fun l hl => ?_)
    rw [hev _ _ hcx l (by omega), ← hXY, ← hc]

public theorem convPrime3_spec (x : A) (xo nx : USize) (hx hxf) (y : A) (yo ny : USize) (hy hyf)
    (sq : Bool) (bits bw : USize) (k : Nat) (half : USize) (hL h1) (cx cy : Nat)
    (hk4 : 4 ≤ k) (hk : k ≤ N.maxK) (hhalf : half.toNat = 2 ^ (k - 1))
    (hb0 : 0 < bits.toNat) (hb : bits.toNat ≤ LA.w + N.lgMin) (hbw : bw.toNat = bits.toNat)
    (hsz : 3 * (half.toNat / 2) * bw.toNat < USize.size)
    (hcxy : cx + cy ≤ 3 * 2 ^ (k - 2) + 1) (hcx : cx ≤ 3 * 2 ^ (k - 2)) (hcy : cy ≤ 3 * 2 ^ (k - 2))
    (hX : LimbArray.valAt x xo.toNat nx.toNat < 2 ^ (bits.toNat * cx))
    (hY : LimbArray.valAt y yo.toNat ny.toNat < 2 ^ (bits.toNat * cy))
    (hsq : sq = true → LimbArray.valAt x xo.toNat nx.toNat = LimbArray.valAt y yo.toNat ny.toNat ∧
      cx = cy) :
    LA.size (convPrime3 (A := A) i x xo nx hx hxf y yo ny hy hyf sq bits bw k half hL h1) =
      3 * 2 ^ (k - 2) ∧
    ∀ t, t < 3 * 2 ^ (k - 2) →
      dg (convPrime3 (A := A) i x xo nx hx hxf y yo ny hy hyf sq bits bw k half hL h1) t <
        2 * LA.val (N.P i) ∧
      fp (LA.val (N.P i))
        (dg (convPrime3 (A := A) i x xo nx hx hxf y yo ny hy hyf sq bits bw k half hL h1) t) =
        fp (LA.val (N.P i)) (pconv (coefN (LimbArray.valAt x xo.toNat nx.toNat) bits.toNat cx)
          (coefN (LimbArray.valAt y yo.toNat ny.toNat) bits.toNat cy) cy t) := by
  obtain ⟨hn, hS⟩ := convPrime3_sem (A := A) i hi x xo nx hx hxf y yo ny hy hyf sq bits bw k half
    hL h1 cx cy hk4 hk hhalf hb0 hb hbw hsz hcx hcy hX hY hsq
  obtain ⟨hTw, hzi⟩ := convTw_spec (A := A) i hi k (by omega) hk
  refine ⟨hn, fun t ht => ⟨(hS t (by omega)).1, ?_⟩⟩
  rw [(hS t (by omega)).2]
  rw [crtF_invF_pconv _ _ hzi k hk4 hTw _ _ cx cy
      (fun u hu => by simp only [cfv, show ¬ u < cx by omega, ite_false]) hcxy _ _ t ht, pconv_cfv]
  exact (convScale_spec (A := A) i hi k hk).2 _

end

public theorem convAll3_dg (x : A) (xo nx : USize) (hx hxf) (y : A) (yo ny : USize) (hy hyf)
    (sq : Bool) (bits bw : USize) (k : Nat) (half : USize) (hL h1) (r : Nat) (L3 : USize)
    (hL0 : 0 < L3.toNat)
    (hcn : ∀ i < r, LA.size (convPrime3 (A := A) i x xo nx hx hxf y yo ny hy hyf sq bits bw k half
      hL h1) = L3.toNat) (m : Nat) :
    ∀ res : A, m ≤ r → r * L3.toNat ≤ LA.size res → Fits res → ∀ z,
      dg (convAll3 x xo nx hx hxf y yo ny hy hyf sq bits bw k half hL h1 r L3 res m) z =
        if (r - m) * L3.toNat ≤ z ∧ z < r * L3.toNat then
          dg (convPrime3 (A := A) (z / L3.toNat) x xo nx hx hxf y yo ny hy hyf sq bits bw k half
            hL h1) (z % L3.toNat)
        else dg res z := by
  induction m with
  | zero =>
    intro res _ _ _ z
    simp only [convAll3, Nat.sub_zero]
    rw [ite_eq_right (by omega)]
  | succ m ih =>
    intro res hm hn hrf z
    have hsz := hrf.size_lt
    have hcp := hcn (r - (m + 1)) (by omega)
    have hblk : (r - (m + 1)) * L3.toNat + L3.toNat ≤ r * L3.toNat := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have ho : (USize.ofNat (r - (m + 1)) * L3).toNat = (r - (m + 1)) * L3.toNat := by
      rw [usize_ofNat_mul _ _ (by omega)]
    simp only [convAll3]
    rw [ih _ (by omega) (by simp only [size_copyAt]; omega)
      (by unfold Fits; rw [size_copyAt]; exact hrf) z,
      copyAt_dg _ _ _ (by rw [ho, hcp]; omega), ho, hcp]
    generalize hLd : L3.toNat = L at *
    have hq : (r - (m + 1) + 1) * L = (r - (m + 1)) * L + L := Nat.succ_mul _ _
    rw [show r - (m + 1) + 1 = r - m by omega] at hq
    have hrq : (r - m) * L ≤ r * L := Nat.mul_le_mul_right _ (by omega)
    by_cases h1 : (r - m) * L ≤ z ∧ z < r * L
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : (r - (m + 1)) * L ≤ z ∧ z < (r - (m + 1)) * L + L
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
        have hd : z / L = r - (m + 1) := by
          apply Nat.div_eq_of_lt_le h2.1; rw [Nat.succ_mul]; exact h2.2
        rw [hd, Nat.mod_def, hd, Nat.mul_comm]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

end Ntt

end MPN
