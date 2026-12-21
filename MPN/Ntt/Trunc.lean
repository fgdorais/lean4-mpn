/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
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

end Ntt

end MPN
