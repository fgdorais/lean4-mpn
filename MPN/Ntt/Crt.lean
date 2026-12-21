/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais, Kim Morrison
-/
module

public import MPN.Ntt.Conv

/-!
# Garner's algorithm: the residues become the mixed-radix digits

From the proofs of Kim Morrison's draft of big numbers for Lean core.
-/

set_option linter.unusedSectionVars false

namespace MPN

namespace Ntt

variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L] [N : NttOps A L]

public theorem reduceLoop_dg (p : L) (a : A) (hf) (o L' : USize) (h) (t : USize) :
    ∀ y, dg (reduceLoop p a hf o L' h t) y =
      if o.toNat + t.toNat ≤ y ∧ y < o.toNat + L'.toNat then
        LA.val (red (A := A) p (red (A := A) (R.add p p) (LA.get a y))) else dg a y := by
  fun_induction reduceLoop p a hf o L' h t with
  | case1 a hf h t ht ht' e ih =>
    intro y
    rw [ih y, toNat_succ_of_lt ht]
    simp only [dg_uset, R.get_uset, R.uget_eq, e]
    by_cases y0 : o.toNat + t.toNat = y
    · subst y0; simp [ht']; omega
    · simp only [y0, ite_false]
      by_cases hy : o.toNat + t.toNat ≤ y ∧ y < o.toNat + L'.toNat
      · rw [ite_eq_left (by omega), ite_eq_left hy]
      · rw [ite_eq_right (by omega), ite_eq_right hy]
  | case2 a hf h t ht =>
    intro y
    have := not_lt_toNat ht
    rw [ite_eq_right (by omega)]

public theorem garnerScale_dg (p pinv Q : L) (a : A) (hf) (d L' : USize) (hd) (t : USize) :
    ∀ y, dg (garnerScale p pinv Q a hf d L' hd t) y =
      if d.toNat + t.toNat ≤ y ∧ y < d.toNat + L'.toNat then
        LA.val (red (A := A) p (mont (A := A) p pinv (LA.get a y) Q)) else dg a y := by
  fun_induction garnerScale p pinv Q a hf d L' hd t with
  | case1 a hf hd t ht ht' e ih =>
    intro y
    rw [ih y, toNat_succ_of_lt ht]
    simp only [dg_uset, R.get_uset, R.uget_eq, e]
    by_cases y0 : d.toNat + t.toNat = y
    · subst y0; simp [ht']; omega
    · simp only [y0, ite_false]
      by_cases hy : d.toNat + t.toNat ≤ y ∧ y < d.toNat + L'.toNat
      · rw [ite_eq_left (by omega), ite_eq_left hy]
      · rw [ite_eq_right (by omega), ite_eq_right hy]
  | case2 a hf hd t ht =>
    intro y
    have := not_lt_toNat ht
    rw [ite_eq_right (by omega)]

public theorem garnerSub_dg (p pinv M : L) (a : A) (hf) (d s L' : USize) (hd hs) (t : USize)
    (hds : d.toNat + L'.toNat ≤ s.toNat ∨ s.toNat + L'.toNat ≤ d.toNat) :
    ∀ y, dg (garnerSub p pinv M a hf d s L' hd hs t) y =
      if d.toNat + t.toNat ≤ y ∧ y < d.toNat + L'.toNat then
        LA.val (red (A := A) p (R.sub (R.add (LA.get a y) p)
          (red (A := A) p (mont (A := A) p pinv (LA.get a (y - d.toNat + s.toNat)) M))))
      else dg a y := by
  fun_induction garnerSub p pinv M a hf d s L' hd hs t with
  | case1 a hf hd hs t ht ht' e e' x y' ih =>
    intro y
    rw [ih y, toNat_succ_of_lt ht]
    simp only [x, y', dg_uset, R.get_uset, R.uget_eq, e, e']
    by_cases y0 : d.toNat + t.toNat = y
    · subst y0
      simp only [ite_true, show ¬ (d.toNat + (t.toNat + 1) ≤ d.toNat + t.toNat) by omega, false_and,
        ite_false, show d.toNat + t.toNat ≤ d.toNat + t.toNat by omega, true_and,
        show d.toNat + t.toNat < d.toNat + L'.toNat by omega,
        show d.toNat + t.toNat - d.toNat + s.toNat = s.toNat + t.toNat by omega,
        show ¬ (d.toNat + t.toNat = s.toNat + t.toNat) by omega]
    · simp only [y0, ite_false]
      by_cases hy : d.toNat + t.toNat ≤ y ∧ y < d.toNat + L'.toNat
      · rw [ite_eq_left (by omega), ite_eq_left hy, ite_eq_right (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right hy]
  | case2 a hf hd hs t ht =>
    intro y
    have := not_lt_toNat ht
    rw [ite_eq_right (by omega)]

section
variable {p pinv : L} (hP : NttPrime A p pinv) [NeZero (LA.val p)]
include hP

public theorem NttPrime.reduce_val (x : L) (hx : LA.val x < 2 * LA.val p) :
    LA.val (red (A := A) p (red (A := A) (R.add p p) x)) = LA.val x % LA.val p := by
  rw [val_red, val_red, hP.p2_val]
  simp only [show ¬ 2 * LA.val p ≤ LA.val x by omega, ite_false]
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

public theorem NttPrime.sub_val (x v M : L) (hx : LA.val x < LA.val p) (hM : LA.val M < LA.val p) :
    LA.val (red (A := A) p (R.sub (R.add x p) (red (A := A) p (mont (A := A) p pinv v M)))) <
      LA.val p ∧
      fp (LA.val p) (LA.val (red (A := A) p (R.sub (R.add x p)
          (red (A := A) p (mont (A := A) p pinv v M))))) =
        fp (LA.val p) (LA.val x) - fp (LA.val p) (LA.val v) * mv A p pinv (LA.val M) := by
  have hlt := hP.lt
  have hv := LA.val_lt v
  have hb : LA.val v * LA.val M < 2 ^ LA.w * LA.val p := by
    have : LA.val v * LA.val M ≤ LA.val v * LA.val p := Nat.mul_le_mul_left _ (by omega)
    have : LA.val v * LA.val p < 2 ^ LA.w * LA.val p :=
      Nat.mul_lt_mul_of_pos_right hv (by have := hP.pos; omega)
    omega
  have h1 := hP.redp_lt _ (hP.mont_lt _ _ hb)
  have ea : LA.val (R.add x p) = LA.val x + LA.val p := val_add_of_lt _ _ (by omega)
  have e : LA.val (R.sub (R.add x p) (red (A := A) p (mont (A := A) p pinv v M))) =
      LA.val x + LA.val p - LA.val (red (A := A) p (mont (A := A) p pinv v M)) := by
    rw [R.val_sub, ea, show LA.val x + LA.val p + (2 ^ LA.w - LA.val (red (A := A) p
      (mont (A := A) p pinv v M))) = LA.val x + LA.val p - LA.val (red (A := A) p
        (mont (A := A) p pinv v M)) + 2 ^ LA.w by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨hP.redp_lt _ (by rw [e]; omega), ?_⟩
  rw [hP.fp_redp, e, fp_sub _ _ (by omega), fp_add, fp_self, hP.fp_redp, hP.mv_mont _ _ hb]
  grind

public theorem NttPrime.scale_val (x Q : L) (hx : LA.val x < LA.val p) (hQ : LA.val Q < LA.val p) :
    LA.val (red (A := A) p (mont (A := A) p pinv x Q)) < LA.val p ∧
      fp (LA.val p) (LA.val (red (A := A) p (mont (A := A) p pinv x Q))) =
        fp (LA.val p) (LA.val x) * mv A p pinv (LA.val Q) := by
  have hb := hP.mont_lt_p x Q (by omega) hQ
  refine ⟨hP.redp_lt _ (hP.mont_lt _ _ hb), ?_⟩
  rw [hP.fp_redp, hP.mv_mont _ _ hb]

end

variable (A) in
/-- The Garner digit `i` of `C`. -/
@[expose] public def gv (C i : Nat) : Nat := C / primeProd A N.P i % LA.val (N.P i)

variable (A) in
/-- `Σ_{l < j} P_l v_l`. -/
@[expose] public def gS (C : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => gS C j + primeProd A N.P j * gv A C j

public theorem gS_eq (C j : Nat) : gS A C j = C % primeProd A N.P j := by
  induction j with
  | zero => simp [gS, primeProd, Nat.mod_one]
  | succ j ih => rw [gS, ih, primeProd, Nat.mod_mul, gv]

public theorem usize_ofNat_mul (i : Nat) (L' : USize) (h : i * L'.toNat < USize.size) :
    (USize.ofNat i * L').toNat = i * L'.toNat := by
  rcases Nat.eq_zero_or_pos L'.toNat with h0 | h0
  · rw [USize.toNat_mul, h0]; simp
  · have hi : i < USize.size := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ h0) h
    rw [USize.toNat_mul, USize.toNat_ofNat_of_lt' hi, Nat.mod_eq_of_lt h]

public theorem mv_garnerM (i j : Nat) (hi : i < N.count) (hj : j < i) :
    mv A (N.P i) (N.Pinv i) (LA.val (N.GM i j)) = fp (LA.val (N.P i)) (primeProd A N.P j) := by
  have hc := N.facts i hi
  rw [mv, hc.m_eq j hj, fp_mod, fp_mul, Lean.Grind.Semiring.mul_assoc, hc.prime.r_rinv]
  grind

public theorem mv_garnerQ (i : Nat) (hi : i < N.count) (h0 : 0 < i) :
    mv A (N.P i) (N.Pinv i) (LA.val (N.GQ i)) * fp (LA.val (N.P i)) (primeProd A N.P i) = 1 := by
  have hc := N.facts i hi
  have := congrArg (fp (LA.val (N.P i))) (hc.q_inv h0)
  rw [fp_mod, fp_mod, fp_mul] at this
  rw [mv, ← hc.prime.r_rinv, ← this]
  grind

public theorem garnerPrime_spec (C : Nat → Nat) (L' : USize) (i : Nat) (hi : i < N.count)
    (h0 : 0 < i) (a : A) (hf) (j : Nat) :
    (i + 1) * L'.toNat ≤ LA.size a → j ≤ i →
      (∀ l < i, ∀ t < L'.toNat, dg a (l * L'.toNat + t) = gv A (C t) l) →
      (∀ t < L'.toNat, dg a (i * L'.toNat + t) < LA.val (N.P i) ∧
        fp (LA.val (N.P i)) (dg a (i * L'.toNat + t)) =
          fp (LA.val (N.P i)) (C t) - fp (LA.val (N.P i)) (gS A (C t) j)) →
      (∀ y, (y < i * L'.toNat ∨ (i + 1) * L'.toNat ≤ y) →
        dg (garnerPrime a hf L' i j) y = dg a y) ∧
      ∀ t < L'.toNat, dg (garnerPrime a hf L' i j) (i * L'.toNat + t) = gv A (C t) i := by
  fun_induction garnerPrime a hf L' i j with
  | case1 a hf j hj d s h ih =>
    intro hn _ hlo hblk
    have hsz := hf.size_lt
    have hii : (i + 1) * L'.toNat = i * L'.toNat + L'.toNat := Nat.succ_mul _ _
    have hd : d.toNat = i * L'.toNat := usize_ofNat_mul _ _ (by omega)
    have hji : (j + 1) * L'.toNat ≤ i * L'.toNat := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at hji
    have hs : s.toNat = j * L'.toNat := usize_ofNat_mul _ _ (by omega)
    have hdig := garnerSub_dg (N.P i) (N.Pinv i) (N.GM i j) a hf d s L' h.1 h.2 0
      (by rw [hd, hs]; omega)
    simp only [hd, hs, USize.toNat_zero, Nat.add_zero] at hdig
    have hc := N.facts i hi
    obtain ⟨ih1, ih2⟩ := ih (by simp only [size_garnerSub]; omega) (by omega)
      (by
        intro l hl t ht
        rw [hdig, ite_eq_right (by
          have := Nat.mul_le_mul_right L'.toNat (show l + 1 ≤ i by omega); rw [Nat.succ_mul] at this
          omega)]
        exact hlo l hl t ht)
      (by
        intro t ht
        rw [hdig, ite_eq_left (by omega),
          show i * L'.toNat + t - i * L'.toNat + j * L'.toNat = j * L'.toNat + t by omega]
        have hx := hblk t ht
        have hj' := hlo j hj t ht
        obtain ⟨h1, h2⟩ := hc.prime.sub_val (LA.get a (i * L'.toNat + t))
          (LA.get a (j * L'.toNat + t)) (N.GM i j) hx.1 (hc.m_lt j hj)
        refine ⟨h1, ?_⟩
        rw [h2]
        change fp _ (dg a _) - fp _ (dg a _) * _ = _
        rw [hx.2, hj', mv_garnerM i j hi hj, gS, fp_add, fp_mul]
        grind)
    refine ⟨fun y hy => ?_, ih2⟩
    rw [ih1 y hy, hdig, ite_eq_right (by omega)]
  | case2 a hf j hj d s h =>
    intro hn _ _ _
    have hsz := hf.size_lt
    have hii : (i + 1) * L'.toNat = i * L'.toNat + L'.toNat := Nat.succ_mul _ _
    have hd : d.toNat = i * L'.toNat := usize_ofNat_mul _ _ (by omega)
    have hji : (j + 1) * L'.toNat ≤ i * L'.toNat := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at hji
    have hs : s.toNat = j * L'.toNat := usize_ofNat_mul _ _ (by omega)
    exact absurd ⟨by rw [hd]; omega, by rw [hs]; omega⟩ h
  | case3 a hf j hj d h =>
    intro hn hji _ hblk
    have hsz := hf.size_lt
    have hii : (i + 1) * L'.toNat = i * L'.toNat + L'.toNat := Nat.succ_mul _ _
    have hd : d.toNat = i * L'.toNat := usize_ofNat_mul _ _ (by omega)
    have hdig := garnerScale_dg (N.P i) (N.Pinv i) (N.GQ i) a hf d L' h 0
    simp only [hd, USize.toNat_zero, Nat.add_zero] at hdig
    have hc := N.facts i hi
    have hj' : j = i := by omega
    rw [hj'] at hblk
    refine ⟨fun y hy => by rw [hdig, ite_eq_right (by omega)], fun t ht => ?_⟩
    rw [hdig, ite_eq_left (by omega)]
    have hx := hblk t ht
    obtain ⟨h1, h2⟩ := hc.prime.scale_val (LA.get a (i * L'.toNat + t)) (N.GQ i) hx.1 hc.q_lt
    apply fp_eq_of_lt h1 (Nat.mod_lt _ (by have := hc.prime.pos; omega))
    rw [h2]
    change fp _ (dg a _) * _ = _
    rw [hx.2, gS_eq, fp_mod]
    have e := congrArg (fp (LA.val (N.P i))) (Nat.mod_add_div (C t) (primeProd A N.P i))
    rw [fp_add, fp_mul] at e
    have hq := mv_garnerQ (A := A) i hi h0
    rw [← e]
    grind
  | case4 a hf j hj d h =>
    intro hn _ _ _
    have hsz := hf.size_lt
    have hii : (i + 1) * L'.toNat = i * L'.toNat + L'.toNat := Nat.succ_mul _ _
    have hd : d.toNat = i * L'.toNat := usize_ofNat_mul _ _ (by omega)
    exact absurd (by rw [hd]; omega) h

variable (A) in
/-- The state of Garner's algorithm before prime `i`. -/
@[expose] public def GarnerInv (C : Nat → Nat) (L' : Nat) (r : Nat) (a : A) (i : Nat) : Prop :=
  (∀ l < i, ∀ t < L', dg a (l * L' + t) = gv A (C t) l) ∧
  (∀ l, i ≤ l → l < r → ∀ t < L', dg a (l * L' + t) < 2 * LA.val (N.P l) ∧
    fp (LA.val (N.P l)) (dg a (l * L' + t)) = fp (LA.val (N.P l)) (C t))

public theorem garnerStep_spec (C : Nat → Nat) (L' : USize) (r : Nat) (hr : r ≤ N.count) (a : A)
    (hf) (i : Nat) (hi : i < r) (hn : r * L'.toNat ≤ LA.size a) (hI : GarnerInv A C L'.toNat r a i) :
    GarnerInv A C L'.toNat r (garnerStep a hf L' i) (i + 1) := by
  have hsz := hf.size_lt
  have hii : (i + 1) * L'.toNat = i * L'.toNat + L'.toNat := Nat.succ_mul _ _
  have hir : (i + 1) * L'.toNat ≤ r * L'.toNat := Nat.mul_le_mul_right _ hi
  have hd : (USize.ofNat i * L').toNat = i * L'.toNat := usize_ofNat_mul _ _ (by omega)
  have hc := N.facts i (by omega)
  have hh : (USize.ofNat i * L').toNat + L'.toNat ≤ LA.size a := by omega
  have hdig := reduceLoop_dg (N.P i) a hf (USize.ofNat i * L') L' hh 0
  simp only [hd, USize.toNat_zero, Nat.add_zero] at hdig
  have lo : ∀ l < i, ∀ t < L'.toNat, dg (reduceLoop (N.P i) a hf (USize.ofNat i * L') L' hh 0)
      (l * L'.toNat + t) = gv A (C t) l := by
    intro l hl t ht
    have := Nat.mul_le_mul_right L'.toNat (show l + 1 ≤ i by omega); rw [Nat.succ_mul] at this
    rw [hdig, ite_eq_right (by omega)]; exact hI.1 l hl t ht
  have hiL : ∀ l, i + 1 ≤ l → i * L'.toNat + L'.toNat ≤ l * L'.toNat := fun l hl => by
    have := Nat.mul_le_mul_right L'.toNat hl; rw [Nat.succ_mul] at this; omega
  have up : ∀ l, i + 1 ≤ l → l < r → ∀ t < L'.toNat,
      dg (reduceLoop (N.P i) a hf (USize.ofNat i * L') L' hh 0) (l * L'.toNat + t) =
        dg a (l * L'.toNat + t) := by
    intro l hl _ t _
    have := hiL l hl
    rw [hdig, ite_eq_right (by omega)]
  have mid : ∀ t < L'.toNat,
      dg (reduceLoop (N.P i) a hf (USize.ofNat i * L') L' hh 0) (i * L'.toNat + t) =
        C t % LA.val (N.P i) := by
    intro t ht
    rw [hdig, ite_eq_left (by omega)]
    have hx := hI.2 i (by omega) hi t ht
    rw [hc.prime.reduce_val _ hx.1]
    exact (fp_eq_iff _ _).mp hx.2
  simp only [garnerStep, reduceAt, dite_eq_left hh]
  split
  · rename_i h0
    subst h0
    refine ⟨fun l hl t ht => ?_, fun l hl hlr t ht => ?_⟩
    · have : l = 0 := by omega
      subst this
      have := mid t ht
      simp only [Nat.zero_mul, Nat.zero_add] at this ⊢
      rw [this, gv, primeProd, Nat.div_one]
    · rw [up l hl hlr t ht]; exact hI.2 l (by omega) hlr t ht
  · rename_i h0
    have hinv : ∀ t < L'.toNat,
        dg (reduceLoop (N.P i) a hf (USize.ofNat i * L') L' hh 0) (i * L'.toNat + t) <
          LA.val (N.P i) ∧
        fp (LA.val (N.P i)) (dg (reduceLoop (N.P i) a hf (USize.ofNat i * L') L' hh 0)
          (i * L'.toNat + t)) = fp (LA.val (N.P i)) (C t) - fp (LA.val (N.P i)) (gS A (C t) 0) := by
      intro t ht
      rw [mid t ht]
      refine ⟨Nat.mod_lt _ (by have := hc.prime.pos; omega), ?_⟩
      rw [fp_mod, gS, fp_zero]; grind
    obtain ⟨g1, g2⟩ := garnerPrime_spec C L' i (by omega) (by omega) _
      (by unfold Fits; rw [size_reduceLoop]; exact hf) 0 (by simp only [size_reduceLoop]; omega)
      (by omega) lo hinv
    refine ⟨fun l hl t ht => ?_, fun l hl hlr t ht => ?_⟩
    · rcases Nat.lt_or_ge l i with hl' | hl'
      · have := Nat.mul_le_mul_right L'.toNat (show l + 1 ≤ i by omega); rw [Nat.succ_mul] at this
        rw [g1 _ (Or.inl (by omega))]; exact lo l hl' t ht
      · have : l = i := by omega
        subst this; exact g2 t ht
    · have := hiL l hl
      rw [g1 _ (Or.inr (by omega)), up l hl hlr t ht]; exact hI.2 l (by omega) hlr t ht

public theorem garnerAll_spec (C : Nat → Nat) (L' : USize) (r : Nat) (hr : r ≤ N.count) (a : A)
    (hf) (i : Nat) : r * L'.toNat ≤ LA.size a → GarnerInv A C L'.toNat r a i →
      ∀ l < r, ∀ t < L'.toNat, dg (garnerAll a hf L' r i) (l * L'.toNat + t) = gv A (C t) l := by
  fun_induction garnerAll a hf L' r i with
  | case1 a hf i hi ih =>
    intro hn hI
    exact ih (by simp only [size_garnerStep]; omega) (garnerStep_spec C L' r hr a hf i hi hn hI)
  | case2 a hf i hi =>
    intro _ hI l hl t ht
    exact hI.1 l (by omega) t ht

public theorem copyAt_dg (res s : A) (o : USize) (ho : o.toNat + LA.size s ≤ LA.size res) :
    ∀ y, dg (copyAt res s o) y =
      if o.toNat ≤ y ∧ y < o.toNat + LA.size s then dg s (y - o.toNat) else dg res y := by
  intro y
  simp only [copyAt, ite_eq_left ho, dg]
  rw [R.get_copyIn _ _ _ _ _ _ ho (by omega)]
  split <;> simp

public theorem convAll_dg (x : A) (xo nx : USize) (hx hxf) (y : A) (yo ny : USize) (hy hyf)
    (sq : Bool) (bits bw cx cy : USize) (k : Nat) (half : USize) (hL h1) (r : Nat)
    (hcn : ∀ i < r, LA.size (convPrime (A := A) i x xo nx hx hxf y yo ny hy hyf sq bits bw cx cy k
      half hL h1) = 2 * half.toNat) (m : Nat) :
    ∀ res : A, m ≤ r → r * (2 * half.toNat) ≤ LA.size res → Fits res → ∀ z,
      dg (convAll x xo nx hx hxf y yo ny hy hyf sq bits bw cx cy k half hL h1 r res m) z =
        if (r - m) * (2 * half.toNat) ≤ z ∧ z < r * (2 * half.toNat) then
          dg (convPrime (A := A) (z / (2 * half.toNat)) x xo nx hx hxf y yo ny hy hyf sq bits bw cx cy
            k half hL h1) (z % (2 * half.toNat))
        else dg res z := by
  induction m with
  | zero =>
    intro res _ _ _ z
    simp only [convAll, Nat.sub_zero]
    rw [ite_eq_right (by omega)]
  | succ m ih =>
    intro res hm hn hrf z
    have hsz := hrf.size_lt
    have e2 : (half + half).toNat = 2 * half.toNat := by
      rw [toNat_add_of_lt_size (by have := maxBytes_lt; omega)]; omega
    have hL0 : 0 < 2 * half.toNat := by omega
    have hcp := hcn (r - (m + 1)) (by omega)
    have ho : (USize.ofNat (r - (m + 1)) * (half + half)).toNat = (r - (m + 1)) * (2 * half.toNat) := by
      have : (r - (m + 1)) * (2 * half.toNat) ≤ r * (2 * half.toNat) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [usize_ofNat_mul _ _ (by rw [e2]; omega), e2]
    have hblk : (r - (m + 1)) * (2 * half.toNat) + 2 * half.toNat ≤ r * (2 * half.toNat) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    simp only [convAll]
    rw [ih _ (by omega) (by simp only [size_copyAt]; omega)
      (by unfold Fits; rw [size_copyAt]; exact hrf) z,
      copyAt_dg _ _ _ (by rw [ho, hcp]; omega), ho, hcp]
    generalize hLd : 2 * half.toNat = L at *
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
