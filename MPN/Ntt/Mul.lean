/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais, Kim Morrison
-/
module

public import MPN.Ntt.Trunc

/-!
# The product by the transforms

From the proofs of Kim Morrison's draft of big numbers for Lean core.
-/

set_option linter.unusedSectionVars false

namespace MPN

namespace Ntt

public theorem le_two_pow_clog2 (n : Nat) : n ≤ 2 ^ clog2 n := by
  unfold clog2
  split
  · simp; omega
  · have := Nat.lt_log2_self (n := n - 1); omega

public theorem nttCount_spec (w n b : Nat) (hb : 0 < b) :
    w * n ≤ nttCount w n b * b ∧ nttCount w n b * b ≤ w * n + b - 1 ∧
      (0 < w * n → 0 < nttCount w n b) := by
  unfold nttCount
  have h1 := Nat.div_add_mod (w * n + b - 1) b
  have h2 := Nat.mod_lt (w * n + b - 1) hb
  rw [Nat.mul_comm] at h1
  refine ⟨by omega, by omega, fun hn => Nat.div_pos (by omega) hb⟩

public theorem coefN_le (X b c u : Nat) : coefN X b c u ≤ 2 ^ b - 1 := by
  unfold coefN; split
  · have := Nat.mod_lt (X / 2 ^ (b * u)) (Nat.two_pow_pos b); omega
  · omega

public theorem pev_mul_left (f : Nat → Nat) (c x n : Nat) :
    pev (fun u => c * f u) x n = c * pev f x n := by
  induction n with
  | zero => simp [pev]
  | succ n ih => simp only [pev, ih]; grind

public theorem pev_zero_fun (x n : Nat) : pev (fun _ => 0) x n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pev, ih]

public theorem coefN_pev (X b c : Nat) (hX : X < 2 ^ (b * c)) : pev (coefN X b c) (2 ^ b) c = X := by
  rw [pev_congr (2 ^ b) c (g := fun i => X / 2 ^ (b * i) % 2 ^ b) (fun t ht => by
    simp only [coefN, ite_eq_left ht]), ← pev_coeffs, Nat.mod_eq_of_lt hX]

public theorem prod_pev (X Y b cx cy : Nat) (hX : X < 2 ^ (b * cx)) (hY : Y < 2 ^ (b * cy))
    (hcy : 0 < cy) :
    X * Y = pev (pconv (coefN X b cx) (coefN Y b cy) cy) (2 ^ b) (cx + cy - 1) := by
  rw [← pev_pconv _ _ _ cx _ (fun t ht => by simp only [coefN]; rw [ite_eq_right (by omega)]) cy
    (by omega), coefN_pev X b cx hX, coefN_pev Y b cy hY]

variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L] [N : NttOps A L]

public theorem nttFits_spec {na nb r k b : Nat} (h : nttFits A na nb r k b = true) :
    3 ≤ r ∧ r ≤ N.count ∧ 2 ≤ k ∧ k ≤ N.maxK ∧ 0 < b ∧ b ≤ LA.w + N.lgMin ∧
      nttCount LA.w na b + nttCount LA.w nb b ≤ 2 ^ k + 1 ∧
      2 * b + clog2 (nttCount LA.w nb b) + 1 ≤ N.lgProd * r := by
  simp only [nttFits, Nat.one_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

public theorem ntt3Fits_spec {na nb r k b : Nat} (h : ntt3Fits A na nb r k b = true) :
    3 ≤ r ∧ r ≤ N.count ∧ 4 ≤ k ∧ k ≤ N.maxK ∧ 0 < b ∧ b ≤ LA.w + N.lgMin ∧
      nttCount LA.w na b + nttCount LA.w nb b ≤ 3 * 2 ^ (k - 2) + 1 ∧
      2 * b + clog2 (nttCount LA.w nb b) + 1 ≤ N.lgProd * r := by
  simp only [ntt3Fits, Nat.one_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

public theorem pconv_lt_PP (X Y b cx cy r : Nat) (hr : 3 ≤ r) (hrc : r ≤ N.count)
    (hb : 2 * b + clog2 cy + 1 ≤ N.lgProd * r) (t : Nat) :
    pconv (coefN X b cx) (coefN Y b cy) cy t < primeProd A N.P r := by
  have h1 := pconv_le (coefN X b cx) (coefN Y b cy) (2 ^ b - 1) (coefN_le X b cx) (coefN_le Y b cy)
    cy t
  have h2 : cy * ((2 ^ b - 1) * (2 ^ b - 1)) ≤ 2 ^ clog2 cy * (2 ^ b * 2 ^ b) :=
    Nat.mul_le_mul (le_two_pow_clog2 cy) (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
  have h3 : 2 ^ clog2 cy * (2 ^ b * 2 ^ b) ≤ 2 ^ (N.lgProd * r - 1) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have := N.prod_gt r hr hrc
  omega

public theorem hsum_gv (C : Nat → Nat) (x cnt r : Nat) :
    hsum A (fun l => pev (fun u => gv A (C u) l) x cnt) r = pev (fun u => gS A (C u) r) x cnt := by
  induction r with
  | zero => simp [hsum, gS, pev_zero_fun]
  | succ r ih =>
    rw [hsum, ih, ← pev_mul_left, ← pev_add]
    rfl

public theorem hsum_congr {V V' : Nat → Nat} (r : Nat) (h : ∀ l < r, V l = V' l) :
    hsum A V r = hsum A V' r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [hsum, hsum, ih (fun l hl => h l (by omega)), h r (by omega)]

public theorem val_lt_of_count (x : A) (xo nx b : Nat) (hb : 0 < b) :
    LimbArray.valAt x xo nx < 2 ^ (b * nttCount LA.w nx b) := by
  have h1 := LimbArray.valAt_lt x xo nx
  have := (nttCount_spec LA.w nx b hb).1
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm b]; omega))

public theorem vall_zeros (n : Nat) : vall (R.zeros (A := A) n) = 0 :=
  LimbArray.valAt_eq_zero _ fun i _ _ => R.val_get_zeros n i

public theorem nttMul_core (x : A) (xo nx : USize) (hx hxf) (y : A) (yo ny : USize) (hy hyf)
    (sq : Bool) (bits bw cx cy : USize) (k : Nat) (half : USize) (hL h1) (r : Nat)
    (z0 : A) (hz0f) (hgf) (cnt : USize) (out : A) (hof)
    (hk2 : 2 ≤ k) (hk : k ≤ N.maxK) (hhalf : half.toNat = 2 ^ (k - 1))
    (hb0 : 0 < bits.toNat) (hb : bits.toNat ≤ LA.w + N.lgMin) (hbw : bw.toNat = bits.toNat)
    (hcxy : cx.toNat + cy.toNat ≤ 2 * half.toNat + 1) (hcx : cx.toNat ≤ 2 * half.toNat)
    (hcy : cy.toNat ≤ 2 * half.toNat)
    (hsx : cx.toNat * bw.toNat < USize.size) (hsy : cy.toNat * bw.toNat < USize.size)
    (hsq : sq = true → LimbArray.valAt x xo.toNat nx.toNat = LimbArray.valAt y yo.toNat ny.toNat ∧
      cx = cy)
    (hr3 : 3 ≤ r) (hrc : r ≤ N.count) (hz0 : r * (2 * half.toNat) ≤ LA.size z0)
    (hbits : 2 * bits.toNat + clog2 cy.toNat + 1 ≤ N.lgProd * r)
    (hcnt : cnt.toNat = cx.toNat + cy.toNat - 1) (hcy0 : 0 < cy.toNat)
    (hX : LimbArray.valAt x xo.toNat nx.toNat < 2 ^ (bits.toNat * cx.toNat))
    (hY : LimbArray.valAt y yo.toNat ny.toNat < 2 ^ (bits.toNat * cy.toNat))
    (hs : bw.toNat * cnt.toNat < USize.size) (hout : vall out = 0)
    (hW : LimbArray.valAt x xo.toNat nx.toNat * LimbArray.valAt y yo.toNat ny.toNat <
      2 ^ (LA.w * LA.size out)) :
    vall (hornerAll (garnerAll (convAll x xo nx hx hxf y yo ny hy hyf sq bits bw cx cy k half hL h1
      r z0 r) hz0f (half + half) r 0) hgf (half + half) cnt bw out hof r) =
        LimbArray.valAt x xo.toNat nx.toNat * LimbArray.valAt y yo.toNat ny.toNat := by
  have eL : (half + half).toNat = 2 * half.toNat := by
    rw [toNat_add_of_lt_size (by have := maxBytes_lt; omega)]; omega
  have hL0 : 0 < 2 * half.toNat := by omega
  have hcs := fun i (hi : i < r) => convPrime_spec (A := A) i (by omega) x xo nx hx hxf y yo ny hy
    hyf sq bits bw cx cy k half hL h1 hk2 hk hhalf hb0 hb hbw hcxy hcx hcy hsx hsy hsq
  have hz0f' : Fits z0 := by
    have := hz0f; unfold Fits at this ⊢; rw [size_convAll] at this; exact this
  have hcd := convAll_dg x xo nx hx hxf y yo ny hy hyf sq bits bw cx cy k half hL h1 r
    (fun i hi => (hcs i hi).1) r z0 (Nat.le_refl _) hz0 hz0f'
  generalize hC : (fun t => pconv (coefN (LimbArray.valAt x xo.toNat nx.toNat) bits.toNat cx.toNat)
    (coefN (LimbArray.valAt y yo.toNat ny.toNat) bits.toNat cy.toNat) cy.toNat t) = C
  have hblk : ∀ l < r, ∀ t < 2 * half.toNat,
      dg (convAll x xo nx hx hxf y yo ny hy hyf sq bits bw cx cy k half hL h1 r z0 r)
        (l * (2 * half.toNat) + t) =
      dg (convPrime (A := A) l x xo nx hx hxf y yo ny hy hyf sq bits bw cx cy k half hL h1) t := by
    intro l hl t ht
    have hlr : (l + 1) * (2 * half.toNat) ≤ r * (2 * half.toNat) := Nat.mul_le_mul_right _ hl
    rw [Nat.succ_mul] at hlr
    rw [hcd, Nat.sub_self, Nat.zero_mul, ite_eq_left (by omega),
      Nat.mul_comm l, Nat.mul_add_div hL0, Nat.div_eq_of_lt ht, Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt ht]
  have hG : GarnerInv A C (2 * half.toNat) r
      (convAll x xo nx hx hxf y yo ny hy hyf sq bits bw cx cy k half hL h1 r z0 r) 0 := by
    refine ⟨fun l hl => absurd hl (Nat.not_lt_zero _), fun l _ hl t ht => ?_⟩
    rw [hblk l hl t ht, ← hC]
    exact (hcs l hl).2 t ht
  have hAn : LA.size (convAll x xo nx hx hxf y yo ny hy hyf sq bits bw cx cy k half hL h1 r z0 r) =
      LA.size z0 := size_convAll ..
  generalize convAll x xo nx hx hxf y yo ny hy hyf sq bits bw cx cy k half hL h1 r z0 r = Z
    at hG hAn hz0f hgf ⊢
  have hga := garnerAll_spec C (half + half) r hrc Z hz0f 0 (by rw [eL, hAn]; exact hz0)
    (by rw [eL]; exact hG)
  rw [eL] at hga
  rw [hornerAll_spec _ _ _ _ _ r (by rw [size_garnerAll, eL, hAn]; exact hz0)
    (by rw [hcnt, eL]; omega) hs r out hof (Nat.le_refl _), hout, Nat.zero_mul, Nat.zero_add, eL]
  rw [hsum_congr r (V' := fun l => pev (fun u => gv A (C u) l) (2 ^ bw.toNat) cnt.toNat)
    (fun l hl => pev_congr _ _ (fun u hu => hga l hl u (by rw [hcnt] at hu; omega))), hsum_gv,
    pev_congr _ _ (g := C) (fun u _ => by
      rw [gS_eq, Nat.mod_eq_of_lt (by rw [← hC]; exact pconv_lt_PP _ _ _ _ _ r hr3 hrc hbits u)]),
    hcnt, hbw, ← hC, ← prod_pev _ _ _ _ _ hX hY hcy0, Nat.mod_eq_of_lt hW]

public theorem nttMul3_core (x : A) (xo nx : USize) (hx hxf) (y : A) (yo ny : USize) (hy hyf)
    (sq : Bool) (bits bw : USize) (k : Nat) (half : USize) (hL h1) (r : Nat) (L3 : USize)
    (z0 : A) (hz0f hgf) (cnt : USize) (out : A) (hof) (cx cy : Nat)
    (hk4 : 4 ≤ k) (hk : k ≤ N.maxK) (hhalf : half.toNat = 2 ^ (k - 1))
    (hL3 : L3.toNat = 3 * 2 ^ (k - 2))
    (hb0 : 0 < bits.toNat) (hb : bits.toNat ≤ LA.w + N.lgMin) (hbw : bw.toNat = bits.toNat)
    (hsz : 3 * (half.toNat / 2) * bw.toNat < USize.size)
    (hcxy : cx + cy ≤ 3 * 2 ^ (k - 2) + 1) (hcx : cx ≤ 3 * 2 ^ (k - 2)) (hcy : cy ≤ 3 * 2 ^ (k - 2))
    (hsq : sq = true → LimbArray.valAt x xo.toNat nx.toNat = LimbArray.valAt y yo.toNat ny.toNat ∧
      cx = cy)
    (hr3 : 3 ≤ r) (hrc : r ≤ N.count) (hz0 : r * L3.toNat ≤ LA.size z0)
    (hbits : 2 * bits.toNat + clog2 cy + 1 ≤ N.lgProd * r)
    (hcnt : cnt.toNat = cx + cy - 1) (hcy0 : 0 < cy)
    (hX : LimbArray.valAt x xo.toNat nx.toNat < 2 ^ (bits.toNat * cx))
    (hY : LimbArray.valAt y yo.toNat ny.toNat < 2 ^ (bits.toNat * cy))
    (hs : bw.toNat * cnt.toNat < USize.size) (hout : vall out = 0)
    (hW : LimbArray.valAt x xo.toNat nx.toNat * LimbArray.valAt y yo.toNat ny.toNat <
      2 ^ (LA.w * LA.size out)) :
    vall (hornerAll (garnerAll (convAll3 x xo nx hx hxf y yo ny hy hyf sq bits bw k half hL h1 r L3
      z0 r) hz0f L3 r 0) hgf L3 cnt bw out hof r) =
        LimbArray.valAt x xo.toNat nx.toNat * LimbArray.valAt y yo.toNat ny.toNat := by
  have hL0 : 0 < L3.toNat := by rw [hL3]; have := Nat.two_pow_pos (k - 2); omega
  have hcs := fun i (hi : i < r) => convPrime3_spec (A := A) i (by omega) x xo nx hx hxf y yo ny hy
    hyf sq bits bw k half hL h1 cx cy hk4 hk hhalf hb0 hb hbw hsz hcxy hcx hcy hX hY hsq
  have hz0f' : Fits z0 := by
    have := hz0f; unfold Fits at this ⊢; rw [size_convAll3] at this; exact this
  have hcd := convAll3_dg x xo nx hx hxf y yo ny hy hyf sq bits bw k half hL h1 r L3 hL0
    (fun i hi => by rw [hL3]; exact (hcs i hi).1) r z0 (Nat.le_refl _) hz0 hz0f'
  generalize hC : (fun t => pconv (coefN (LimbArray.valAt x xo.toNat nx.toNat) bits.toNat cx)
    (coefN (LimbArray.valAt y yo.toNat ny.toNat) bits.toNat cy) cy t) = C
  have hblk : ∀ l < r, ∀ t < L3.toNat,
      dg (convAll3 x xo nx hx hxf y yo ny hy hyf sq bits bw k half hL h1 r L3 z0 r)
        (l * L3.toNat + t) =
      dg (convPrime3 (A := A) l x xo nx hx hxf y yo ny hy hyf sq bits bw k half hL h1) t := by
    intro l hl t ht
    have hlr : (l + 1) * L3.toNat ≤ r * L3.toNat := Nat.mul_le_mul_right _ hl
    rw [Nat.succ_mul] at hlr
    rw [hcd, Nat.sub_self, Nat.zero_mul, ite_eq_left (by omega),
      Nat.mul_comm l, Nat.mul_add_div hL0, Nat.div_eq_of_lt ht, Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt ht]
  have hG : GarnerInv A C L3.toNat r
      (convAll3 x xo nx hx hxf y yo ny hy hyf sq bits bw k half hL h1 r L3 z0 r) 0 := by
    refine ⟨fun l hl => absurd hl (Nat.not_lt_zero _), fun l _ hl t ht => ?_⟩
    rw [hblk l hl t ht, ← hC]
    exact (hcs l hl).2 t (by rw [← hL3]; exact ht)
  have hAn : LA.size (convAll3 x xo nx hx hxf y yo ny hy hyf sq bits bw k half hL h1 r L3 z0 r) =
      LA.size z0 := size_convAll3 ..
  generalize convAll3 x xo nx hx hxf y yo ny hy hyf sq bits bw k half hL h1 r L3 z0 r = Z
    at hG hAn hz0f hgf ⊢
  have hga := garnerAll_spec C L3 r hrc Z hz0f 0 (by rw [hAn]; exact hz0) hG
  rw [hornerAll_spec _ _ _ _ _ r (by rw [size_garnerAll, hAn]; exact hz0)
    (by rw [hcnt, hL3]; omega) hs r out hof (Nat.le_refl _), hout, Nat.zero_mul, Nat.zero_add]
  rw [hsum_congr r (V' := fun l => pev (fun u => gv A (C u) l) (2 ^ bw.toNat) cnt.toNat)
    (fun l hl => pev_congr _ _ (fun u hu => hga l hl u (by rw [hcnt] at hu; rw [hL3]; omega))),
    hsum_gv,
    pev_congr _ _ (g := C) (fun u _ => by
      rw [gS_eq, Nat.mod_eq_of_lt (by rw [← hC]; exact pconv_lt_PP _ _ _ _ _ r hr3 hrc hbits u)]),
    hcnt, hbw, ← hC, ← prod_pev _ _ _ _ _ hX hY hcy0, Nat.mod_eq_of_lt hW]

public theorem maxBytes_mul16 : maxBytes * 16 = USize.size := by
  have : USize.size = 2 ^ System.Platform.numBits := rfl
  rcases System.Platform.numBits_eq with h | h <;> simp [maxBytes, this, h]

/-- The product by the transforms, when it is defined, has `nx + ny` limbs and the product value. -/
public theorem nttMul_spec (x : A) (xo nx : USize) (hx hxf) (y : A) (yo ny : USize) (hy hyf)
    (sq : Bool) (res : A) (hnx : 0 < nx.toNat) (hny : 0 < ny.toNat)
    (hsq : sq = true → nx = ny ∧
      LimbArray.valAt x xo.toNat nx.toNat = LimbArray.valAt y yo.toNat ny.toNat)
    (h : nttMul x xo nx hx hxf y yo ny hy hyf sq = some res) :
    LA.size res = nx.toNat + ny.toNat ∧
      vall res = LimbArray.valAt x xo.toNat nx.toNat * LimbArray.valAt y yo.toNat ny.toNat := by
  have hm16 := maxBytes_mul16
  have hw64 := N.w_le
  have hw2 := R.w_ge
  have hlm := N.lgMin_le
  have hW : LimbArray.valAt x xo.toNat nx.toNat * LimbArray.valAt y yo.toNat ny.toNat <
      2 ^ (LA.w * (nx.toNat + ny.toNat)) := by
    rw [Nat.mul_add, Nat.pow_add]
    exact Nat.mul_lt_mul'' (LimbArray.valAt_lt ..) (LimbArray.valAt_lt ..)
  unfold nttMul at h
  generalize hP : nttParams A nx.toNat ny.toNat = P at h
  obtain ⟨r, k, b, tr⟩ := P
  dsimp only at h
  cases tr with
  | true =>
    simp only [ite_true] at h
    split at h
    · rename_i hf
      injection h with h
      subst h
      obtain ⟨hr3, hrc, hk4, hkm, hb0, hbw, hcnt, hbits⟩ := ntt3Fits_spec hf.1
      have hxy8 := hf.2.2
      have hkr := hf.2.1
      obtain ⟨cx1, cx2, cx3⟩ := nttCount_spec LA.w nx.toNat b hb0
      obtain ⟨cy1, cy2, cy3⟩ := nttCount_spec LA.w ny.toNat b hb0
      have cx0 := cx3 (Nat.mul_pos (by omega) hnx)
      have cy0 := cy3 (Nat.mul_pos (by omega) hny)
      have hX := val_lt_of_count x xo.toNat nx.toNat b hb0
      have hY := val_lt_of_count y yo.toNat ny.toNat b hb0
      generalize hcx : nttCount LA.w nx.toNat b = cx at *
      generalize hcy : nttCount LA.w ny.toNat b = cy at *
      have hwn : LA.w * nx.toNat ≤ 64 * nx.toNat := Nat.mul_le_mul_right _ hw64
      have hwn' : LA.w * ny.toNat ≤ 64 * ny.toNat := Nat.mul_le_mul_right _ hw64
      have hcxs : cx < USize.size := by
        have : cx ≤ cx * b := Nat.le_mul_of_pos_right _ hb0
        omega
      have hcys : cy < USize.size := by
        have : cy ≤ cy * b := Nat.le_mul_of_pos_right _ hb0
        omega
      have hk2 : 2 ^ k = 4 * 2 ^ (k - 2) := by
        have : 2 ^ k = 2 ^ (k - 2) * 2 * 2 := by
          rw [← Nat.pow_succ, ← Nat.pow_succ]; congr 1; omega
        omega
      have hk1 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
        rw [show k - 1 = k - 2 + 1 by omega, Nat.pow_succ]; omega
      have hkr' : 2 ^ k ≤ 2 ^ k * r := Nat.le_mul_of_pos_right _ (by omega)
      have ehalf : (pow2USize (k - 1)).toNat = 2 ^ (k - 1) :=
        pow2USize_toNat _ (by have := maxBytes_lt; omega)
      have e2 : (pow2USize (k - 2)).toNat = 2 ^ (k - 2) :=
        pow2USize_toNat _ (by have := maxBytes_lt; omega)
      have eL3 : (3 * pow2USize (k - 2)).toNat = 3 * 2 ^ (k - 2) := by
        rw [USize.toNat_mul, e2, show (3 : USize).toNat = 3 from usize_lit_toNat 3 (by decide)]
        exact Nat.mod_eq_of_lt (by rw [← USize.size_eq_two_pow]; omega)
      have ebw : b.toUSize.toNat = b := USize.toNat_ofNat_of_lt' (by omega)
      refine ⟨by rw [size_hornerAll, R.size_zeros], ?_⟩
      apply nttMul3_core (cx := cx) (cy := cy)
      · omega
      · omega
      · exact ehalf
      · exact eL3
      · rw [ebw]; exact hb0
      · rw [ebw]; exact hbw
      · rfl
      · rw [ehalf, hk1, ebw, Nat.mul_div_cancel_left _ (by decide)]
        have : 3 * 2 ^ (k - 2) * b ≤ 3 * 2 ^ (k - 2) * 128 := Nat.mul_le_mul_left _ (by omega)
        omega
      · omega
      · omega
      · omega
      · intro hs
        obtain ⟨e1, e2⟩ := hsq hs
        subst e1
        exact ⟨e2, by rw [← hcx, ← hcy]⟩
      · exact hr3
      · exact hrc
      · rw [R.size_zeros, eL3, hk2, Nat.mul_comm (4 * 2 ^ (k - 2)) r]
        exact Nat.mul_le_mul_left r (by omega)
      · rw [ebw]; exact hbits
      · exact USize.toNat_ofNat_of_lt' (by omega)
      · exact cy0
      · rw [ebw]; exact hX
      · rw [ebw]; exact hY
      · rw [ebw, USize.toNat_ofNat_of_lt' (by omega)]
        have : b * (cx + cy - 1) ≤ cx * b + cy * b := by
          rw [Nat.mul_sub, Nat.mul_add]; rw [Nat.mul_comm b cx, Nat.mul_comm b cy]; omega
        omega
      · exact vall_zeros _
      · rw [R.size_zeros]; exact hW
    · contradiction
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    split at h
    · rename_i hf
      injection h with h
      subst h
      obtain ⟨hr3, hrc, hk2, hkm, hb0, hbw, hcnt, hbits⟩ := nttFits_spec hf.1
      have hxy8 := hf.2.2
      have hkr := hf.2.1
      obtain ⟨cx1, cx2, cx3⟩ := nttCount_spec LA.w nx.toNat b hb0
      obtain ⟨cy1, cy2, cy3⟩ := nttCount_spec LA.w ny.toNat b hb0
      have cx0 := cx3 (Nat.mul_pos (by omega) hnx)
      have cy0 := cy3 (Nat.mul_pos (by omega) hny)
      have hX := val_lt_of_count x xo.toNat nx.toNat b hb0
      have hY := val_lt_of_count y yo.toNat ny.toNat b hb0
      obtain ⟨cx, hcx⟩ : ∃ cx, nttCount LA.w nx.toNat b = cx := ⟨_, rfl⟩
      obtain ⟨cy, hcy⟩ : ∃ cy, nttCount LA.w ny.toNat b = cy := ⟨_, rfl⟩
      rw [hcx] at cx1 cx2 cx0 hX hcnt
      rw [hcy] at cy1 cy2 cy0 hY hcnt hbits
      have hwn : LA.w * nx.toNat ≤ 64 * nx.toNat := Nat.mul_le_mul_right _ hw64
      have hwn' : LA.w * ny.toNat ≤ 64 * ny.toNat := Nat.mul_le_mul_right _ hw64
      have hcxs : cx < USize.size := by
        have : cx ≤ cx * b := Nat.le_mul_of_pos_right _ hb0
        omega
      have hcys : cy < USize.size := by
        have : cy ≤ cy * b := Nat.le_mul_of_pos_right _ hb0
        omega
      have hk1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        rw [← Nat.pow_succ']; congr 1; omega
      have hkr' : 2 ^ k ≤ 2 ^ k * r := Nat.le_mul_of_pos_right _ (by omega)
      have ehalf : (pow2USize (k - 1)).toNat = 2 ^ (k - 1) :=
        pow2USize_toNat _ (by have := maxBytes_lt; omega)
      have ebw : b.toUSize.toNat = b := USize.toNat_ofNat_of_lt' (by omega)
      have ecx : (nttCount LA.w nx.toNat b).toUSize.toNat = cx := by
        rw [hcx]; exact USize.toNat_ofNat_of_lt' hcxs
      have ecy : (nttCount LA.w ny.toNat b).toUSize.toNat = cy := by
        rw [hcy]; exact USize.toNat_ofNat_of_lt' hcys
      refine ⟨by rw [size_hornerAll, R.size_zeros], ?_⟩
      apply nttMul_core
      · omega
      · omega
      · exact ehalf
      · rw [ebw]; exact hb0
      · rw [ebw]; exact hbw
      · rfl
      · rw [ecx, ecy, ehalf]; omega
      · rw [ecx, ehalf]; omega
      · rw [ecy, ehalf]; omega
      · rw [ecx, ebw]; omega
      · rw [ecy, ebw]; omega
      · intro hs
        obtain ⟨e1, e2⟩ := hsq hs
        refine ⟨e2, ?_⟩
        subst e1
        rfl
      · exact hr3
      · exact hrc
      · rw [R.size_zeros, ehalf, ← hk1, Nat.mul_comm]; exact Nat.le_refl _
      · rw [ebw, ecy]; exact hbits
      · rw [ecx, ecy, hcx, hcy]; exact USize.toNat_ofNat_of_lt' (by omega)
      · rw [ecy]; exact cy0
      · rw [ebw, ecx]; exact hX
      · rw [ebw, ecy]; exact hY
      · rw [ebw, hcx, hcy, USize.toNat_ofNat_of_lt' (by omega)]
        have : b * (cx + cy - 1) ≤ cx * b + cy * b := by
          rw [Nat.mul_sub, Nat.mul_add]; rw [Nat.mul_comm b cx, Nat.mul_comm b cy]; omega
        omega
      · exact vall_zeros _
      · rw [R.size_zeros]; exact hW
    · contradiction

end Ntt

end MPN
