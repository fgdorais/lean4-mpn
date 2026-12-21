/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais, Kim Morrison
-/
module

public import MPN.Ntt.Crt

/-!
# Horner's rule over the primes: the product from the Garner digits

From the proofs of Kim Morrison's draft of big numbers for Lean core.
-/

set_option linter.unusedSectionVars false

namespace MPN

namespace Ntt

variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L]

variable (A) in
public theorem mod_add_pow (V c o n : Nat) (hV : V < 2 ^ (LA.w * n)) (ho : n ≤ o) :
    (V + c * 2 ^ (LA.w * o)) % 2 ^ (LA.w * n) = V := by
  rw [show LA.w * o = LA.w * n + LA.w * (o - n) by rw [← Nat.mul_add]; congr 1; omega, Nat.pow_add,
    ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ (LA.w * n)), Nat.mul_assoc, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hV]

/-- The value of all the limbs of `a`. -/
@[expose] public def vall (a : A) : Nat := LimbArray.valAt a 0 (LA.size a)

public theorem vall_lt (a : A) : vall a < 2 ^ (LA.w * LA.size a) := LimbArray.valAt_lt ..

public theorem valAt_split (a : A) (j n : Nat) (hj : j < n) :
    LimbArray.valAt a 0 n = LimbArray.valAt a 0 j +
      2 ^ (LA.w * j) * (dg a j + 2 ^ LA.w * LimbArray.valAt a (j + 1) (n - j - 1)) := by
  rw [show n = j + ((n - j - 1) + 1) by omega, LimbArray.valAt_add, LimbArray.valAt_succ]
  simp only [Nat.zero_add, dg, show j + (n - j - 1 + 1) - j - 1 = n - j - 1 by omega]

public theorem vall_uset (a : A) (j : USize) (v : L) (h : j.toNat < LA.size a) :
    vall (R.uset a j v h) + dg a j.toNat * 2 ^ (LA.w * j.toNat) =
      vall a + LA.val v * 2 ^ (LA.w * j.toNat) := by
  simp only [vall, R.size_uset]
  rw [valAt_split _ _ _ h, valAt_split a _ _ h,
    WordArray.valAt_uset_of _ _ _ _ 0 j.toNat (Or.inr (by omega)),
    WordArray.valAt_uset_of _ _ _ _ (j.toNat + 1) _ (Or.inl (by omega)), dg_uset, ite_eq_left rfl]
  generalize LimbArray.valAt a 0 j.toNat = X
  generalize LimbArray.valAt a (j.toNat + 1) (LA.size a - j.toNat - 1) = Y
  generalize 2 ^ (LA.w * j.toNat) = B
  grind

public theorem carry_val (x c : L) :
    LA.val (R.ofBool (R.ltB (R.add x c) c) : L) = (LA.val x + LA.val c) / 2 ^ LA.w := by
  have := LA.val_lt x; have := LA.val_lt c
  rw [R.val_ofBool]
  split
  · rename_i h
    rw [R.ltB_iff, R.val_add] at h
    have : 2 ^ LA.w ≤ LA.val x + LA.val c := by
      apply Nat.le_of_not_lt; intro hc; rw [Nat.mod_eq_of_lt hc] at h; omega
    rw [Nat.div_eq_of_lt_le] <;> omega
  · rename_i h
    rw [R.ltB_iff, R.val_add] at h
    have : LA.val x + LA.val c < 2 ^ LA.w := by
      apply Nat.lt_of_not_le; intro hc
      rw [show LA.val x + LA.val c = (LA.val x + LA.val c - 2 ^ LA.w) + 2 ^ LA.w by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      omega
    rw [Nat.div_eq_of_lt this]

public theorem carryLoop_spec (out : A) (hf) (o : USize) (carry : L) :
    vall (carryLoop out hf o carry) =
      (vall out + LA.val carry * 2 ^ (LA.w * o.toNat)) % 2 ^ (LA.w * LA.size out) := by
  fun_induction carryLoop out hf o carry with
  | case1 out hf o carry h0 =>
    rw [(R.isZero_iff _).mp h0, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt (vall_lt out)]
  | case2 out hf o carry h0 h ho s ih =>
    rw [ih, R.size_uset, hf.succ (by omega)]
    have e1 := vall_uset out o s ho
    have e2 : LA.val s = (dg out o.toNat + LA.val carry) % 2 ^ LA.w := by
      simp only [s, R.val_add, val_uget]
    have e3 := carry_val (A := A) (R.uget out o ho) carry
    rw [val_uget] at e3
    simp only [s] at e3 ⊢
    rw [e3]
    have key : vall (R.uset out o (R.add (R.uget out o ho) carry) ho) +
        (dg out o.toNat + LA.val carry) / 2 ^ LA.w * 2 ^ (LA.w * (o.toNat + 1)) =
        vall out + LA.val carry * 2 ^ (LA.w * o.toNat) := by
      have hd := Nat.div_add_mod (dg out o.toNat + LA.val carry) (2 ^ LA.w)
      rw [show LA.w * (o.toNat + 1) = LA.w * o.toNat + LA.w by rw [Nat.mul_succ], Nat.pow_add]
      rw [← e2] at hd
      generalize (2 : Nat) ^ (LA.w * o.toNat) = B at *
      generalize (dg out o.toNat + LA.val carry) / 2 ^ LA.w = q at *
      generalize LA.val s = S at *
      generalize vall (R.uset out o (R.add (R.uget out o ho) carry) ho) = V' at *
      have h2 : (dg out o.toNat + LA.val carry) * B = (2 ^ LA.w * q + S) * B := by rw [hd]
      grind
    rw [key]
  | case3 out hf o carry h0 h =>
    have : LA.size out ≤ o.toNat := by
      have := not_lt_toNat h
      rw [hf.usz_toNat] at this; exact this
    rw [mod_add_pow A _ _ _ _ (vall_lt out) this]

public theorem arith2 {V2 V1 V0 d d1 lo hi s1 s2 c1 c2 B W : Nat}
    (v2 : V2 + d1 * (B * W) = V1 + s2 * (B * W)) (v1 : V1 + d * B = V0 + s1 * B)
    (hd1 : s1 + W * c1 = d + lo) (hd2 : s2 + W * c2 = d1 + hi + c1) :
    V2 + c2 * (B * W * W) = V0 + (lo + W * hi) * B := by
  have k1 : (s1 + W * c1) * B = (d + lo) * B := by rw [hd1]
  have k2 : (s2 + W * c2) * (B * W) = (d1 + hi + c1) * (B * W) := by rw [hd2]
  grind

public theorem addTwo_spec (out : A) (hf) (v : USize) (lo hi : L) :
    vall (addTwo out hf v lo hi) =
      (vall out + (LA.val lo + 2 ^ LA.w * LA.val hi) * 2 ^ (LA.w * v.toNat)) %
        2 ^ (LA.w * LA.size out) := by
  have hsz := hf.size_lt
  have pw : (2 : Nat) ^ (LA.w * (v.toNat + 1)) = 2 ^ (LA.w * v.toNat) * 2 ^ LA.w := by
    rw [Nat.mul_succ, Nat.pow_add]
  unfold addTwo
  split
  · rename_i h
    have hv := hf.lt h
    have e1 : (v + 1).toNat = v.toNat + 1 := hf.succ (by omega)
    have q := R.val_addC (R.uget out v hv) lo R.zero
    rw [val_uget, R.val_zero, Nat.add_zero] at q
    have v1 := vall_uset out v (R.addC (R.uget out v hv) lo R.zero).1 hv
    dsimp only
    split
    · rename_i h1
      have hw1 := (hf.uset v (R.addC (R.uget out v hv) lo R.zero).1 hv).lt h1
      rw [R.size_uset, e1] at hw1
      have e2 : (v + 1 + 1).toNat = v.toNat + 1 + 1 := by
        rw [(hf.uset v (R.addC (R.uget out v hv) lo R.zero).1 hv).succ (by
          rw [R.size_uset, e1]; omega), e1]
      rw [carryLoop_spec, R.size_uset, R.size_uset, e2]
      have r := R.val_addC (R.uget (R.uset out v (R.addC (R.uget out v hv) lo R.zero).1 hv) (v + 1)
        ((hf.uset ..).lt h1)) hi (R.addC (R.uget out v hv) lo R.zero).2
      rw [val_uget, dg_uset, e1, ite_eq_right (by omega)] at r
      have v2 := vall_uset (R.uset out v (R.addC (R.uget out v hv) lo R.zero).1 hv) (v + 1)
        (R.addC (R.uget (R.uset out v (R.addC (R.uget out v hv) lo R.zero).1 hv) (v + 1)
          ((hf.uset ..).lt h1)) hi (R.addC (R.uget out v hv) lo R.zero).2).1 ((hf.uset ..).lt h1)
      rw [e1, dg_uset, ite_eq_right (by omega), pw] at v2
      have pw2 : (2 : Nat) ^ (LA.w * (v.toNat + 1 + 1)) =
          2 ^ (LA.w * v.toNat) * 2 ^ LA.w * 2 ^ LA.w := by
        rw [Nat.mul_succ, Nat.mul_succ, Nat.pow_add, Nat.pow_add]
      rw [pw2, arith2 v2 v1 q r]
    · rename_i h1
      have hn : LA.size out = v.toNat + 1 := by
        have := not_lt_toNat h1
        rw [(hf.uset ..).usz_toNat, R.size_uset, e1] at this; omega
      rw [hn]
      have key : vall out + (LA.val lo + 2 ^ LA.w * LA.val hi) * 2 ^ (LA.w * v.toNat) =
          vall (R.uset out v (R.addC (R.uget out v hv) lo R.zero).1 hv) +
            (LA.val hi + LA.val (R.addC (R.uget out v hv) lo R.zero).2) *
              2 ^ (LA.w * (v.toNat + 1)) := by
        rw [pw]
        generalize (2 : Nat) ^ (LA.w * v.toNat) = B at *
        have k1 : (dg out v.toNat + LA.val lo) * B = (LA.val (R.addC (R.uget out v hv) lo R.zero).1 +
            2 ^ LA.w * LA.val (R.addC (R.uget out v hv) lo R.zero).2) * B := by rw [q]
        grind
      rw [key, mod_add_pow A _ _ _ _ (by
        have := vall_lt (R.uset out v (R.addC (R.uget out v hv) lo R.zero).1 hv)
        rwa [R.size_uset, hn] at this) (Nat.le_refl _)]
  · rename_i h
    have : LA.size out ≤ v.toNat := by
      have := not_lt_toNat h
      rw [hf.usz_toNat] at this; exact this
    rw [mod_add_pow A _ _ _ _ (vall_lt out) this]

public theorem split_nat (w D s : Nat) (hD : D < 2 ^ w) (hs : s < w) :
    D * 2 ^ s % 2 ^ w + 2 ^ w * (D / 2 / 2 ^ (w - 1 - s)) = D * 2 ^ s := by
  rw [Nat.div_div_eq_div_mul, show 2 * 2 ^ (w - 1 - s) = 2 ^ (w - s) by
    rw [← Nat.pow_succ']; congr 1; omega]
  have e64 : (2 : Nat) ^ w = 2 ^ (w - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
  have hm := Nat.div_add_mod D (2 ^ (w - s))
  have hr := Nat.mod_lt D (Nat.two_pow_pos (w - s))
  generalize D / 2 ^ (w - s) = q at *
  generalize D % 2 ^ (w - s) = r at *
  subst hm
  have hrs : r * 2 ^ s < 2 ^ w := by
    rw [e64]; exact Nat.mul_lt_mul_of_pos_right hr (Nat.two_pow_pos s)
  rw [show (2 ^ (w - s) * q + r) * 2 ^ s = r * 2 ^ s + 2 ^ w * q by rw [e64]; grind,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrs]

public theorem split_shift (d : L) (pos : USize) :
    LA.val (R.shl d (R.ofUSize (pos % R.wU))) + 2 ^ LA.w *
      LA.val (R.shr (R.shr d R.one) (R.sub (R.ofUSize (R.wU - 1)) (R.ofUSize (pos % R.wU)))) =
      LA.val d * 2 ^ (pos.toNat % LA.w) := by
  have hw2 := R.w_ge
  have hlt := Nat.lt_two_pow_self (n := LA.w)
  have hsl : pos.toNat % LA.w < LA.w := Nat.mod_lt _ (by omega)
  have hshv : LA.val (R.ofUSize (pos % R.wU) : L) = pos.toNat % LA.w := by
    rw [R.val_ofUSize, USize.toNat_mod, R.toNat_wU]; exact Nat.mod_eq_of_lt (by omega)
  have hw1 : LA.val (R.ofUSize (R.wU - 1) : L) = LA.w - 1 := by
    rw [R.val_ofUSize, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by
      rw [R.toNat_wU]; simp; omega)), R.toNat_wU]
    simp only [USize.toNat_one]; exact Nat.mod_eq_of_lt (by omega)
  have hsub : LA.val (R.sub (R.ofUSize (R.wU - 1)) (R.ofUSize (pos % R.wU)) : L) =
      LA.w - 1 - pos.toNat % LA.w := by
    rw [R.val_sub, hw1, hshv, show LA.w - 1 + (2 ^ LA.w - pos.toNat % LA.w) =
      LA.w - 1 - pos.toNat % LA.w + 2 ^ LA.w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [R.val_shl, R.val_shr, R.val_shr, R.val_one, hshv, hsub, Nat.mod_eq_of_lt hsl,
    Nat.mod_eq_of_lt (show 1 < LA.w by omega), Nat.mod_eq_of_lt (show LA.w - 1 - pos.toNat % LA.w < LA.w by omega),
    Nat.pow_one]
  exact split_nat _ _ _ (LA.val_lt d) hsl

/-- `Σ_{c ≤ u < n} F u x^u`. -/
@[expose] public def tsum (F : Nat → Nat) (x c n : Nat) : Nat := x ^ c * pev (fun u => F (c + u)) x (n - c)

public theorem pev_succ_low (f : Nat → Nat) (x : Nat) (m : Nat) :
    pev f x (m + 1) = f 0 + x * pev (fun u => f (u + 1)) x m := by
  induction m with
  | zero => simp [pev]
  | succ m ih =>
    rw [pev, ih, pev, Nat.pow_succ]
    grind

public theorem tsum_step (F : Nat → Nat) (x c n : Nat) (h : c < n) :
    tsum F x c n = F c * x ^ c + tsum F x (c + 1) n := by
  unfold tsum
  rw [show n - c = (n - (c + 1)) + 1 by omega, pev_succ_low, Nat.pow_succ]
  simp only [Nat.add_zero]
  rw [pev_congr x (n - (c + 1)) (g := fun u => F (c + 1 + u)) (fun t _ => by
    show F (c + (t + 1)) = F (c + 1 + t); congr 1; omega)]
  grind

public theorem tsum_zero (F : Nat → Nat) (x n : Nat) : tsum F x 0 n = pev F x n := by
  simp [tsum]

public theorem tsum_end (F : Nat → Nat) (x c n : Nat) (h : n ≤ c) : tsum F x c n = 0 := by
  simp [tsum, show n - c = 0 by omega, pev]

section
variable [N : NttOps A L]

public theorem packAdd_spec (out : A) (hof) (a : A) (hf) (o cnt bw : USize) (h) (c pos : USize)
    (hs : bw.toNat * cnt.toNat < USize.size) :
    c.toNat ≤ cnt.toNat → pos.toNat = bw.toNat * c.toNat →
      vall (packAdd out hof a hf o cnt bw h c pos) =
        (vall out + tsum (fun u => dg a (o.toNat + u)) (2 ^ bw.toNat) c.toNat cnt.toNat) %
          2 ^ (LA.w * LA.size out) := by
  fun_induction packAdd out hof a hf o cnt bw h c pos with
  | case1 out hof c pos hc hc' e d sh w1 ih =>
    intro _ hpos
    have hc1 : bw.toNat * (c.toNat + 1) < USize.size := Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (by omega)) hs
    have ec : (c + 1).toNat = c.toNat + 1 := toNat_succ_of_lt hc
    have ep : (pos + bw).toNat = bw.toNat * (c.toNat + 1) := by
      rw [toNat_add_of_lt_size (by rw [hpos]; rw [Nat.mul_succ] at hc1; omega), hpos, Nat.mul_succ]
    rw [ih (by omega) (by rw [ec, ep]), size_addTwo, addTwo_spec, ec, Nat.mod_add_mod,
      tsum_step _ _ _ _ hc', Nat.add_assoc]
    congr 2
    have hpd : (pos / R.wU).toNat = pos.toNat / LA.w := by rw [USize.toNat_div, R.toNat_wU]
    simp only [sh, w1]
    rw [split_shift, hpd, Nat.mul_assoc, ← Nat.pow_add,
      show pos.toNat % LA.w + LA.w * (pos.toNat / LA.w) = pos.toNat by
        have := Nat.mod_add_div pos.toNat LA.w; omega,
      hpos, Nat.pow_mul]
    simp only [d, val_uget, e]
  | case2 out hof c pos hc =>
    intro hc' _
    rw [tsum_end _ _ _ _ (by have := not_lt_toNat hc; omega), Nat.add_zero,
      Nat.mod_eq_of_lt (vall_lt out)]

public theorem mulAddW_spec (p : L) (xw : A) (hf) (j : USize) (carry : L) :
    j.toNat ≤ LA.size xw →
      vall (mulAddW p xw hf j carry) =
        (LimbArray.valAt xw 0 j.toNat + 2 ^ (LA.w * j.toNat) *
          (LimbArray.valAt xw j.toNat (LA.size xw - j.toNat) * LA.val p + LA.val carry)) %
            2 ^ (LA.w * LA.size xw) := by
  fun_induction mulAddW p xw hf j carry with
  | case1 xw hf j carry h hj m ih =>
    intro _
    have ej : (j + 1).toNat = j.toNat + 1 := hf.succ (by omega)
    rw [ih (by rw [R.size_uset, ej]; omega), R.size_uset, ej,
      LimbArray.valAt_add, LimbArray.valAt_one, R.get_uset, Nat.zero_add, ite_eq_left rfl,
      WordArray.valAt_uset_of _ _ _ _ 0 j.toNat (Or.inr (by omega)),
      WordArray.valAt_uset_of _ _ _ _ (j.toNat + 1) _ (Or.inl (by omega))]
    have hf' : LimbArray.valAt xw j.toNat (LA.size xw - j.toNat) =
        dg xw j.toNat + 2 ^ LA.w * LimbArray.valAt xw (j.toNat + 1) (LA.size xw - (j.toNat + 1)) := by
      rw [show LA.size xw - j.toNat = (LA.size xw - (j.toNat + 1)) + 1 by omega,
        LimbArray.valAt_succ]; rfl
    rw [hf']
    have m1 := R.val_mulAdd2 (R.uget xw j hj) p carry R.zero
    rw [val_uget, R.val_zero, Nat.add_zero] at m1
    have pw : (2 : Nat) ^ (LA.w * (j.toNat + 1)) = 2 ^ (LA.w * j.toNat) * 2 ^ LA.w := by
      rw [Nat.mul_succ, Nat.pow_add]
    rw [pw]
    apply congrArg (· % 2 ^ (LA.w * LA.size xw))
    simp only [m]
    generalize (2 : Nat) ^ (LA.w * j.toNat) = B at *
    generalize LA.val (R.mulAdd2 (R.uget xw j hj) p carry R.zero).1 = s at *
    generalize LA.val (R.mulAdd2 (R.uget xw j hj) p carry R.zero).2 = c at *
    have k : (s + 2 ^ LA.w * c) * B = (dg xw j.toNat * LA.val p + LA.val carry) * B := by rw [m1]
    grind
  | case2 xw hf j carry h =>
    intro hj
    have : j.toNat = LA.size xw := by
      have := not_lt_toNat h; rw [hf.usz_toNat] at this; omega
    rw [this, Nat.sub_self, LimbArray.valAt_zero, Nat.zero_mul, Nat.zero_add, Nat.mul_comm,
      mod_add_pow A _ _ _ _ (LimbArray.valAt_lt ..) (Nat.le_refl _)]
    rfl

public theorem mulAddW_zero (p : L) (xw : A) (hf) :
    vall (mulAddW p xw hf 0 R.zero) = vall xw * LA.val p % 2 ^ (LA.w * LA.size xw) := by
  rw [mulAddW_spec p xw hf 0 R.zero (by simp)]
  simp [R.val_zero, vall]

variable (A) in
/-- `Σ_{l < i} P_l V_l`. -/
@[expose] public def hsum (V : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => hsum V i + primeProd A N.P i * V i

public theorem hornerAll_spec (a : A) (hf) (L' cnt bw : USize) (r : Nat)
    (hn : r * L'.toNat ≤ LA.size a) (hc : cnt.toNat ≤ L'.toNat)
    (hs : bw.toNat * cnt.toNat < USize.size) (i : Nat) :
    ∀ out hof, i ≤ r → vall (hornerAll a hf L' cnt bw out hof i) =
      (vall out * primeProd A N.P i + hsum A (fun l => pev (fun u => dg a (l * L'.toNat + u))
        (2 ^ bw.toNat) cnt.toNat) i) % 2 ^ (LA.w * LA.size out) := by
  induction i with
  | zero =>
    intro out hof _
    simp [hornerAll, primeProd, hsum, Nat.mod_eq_of_lt (vall_lt out)]
  | succ i ih =>
    intro out hof hi
    have hsz := hf.size_lt
    have hii : (i + 1) * L'.toNat = i * L'.toNat + L'.toNat := Nat.succ_mul _ _
    have hir : (i + 1) * L'.toNat ≤ r * L'.toNat := Nat.mul_le_mul_right _ hi
    have hd : (USize.ofNat i * L').toNat = i * L'.toNat := usize_ofNat_mul _ _ (by omega)
    have hh : (USize.ofNat i * L').toNat + cnt.toNat ≤ LA.size a := by omega
    simp only [hornerAll]
    rw [ih _ _ (by omega)]
    simp only [hornerStep, dite_eq_left hh]
    rw [size_packAdd, size_mulAddW,
      packAdd_spec _ _ _ _ _ _ _ _ _ _ hs (by simp) (by simp), size_mulAddW, mulAddW_zero,
      USize.toNat_zero, tsum_zero, hd,
      Nat.mod_add_mod, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod, hsum, primeProd]
    apply congrArg (· % 2 ^ (LA.w * LA.size out))
    grind

end

end Ntt

end MPN
