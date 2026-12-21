/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais, Kim Morrison
-/
module

public import MPN.Ntt.Point
public import MPN.Ntt.Poly

/-!
# The coefficients of a window of limbs

From the proofs of Kim Morrison's draft of big numbers for Lean core.
-/

set_option linter.unusedSectionVars false

namespace MPN

namespace Ntt

/-- `a * 2^i ||| b = a * 2^i + b` for `b < 2^i`. -/
public theorem or_shift_eq_add (a b i : Nat) (hb : b < 2 ^ i) : a * 2 ^ i ||| b = a * 2 ^ i + b := by
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hb]

/-- The window of `w` bits at bit `s < w` of `a + 2^w b`. -/
public theorem win_nat (w a b s : Nat) (ha : a < 2 ^ w) (hs : s < w) :
    (a + 2 ^ w * b) / 2 ^ s % 2 ^ w = a / 2 ^ s + b % 2 ^ s * 2 ^ (w - s) := by
  have hEF : 2 ^ w = 2 ^ s * 2 ^ (w - s) := by rw [← Nat.pow_add]; congr 1; omega
  have hq : a / 2 ^ s < 2 ^ (w - s) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hEF]; exact ha
  have hb := Nat.div_add_mod b (2 ^ s)
  have hbl := Nat.mod_lt b (Nat.two_pow_pos s)
  rw [hEF, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
  rw [← hEF]
  have e : a / 2 ^ s + 2 ^ (w - s) * b =
      (a / 2 ^ s + b % 2 ^ s * 2 ^ (w - s)) + 2 ^ w * (b / 2 ^ s) := by
    rw [hEF]
    generalize 2 ^ (w - s) = F at *
    generalize 2 ^ s = E at *
    rw [← hb]; grind
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have : b % 2 ^ s * 2 ^ (w - s) ≤ (2 ^ s - 1) * 2 ^ (w - s) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.sub_mul, Nat.one_mul, ← hEF] at this
  have := Nat.two_pow_pos (w - s)
  have : 2 ^ (w - s) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  omega

public theorem div_pow_add (X a b : Nat) : X / 2 ^ (a + b) = X / 2 ^ a / 2 ^ b := by
  rw [Nat.pow_add, Nat.div_div_eq_div_mul]

/-- The window of `w` bits at bit `w v + s` from two consecutive limbs. -/
public theorem win_val (w X v s : Nat) (hs : s < w) :
    (X / 2 ^ (w * v) % 2 ^ w + 2 ^ w * (X / 2 ^ (w * (v + 1)) % 2 ^ w)) / 2 ^ s % 2 ^ w =
      X / 2 ^ (w * v + s) % 2 ^ w := by
  rw [show w * (v + 1) = w * v + w by rw [Nat.mul_succ], div_pow_add X (w * v) w,
    div_pow_add X (w * v) s]
  generalize X / 2 ^ (w * v) = Y
  have e : Y % 2 ^ w + 2 ^ w * (Y / 2 ^ w % 2 ^ w) = Y % 2 ^ (w + w) := by
    rw [Nat.pow_add, Nat.mod_mul]
  rw [e]
  have h2 : 2 ^ (w + w) = 2 ^ s * (2 ^ (w - s) * 2 ^ w) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [h2, Nat.mod_mul_right_div_self, Nat.mod_mul_left_mod]

variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L] [N : NttOps A L]

/-- The limbs of a window: the value divided by `2^(w v)` modulo `2ʷ`. -/
public theorem valAt_div_mod (x : A) : ∀ (n q v : Nat),
    LimbArray.valAt x q n / 2 ^ (LA.w * v) % 2 ^ LA.w = if v < n then dg x (q + v) else 0 := by
  intro n
  induction n with
  | zero => intro q v; simp
  | succ n ih =>
    intro q v
    rw [LimbArray.valAt_succ]
    have hd := LA.val_lt (LA.get x q)
    rcases v with _ | v
    · rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
      simp [dg]
    · rw [show LA.w * (v + 1) = LA.w + LA.w * v by rw [Nat.mul_succ, Nat.add_comm],
        div_pow_add, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hd,
        Nat.zero_add, ih (q + 1) v]
      simp only [show v + 1 < n + 1 ↔ v < n by omega, show q + 1 + v = q + (v + 1) by omega]

/-- The limb `(x0 >>> s) ||| (x1 <<< (w - s))`, with no shift by `w`. -/
public theorem win_word (x0 x1 sh : L) (hs : LA.val sh < LA.w) :
    LA.val (R.lor (R.shr x0 sh) (R.shl (R.shl x1 R.one) (R.sub (R.ofUSize (R.wU - 1)) sh))) =
      (LA.val x0 + 2 ^ LA.w * LA.val x1) / 2 ^ LA.val sh % 2 ^ LA.w := by
  have hw2 := R.w_ge
  rw [win_nat _ _ _ _ (LA.val_lt x0) hs]
  have hw1 : LA.val (R.ofUSize (R.wU - 1)) = LA.w - 1 := by
    rw [R.val_ofUSize, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by
      rw [R.toNat_wU]; simp; omega)), R.toNat_wU]
    simp only [USize.toNat_one]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_two_pow_self))
  have h63 : LA.val (R.sub (R.ofUSize (R.wU - 1)) sh) = LA.w - 1 - LA.val sh := by
    rw [R.val_sub, hw1]
    have := Nat.lt_two_pow_self (n := LA.w)
    rw [show LA.w - 1 + (2 ^ LA.w - LA.val sh) = (LA.w - 1 - LA.val sh) + 2 ^ LA.w by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hone : LA.val (R.one : L) % LA.w = 1 := by rw [R.val_one]; exact Nat.mod_eq_of_lt (by omega)
  have hl : LA.val (R.shl (R.shl x1 R.one) (R.sub (R.ofUSize (R.wU - 1)) sh)) =
      LA.val x1 % 2 ^ LA.val sh * 2 ^ (LA.w - LA.val sh) := by
    rw [R.val_shl, R.val_shl, h63, hone, Nat.pow_one,
      Nat.mod_eq_of_lt (a := LA.w - 1 - LA.val sh) (by omega)]
    have e2 : 2 * 2 ^ (LA.w - 1 - LA.val sh) = 2 ^ (LA.w - LA.val sh) := by
      rw [← Nat.pow_succ']; congr 1; omega
    rw [Nat.mod_mul_mod, Nat.mul_assoc, e2]
    have hEF : 2 ^ LA.w = 2 ^ LA.val sh * 2 ^ (LA.w - LA.val sh) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hEF, Nat.mul_mod_mul_right]
  have hr : LA.val (R.shr x0 sh) = LA.val x0 / 2 ^ LA.val sh := by
    rw [R.val_shr, Nat.mod_eq_of_lt hs]
  have hq : LA.val x0 / 2 ^ LA.val sh < 2 ^ (LA.w - LA.val sh) := by
    have hEF : 2 ^ LA.w = 2 ^ LA.val sh * 2 ^ (LA.w - LA.val sh) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hEF]; exact LA.val_lt x0
  rw [R.val_lor, hr, hl, Nat.or_comm, or_shift_eq_add _ _ _ hq, Nat.add_comm]

public theorem lowBits_val (x : L) (b : USize) (hb0 : 0 < b.toNat) (hb : b.toNat ≤ LA.w) :
    LA.val (lowBits (A := A) x b) = LA.val x % 2 ^ b.toNat := by
  have h64 : (R.wU - b).toNat = LA.w - b.toNat := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [R.toNat_wU]; exact hb)),
      R.toNat_wU]
  have hlt := Nat.lt_two_pow_self (n := LA.w)
  have hm : LA.val (R.shr (R.sub R.zero R.one) (R.ofUSize (R.wU - b))) = 2 ^ b.toNat - 1 := by
    rw [R.val_shr, R.val_ofUSize, h64, Nat.mod_eq_of_lt (a := LA.w - b.toNat) (by omega),
      R.val_sub, R.val_zero, R.val_one, Nat.zero_add,
      Nat.mod_eq_of_lt (a := 2 ^ LA.w - 1) (by omega)]
    by_cases hbw : b.toNat = LA.w
    · rw [hbw, Nat.sub_self, Nat.zero_mod, Nat.pow_zero, Nat.div_one]
    rw [Nat.mod_eq_of_lt (a := LA.w - b.toNat) (by omega)]
    have hEF : 2 ^ LA.w = 2 ^ b.toNat * 2 ^ (LA.w - b.toNat) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hEF]
    have := Nat.two_pow_pos (LA.w - b.toNat)
    have := Nat.two_pow_pos b.toNat
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul, Nat.one_mul]
      have : 2 ^ (LA.w - b.toNat) ≤ 2 ^ b.toNat * 2 ^ (LA.w - b.toNat) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    · rw [Nat.sub_add_cancel (by omega)]; omega
  simp only [lowBits, R.val_land, hm, Nat.and_two_pow_sub_one_eq_mod]

public theorem wordAt_val (x : A) (xo nx : USize) (hx hxf) (v : USize) :
    LA.val (wordAt x xo nx hx hxf v) =
      LimbArray.valAt x xo.toNat nx.toNat / 2 ^ (LA.w * v.toNat) % 2 ^ LA.w := by
  rw [valAt_div_mod]
  simp only [wordAt]
  split
  · next h =>
    have := USize.lt_iff_toNat_lt.mp h
    rw [val_uget, ite_eq_left this, hxf.add (by omega)]
  · next h =>
    rw [ite_eq_right (fun h' => h (USize.lt_iff_toNat_lt.mpr h')), R.val_zero]

section
variable {p pinv : L} (hP : NttPrime A p pinv) [NeZero (LA.val p)]
include hP

public theorem coeffAt_spec (x : A) (xo nx : USize) (hx hxf) (bits pos : USize)
    (hb0 : 0 < bits.toNat) (hb : bits.toNat ≤ LA.w + N.lgMin) (hpm : 2 ^ N.lgMin ≤ LA.val p) :
    LA.val (coeffAt p pinv x xo nx hx hxf bits pos) < 2 * LA.val p ∧
      fp (LA.val p) (LA.val (coeffAt p pinv x xo nx hx hxf bits pos)) =
        mv A p pinv (LimbArray.valAt x xo.toNat nx.toNat / 2 ^ pos.toNat % 2 ^ bits.toNat) := by
  have hw2 := R.w_ge
  have hlm := N.lgMin_le
  have hsz := USize.toNat_lt_size pos
  have hw := USize.toNat_div pos R.wU
  rw [R.toNat_wU] at hw
  have hsh : (pos % R.wU).toNat = pos.toNat % LA.w := by rw [USize.toNat_mod, R.toNat_wU]
  have hlt := Nat.lt_two_pow_self (n := LA.w)
  have hshv : LA.val (R.ofUSize (pos % R.wU) : L) = pos.toNat % LA.w := by
    rw [R.val_ofUSize, hsh]; exact Nat.mod_eq_of_lt (by have := Nat.mod_lt pos.toNat (show 0 < LA.w by omega); omega)
  have hdl : pos.toNat / LA.w + 2 < USize.size := by
    have : pos.toNat / LA.w ≤ pos.toNat / 2 := Nat.div_le_div_left hw2 (by omega)
    have := USize.le_size; omega
  have hw1 : (pos / R.wU + 1).toNat = pos.toNat / LA.w + 1 := by
    rw [toNat_succ_of_lt_size (by rw [hw]; omega), hw]
  have hw2' : (pos / R.wU + 2).toNat = pos.toNat / LA.w + 2 := by
    rw [USize.toNat_add, hw]
    have h2 : (2 : USize).toNat = 2 := by simp
    rw [h2, Nat.mod_eq_of_lt (by rw [← USize.size_eq_two_pow]; omega)]
  have hwa : ∀ v, LA.val (wordAt x xo nx hx hxf v) =
      LimbArray.valAt x xo.toNat nx.toNat / 2 ^ (LA.w * v.toNat) % 2 ^ LA.w :=
    fun v => wordAt_val x xo nx hx hxf v
  generalize LimbArray.valAt x xo.toNat nx.toNat = X at *
  have hpos : pos.toNat = LA.w * (pos.toNat / LA.w) + pos.toNat % LA.w :=
    (Nat.div_add_mod _ _).symm
  have hsl : pos.toNat % LA.w < LA.w := Nat.mod_lt _ (by omega)
  have hlo : LA.val (R.lor (R.shr (wordAt x xo nx hx hxf (pos / R.wU)) (R.ofUSize (pos % R.wU)))
      (R.shl (R.shl (wordAt x xo nx hx hxf (pos / R.wU + 1)) R.one)
        (R.sub (R.ofUSize (R.wU - 1)) (R.ofUSize (pos % R.wU))))) =
      X / 2 ^ pos.toNat % 2 ^ LA.w := by
    rw [win_word _ _ _ (by rw [hshv]; exact hsl), hwa, hwa, hw, hw1, hshv,
      win_val _ _ _ _ hsl, ← hpos]
  have hp := hP.lt
  simp only [coeffAt]
  split
  · next hb64 =>
    have hb64' : bits.toNat ≤ LA.w := by
      have := USize.le_iff_toNat_le.mp hb64; rwa [R.toNat_wU] at this
    have hl := lowBits_val (A := A) (R.lor (R.shr (wordAt x xo nx hx hxf (pos / R.wU))
      (R.ofUSize (pos % R.wU))) (R.shl (R.shl (wordAt x xo nx hx hxf (pos / R.wU + 1)) R.one)
        (R.sub (R.ofUSize (R.wU - 1)) (R.ofUSize (pos % R.wU))))) bits hb0 hb64'
    rw [hlo, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hb64')] at hl
    have hz : LA.val (R.zero : L) < LA.val p := by rw [R.val_zero]; have := hP.pos; omega
    refine ⟨Nat.lt_of_lt_of_le (hP.redc_lt _ _ hz) (by omega), ?_⟩
    rw [hP.mv_redc _ _ hz, hl, R.val_zero]; simp
  · next hb64 =>
    have hb64' : LA.w < bits.toNat := by
      apply Nat.lt_of_not_le; intro hc
      exact hb64 (USize.le_iff_toNat_le.mpr (by rw [R.toNat_wU]; exact hc))
    have hmid : LA.val (R.lor (R.shr (wordAt x xo nx hx hxf (pos / R.wU + 1))
        (R.ofUSize (pos % R.wU))) (R.shl (R.shl (wordAt x xo nx hx hxf (pos / R.wU + 2)) R.one)
          (R.sub (R.ofUSize (R.wU - 1)) (R.ofUSize (pos % R.wU))))) =
        X / 2 ^ (pos.toNat + LA.w) % 2 ^ LA.w := by
      rw [win_word _ _ _ (by rw [hshv]; exact hsl), hwa, hwa, hw1, hw2', hshv,
        show pos.toNat / LA.w + 2 = pos.toNat / LA.w + 1 + 1 by omega, win_val _ _ _ _ hsl,
        show LA.w * (pos.toNat / LA.w + 1) + pos.toNat % LA.w = pos.toNat + LA.w by
          rw [Nat.mul_succ]; omega]
    have hb' : (bits - R.wU).toNat = bits.toNat - LA.w := by
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [R.toNat_wU]; omega)),
        R.toNat_wU]
    have hl := lowBits_val (A := A) (R.lor (R.shr (wordAt x xo nx hx hxf (pos / R.wU + 1))
        (R.ofUSize (pos % R.wU))) (R.shl (R.shl (wordAt x xo nx hx hxf (pos / R.wU + 2)) R.one)
          (R.sub (R.ofUSize (R.wU - 1)) (R.ofUSize (pos % R.wU))))) (bits - R.wU)
      (by rw [hb']; omega) (by rw [hb']; omega)
    rw [hmid, hb', Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))] at hl
    have hhi : (X / 2 ^ (pos.toNat + LA.w)) % 2 ^ (bits.toNat - LA.w) < 2 ^ N.lgMin :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (Nat.pow_le_pow_right (by decide) (by omega))
    refine ⟨Nat.lt_of_lt_of_le (hP.redc_lt _ _ (by rw [hl]; omega)) (by omega), ?_⟩
    rw [hP.mv_redc _ _ (by rw [hl]; omega), hl, hlo, div_pow_add]
    congr 1
    generalize X / 2 ^ pos.toNat = Z
    rw [show 2 ^ bits.toNat = 2 ^ LA.w * 2 ^ (bits.toNat - LA.w) by
      rw [← Nat.pow_add]; congr 1; omega, Nat.mod_mul]
    rw [Nat.add_comm, Nat.mul_comm]

end

variable (A) in
/-- The coefficients of `X` of `b` bits as residues `c 2⁻ʷ`, `cnt` of them. -/
@[expose] public def cfv (p pinv : L) [NeZero (LA.val p)] (X b cnt : Nat) (u : Nat) :
    Fin (LA.val p) :=
  if u < cnt then mv A p pinv (X / 2 ^ (b * u) % 2 ^ b) else 0

/-- The state of the split after `i` coefficients `A`. -/
@[expose] public def splitS {q : Nat} [NeZero q] (F : Nat → Fin q) (half i : Nat) (y : Nat) : Fin q :=
  if y < half then (if y < i then F y else 0) + (if y + half < i then F (y + half) else 0)
  else (if y - half < i then F (y - half) else 0) - (if y < i then F y else 0)

section
variable {p pinv : L} (hP : NttPrime A p pinv) [NeZero (LA.val p)]
include hP

public theorem NttPrime.subpp (o c : L) (ho : LA.val o < 2 * LA.val p)
    (hc : LA.val c < 2 * LA.val p) :
    LA.val (R.add (R.add (R.sub o c) p) p) < 4 * LA.val p ∧
      fp (LA.val p) (LA.val (R.add (R.add (R.sub o c) p) p)) =
        fp (LA.val p) (LA.val o) - fp (LA.val p) (LA.val c) := by
  have hlt := hP.lt
  have := LA.val_lt o; have := LA.val_lt c
  have e : LA.val (R.add (R.add (R.sub o c) p) p) = LA.val o + 2 * LA.val p - LA.val c := by
    rw [R.val_add, R.val_add, R.val_sub]
    simp only [Nat.mod_add_mod]
    rw [show LA.val o + (2 ^ LA.w - LA.val c) + LA.val p + LA.val p =
        (LA.val o + 2 * LA.val p - LA.val c) + 2 ^ LA.w * 1 by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, ?_⟩
  rw [e, fp_sub _ _ (by omega), show 2 * LA.val p = LA.val p + LA.val p by omega,
    ← Nat.add_assoc, fp_add, fp_add, fp_self]; grind

public theorem NttPrime.addpp (o c : L) (ho : LA.val o < 2 * LA.val p)
    (hc : LA.val c < 2 * LA.val p) :
    LA.val (R.add o c) < 4 * LA.val p ∧
      fp (LA.val p) (LA.val (R.add o c)) = fp (LA.val p) (LA.val o) + fp (LA.val p) (LA.val c) := by
  have hlt := hP.lt
  have e : LA.val (R.add o c) = LA.val o + LA.val c := by
    rw [R.val_add]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, by rw [e, fp_add]⟩

public theorem splitStep_sem (c : L) (hc : LA.val c < 2 * LA.val p) (F : Nat → Fin (LA.val p))
    (out : A) (hof) (half i : USize) (hout hi) (hcF : fp (LA.val p) (LA.val c) = F i.toNat)
    (hn : LA.size out = half.toNat + half.toNat)
    (hS : Sem (LA.val p) (4 * LA.val p) out (splitS F half.toNat i.toNat))
    (hB : ∀ y, y < half.toNat → i.toNat ≤ y + half.toNat → dg out y < 2 * LA.val p) :
    Sem (LA.val p) (4 * LA.val p) (splitStep p c out hof half i hout hi)
        (splitS F half.toNat (i.toNat + 1)) ∧
      ∀ y, y < half.toNat → i.toNat + 1 ≤ y + half.toNat →
        dg (splitStep p c out hof half i hout hi) y < 2 * LA.val p := by
  have hlt := hP.lt
  simp only [splitStep]
  split
  · next hl =>
    have hl := USize.lt_iff_toNat_lt.mp hl
    have e : (i + half).toNat = i.toNat + half.toNat := hof.add (by omega)
    have hS2 := (hS.set i (by omega) c (F i.toNat) (by omega) hcF).set (i + half)
      (by rw [R.size_uset]; omega) c (F i.toNat) (by omega) hcF
    refine ⟨hS2.congr fun y hy => ?_, fun y hy hy2 => ?_⟩
    · rw [R.size_uset, R.size_uset] at hy
      simp only [upd, splitS, e]
      by_cases y0 : y = i.toNat
      · subst y0; simp only [ite_true, hl]; grind
      by_cases y1 : y = i.toNat + half.toNat
      · subst y1; simp only [ite_true]; grind
      simp only [y0, y1, ite_false]
      by_cases hy3 : y < half.toNat <;> simp only [hy3, ite_true, ite_false]
      · grind
      · grind
    · rw [dg_uset, dg_uset]
      split
      · omega
      split
      · omega
      exact hB y hy (by omega)
  · next hl =>
    have hl := not_lt_toNat hl
    have e : (i - half).toNat = i.toNat - half.toNat :=
      USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr hl)
    have ho := hB (i.toNat - half.toNat) (by omega) (by omega)
    have hov : fp (LA.val p) (dg out (i.toNat - half.toNat)) = F (i.toNat - half.toNat) := by
      have := (hS (i.toNat - half.toNat) (by omega)).2
      rw [this]; simp only [splitS, show i.toNat - half.toNat < half.toNat by omega, ite_true,
        show i.toNat - half.toNat < i.toNat by omega,
        show ¬ (i.toNat - half.toNat + half.toNat < i.toNat) by omega, ite_false]; grind
    have hg : LA.val (R.uget out (i - half) (by omega)) = dg out (i.toNat - half.toNat) := by
      rw [val_uget, e]
    have a1 := hP.addpp (R.uget out (i - half) (by omega)) c (by rw [hg]; exact ho) hc
    have a2 := hP.subpp (R.uget out (i - half) (by omega)) c (by rw [hg]; exact ho) hc
    rw [hg, hov, hcF] at a1 a2
    have hS2 := (hS.set (i - half) (by omega) _ _ a1.1 a1.2).set i (by rw [R.size_uset]; omega) _ _
      a2.1 a2.2
    refine ⟨hS2.congr fun y hy => ?_, fun y hy hy2 => ?_⟩
    · rw [R.size_uset, R.size_uset] at hy
      simp only [upd, splitS, e]
      by_cases y0 : y = i.toNat
      · subst y0
        simp only [ite_true, show ¬ i.toNat < half.toNat by omega, ite_false,
          show i.toNat - half.toNat < i.toNat + 1 by omega, show i.toNat < i.toNat + 1 by omega]
      by_cases y1 : y = i.toNat - half.toNat
      · subst y1
        simp only [ite_true, show i.toNat - half.toNat < half.toNat by omega,
          show i.toNat - half.toNat < i.toNat + 1 by omega,
          show i.toNat - half.toNat + half.toNat = i.toNat by omega, y0, ite_false,
          show i.toNat < i.toNat + 1 by omega]
      simp only [y0, y1, ite_false]
      grind
    · rw [dg_uset, dg_uset]
      split
      · omega
      split
      · omega
      exact hB y hy (by omega)

public theorem splitLoop_spec (x : A) (xo nx : USize) (hx hxf) (bits bw cnt half : USize)
    (hb0 : 0 < bits.toNat) (hb : bits.toNat ≤ LA.w + N.lgMin) (hpm : 2 ^ N.lgMin ≤ LA.val p)
    (hbw : bw.toNat = bits.toNat) (hcnt : cnt.toNat ≤ half.toNat + half.toNat)
    (hsz : cnt.toNat * bw.toNat < USize.size) (out : A) (hof hout) (i pos : USize) :
    LA.size out = half.toNat + half.toNat → pos.toNat = bw.toNat * i.toNat →
    i.toNat ≤ cnt.toNat →
    Sem (LA.val p) (4 * LA.val p) out
      (splitS (cfv A p pinv (LimbArray.valAt x xo.toNat nx.toNat) bits.toNat cnt.toNat) half.toNat
        i.toNat) →
    (∀ y, y < half.toNat → i.toNat ≤ y + half.toNat → dg out y < 2 * LA.val p) →
    Sem (LA.val p) (4 * LA.val p)
      (splitLoop p pinv x xo nx hx hxf bits bw cnt half out hof hout i pos)
      (splitS (cfv A p pinv (LimbArray.valAt x xo.toNat nx.toNat) bits.toNat cnt.toNat) half.toNat
        cnt.toNat) := by
  fun_induction splitLoop p pinv x xo nx hx hxf bits bw cnt half out hof hout i pos with
  | case1 out hof hout i pos h e h2 ih =>
    intro hn hpos hi hS hB
    have hi1 : (i + 1).toNat = i.toNat + 1 := toNat_succ_of_lt h.1
    have hic := USize.lt_iff_toNat_lt.mp h.1
    have hpos1 : (pos + bw).toNat = bw.toNat * (i.toNat + 1) := by
      rw [USize.toNat_add, hpos, Nat.mod_eq_of_lt (by
        rw [← USize.size_eq_two_pow]
        have : bw.toNat * (i.toNat + 1) ≤ cnt.toNat * bw.toNat := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
        rw [Nat.mul_succ] at this; omega)]
      rw [Nat.mul_succ]
    have hc := coeffAt_spec hP x xo nx hx hxf bits pos hb0 hb hpm
    rw [hpos, hbw] at hc
    have hcv : mv A p pinv (LimbArray.valAt x xo.toNat nx.toNat / 2 ^ (bits.toNat * i.toNat) %
        2 ^ bits.toNat) = cfv A p pinv (LimbArray.valAt x xo.toNat nx.toNat) bits.toNat cnt.toNat
          i.toNat := by
      simp only [cfv, hic, ite_true]
    rw [hcv] at hc
    have hst := splitStep_sem hP _ hc.1 _ out hof half i hout h2 hc.2 hn hS hB
    rw [← hi1] at hst
    exact ih (by simp only [size_splitStep]; exact hn) (by rw [hpos1, hi1]) (by rw [hi1]; omega)
      hst.1 hst.2
  | case2 out hof hout i pos h =>
    intro hn hpos hi hS hB
    have : i.toNat = cnt.toNat := by
      rcases Nat.lt_or_ge i.toNat cnt.toNat with h' | h'
      · exfalso; apply h
        refine ⟨USize.lt_iff_toNat_lt.mpr h', USize.lt_iff_toNat_lt.mpr ?_⟩
        rw [hof.add (by omega)]; omega
      · omega
    rw [this] at hS; exact hS

end

end Ntt

end MPN
