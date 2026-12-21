/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais, Kim Morrison
-/
module

public import MPN.Ntt.Transform

/-!
# The twiddle tables

`Tf γ j` is the product of the factors `γ l` of the set bits `l` of `j`; the table built by
`twTable` holds `Tf` of the powers of the root. From the proofs of Kim Morrison's draft of big
numbers for Lean core.
-/

set_option linter.unusedSectionVars false

namespace MPN

namespace Ntt

/-- The twiddle of block `j`: the product of the factors `γ l` of the set bits `l` of `j`. -/
@[expose] public def Tf {q : Nat} [NeZero q] (γ : Nat → Fin q) (j : Nat) : Fin q :=
  if _h : j = 0 then 1 else Tf γ (j - 2 ^ j.log2) * γ j.log2
termination_by j
decreasing_by have := Nat.log2_self_le _h; have := Nat.two_pow_pos j.log2; omega

public theorem Tf_zero {q : Nat} [NeZero q] (γ : Nat → Fin q) : Tf γ 0 = 1 := by rw [Tf]; simp

public theorem Tf_add {q : Nat} [NeZero q] (γ : Nat → Fin q) (l j : Nat) (hj : j < 2 ^ l) :
    Tf γ (2 ^ l + j) = Tf γ j * γ l := by
  have hl : (2 ^ l + j).log2 = l := by
    rw [Nat.log2_eq_iff (by have := Nat.two_pow_pos l; omega), Nat.pow_succ]; omega
  rw [Tf]; simp only [show 2 ^ l + j ≠ 0 by have := Nat.two_pow_pos l; omega, dite_false, hl,
    Nat.add_sub_cancel_left]

/-- Any `j > 0` is `2^l + j'` with `j' < 2^l`. -/
public theorem split_log2 (j : Nat) (hj : j ≠ 0) : ∃ l j', j = 2 ^ l + j' ∧ j' < 2 ^ l := by
  refine ⟨j.log2, j - 2 ^ j.log2, by have := Nat.log2_self_le hj; omega, ?_⟩
  have := Nat.lt_log2_self (n := j); rw [Nat.pow_succ] at this; omega

public theorem Tf_mul_inv {q : Nat} [NeZero q] (γ γi : Nat → Fin q) (h : ∀ l, γ l * γi l = 1)
    (j : Nat) : Tf γ j * Tf γi j = 1 := by
  induction j using Nat.strongRecOn with
  | _ j ih =>
  by_cases hj : j = 0
  · subst hj; rw [Tf_zero, Tf_zero]; grind
  obtain ⟨l, j', rfl, hj'⟩ := split_log2 j hj
  rw [Tf_add _ l j' hj', Tf_add _ l j' hj']
  have := ih j' (by have := Nat.two_pow_pos l; omega)
  have := h l
  grind

/-- The twiddles `Tf γ` are a table for blocks below `2^K` if `γ 0 ^ 2 = -1` and
`γ (l+1)^2 = γ l`. -/
public theorem Tf_twOK {q : Nat} [NeZero q] (γ : Nat → Fin q) (K : Nat) (h0 : γ 0 ^ 2 = -1)
    (hs : ∀ l, l + 1 < K → γ (l + 1) ^ 2 = γ l) : TwOK (Tf γ) (2 ^ K) := by
  refine ⟨Tf_zero γ, fun j hj => ?_⟩
  induction j using Nat.strongRecOn with
  | _ j ih =>
  by_cases hj0 : j = 0
  · subst hj0; simp only [kap, Nat.zero_mod, Nat.zero_div, ite_true, Tf_zero]; grind
  obtain ⟨l, j', rfl, hj'⟩ := split_log2 j hj0
  have hlK : l < K := by
    have : 2 ^ l < 2 ^ K := by omega
    exact (Nat.pow_lt_pow_iff_right (by decide)).mp this
  rw [Tf_add _ l j' hj']
  rcases l with _ | l
  · have : j' = 0 := by simp at hj'; omega
    subst this
    simp only [kap, Nat.pow_zero, Nat.add_zero, Tf_zero]
    simp only [show 1 % 2 = 1 by rfl, show ¬ (1 = 0) by omega, ite_false, show 1 / 2 = 0 by rfl,
      Tf_zero]
    rw [show (1 : Fin q) * γ 0 = γ 0 by grind, h0]
  · have hj2 : (2 ^ (l + 1) + j') / 2 = 2 ^ l + j' / 2 := by rw [Nat.pow_succ]; omega
    have hm2 : (2 ^ (l + 1) + j') % 2 = j' % 2 := by rw [Nat.pow_succ]; omega
    have hjl : j' / 2 < 2 ^ l := by rw [Nat.pow_succ] at hj'; omega
    have ihj := ih j' (by have := Nat.two_pow_pos (l + 1); omega) (by omega)
    have hsq := hs l (by omega)
    simp only [kap] at ihj ⊢
    rw [hj2, hm2, Tf_add _ l _ hjl]
    have e : (Tf γ j' * γ (l + 1)) ^ 2 = Tf γ j' ^ 2 * γ (l + 1) ^ 2 := by grind
    rw [e, ihj, hsq]
    split <;> grind

variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L]

section
variable {p pinv : L} (hP : NttPrime A p pinv) [NeZero (LA.val p)]
include hP

/-- Montgomery multiplication of reduced residues, reduced. -/
public theorem NttPrime.mulR (a b : L) (ha : LA.val a < LA.val p) (hb : LA.val b < LA.val p) :
    LA.val (red (A := A) p (mont (A := A) p pinv a b)) < LA.val p ∧
      mv A p pinv (LA.val (red (A := A) p (mont (A := A) p pinv a b))) =
        mv A p pinv (LA.val a) * mv A p pinv (LA.val b) := by
  have hab := hP.mont_lt_p a b (by omega) hb
  refine ⟨hP.redp_lt _ (hP.mont_lt _ _ hab), ?_⟩
  have e1 : mv A p pinv (LA.val (red (A := A) p (mont (A := A) p pinv a b))) =
      fp (LA.val p) (LA.val (red (A := A) p (mont (A := A) p pinv a b))) * rinv A p pinv := rfl
  rw [e1, hP.fp_redp, hP.mv_mont _ _ hab]; simp only [mv]; grind

public theorem NttPrime.sqrN_spec (x : L) (hx : LA.val x < LA.val p) (e : Nat) :
    LA.val (sqrN (A := A) p pinv x e) < LA.val p ∧
      mv A p pinv (LA.val (sqrN (A := A) p pinv x e)) = mv A p pinv (LA.val x) ^ (2 ^ e) := by
  induction e generalizing x with
  | zero => exact ⟨hx, by simp [sqrN]; grind⟩
  | succ e ih =>
    have h := hP.mulR x x hx hx
    obtain ⟨h1, h2⟩ := ih _ h.1
    refine ⟨h1, ?_⟩
    simp only [sqrN]
    rw [h2, h.2, Nat.pow_succ', fpow_mul, Lean.Grind.Semiring.pow_two]

/-- The twiddle table state: entries below `t.size` are reduced, and the first `s` are `T`. -/
@[expose] public def TSem (p pinv : L) [NeZero (LA.val p)] (t : A) (s : Nat)
    (T : Nat → Fin (LA.val p)) : Prop :=
  ∀ y, y < LA.size t → dg t y < LA.val p ∧ (y < s → mv A p pinv (dg t y) = T y)

public theorem twFill_spec (c : L) (hc : LA.val c < LA.val p) (t : A) (hf : Fits t) (s : USize) (hs)
    (j : USize) : ∀ (T : Nat → Fin (LA.val p)), j.toNat ≤ s.toNat → TSem p pinv t s.toNat T →
    (∀ y, s.toNat ≤ y → y < s.toNat + j.toNat →
      mv A p pinv (dg t y) = T (y - s.toNat) * mv A p pinv (LA.val c)) →
    TSem p pinv (twFill p pinv c t hf s hs j) (s.toNat + s.toNat)
      (fun y => if y < s.toNat then T y else T (y - s.toNat) * mv A p pinv (LA.val c)) := by
  fun_induction twFill p pinv c t hf s hs j with
  | case1 t hf hs j h hj e ih =>
    intro T hjs hT hdone
    have hg := hT j.toNat (by omega)
    have hm := hP.mulR (R.uget t j (by omega)) c (by rw [val_uget]; exact hg.1) hc
    rw [val_uget, hg.2 hj] at hm
    refine ih T (by have := toNat_succ_of_lt h; omega) (fun y hy => ?_) (fun y hy1 hy2 => ?_)
    · rw [R.size_uset] at hy
      rw [dg_uset]
      split
      · exact ⟨hm.1, by omega⟩
      · exact hT y hy
    · rw [toNat_succ_of_lt h] at hy2
      rw [dg_uset]
      split
      · next he => rw [hm.2]; rw [e] at he; rw [← he]; simp
      · next he => rw [e] at he; exact hdone y hy1 (by omega)
  | case2 t hf hs j h =>
    intro T hjs hT hdone
    have hj := not_lt_toNat h
    intro y hy
    refine ⟨(hT y hy).1, fun hy2 => ?_⟩
    dsimp only
    split
    · exact (hT y hy).2 (by omega)
    · exact hdone y (by omega) (by omega)

public theorem twLoop_spec (w : L) (hw : LA.val w < LA.val p) (e : Nat) (t : A) (hf : Fits t)
    (s : USize) (hs) (l : Nat) : ∀ (K : Nat), LA.size t = 2 ^ K → s.toNat = 2 ^ l → l ≤ K →
    TSem p pinv t s.toNat (Tf (fun l => mv A p pinv (LA.val w) ^ (2 ^ (e - l)))) →
    TSem p pinv (twLoop p pinv w e t hf s hs l) (2 ^ K)
      (Tf (fun l => mv A p pinv (LA.val w) ^ (2 ^ (e - l)))) := by
  fun_induction twLoop p pinv w e t hf s hs l with
  | case1 t hf s hs l h e2 ih =>
    intro K hK hsl hlK hT
    have hc := hP.sqrN_spec w hw (e - l)
    have hF := twFill_spec hP _ hc.1 t hf s h 0 _ (by simp) hT
      (fun y h1 h2 => by simp at h2; omega)
    refine ih K (by simp only [size_twFill]; exact hK) (by rw [e2, hsl, Nat.pow_succ]; omega)
      (by
        have : 2 ^ (l + 1) ≤ 2 ^ K := by rw [Nat.pow_succ, ← hK, ← hsl]; omega
        exact (Nat.pow_le_pow_iff_right (by decide)).mp this)
      (fun y hy => ⟨(hF y hy).1, fun hy2 => ?_⟩)
    rw [e2] at hy2
    rw [(hF y hy).2 hy2, hc.2]
    dsimp only
    split
    · rfl
    · rw [show y = 2 ^ l + (y - s.toNat) by omega, Tf_add _ l _ (by omega),
        show 2 ^ l + (y - s.toNat) - s.toNat = y - s.toNat by omega]
  | case2 t hf s hs l h =>
    intro K hK hsl hlK hT
    have : s.toNat = 2 ^ K := by
      have : 2 ^ l ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hlK
      rcases Nat.lt_or_ge l K with h' | h'
      · have : 2 ^ (l + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) h'
        rw [Nat.pow_succ] at this; omega
      · rw [hsl, show l = K by omega]
    rw [← this]; exact hT

public theorem twTable_spec (one wL : L) (k : Nat) (half : USize) (h h1) (K : Nat)
    (hK : half.toNat = 2 ^ K) (hone : LA.val one < LA.val p) (hone' : mv A p pinv (LA.val one) = 1)
    (hw : LA.val wL < LA.val p) :
    LA.size (twTable (A := A) p pinv one wL k half h h1) = half.toNat ∧
    TSem p pinv (twTable (A := A) p pinv one wL k half h h1) (2 ^ K)
      (Tf (fun l => mv A p pinv (LA.val wL) ^ (2 ^ (k - 2 - l)))) := by
  refine ⟨by simp [twTable, R.size_uset, R.size_zeros], ?_⟩
  simp only [twTable]
  have h1' : (1 : USize).toNat = 1 := by simp
  refine twLoop_spec hP wL hw (k - 2) _ _ 1 _ 0 K (by simp [R.size_uset, R.size_zeros, hK])
    (by rw [h1']) (Nat.zero_le _) ?_
  intro y hy
  simp only [R.size_uset, R.size_zeros] at hy
  rw [dg_uset, dg_zeros]
  refine ⟨by split; exact hone; have := hP.pos; omega, fun hy1 => ?_⟩
  rw [h1'] at hy1
  have : y = 0 := by omega
  subst this
  simp only [USize.toNat_zero, ite_true, hone', Tf_zero]

end

end Ntt

end MPN
