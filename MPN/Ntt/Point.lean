/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais, Kim Morrison
-/
module

public import MPN.Ntt.Product
public import MPN.Ntt.Word

/-!
# The pointwise products

From the proofs of Kim Morrison's draft of big numbers for Lean core.
-/

set_option linter.unusedSectionVars false

namespace MPN

namespace Ntt

variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L] [N : NttOps A L]

section
variable {p pinv : L} (hP : NttPrime A p pinv) [NeZero (LA.val p)]
include hP

public theorem NttPrime.mont_lt_2p (a b : L) (ha : LA.val a < 2 * LA.val p)
    (hb : LA.val b < 2 * LA.val p) : LA.val a * LA.val b < 2 ^ LA.w * LA.val p := by
  have := hP.lt
  have : LA.val a * LA.val b ≤ LA.val a * (2 * LA.val p) := Nat.mul_le_mul_left _ (by omega)
  have : LA.val a * (2 * LA.val p) < 2 ^ LA.w * LA.val p := by
    rw [← Nat.mul_assoc, Nat.mul_comm (LA.val a) 2]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by have := hP.pos; omega)
  omega

/-- The product of two residues below `4p` and `K`, below `2p`. -/
public theorem NttPrime.pmul (u v K : L) (hu : LA.val u < 4 * LA.val p)
    (hv : LA.val v < 4 * LA.val p) (hK : LA.val K < LA.val p) :
    LA.val (mont (A := A) p pinv (red (A := A) (R.add p p) (mont (A := A) p pinv
        (red (A := A) (R.add p p) u) (red (A := A) (R.add p p) v))) K) < 2 * LA.val p ∧
      fp (LA.val p) (LA.val (mont (A := A) p pinv (red (A := A) (R.add p p) (mont (A := A) p pinv
        (red (A := A) (R.add p p) u) (red (A := A) (R.add p p) v))) K)) =
        fp (LA.val p) (LA.val u) * fp (LA.val p) (LA.val v) * rinv A p pinv *
          mv A p pinv (LA.val K) := by
  have h1 := hP.red2_lt u hu
  have h2 := hP.red2_lt v hv
  have hb := hP.mont_lt_2p _ _ h1 h2
  have h3 := hP.mont_lt _ _ hb
  have h4 := hP.red2_lt (mont (A := A) p pinv (red (A := A) (R.add p p) u)
    (red (A := A) (R.add p p) v)) (by omega)
  have hb2 := hP.mont_lt_2p _ K h4 (by omega)
  refine ⟨hP.mont_lt _ _ hb2, ?_⟩
  rw [hP.mv_mont _ _ hb2, hP.fp_red2', hP.mv_mont _ _ hb]
  simp only [mv]; rw [hP.fp_red2', hP.fp_red2']; grind

public theorem pointMul_sem (K : L) (hK : LA.val K < LA.val p) (b : A) (g : Nat → Fin (LA.val p))
    (hb : Sem (LA.val p) (4 * LA.val p) b g) (a : A) (hf hab) (i : USize) :
    ∀ (f : Nat → Fin (LA.val p)), Sem (LA.val p) (4 * LA.val p) a (fun y => if y < i.toNat then
        f y * g y * rinv A p pinv * mv A p pinv (LA.val K) else f y) →
      (∀ y, y < i.toNat → y < LA.size a → dg a y < 2 * LA.val p) →
      Sem (LA.val p) (2 * LA.val p) (pointMul p pinv K a hf b hab i)
        (fun y => f y * g y * rinv A p pinv * mv A p pinv (LA.val K)) := by
  fun_induction pointMul p pinv K a hf b hab i with
  | case1 a hf hab i hu h p2 c ih =>
    intro f hS hB
    have hi1 : (i + 1).toNat = i.toNat + 1 := hf.succ (by omega)
    have hm := hP.pmul (R.uget a i h) (R.uget b i (by omega)) K (hS.val_lt _ _) (hb.val_lt _ _) hK
    rw [hb.fp_get, hS.fp_get] at hm
    simp only [Nat.lt_irrefl, ite_false] at hm
    refine ih f ((hS.set i h _ _ (by have := hm.1; omega) hm.2).congr fun y hy => ?_)
      (fun y hy hyn => ?_)
    · simp only [upd, hi1]
      by_cases y0 : y = i.toNat
      · subst y0; simp
      · simp only [y0, ite_false]; grind
    · rw [R.size_uset] at hyn
      rw [dg_uset]; split
      · exact hm.1
      · exact hB y (by omega) hyn
  | case2 a hf hab i hu =>
    intro f hS hB
    have hi := not_lt_toNat hu
    rw [hf.usz_toNat] at hi
    intro y hy
    refine ⟨hB y (by omega) hy, ?_⟩
    rw [(hS y hy).2]; simp only [show y < i.toNat by omega, ite_true]

public theorem pointSqr_sem (K : L) (hK : LA.val K < LA.val p) (a : A) (hf) (i : USize) :
    ∀ (f : Nat → Fin (LA.val p)), Sem (LA.val p) (4 * LA.val p) a (fun y => if y < i.toNat then
        f y * f y * rinv A p pinv * mv A p pinv (LA.val K) else f y) →
      (∀ y, y < i.toNat → y < LA.size a → dg a y < 2 * LA.val p) →
      Sem (LA.val p) (2 * LA.val p) (pointSqr p pinv K a hf i)
        (fun y => f y * f y * rinv A p pinv * mv A p pinv (LA.val K)) := by
  fun_induction pointSqr p pinv K a hf i with
  | case1 a hf i hu h p2 x ih =>
    intro f hS hB
    have hi1 : (i + 1).toNat = i.toNat + 1 := hf.succ (by omega)
    have hm := hP.pmul (R.uget a i h) (R.uget a i h) K (hS.val_lt _ _) (hS.val_lt _ _) hK
    rw [hS.fp_get] at hm
    simp only [Nat.lt_irrefl, ite_false] at hm
    refine ih f ((hS.set i h _ _ (by have := hm.1; omega) hm.2).congr fun y hy => ?_)
      (fun y hy hyn => ?_)
    · simp only [upd, hi1]
      by_cases y0 : y = i.toNat
      · subst y0; simp
      · simp only [y0, ite_false]; grind
    · rw [R.size_uset] at hyn
      rw [dg_uset]; split
      · exact hm.1
      · exact hB y (by omega) hyn
  | case2 a hf i hu =>
    intro f hS hB
    have hi := not_lt_toNat hu
    rw [hf.usz_toNat] at hi
    intro y hy
    refine ⟨hB y (by omega) hy, ?_⟩
    rw [(hS y hy).2]; simp only [show y < i.toNat by omega, ite_true]

end

end Ntt

end MPN
