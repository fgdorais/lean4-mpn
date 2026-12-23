/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Prime
public import MPN.Integer
import all MPN.Prime
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2

/-!
# The Jacobi and Kronecker symbols

`GInt.kronecker a b` is the Kronecker symbol `(a/b)`, GMP's `mpz_kronecker`, which is also its
`mpz_jacobi` and `mpz_legendre`: the Jacobi symbol for odd `b > 0`, the Legendre symbol for an odd
prime `b`. It is proved to compute `Prime.kronecker`, which states the symbol plainly on `Int`:
`(a/0) = 1` if `|a| = 1` and `0` otherwise, and for `b = ±2ᵛ n` with `n` odd,
`(a/b) = (a / -1)^[b < 0] (a/2)ᵛ (a/n)`, where `(a / -1) = -1` iff `a < 0`, `(a/2)` is `0` for even
`a`, `-1` for `a ≡ ±3 (mod 8)` and `1` for `a ≡ ±1 (mod 8)`, and `(a/n)` is the Jacobi symbol
`Prime.jacobi` by its textbook algorithm. That this algorithm computes the product of Legendre
symbols, which needs quadratic reciprocity, is not proved.

`GNat.jacobi` runs that algorithm on `GNat`, one division per step, until the modulus fits in a
word, and then on words (`GNat.jacobiW`). It takes time quadratic in the size, like the Euclidean
algorithm by divisions: GMP's subquadratic algorithm follows another path, whose agreement with
this one would need properties of the symbol that are not proved here.
-/

namespace MPN

namespace Prime

/-- The Kronecker symbol `(a/b)` (see the module documentation). -/
public def kronecker (a b : Int) : Int :=
  if b = 0 then (if a.natAbs = 1 then 1 else 0)
  else
    let v := twoAdic b.natAbs
    let n := b.natAbs / 2 ^ v
    let s₂ : Int :=
      if v = 0 then 1
      else if a % 2 = 0 then 0
      else if v % 2 = 1 ∧ (a % 8 = 3 ∨ a % 8 = 5) then -1
      else 1
    let s₁ : Int := if b < 0 ∧ a < 0 then -1 else 1
    s₁ * s₂ * jacobi (a % n).toNat n

theorem jacobi_mod (a n : Nat) : jacobi (a % n) n = jacobi a n := by
  conv => lhs; rw [jacobi]
  conv => rhs; rw [jacobi]
  simp only [Nat.mod_mod]

/-- `twoAdic z` is the position of the lowest one bit of `z ≠ 0`. -/
theorem twoAdic_eq (z t : Nat) (h₁ : z.testBit t = true) (h₂ : ∀ j < t, z.testBit j = false) :
    twoAdic z = t := by
  induction t generalizing z with
  | zero =>
    have hz : z % 2 = 1 := by rw [Nat.testBit_zero] at h₁; simpa using h₁
    rw [twoAdic, dite_eq_right (by lia)]
  | succ t ih =>
    have h0 := h₂ 0 (by lia)
    rw [Nat.testBit_zero] at h0
    have hz : z % 2 = 0 := by simpa using h0
    have hz0 : z ≠ 0 := by
      intro h; subst h; simp at h₁
    rw [twoAdic, dite_eq_left ⟨hz0, hz⟩, ih (z / 2)]
    · rwa [Nat.testBit_add_one] at h₁
    · intro j hj; have := h₂ (j + 1) (by lia); rwa [Nat.testBit_add_one] at this

end Prime

namespace GNat

variable {A : Type} [C : NatLimbs A]

theorem toNat_log2 (x : UInt64) : x.log2.toNat = x.toNat.log2 := rfl

/--
`Prime.jacobi a.toNat n.toNat`, negated when `neg`, on words (`jacobiW_eq`): the same algorithm,
with the trailing zeros of `r` as the logarithm of `r ^ (r - 1)`.
-/
public def jacobiW (neg : Bool) (a n : UInt64) : Int :=
  if n ≤ 1 then (if neg then -1 else 1)
  else
    let r := a % n
    if r = 0 then 0
    else
      let t := (r ^^^ (r - 1)).log2
      let b := r >>> t
      let n8 := n % 8
      let neg := if t % 2 = 1 ∧ (n8 = 3 ∨ n8 = 5) then !neg else neg
      let neg := if b % 4 = 3 ∧ n % 4 = 3 then !neg else neg
      jacobiW neg (n % b) b
termination_by n.toNat
decreasing_by
  have h₁ : r.toNat < n.toNat := by
    rw [UInt64.toNat_mod]; exact Nat.mod_lt _ (by rw [UInt64.le_iff_toNat_le] at *; simp at *; lia)
  have h₂ : b.toNat ≤ r.toNat := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
  lia

public theorem jacobiW_eq (neg : Bool) (a n : UInt64) :
    jacobiW neg a n = (if neg then -1 else 1) * Prime.jacobi a.toNat n.toNat := by
  induction neg, a, n using jacobiW.induct with
  | case1 a n hn =>
    have hn' : n.toNat ≤ 1 := by rw [UInt64.le_iff_toNat_le] at hn; simpa using hn
    rw [jacobiW, ite_eq_left hn, Prime.jacobi, dite_eq_left hn']
    simp
  | case2 neg a n hn hneg =>
    have hn' : n.toNat ≤ 1 := by rw [UInt64.le_iff_toNat_le] at hn; simpa using hn
    rw [jacobiW, ite_eq_left hn, Prime.jacobi, dite_eq_left hn']
    simp
  | case3 neg a n hn r hr =>
    simp only [r] at hr
    have hn' : ¬ n.toNat ≤ 1 := by rw [UInt64.le_iff_toNat_le] at hn; simpa using hn
    have hr' : a.toNat % n.toNat = 0 := by rw [← UInt64.toNat_mod, hr]; rfl
    rw [jacobiW, ite_eq_right hn]; dsimp only; rw [ite_eq_left hr, Prime.jacobi, dite_eq_right hn', dite_eq_left hr']
    simp
  | case4 neg a n hn r hr t b n8 neg₁ neg₂ ih =>
    simp only [r, t, b, n8, neg₁, neg₂, dite_eq_ite] at hr ih
    have hn' : ¬ n.toNat ≤ 1 := by rw [UInt64.le_iff_toNat_le] at hn; simpa using hn
    have hR : (a % n).toNat = a.toNat % n.toNat := UInt64.toNat_mod _ _
    have hr' : a.toNat % n.toNat ≠ 0 := by
      rw [← hR]; intro e; exact hr (UInt64.toNat_inj.1 (by rw [e]; rfl))
    have hx : ((a % n) ^^^ (a % n - 1)).toNat = (a.toNat % n.toNat) ^^^ (a.toNat % n.toNat - 1) := by
      rw [UInt64.toNat_xor, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hR]; simp; lia), hR]
      rfl
    have ht : ((a % n) ^^^ (a % n - 1)).log2.toNat = Prime.twoAdic (a.toNat % n.toNat) := by
      rw [toNat_log2, hx]
      exact (Prime.twoAdic_eq _ _ (GNat.testBit_log2_xor_sub_one hr').1
        (GNat.testBit_log2_xor_sub_one hr').2).symm
    have ht64 : ((a % n) ^^^ (a % n - 1)).log2.toNat < 64 := by
      rw [toNat_log2]
      have := ((a % n) ^^^ (a % n - 1)).toNat_lt
      rcases Nat.eq_zero_or_pos ((a % n) ^^^ (a % n - 1)).toNat with h | h
      · rw [h]; decide
      · exact (Nat.log2_lt (by lia)).2 this
    have hb : ((a % n) >>> ((a % n) ^^^ (a % n - 1)).log2).toNat =
        a.toNat % n.toNat / 2 ^ Prime.twoAdic (a.toNat % n.toNat) := by
      rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt ht64, ht, hR, Nat.shiftRight_eq_div_pow]
    have e₁ : ((a % n) ^^^ (a % n - 1)).log2 % 2 = 1 ↔ Prime.twoAdic (a.toNat % n.toNat) % 2 = 1 := by
      rw [← UInt64.toNat_inj, UInt64.toNat_mod, ht]; simp
    have e₃ : n % 8 = 3 ↔ n.toNat % 8 = 3 := by rw [← UInt64.toNat_inj, UInt64.toNat_mod]; simp
    have e₅ : n % 8 = 5 ↔ n.toNat % 8 = 5 := by rw [← UInt64.toNat_inj, UInt64.toNat_mod]; simp
    have e₄ : n % 4 = 3 ↔ n.toNat % 4 = 3 := by rw [← UInt64.toNat_inj, UInt64.toNat_mod]; simp
    have e₆ : (a % n) >>> ((a % n) ^^^ (a % n - 1)).log2 % 4 = 3 ↔
        a.toNat % n.toNat / 2 ^ Prime.twoAdic (a.toNat % n.toNat) % 4 = 3 := by
      rw [← UInt64.toNat_inj, UInt64.toNat_mod, hb]; simp
    rw [jacobiW, ite_eq_right hn]; dsimp only; rw [ite_eq_right hr, ih]
    conv => rhs; rw [Prime.jacobi, dite_eq_right hn', dite_eq_right hr']
    dsimp only
    simp only [UInt64.toNat_mod, hb, e₁, e₃, e₄, e₅, e₆]
    cases neg <;> (repeat' split) <;> simp_all <;> lia

theorem twoAdic_eq_ctz (x : GNat A) (hx : x.toNat ≠ 0) : Prime.twoAdic x.toNat = x.ctz :=
  Prime.twoAdic_eq _ _ (ctz_spec x hx).1 (ctz_spec x hx).2

theorem two_pow_le_toNat_large (a : A) (h) : 2 ^ 64 ≤ (large a h : GNat A).toNat := h.2

/--
The Jacobi symbol `(a/n)` for odd `n`, `Prime.jacobi a.toNat n.toNat` (`jacobi_eq`): its textbook
algorithm on `GNat` while `n` has more than one limb, then on `Nat`.
-/
@[specialize] public def jacobi (a n : GNat A) : Int :=
  match n with
  | small w =>
    match a % small w with
    | small r => jacobiW false r w
    | large _ _ => 1  -- only for `w = 0`
  | large l h =>
    let n := large l h
    let r := a % n
    if r.isZero then 0
    else
      let t := r.ctz
      let b := r.shiftRight t
      let n8 := (n.land (ofNat 7)).toNat
      let s : Int := if t % 2 = 1 ∧ (n8 = 3 ∨ n8 = 5) then -1 else 1
      let s := if (b.land (ofNat 3)).toNat = 3 ∧ n8 % 4 = 3 then -s else s
      s * jacobi (n % b) b
termination_by n.toNat
decreasing_by
  have : r.toNat < n.toNat := by
    have := two_pow_le_toNat_large l h
    rw [toNat_hMod]; exact Nat.mod_lt _ (by lia)
  have : b.toNat ≤ r.toNat := by
    rw [toNat_shiftRight]; exact Nat.div_le_self _ _
  lia

theorem and7 (x : Nat) : x &&& 7 = x % 8 := Nat.and_two_pow_sub_one_eq_mod x 3
theorem and3 (x : Nat) : x &&& 3 = x % 4 := Nat.and_two_pow_sub_one_eq_mod x 2

public theorem jacobi_eq (a n : GNat A) : jacobi a n = Prime.jacobi a.toNat n.toNat := by
  induction a, n using jacobi.induct with
  | case1 a w r hr =>
    rw [jacobi]
    split
    · rename_i r' hr'
      rw [hr] at hr'; cases hr'
      have := congrArg toNat hr
      rw [toNat_hMod, toNat_small, toNat_small] at this
      rw [jacobiW_eq, toNat_small, ← this, Prime.jacobi_mod]
      simp
    · rename_i l h' hr'
      rw [hr] at hr'; cases hr'
  | case2 a w l h' hr =>
    rw [jacobi]
    split
    · rename_i r' hr'
      rw [hr] at hr'; cases hr'
    · rename_i l' h'' hr'
      have := congrArg toNat hr
      have h2 := two_pow_le_toNat_large l h'
      rw [toNat_hMod, toNat_small] at this
      have hw : w.toNat = 0 := by
        have := w.toNat_lt
        rcases Nat.eq_zero_or_pos w.toNat with h | h
        · exact h
        · have := Nat.mod_lt a.toNat h; lia
      rw [toNat_small, hw, Prime.jacobi, dite_eq_left (by lia)]
  | case3 a l h n r hr =>
    have := two_pow_le_toNat_large l h
    rw [isZero_iff, toNat_hMod] at hr
    rw [jacobi, Prime.jacobi, dite_eq_right (by lia)]
    simp only
    rw [ite_eq_left ((isZero_iff _).2 (by rw [toNat_hMod]; exact hr)), dite_eq_left hr]
  | case4 a l h n r hr t b ih =>
    simp only [n, r, t, b] at hr ih
    have hN := two_pow_le_toNat_large l h
    have hr0 : (a % large l h).toNat ≠ 0 := fun e => hr ((isZero_iff _).2 e)
    have htw : Prime.twoAdic (a.toNat % (large l h).toNat) = (a % large l h).ctz := by
      rw [← twoAdic_eq_ctz _ hr0, toNat_hMod]
    have hb : ((a % large l h).shiftRight (a % large l h).ctz).toNat =
        a.toNat % (large l h).toNat / 2 ^ (a % large l h).ctz := by
      rw [toNat_shiftRight, toNat_hMod]
    have hr0' : ¬ a.toNat % (large l h).toNat = 0 := by rw [← toNat_hMod]; exact hr0
    rw [jacobi]
    dsimp only
    rw [ite_eq_right_iff.mpr (fun e => absurd e hr), ih]
    conv => rhs; rw [Prime.jacobi]
    rw [dite_eq_right (by lia), dite_eq_right hr0']
    dsimp only
    simp only [toNat_hMod, toNat_land, toNat_ofNat, and7, and3, htw, hb,
      Nat.mod_mod_of_dvd _ (show 4 ∣ 8 by decide)]

end GNat

namespace GInt

variable {A : Type} [C : NatLimbs A]

/--
The Kronecker symbol `(a/b)`, like GMP's `mpz_kronecker`, `mpz_jacobi` and `mpz_legendre`:
`Prime.kronecker a.toInt b.toInt` (`kronecker_eq`).
-/
@[specialize] public def kronecker (a b : GInt A) : Int :=
  let bm := b.natAbs
  if bm.isZero then (if a.natAbs.isOne then 1 else 0)
  else
    let v := bm.ctz
    let n := bm.shiftRight v
    let a8 := (a.emod (ofNat 8)).natAbs.toNat
    let s₂ : Int :=
      if v = 0 then 1
      else if a8 % 2 = 0 then 0
      else if v % 2 = 1 ∧ (a8 = 3 ∨ a8 = 5) then -1
      else 1
    let s₁ : Int := if b.isNeg && a.isNeg then -1 else 1
    s₁ * s₂ * GNat.jacobi (a.emod (nonneg n)).natAbs n

public theorem kronecker_eq (a b : GInt A) : kronecker a b = Prime.kronecker a.toInt b.toInt := by
  unfold kronecker Prime.kronecker
  by_cases hb : b.toInt = 0
  · have : b.natAbs.isZero = true := by rw [GNat.isZero_iff, toNat_natAbs, hb]; rfl
    rw [ite_eq_left this, ite_eq_left hb]
    by_cases ha : a.toInt.natAbs = 1
    · rw [ite_eq_left ((GNat.isOne_iff _).2 (by rw [toNat_natAbs, ha])), ite_eq_left ha]
    · rw [ite_eq_right (by rw [GNat.isOne_iff, toNat_natAbs]; exact ha), ite_eq_right ha]
  have hb' : ¬ b.natAbs.isZero = true := by rw [GNat.isZero_iff, toNat_natAbs]; lia
  rw [ite_eq_right hb', ite_eq_right hb]
  dsimp only
  have hv : b.natAbs.ctz = Prime.twoAdic b.toInt.natAbs := by
    rw [← toNat_natAbs, GNat.twoAdic_eq_ctz _ (by rw [toNat_natAbs]; lia)]
  have hn : (b.natAbs.shiftRight b.natAbs.ctz).toNat = b.toInt.natAbs / 2 ^ Prime.twoAdic b.toInt.natAbs := by
    rw [GNat.toNat_shiftRight, toNat_natAbs, hv]
  have ha8 : ((a.emod (ofNat 8)).natAbs.toNat : Int) = a.toInt % 8 := by
    rw [toNat_natAbs, toInt_emod, toInt_ofNat]
    exact Int.natAbs_of_nonneg (Int.emod_nonneg _ (by decide))
  have hpos : 0 < b.toInt.natAbs / 2 ^ Prime.twoAdic b.toInt.natAbs := by
    obtain ⟨c, hc⟩ := Prime.pow_twoAdic_dvd b.toInt.natAbs
    have := Nat.two_pow_pos (Prime.twoAdic b.toInt.natAbs)
    rw [Nat.div_eq_of_eq_mul_right this hc]
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, Nat.mul_zero] at hc; lia
    · exact h
  have hj : (a.emod (nonneg (b.natAbs.shiftRight b.natAbs.ctz))).natAbs =
      GNat.ofNat (a.toInt % ((b.toInt.natAbs / 2 ^ Prime.twoAdic b.toInt.natAbs : Nat) : Int)).toNat := by
    rw [← GNat.toNat_inj, GNat.toNat_ofNat, toNat_natAbs, toInt_emod, toInt_nonneg, hn]
    have := Int.emod_nonneg a.toInt (b := ((b.toInt.natAbs / 2 ^ Prime.twoAdic b.toInt.natAbs : Nat) : Int)) (by lia)
    lia
  rw [hj, GNat.jacobi_eq, GNat.toNat_ofNat, hn, hv]
  have hneg : (b.isNeg && a.isNeg) = true ↔ b.toInt < 0 ∧ a.toInt < 0 := by
    rw [Bool.and_eq_true, isNeg_iff, isNeg_iff]
  generalize (a.emod (ofNat 8)).natAbs.toNat = k at ha8 ⊢
  have e₂ : k % 2 = 0 ↔ a.toInt % 2 = 0 := by lia
  have e₃ : k = 3 ↔ a.toInt % 8 = 3 := by lia
  have e₅ : k = 5 ↔ a.toInt % 8 = 5 := by lia
  simp only [hneg, e₂, e₃, e₅]

end GInt

end MPN
