/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais, Kim Morrison
-/
module

public import MPN.Ntt.Coef
public import MPN.Ntt.Twiddle
public import MPN.Ntt.Inv

/-!
# The convolution modulo one prime

From the proofs of Kim Morrison's draft of big numbers for Lean core.
-/

set_option linter.unusedSectionVars false

namespace MPN

namespace Ntt

section
variable {q : Nat} [NeZero q]

public theorem ev_eq_pev (f : Nat → Fin q) (c : Fin q) (n : Nat) : ev f 0 c n = pev f c n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ev, pev, ih, Nat.zero_add]

public theorem pev_smul (f : Nat → Fin q) (c x : Fin q) (n : Nat) :
    pev (fun t => f t * c) x n = pev f x n * c := by
  induction n with
  | zero => simp only [pev]; grind
  | succ n ih => rw [pev, pev, ih]; grind

public theorem pconv_scale (A B : Nat → Fin q) (c : Fin q) (m t : Nat) :
    pconv (fun u => A u * c) (fun u => B u * c) m t = pconv A B m t * (c * c) := by
  induction m with
  | zero => simp only [pconv]; grind
  | succ m ih =>
    simp only [pconv, ih]
    split <;> grind

public theorem fp_pconv (A B : Nat → Nat) (m t : Nat) :
    fp q (pconv A B m t) = pconv (fun u => fp q (A u)) (fun u => fp q (B u)) m t := by
  induction m with
  | zero => simp only [pconv]; exact fp_zero
  | succ m ih =>
    simp only [pconv]
    rw [fp_add, fp_mul, ih]
    split
    · rfl
    · rw [fp_zero]

public theorem fpow_mul_distrib (a b : Fin q) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp only [fpow_zero]; grind
  | succ n ih => rw [fpow_succ, fpow_succ, fpow_succ, ih]; grind

omit [NeZero q] in
/-- An inverse level at `x < L` only reads the entries below `L`. -/
public theorem ilvlF_congr_lt (zi : Nat → Fin q) (B L : Nat) (hB : 0 < B) (hBL : L % (2 * B) = 0)
    (g g' : Nat → Fin q) (h : ∀ y, y < L → g y = g' y) (x : Nat) (hx : x < L) :
    ilvlF zi (2 * B) g x = ilvlF zi (2 * B) g' x := by
  simp only [ilvlF, show 2 * B / 2 = B by omega]
  have hq := Nat.div_add_mod x (2 * B)
  have hr := Nat.mod_lt x (show 0 < 2 * B by omega)
  have hblk : x / (2 * B) * (2 * B) + 2 * B ≤ L := by
    obtain ⟨M, hM⟩ : ∃ M, L = M * (2 * B) := ⟨L / (2 * B), by
      have := Nat.div_add_mod L (2 * B); rw [hBL] at this; rw [Nat.mul_comm]; omega⟩
    have : x / (2 * B) < M := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    have := Nat.mul_le_mul_right (2 * B) (show x / (2 * B) + 1 ≤ M by omega)
    rw [Nat.add_mul] at this; omega
  have hxe : x / (2 * B) * (2 * B) + x % (2 * B) = x := by rw [Nat.mul_comm]; exact hq
  split
  · rw [h x hx, h (x + B) (by omega)]
  · rw [h x hx, h (x - B) (by omega)]

omit [NeZero q] in
public theorem invF_congr_lt (zi : Nat → Fin q) (L : Nat) : ∀ (e : Nat), L % 2 ^ e = 0 →
    ∀ (g g' : Nat → Fin q), (∀ y, y < L → g y = g' y) → ∀ x, x < L →
      invF zi e g x = invF zi e g' x := by
  intro e
  induction e with
  | zero => intro _ g g' h x hx; exact h x hx
  | succ e ih =>
    intro hL g g' h x hx
    have hL' : L % 2 ^ e = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega))
      (Nat.dvd_of_mod_eq_zero hL))
    simp only [invF]
    rw [Nat.pow_succ, Nat.mul_comm] at hL ⊢
    exact ilvlF_congr_lt zi (2 ^ e) L (Nat.two_pow_pos e) hL _ _ (ih hL' g g' h) x hx

/-- The split is the first level of the transform on the padded coefficients. -/
public theorem splitS_eq_lvlF (z : Nat → Fin q) (hz : z 0 = 1) (A : Nat → Fin q) (half cnt : Nat)
    (hA : ∀ u, cnt ≤ u → A u = 0) (_hc : cnt ≤ 2 * half) (y : Nat) (hy : y < 2 * half) :
    splitS A half cnt y = lvlF z (2 * half) A y := by
  simp only [splitS, lvlF, show 2 * half / 2 = half by omega, Nat.mod_eq_of_lt hy,
    Nat.div_eq_of_lt hy, hz]
  split
  · by_cases h1 : y < cnt <;> by_cases h2 : y + half < cnt <;> simp only [h1, h2, ite_true, ite_false] <;>
      (try rw [hA y (by omega)]) <;> (try rw [hA (y + half) (by omega)]) <;> grind
  · by_cases h1 : y - half < cnt <;> by_cases h2 : y < cnt <;> simp only [h1, h2, ite_true, ite_false] <;>
      (try rw [hA y (by omega)]) <;> (try rw [hA (y - half) (by omega)]) <;> grind

/-- `fp (x^(2^e) mod p) = fp x ^ 2^e`. -/
public theorem fp_powSq (x e : Nat) : fp q (powSq q x e) = fp q x ^ (2 ^ e) := by
  induction e generalizing x with
  | zero => simp only [powSq, Nat.pow_zero, fp_mod]; rw [fpow_one]
  | succ e ih =>
    rw [powSq, ih, fp_mod, fp_mul, Nat.pow_succ, Nat.mul_comm, fpow_mul]
    congr 1
    rw [show (2 : Nat) = 1 + 1 by rfl, fpow_succ, fpow_one]

public theorem fp_two : fp q 2 = 2 := by
  rw [show (2 : Nat) = 1 + 1 by rfl, fp_add, fp_one]; grind

end

variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L] [N : NttOps A L]

section
variable {p pinv : L} (hP : NttPrime A p pinv) [NeZero (LA.val p)]
include hP

public theorem NttPrime.mv_of_fp (x : L) (c : Fin (LA.val p))
    (h : fp (LA.val p) (LA.val x) = c * fp (LA.val p) (2 ^ LA.w)) :
    mv A p pinv (LA.val x) = c := by
  simp only [mv]; rw [h, Lean.Grind.Semiring.mul_assoc, hP.r_rinv]; grind

public theorem NttPrime.mont_one (r2 : L) (hr2 : LA.val r2 < LA.val p) :
    LA.val (red (A := A) p (mont (A := A) p pinv R.one r2)) < LA.val p ∧
      mv A p pinv (LA.val (red (A := A) p (mont (A := A) p pinv R.one r2))) =
        mv A p pinv (LA.val r2) * rinv A p pinv := by
  have hb : LA.val (R.one : L) * LA.val r2 < 2 ^ LA.w * LA.val p := by
    rw [R.val_one, Nat.one_mul]
    exact Nat.lt_of_lt_of_le hr2 (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  refine ⟨hP.redp_lt _ (hP.mont_lt _ _ hb), ?_⟩
  simp only [mv]; rw [hP.fp_redp, hP.mv_mont _ _ hb]; simp only [mv]
  rw [R.val_one, fp_one]; grind

end

/-- `2^maxK < p` for the primes of the table. -/
public theorem NttOps.maxK_lt (i : Nat) (hi : i < N.count) : 2 ^ N.maxK < LA.val (N.P i) := by
  have hC := N.facts i hi
  have hd := hC.dvd
  have hp := hC.prime.pos
  have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hd)
  omega

public theorem NttOps.maxK_lt_w (hc : 0 < N.count) : N.maxK < LA.w := by
  have h1 := NttOps.maxK_lt (A := A) 0 hc
  have h2 := LA.val_lt (N.P 0)
  exact (Nat.pow_lt_pow_iff_right (by decide)).mp (Nat.lt_trans h1 h2)

public theorem prime_fin (i : Nat) (hi : i < N.count) [NeZero (LA.val (N.P i))] :
    mv A (N.P i) (N.Pinv i) (LA.val (N.R2 i)) = fp (LA.val (N.P i)) (2 ^ LA.w) ∧
    LA.val (N.R2 i) < LA.val (N.P i) ∧
    mv A (N.P i) (N.Pinv i) (LA.val (N.W i)) ^ (2 ^ (N.maxK - 1)) = -1 ∧
    mv A (N.P i) (N.Pinv i) (LA.val (N.W i)) * mv A (N.P i) (N.Pinv i) (LA.val (N.Wi i)) = 1 := by
  have hC := N.facts i hi
  have hP := hC.prime
  have hr := hP.r_rinv
  refine ⟨hP.mv_of_fp _ _ ?_, ?_, ?_, ?_⟩
  · rw [hC.r2, fp_mod, Nat.two_mul, Nat.pow_add, fp_mul]
  · rw [hC.r2]; exact Nat.mod_lt _ (by have := hP.pos; omega)
  · have h := hC.w_order
    have h0 : fp (LA.val (N.P i)) (powSq (LA.val (N.P i)) (LA.val (N.W i)) (N.maxK - 1) +
        powSq (LA.val (N.P i)) (2 ^ LA.w) (N.maxK - 1)) = 0 := by
      rw [← fp_mod, h]; exact fp_zero
    rw [fp_add, fp_powSq, fp_powSq] at h0
    simp only [mv]
    rw [fpow_mul_distrib]
    have e : fp (LA.val (N.P i)) (LA.val (N.W i)) ^ 2 ^ (N.maxK - 1) =
        - fp (LA.val (N.P i)) (2 ^ LA.w) ^ 2 ^ (N.maxK - 1) := by grind
    rw [e, show ∀ a b : Fin (LA.val (N.P i)), -a * b = -(a * b) from fun a b => by grind,
      ← fpow_mul_distrib, hr]
    rw [show (1 : Fin (LA.val (N.P i))) ^ 2 ^ (N.maxK - 1) = 1 from Lean.Grind.Semiring.one_pow _]
  · simp only [mv]
    have h := hC.w_inv
    have : fp (LA.val (N.P i)) (LA.val (N.W i) * LA.val (N.Wi i)) =
        fp (LA.val (N.P i)) (2 ^ LA.w) * fp (LA.val (N.P i)) (2 ^ LA.w) := by
      rw [← fp_mod, h, fp_mod, Nat.two_mul, Nat.pow_add, fp_mul]
    rw [fp_mul] at this
    have e : fp (LA.val (N.P i)) (LA.val (N.W i)) * rinv A (N.P i) (N.Pinv i) *
        (fp (LA.val (N.P i)) (LA.val (N.Wi i)) * rinv A (N.P i) (N.Pinv i)) =
        (fp (LA.val (N.P i)) (LA.val (N.W i)) * fp (LA.val (N.P i)) (LA.val (N.Wi i))) *
          (rinv A (N.P i) (N.Pinv i) * rinv A (N.P i) (N.Pinv i)) := by grind
    rw [e, this]
    have e2 : fp (LA.val (N.P i)) (2 ^ LA.w) * fp (LA.val (N.P i)) (2 ^ LA.w) *
        (rinv A (N.P i) (N.Pinv i) * rinv A (N.P i) (N.Pinv i)) =
        (fp (LA.val (N.P i)) (2 ^ LA.w) * rinv A (N.P i) (N.Pinv i)) *
          (fp (LA.val (N.P i)) (2 ^ LA.w) * rinv A (N.P i) (N.Pinv i)) := by grind
    rw [e2, hr]; grind

/-- The word `p - (p - 1) / 2^k`, the inverse of `2^k` modulo `p_i`. -/
@[expose] public def linvW (i k : Nat) : L :=
  R.sub (N.P i) (R.shr (R.sub (N.P i) R.one) (R.ofUSize k.toUSize))

/-- The inverse of `2^k` modulo `p_i`. -/
public theorem linv_spec (i : Nat) (hi : i < N.count) [NeZero (LA.val (N.P i))] (k : Nat)
    (hk : k ≤ N.maxK) :
    LA.val (linvW (A := A) i k) < LA.val (N.P i) ∧
      fp (LA.val (N.P i)) 2 ^ k * fp (LA.val (N.P i)) (LA.val (linvW (A := A) i k)) = 1 := by
  have hC := N.facts i hi
  have hP := hC.prime
  have hp := hP.pos
  have hlt := hP.p_lt
  have hd := hC.dvd
  have hkw : k < LA.w := Nat.lt_of_le_of_lt hk (NttOps.maxK_lt_w (A := A) (by omega))
  have hkw2 : k < 2 ^ LA.w := Nat.lt_of_lt_of_le hkw (Nat.le_of_lt Nat.lt_two_pow_self)
  have e1 : LA.val (R.sub (N.P i) R.one) = LA.val (N.P i) - 1 := by
    rw [R.val_sub, R.val_one]
    rw [show LA.val (N.P i) + (2 ^ LA.w - 1) = LA.val (N.P i) - 1 + 2 ^ LA.w by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have ek : LA.val (R.ofUSize k.toUSize : L) % LA.w = k := by
    rw [R.val_ofUSize, USize.toNat_ofNat_of_lt' (by
      have : k ≤ 32 := by have := N.maxK_le; omega
      have : 2 ^ 32 ≤ USize.size := USize.le_size
      omega), Nat.mod_eq_of_lt hkw2, Nat.mod_eq_of_lt hkw]
  have e2 : LA.val (R.shr (R.sub (N.P i) R.one) (R.ofUSize k.toUSize)) =
      (LA.val (N.P i) - 1) / 2 ^ k := by
    rw [R.val_shr, e1, ek]
  have hdk : (LA.val (N.P i) - 1) / 2 ^ k * 2 ^ k = LA.val (N.P i) - 1 := by
    apply Nat.div_mul_cancel
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) (Nat.dvd_of_mod_eq_zero hd)
  have hk2 : 2 ^ k ≤ 2 ^ N.maxK := Nat.pow_le_pow_right (by decide) hk
  have hK := NttOps.maxK_lt (A := A) i hi
  have hpos : 1 ≤ (LA.val (N.P i) - 1) / 2 ^ k := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]; omega
  have hle : (LA.val (N.P i) - 1) / 2 ^ k ≤ LA.val (N.P i) :=
    Nat.le_trans (Nat.div_le_self _ _) (by omega)
  have e3 : LA.val (linvW (A := A) i k) = LA.val (N.P i) - (LA.val (N.P i) - 1) / 2 ^ k := by
    simp only [linvW]
    rw [R.val_sub, e2, show LA.val (N.P i) + (2 ^ LA.w - (LA.val (N.P i) - 1) / 2 ^ k) =
      LA.val (N.P i) - (LA.val (N.P i) - 1) / 2 ^ k + 2 ^ LA.w by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [e3]; omega, ?_⟩
  rw [e3, ← fp_pow, ← fp_mul]
  have : 2 ^ k * (LA.val (N.P i) - (LA.val (N.P i) - 1) / 2 ^ k) =
      1 + (2 ^ k - 1) * LA.val (N.P i) := by
    have h1 := Nat.mul_sub (2 ^ k) (LA.val (N.P i)) ((LA.val (N.P i) - 1) / 2 ^ k)
    have h2 : 2 ^ k * ((LA.val (N.P i) - 1) / 2 ^ k) = LA.val (N.P i) - 1 := by
      rw [Nat.mul_comm]; exact hdk
    have h3 : (2 ^ k - 1) * LA.val (N.P i) = 2 ^ k * LA.val (N.P i) - LA.val (N.P i) := by
      rw [Nat.sub_mul, Nat.one_mul]
    have h4 : LA.val (N.P i) ≤ 2 ^ k * LA.val (N.P i) :=
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have h5 : 2 ^ k * ((LA.val (N.P i) - 1) / 2 ^ k) ≤ 2 ^ k * LA.val (N.P i) :=
      Nat.mul_le_mul_left _ hle
    omega
  rw [this, fp_add_mul_self, fp_one]

/-- The coefficient `u < c` of `b` bits of `X`. -/
@[expose] public def coefN (X b c : Nat) (u : Nat) : Nat := if u < c then X / 2 ^ (b * u) % 2 ^ b else 0

public theorem cfv_eq {p pinv : L} [NeZero (LA.val p)] (X b c u : Nat) :
    cfv A p pinv X b c u = fp (LA.val p) (coefN X b c u) * rinv A p pinv := by
  simp only [cfv, coefN, mv]; split
  · rfl
  · rw [fp_zero]; grind

/-- The forward transform of the split computes the evaluations of the coefficients. -/
public theorem fwd_split_ev {q : Nat} [NeZero q] (z : Nat → Fin q) (k : Nat) (hk : 1 ≤ k)
    (hz : TwOK z (2 ^ (k - 1))) (A : Nat → Fin q) (cnt : Nat) (hA : ∀ u, cnt ≤ u → A u = 0)
    (hc : cnt ≤ 2 ^ k) (l : Nat) (hl : l < 2 ^ k) :
    fwdF z (k - 1) (splitS A (2 ^ (k - 1)) cnt) l = pev A (kap z l) cnt := by
  have hk2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [show k = k - 1 + 1 by omega, Nat.pow_succ]; simp only [Nat.add_sub_cancel]; omega
  have hT := evInv_top z (2 * 2 ^ (k - 1)) A
  rw [show 2 * 2 ^ (k - 1) = 2 ^ (k - 1 + 1) by rw [Nat.pow_succ]; omega] at hT
  have hE := evInv_lvlF z (2 ^ (k - 1)) hz A A (k - 1) (by
    rw [show 2 * 2 ^ (k - 1) = 2 ^ (k - 1 + 1) by rw [Nat.pow_succ]; omega]; exact hT)
  rw [show 2 ^ (k - 1 + 1) = 2 * 2 ^ (k - 1) by rw [Nat.pow_succ]; omega] at hE
  have hE' : EvInv z (2 * 2 ^ (k - 1)) A (splitS A (2 ^ (k - 1)) cnt) (2 ^ (k - 1)) := by
    intro l' hl'
    rw [← hE l' hl']
    apply ev_congr
    intro t ht
    have hsz := Nat.two_pow_pos (k - 1)
    have : l' / 2 ^ (k - 1) * 2 ^ (k - 1) + t < 2 * 2 ^ (k - 1) := by
      have h1 : l' / 2 ^ (k - 1) < 2 := by rw [Nat.div_lt_iff_lt_mul hsz]; omega
      have : l' / 2 ^ (k - 1) * 2 ^ (k - 1) ≤ 1 * 2 ^ (k - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    rw [splitS_eq_lvlF z hz.1 A _ cnt hA (by omega) _ this]
  rw [fwdF_ev z _ hz A (k - 1) _ hE' l (by omega), ev_eq_pev]
  rw [show 2 * 2 ^ (k - 1) = cnt + (2 * 2 ^ (k - 1) - cnt) by omega, pev_zero_tail A _ cnt _ hA]

/-- The twiddles of the transform of length `2^k` modulo `p_i`, from the root `w`. -/
@[expose] public def twZ (i k : Nat) [NeZero (LA.val (N.P i))] (w : L) : Nat → Fin (LA.val (N.P i)) :=
  Tf (fun l => mv A (N.P i) (N.Pinv i) (LA.val (sqrN (A := A) (N.P i) (N.Pinv i) w (N.maxK - k))) ^
    (2 ^ (k - 2 - l)))

/-- The twiddles of the transform of length `2^k` modulo `p_i`, and their inverses. -/
public theorem convTw_spec (i : Nat) (hi : i < N.count) [NeZero (LA.val (N.P i))] (k : Nat)
    (hk2 : 2 ≤ k) (hk : k ≤ N.maxK) :
    TwOK (twZ (A := A) i k (N.W i)) (2 ^ (k - 1)) ∧
    ∀ j, twZ (A := A) i k (N.W i) j * twZ (A := A) i k (N.Wi i) j = 1 := by
  have hC := N.facts i hi
  have hP := hC.prime
  obtain ⟨-, -, hw31, hwwi⟩ := prime_fin (A := A) i hi
  have hwL := hP.sqrN_spec (N.W i) hC.w_lt (N.maxK - k)
  have hwLi := hP.sqrN_spec (N.Wi i) hC.wi_lt (N.maxK - k)
  refine ⟨?_, Tf_mul_inv _ _ fun l => ?_⟩
  · apply Tf_twOK _ (k - 1)
    · rw [hwL.2, ← fpow_mul, ← fpow_mul,
        show 2 ^ (N.maxK - k) * (2 ^ (k - 2 - 0) * 2) = 2 ^ (N.maxK - 1) by
          rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega, hw31]
    · intro l hl
      rw [← fpow_mul, show 2 ^ (k - 2 - (l + 1)) * 2 = 2 ^ (k - 2 - l) by
        rw [← Nat.pow_succ]; congr 1; omega]
  · rw [← fpow_mul_distrib, hwL.2, hwLi.2, ← fpow_mul_distrib, hwwi, Lean.Grind.Semiring.one_pow,
      Lean.Grind.Semiring.one_pow]

/--
The constant of the pointwise products modulo `p_i`: it is below `p_i`, and it cancels the
Montgomery factors of the two operands and the factor `2^k` of the inverse transform.
-/
public theorem convScale_spec (i : Nat) (hi : i < N.count) [NeZero (LA.val (N.P i))] (k : Nat)
    (hk : k ≤ N.maxK) :
    LA.val (pointK (A := A) i k) < LA.val (N.P i) ∧
    ∀ C : Fin (LA.val (N.P i)),
      2 ^ k * (C * (rinv A (N.P i) (N.Pinv i) * rinv A (N.P i) (N.Pinv i)) *
        (rinv A (N.P i) (N.Pinv i) * mv A (N.P i) (N.Pinv i) (LA.val (pointK (A := A) i k)))) = C := by
  have hC := N.facts i hi
  have hP := hC.prime
  have hr := hP.r_rinv
  obtain ⟨hmr2, hr2, -, -⟩ := prime_fin (A := A) i hi
  have hlinv := linv_spec (A := A) i hi k hk
  rw [fp_two] at hlinv
  have m3 := hP.mulR _ _ hr2 hr2
  have m4 := hP.mulR _ _ m3.1 hr2
  have m5 := hP.mulR _ _ m4.1 hr2
  have mK := hP.mulR _ _ m5.1 hlinv.1
  rw [m5.2, m4.2, m3.2, hmr2] at mK
  have eK : pointK (A := A) i k = red (A := A) (N.P i) (mont (A := A) (N.P i) (N.Pinv i)
      (red (A := A) (N.P i) (mont (A := A) (N.P i) (N.Pinv i)
        (red (A := A) (N.P i) (mont (A := A) (N.P i) (N.Pinv i)
          (red (A := A) (N.P i) (mont (A := A) (N.P i) (N.Pinv i) (N.R2 i) (N.R2 i)))
          (N.R2 i))) (N.R2 i))) (linvW (A := A) i k)) := rfl
  rw [eK]
  refine ⟨mK.1, fun C => ?_⟩
  rw [mK.2]
  simp only [mv]
  have h2 := hlinv.2
  generalize fp (LA.val (N.P i)) (LA.val (linvW (A := A) i k)) = li at h2 ⊢
  generalize fp (LA.val (N.P i)) (2 ^ LA.w) = Rw at hr ⊢
  generalize rinv A (N.P i) (N.Pinv i) = ri at hr ⊢
  generalize (2 : Fin (LA.val (N.P i))) ^ k = E at h2 ⊢
  grind

public theorem pconv_cfv {p pinv : L} [NeZero (LA.val p)] (X Y b cx cy m t : Nat) :
    pconv (cfv A p pinv X b cx) (cfv A p pinv Y b cy) m t =
      fp (LA.val p) (pconv (coefN X b cx) (coefN Y b cy) m t) * (rinv A p pinv * rinv A p pinv) := by
  rw [show cfv A p pinv X b cx = fun u => fp (LA.val p) (coefN X b cx u) * rinv A p pinv from
      funext fun u => cfv_eq _ _ _ u,
    show cfv A p pinv Y b cy = fun u => fp (LA.val p) (coefN Y b cy u) * rinv A p pinv from
      funext fun u => cfv_eq _ _ _ u, pconv_scale, ← fp_pconv]

/--
The forward transform of a scaled linear convolution is the scaled product of the evaluations.
-/
public theorem fwdF_pconv_mul {q : Nat} [NeZero q] (z : Nat → Fin q) (k : Nat) (hk : 1 ≤ k)
    (hz : TwOK z (2 ^ (k - 1))) (A B : Nat → Fin q) (cx cy : Nat) (hA : ∀ u, cx ≤ u → A u = 0)
    (hc : cx + cy ≤ 2 ^ k + 1) (c d : Fin q) (l : Nat) (hl : l < 2 ^ k) :
    fwdF z k (fun t => pconv A B cy t * (c * d)) l =
      pev A (kap z l) cx * pev B (kap z l) cy * c * d := by
  have hk2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [show k = k - 1 + 1 by omega, Nat.pow_succ]; simp only [Nat.add_sub_cancel]; omega
  have hT := evInv_top z (2 * 2 ^ (k - 1)) (fun t => pconv A B cy t * (c * d))
  rw [← hk2] at hT
  rw [fwdF_ev z (2 ^ (k - 1)) hz _ k _ (by rw [← hk2]; exact hT) l (by omega), ev_eq_pev, pev_smul,
    ← hk2, ← pev_pconv _ _ _ cx _ hA cy hc]
  grind

/-- The inverse transform of the products of the evaluations is the scaled linear convolution. -/
public theorem invF_pconv {q : Nat} [NeZero q] (z zi : Nat → Fin q) (hzi : ∀ j, z j * zi j = 1)
    (k : Nat) (hk : 1 ≤ k) (hz : TwOK z (2 ^ (k - 1))) (A B : Nat → Fin q) (cx cy : Nat)
    (hA : ∀ u, cx ≤ u → A u = 0) (hc : cx + cy ≤ 2 ^ k + 1) (c d : Fin q) (t : Nat)
    (ht : t < 2 ^ k) :
    invF zi k (fun j => pev A (kap z j) cx * pev B (kap z j) cy * c * d) t =
      2 ^ k * (pconv A B cy t * (c * d)) := by
  rw [invF_congr_lt zi (2 ^ k) k (by simp) _ (fwdF z k (fun t => pconv A B cy t * (c * d)))
    (fun l hl => (fwdF_pconv_mul z k hk hz A B cx cy hA hc c d l hl).symm) t ht,
    invF_fwdF z zi hzi k _ t]

section
variable (i : Nat) (hi : i < N.count) [NeZero (LA.val (N.P i))]
include hi

/-- The forward transform of the split of the coefficients modulo `p_i`, for a table `tw`. -/
theorem conv_fwd (k : Nat) (half : USize)
    (hhalf : half.toNat = 2 ^ (k - 1)) (hL : half.toNat * 16 ≤ maxBytes) (bits bw : USize)
    (hb0 : 0 < bits.toNat) (hb : bits.toNat ≤ LA.w + N.lgMin) (hbw : bw.toNat = bits.toNat)
    (tw : A) (htf : Fits tw) (htn : LA.size tw = half.toNat)
    (htw : TSem (N.P i) (N.Pinv i) tw (2 ^ (k - 1)) (twZ (A := A) i k (N.W i)))
    (z : A) (zo nz : USize) (hzz hzf) (cz : USize) (hcz : cz.toNat ≤ 2 * half.toNat)
    (hsz : cz.toNat * bw.toNat < USize.size) (hof hout hA) :
    LA.size (fwdTop (N.P i) (N.Pinv i) (splitLoop (N.P i) (N.Pinv i) z zo nz hzz hzf bits bw cz half
      (R.zeros (half + half).toNat) hof hout 0 0) hA tw htf (half >>> 1) (k % 2 == 0)) =
        2 * half.toNat ∧
    Sem (LA.val (N.P i)) (4 * LA.val (N.P i))
      (fwdTop (N.P i) (N.Pinv i) (splitLoop (N.P i) (N.Pinv i) z zo nz hzz hzf bits bw cz half
        (R.zeros (half + half).toNat) hof hout 0 0) hA tw htf (half >>> 1) (k % 2 == 0))
      (fwdF (twZ (A := A) i k (N.W i)) (k - 1)
        (splitS (cfv A (N.P i) (N.Pinv i) (LimbArray.valAt z zo.toNat nz.toNat) bits.toNat cz.toNat)
          half.toNat cz.toNat)) := by
  have hC := N.facts i hi
  have hP := hC.prime
  have hp := hP.pos
  have e2 : (half + half).toNat = half.toNat + half.toNat :=
    toNat_add_of_lt_size (by have := maxBytes_lt; omega)
  have hsp := splitLoop_spec hP z zo nz hzz hzf bits bw cz half hb0 hb hC.big hbw (by omega) hsz
    (R.zeros (half + half).toNat) hof hout 0 0 (by rw [R.size_zeros, e2]) (by simp) (by simp)
    ((Sem.zeros _ _ (by omega) _).congr fun y _ => by simp [splitS])
    (fun y _ _ => by rw [dg_zeros]; omega)
  refine ⟨by simp only [size_fwdTop, size_splitLoop, R.size_zeros, e2]; omega, ?_⟩
  refine fwdTop_sem hP _ _ tw htf (half >>> 1) _ (fun j hj => (htw j hj).1) (twZ (A := A) i k (N.W i))
    (fun j hj => (htw j hj).2 (by rw [← hhalf, ← htn]; exact hj))
    (by simp only [size_splitLoop, R.size_zeros, e2, htn]; omega) (k - 1) _
    (by rw [show half >>> 1 = half >>> (OfNat.ofNat 1 : USize) from rfl,
      usize_shr_toNat half 1 (by decide), hhalf])
    (by simp only [size_splitLoop, R.size_zeros, e2]; rw [hhalf]; simp [← Nat.two_mul])
    hsp

/-- The inverse transform modulo `p_i`, for a table `twi`. -/
theorem conv_inv (k : Nat) (half : USize) (hhalf : half.toNat = 2 ^ (k - 1)) (hk2 : 2 ≤ k)
    (twi : A) (htif : Fits twi) (htn : LA.size twi = half.toNat)
    (htw : TSem (N.P i) (N.Pinv i) twi (2 ^ (k - 1)) (twZ (A := A) i k (N.Wi i)))
    (P : A) (hPf hm) (g g' : Nat → Fin (LA.val (N.P i))) (hPn : LA.size P = 2 * half.toNat)
    (hS : Sem (LA.val (N.P i)) (2 * LA.val (N.P i)) P g) (hg : ∀ l, l < 2 * half.toNat → g l = g' l) :
    LA.size (invLevels (N.P i) (N.Pinv i) P hPf twi htif 1 hm) = 2 * half.toNat ∧
    Sem (LA.val (N.P i)) (2 * LA.val (N.P i)) (invLevels (N.P i) (N.Pinv i) P hPf twi htif 1 hm)
      (invF (twZ (A := A) i k (N.Wi i)) k g') := by
  have hC := N.facts i hi
  have hP := hC.prime
  have hL2 : 2 * half.toNat = 2 ^ k := by
    rw [hhalf, show k = k - 1 + 1 by omega, Nat.pow_succ]; simp only [Nat.add_sub_cancel]; omega
  refine ⟨by simp only [size_invLevels]; exact hPn, ?_⟩
  have hI := invLevels_sem hP twi htif (fun j hj => (htw j hj).1) (twZ (A := A) i k (N.Wi i))
    (fun j hj => (htw j hj).2 (by rw [← hhalf, ← htn]; exact hj)) P hPf 1 hm
    (by rw [hPn, htn]; omega) 0 k g (by simp) (by rw [hPn, hL2]) (by omega) hS
  exact hI.congr fun t ht => invF_congr_lt _ (2 * half.toNat) k (by rw [hL2]; simp) g g' hg t
    (by simp only [size_invLevels] at ht; omega)

/--
`convPrime` computes the inverse transform of the products of the evaluations of the two
coefficient functions, scaled by the constant of `convScale_spec`.
-/
public theorem convPrime_sem (x : A) (xo nx : USize) (hx hxf) (y : A) (yo ny : USize) (hy hyf)
    (sq : Bool) (bits bw cx cy : USize) (k : Nat) (half : USize) (hL h1)
    (hk2 : 2 ≤ k) (hk : k ≤ N.maxK) (hhalf : half.toNat = 2 ^ (k - 1))
    (hb0 : 0 < bits.toNat) (hb : bits.toNat ≤ LA.w + N.lgMin) (hbw : bw.toNat = bits.toNat)
    (hcx : cx.toNat ≤ 2 * half.toNat) (hcy : cy.toNat ≤ 2 * half.toNat)
    (hsx : cx.toNat * bw.toNat < USize.size) (hsy : cy.toNat * bw.toNat < USize.size)
    (hsq : sq = true → LimbArray.valAt x xo.toNat nx.toNat = LimbArray.valAt y yo.toNat ny.toNat ∧
      cx = cy) :
    LA.size (convPrime (A := A) i x xo nx hx hxf y yo ny hy hyf sq bits bw cx cy k half hL h1) =
      2 * half.toNat ∧
    Sem (LA.val (N.P i)) (2 * LA.val (N.P i))
      (convPrime (A := A) i x xo nx hx hxf y yo ny hy hyf sq bits bw cx cy k half hL h1)
      (invF (twZ (A := A) i k (N.Wi i)) k (fun j =>
        pev (cfv A (N.P i) (N.Pinv i) (LimbArray.valAt x xo.toNat nx.toNat) bits.toNat cx.toNat)
          (kap (twZ (A := A) i k (N.W i)) j) cx.toNat *
        pev (cfv A (N.P i) (N.Pinv i) (LimbArray.valAt y yo.toNat ny.toNat) bits.toNat cy.toNat)
          (kap (twZ (A := A) i k (N.W i)) j) cy.toNat *
        rinv A (N.P i) (N.Pinv i) * mv A (N.P i) (N.Pinv i) (LA.val (pointK (A := A) i k)))) := by
  have hC := N.facts i hi
  have hP := hC.prime
  have hr := hP.r_rinv
  obtain ⟨hmr2, hr2, -, -⟩ := prime_fin (A := A) i hi
  have hp := hP.pos
  have hone := hP.mont_one (N.R2 i) hr2
  rw [hmr2, hr] at hone
  have hwL := hP.sqrN_spec (N.W i) hC.w_lt (N.maxK - k)
  have hwLi := hP.sqrN_spec (N.Wi i) hC.wi_lt (N.maxK - k)
  have htwS := twTable_spec hP (monOne (A := A) i) _ k half (half_fits hL) h1 (k - 1) hhalf
    hone.1 hone.2 hwL.1
  have htwiS := twTable_spec hP (monOne (A := A) i) _ k half (half_fits hL) h1 (k - 1) hhalf
    hone.1 hone.2 hwLi.1
  have hK := (convScale_spec (A := A) i hi k hk).1
  have hL2 : 2 * half.toNat = 2 ^ k := by
    rw [hhalf, show k = k - 1 + 1 by omega, Nat.pow_succ]; simp only [Nat.add_sub_cancel]; omega
  obtain ⟨hTw, -⟩ := convTw_spec (A := A) i hi k hk2 hk
  have hev : ∀ (X cz : Nat), cz ≤ 2 * half.toNat → ∀ l, l < 2 * half.toNat →
      fwdF (twZ (A := A) i k (N.W i)) (k - 1)
        (splitS (cfv A (N.P i) (N.Pinv i) X bits.toNat cz) half.toNat cz) l =
      pev (cfv A (N.P i) (N.Pinv i) X bits.toNat cz) (kap (twZ (A := A) i k (N.W i)) l) cz := by
    intro X cz hcz l hl
    rw [hhalf]
    exact fwd_split_ev _ k (by omega) hTw _ cz
      (fun u hu => by simp only [cfv, show ¬ u < cz by omega, ite_false]) (by omega) l (by omega)
  have hfwd := conv_fwd (A := A) i hi k half hhalf hL bits bw hb0 hb hbw _
    (by unfold Fits; rw [size_twTable]; exact half_fits hL) htwS.1 htwS.2
  have hinv := conv_inv (A := A) i hi k half hhalf hk2 _
    (by unfold Fits; rw [size_twTable]; exact half_fits hL) htwiS.1 htwiS.2
  have e2 : (half + half).toNat = half.toNat + half.toNat :=
    toNat_add_of_lt_size (by have := maxBytes_lt; omega)
  simp only [convPrime]
  cases sq with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨hna, hfa⟩ := hfwd x xo nx hx hxf cx hcx hsx
      (fits_zeros (A := A) (by rw [e2]; omega)) (by simp [R.size_zeros, e2])
      (by unfold Fits; rw [size_splitLoop, R.size_zeros]; have := maxBytes_lt; omega)
    obtain ⟨hnb, hfb⟩ := hfwd y yo ny hy hyf cy hcy hsy
      (fits_zeros (A := A) (by rw [e2]; omega)) (by simp [R.size_zeros, e2])
      (by unfold Fits; rw [size_splitLoop, R.size_zeros]; have := maxBytes_lt; omega)
    have hpm := pointMul_sem hP _ hK _ _ hfb _
      (by have := maxBytes_lt; unfold Fits; omega) (by omega) 0
      (fwdF (twZ (A := A) i k (N.W i)) (k - 1) (splitS (cfv A (N.P i) (N.Pinv i)
        (LimbArray.valAt x xo.toNat nx.toNat) bits.toNat cx.toNat) half.toNat cx.toNat))
      (hfa.congr fun _ _ => by simp) (fun _ h _ => by simp at h)
    exact hinv _ _ _ _ _ (by simp only [size_pointMul]; exact hna) hpm
      (fun l hl => by rw [hev _ _ hcx l hl, hev _ _ hcy l hl])
  | true =>
    obtain ⟨hXY, hc⟩ := hsq rfl
    simp only [ite_true]
    obtain ⟨hna, hfa⟩ := hfwd x xo nx hx hxf cx hcx hsx
      (fits_zeros (A := A) (by rw [e2]; omega)) (by simp [R.size_zeros, e2])
      (by unfold Fits; rw [size_splitLoop, R.size_zeros]; have := maxBytes_lt; omega)
    have hps := pointSqr_sem hP _ hK _
      (by have := maxBytes_lt; unfold Fits; omega) 0
      (fwdF (twZ (A := A) i k (N.W i)) (k - 1) (splitS (cfv A (N.P i) (N.Pinv i)
        (LimbArray.valAt x xo.toNat nx.toNat) bits.toNat cx.toNat) half.toNat cx.toNat))
      (hfa.congr fun _ _ => by simp)
      (fun _ h _ => by simp at h)
    refine hinv _ _ _ _ _ (by simp only [size_pointSqr]; exact hna) hps (fun l hl => ?_)
    rw [hev _ _ hcx l hl, ← hXY, ← hc]

public theorem convPrime_spec (x : A) (xo nx : USize) (hx hxf) (y : A) (yo ny : USize) (hy hyf)
    (sq : Bool) (bits bw cx cy : USize) (k : Nat) (half : USize) (hL h1)
    (hk2 : 2 ≤ k) (hk : k ≤ N.maxK) (hhalf : half.toNat = 2 ^ (k - 1))
    (hb0 : 0 < bits.toNat) (hb : bits.toNat ≤ LA.w + N.lgMin) (hbw : bw.toNat = bits.toNat)
    (hcxy : cx.toNat + cy.toNat ≤ 2 * half.toNat + 1) (hcx : cx.toNat ≤ 2 * half.toNat)
    (hcy : cy.toNat ≤ 2 * half.toNat)
    (hsx : cx.toNat * bw.toNat < USize.size) (hsy : cy.toNat * bw.toNat < USize.size)
    (hsq : sq = true → LimbArray.valAt x xo.toNat nx.toNat = LimbArray.valAt y yo.toNat ny.toNat ∧
      cx = cy) :
    LA.size (convPrime (A := A) i x xo nx hx hxf y yo ny hy hyf sq bits bw cx cy k half hL h1) =
      2 * half.toNat ∧
    ∀ t, t < 2 * half.toNat →
      dg (convPrime (A := A) i x xo nx hx hxf y yo ny hy hyf sq bits bw cx cy k half hL h1) t <
        2 * LA.val (N.P i) ∧
      fp (LA.val (N.P i))
        (dg (convPrime (A := A) i x xo nx hx hxf y yo ny hy hyf sq bits bw cx cy k half hL h1) t) =
        fp (LA.val (N.P i)) (pconv (coefN (LimbArray.valAt x xo.toNat nx.toNat) bits.toNat cx.toNat)
          (coefN (LimbArray.valAt y yo.toNat ny.toNat) bits.toNat cy.toNat) cy.toNat t) := by
  have hL2 : 2 * half.toNat = 2 ^ k := by
    rw [hhalf, show k = k - 1 + 1 by omega, Nat.pow_succ]; simp only [Nat.add_sub_cancel]; omega
  obtain ⟨hn, hS⟩ := convPrime_sem (A := A) i hi x xo nx hx hxf y yo ny hy hyf sq bits bw cx cy k
    half hL h1 hk2 hk hhalf hb0 hb hbw hcx hcy hsx hsy hsq
  obtain ⟨hTw, hzi⟩ := convTw_spec (A := A) i hi k hk2 hk
  refine ⟨hn, fun t ht => ⟨(hS t (by omega)).1, ?_⟩⟩
  rw [(hS t (by omega)).2]
  rw [invF_pconv _ _ hzi k (by omega) hTw _ _ cx.toNat cy.toNat
      (fun u hu => by simp only [cfv, show ¬ u < cx.toNat by omega, ite_false]) (by omega) _ _ t
      (by omega), pconv_cfv]
  exact (convScale_spec (A := A) i hi k hk).2 _

end

end Ntt

end MPN
