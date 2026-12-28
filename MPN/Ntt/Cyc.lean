/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais, Kim Morrison
-/
module

public import MPN.Ntt.Mul

/-!
# Products modulo `2^(bits 2^k) - 1` by the transforms

The cyclic convolution of length `L = 2^k` of the `bits`-bit coefficients of two operands below
`2^(bits L)` gives their product modulo `2^(bits L) - 1`: coefficient `t` of the cyclic
convolution is the sum of the coefficients `t` and `t + L` of the linear one, and `2^(bits L) ≡ 1`.
This costs a transform of length `L` where the full product needs one of length `2 L`. Barrett's
division takes its products modulo `β^N - 1` this way (`Dispatch.mulModW`), with `w N = bits L`.

From the cyclic products of Kim Morrison's draft of big numbers for Lean core (kim-em/lean4,
`bignum-refactor`), at any limb width.
-/

set_option linter.unusedSectionVars false

namespace MPN

namespace Ntt

open Lean.Grind

/-! ## Cyclic convolutions -/

section
variable {α : Type} [CommSemiring α]

/-- Coefficient `t < L` of the product modulo `x^L - 1`: the linear coefficients `t` and `t + L`. -/
@[expose] public def cycC (A B : Nat → α) (m L t : Nat) : α := pconv A B m t + pconv A B m (t + L)

public theorem pev_split (f : Nat → α) (x : α) (L K : Nat) :
    pev f x (L + K) = pev f x L + x ^ L * pev (fun t => f (L + t)) x K := by
  induction K with
  | zero => simp only [Nat.add_zero, pev]; grind
  | succ K ih =>
    rw [← Nat.add_assoc, pev, ih, pev, Semiring.pow_add]
    grind

public theorem pev_cycC (A B : Nat → α) (m L : Nat) (x : α) (hx : x ^ L = 1) :
    pev (cycC A B m L) x L = pev (pconv A B m) x (L + L) := by
  rw [pev_split, hx, show cycC A B m L = fun t => pconv A B m t + pconv A B m (t + L) from rfl,
    pev_add, pev_congr x L (f := fun t => pconv A B m (t + L)) (g := fun t => pconv A B m (L + t))
      (fun t _ => by rw [Nat.add_comm])]
  grind

end

section
variable {q : Nat} [NeZero q]

public theorem cycC_scale (A B : Nat → Fin q) (c : Fin q) (m L t : Nat) :
    cycC (fun u => A u * c) (fun u => B u * c) m L t = cycC A B m L t * (c * c) := by
  simp only [cycC, pconv_scale]; grind

public theorem fp_cycC (A B : Nat → Nat) (m L t : Nat) :
    fp q (cycC A B m L t) = cycC (fun u => fp q (A u)) (fun u => fp q (B u)) m L t := by
  simp only [cycC, fp_add, fp_pconv]

/-- The inverse transform of the products of the evaluations is the scaled cyclic convolution. -/
public theorem invF_cycC (z zi : Nat → Fin q) (hzi : ∀ j, z j * zi j = 1)
    (k : Nat) (hk : 1 ≤ k) (hz : TwOK z (2 ^ (k - 1))) (A B : Nat → Fin q) (cx cy L : Nat)
    (hL : L = 2 ^ k) (hA : ∀ u, cx ≤ u → A u = 0) (hcx : cx ≤ L) (hcy : cy ≤ L) (c d : Fin q)
    (t : Nat) (ht : t < L) :
    invF zi k (fun j => pev A (kap z j) cx * pev B (kap z j) cy * c * d) t =
      2 ^ k * (cycC A B cy L t * (c * d)) := by
  subst hL
  have hk2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [show k = k - 1 + 1 by omega, Nat.pow_succ]; simp only [Nat.add_sub_cancel]; omega
  have hfwd : ∀ l, l < 2 ^ k → pev A (kap z l) cx * pev B (kap z l) cy * c * d =
      fwdF z k (fun t => cycC A B cy (2 ^ k) t * (c * d)) l := by
    intro l hl
    have hroot : kap z l ^ (2 ^ k) = 1 := by
      rw [kap_pow z _ hz k l (by omega), Nat.div_eq_of_lt hl]; simp [kap, hz.1]
    have hT := evInv_top z (2 * 2 ^ (k - 1)) (fun t => cycC A B cy (2 ^ k) t * (c * d))
    rw [← hk2] at hT
    rw [fwdF_ev z (2 ^ (k - 1)) hz _ k _ (by rw [← hk2]; exact hT) l (by omega), ev_eq_pev, pev_smul,
      ← hk2, pev_cycC _ _ _ _ _ hroot, ← pev_pconv _ _ _ cx _ hA cy (by omega)]
    grind
  rw [invF_congr_lt zi (2 ^ k) k (by simp) _ _ hfwd t ht, invF_fwdF z zi hzi k _ t]

end

public theorem pconv_coefN_lt (X Y b cx cy k : Nat) (hcy : cy ≤ 2 ^ k) (t : Nat) :
    pconv (coefN X b cx) (coefN Y b cy) cy t < 2 ^ (2 * b + k) := by
  have h1 := pconv_le (coefN X b cx) (coefN Y b cy) (2 ^ b - 1) (coefN_le X b cx) (coefN_le Y b cy)
    cy t
  have hb := Nat.two_pow_pos b
  have h2 : (2 ^ b - 1) * (2 ^ b - 1) < 2 ^ b * 2 ^ b :=
    Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) hb
  have e : 2 ^ (2 * b + k) = 2 ^ k * (2 ^ b * 2 ^ b) := by
    rw [← Nat.pow_add, ← Nat.pow_add, Nat.mul_comm]; congr 1; omega
  rw [e]
  rcases Nat.eq_zero_or_pos cy with h0 | h0
  · subst h0; simp only [Nat.zero_mul] at h1
    have : 0 < 2 ^ k * (2 ^ b * 2 ^ b) := Nat.mul_pos (Nat.two_pow_pos k) (Nat.mul_pos hb hb)
    omega
  · calc pconv (coefN X b cx) (coefN Y b cy) cy t ≤ cy * ((2 ^ b - 1) * (2 ^ b - 1)) := h1
      _ ≤ 2 ^ k * ((2 ^ b - 1) * (2 ^ b - 1)) := Nat.mul_le_mul_right _ hcy
      _ < 2 ^ k * (2 ^ b * 2 ^ b) := Nat.mul_lt_mul_of_pos_left h2 (Nat.two_pow_pos k)

public theorem cycC_coefN_lt (X Y b cx cy k L : Nat) (hcy : cy ≤ 2 ^ k) (t : Nat) :
    cycC (coefN X b cx) (coefN Y b cy) cy L t < 2 ^ (2 * b + k + 1) := by
  have h1 := pconv_coefN_lt X Y b cx cy k hcy t
  have h2 := pconv_coefN_lt X Y b cx cy k hcy (t + L)
  rw [Nat.pow_succ]; simp only [cycC]; omega

/-- `2^m ≡ 1` modulo `2^m - 1`. -/
public theorem mod_two_pow_fold (A B m : Nat) :
    (A + 2 ^ m * B) % (2 ^ m - 1) = (A + B) % (2 ^ m - 1) := by
  obtain ⟨W, hW⟩ : ∃ W, 2 ^ m = W + 1 := ⟨2 ^ m - 1, by have := Nat.one_le_two_pow (n := m); omega⟩
  rw [hW, Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul,
    show A + (W * B + B) = (A + B) + W * B by omega, Nat.add_mul_mod_self_left]

public theorem pev_lt_mul (f : Nat → Nat) (x M : Nat) (hx : 2 ≤ x) (hf : ∀ u, f u < M) :
    ∀ n, pev f x n < M * x ^ n := by
  intro n
  induction n with
  | zero => have := hf 0; simp only [pev, Nat.pow_zero, Nat.mul_one]; omega
  | succ n ih =>
    have h2 : f n * x ^ n ≤ M * x ^ n := Nat.mul_le_mul_right _ (Nat.le_of_lt (hf n))
    have h3 : M * x ^ n * 2 ≤ M * x ^ n * x := Nat.mul_le_mul_left _ hx
    rw [pev, Nat.pow_succ, ← Nat.mul_assoc]
    omega

variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L] [N : NttOps A L]

public theorem cycC_cfv {p pinv : L} [NeZero (LA.val p)] (X Y b cx cy m L' t : Nat) :
    cycC (cfv A p pinv X b cx) (cfv A p pinv Y b cy) m L' t =
      fp (LA.val p) (cycC (coefN X b cx) (coefN Y b cy) m L' t) *
        (rinv A p pinv * rinv A p pinv) := by
  rw [show cfv A p pinv X b cx = fun u => fp (LA.val p) (coefN X b cx u) * rinv A p pinv from
      funext fun u => cfv_eq _ _ _ u,
    show cfv A p pinv Y b cy = fun u => fp (LA.val p) (coefN Y b cy u) * rinv A p pinv from
      funext fun u => cfv_eq _ _ _ u, cycC_scale, ← fp_cycC]

/-! ## The residues -/

/-- `convPrime` without `cx + cy ≤ L + 1` gives the cyclic convolution modulo `p_i`. -/
public theorem convPrimeCyc_spec (i : Nat) (hi : i < N.count)
    (x : A) (xo nx : USize) (hx hxf) (y : A) (yo ny : USize) (hy hyf)
    (sq : Bool) (bits bw cx cy : USize) (k : Nat) (half : USize) (hL h1)
    (hk2 : 2 ≤ k) (hk : k ≤ N.maxK) (hhalf : half.toNat = 2 ^ (k - 1))
    (hb0 : 0 < bits.toNat) (hb : bits.toNat ≤ LA.w + N.lgMin) (hbw : bw.toNat = bits.toNat)
    (hcx : cx.toNat ≤ 2 * half.toNat) (hcy : cy.toNat ≤ 2 * half.toNat)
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
        fp (LA.val (N.P i)) (cycC (coefN (LimbArray.valAt x xo.toNat nx.toNat) bits.toNat cx.toNat)
          (coefN (LimbArray.valAt y yo.toNat ny.toNat) bits.toNat cy.toNat) cy.toNat
          (2 * half.toNat) t) := by
  have hL2 : 2 * half.toNat = 2 ^ k := by
    rw [hhalf, show k = k - 1 + 1 by omega, Nat.pow_succ]; simp only [Nat.add_sub_cancel]; omega
  obtain ⟨hn, hS⟩ := convPrime_sem (A := A) i hi x xo nx hx hxf y yo ny hy hyf sq bits bw cx cy k
    half hL h1 hk2 hk hhalf hb0 hb hbw hcx hcy hsx hsy hsq
  obtain ⟨hTw, hzi⟩ := convTw_spec (A := A) i hi k hk2 hk
  refine ⟨hn, fun t ht => ⟨(hS t (by omega)).1, ?_⟩⟩
  rw [(hS t (by omega)).2]
  rw [invF_cycC _ _ hzi k (by omega) hTw _ _ cx.toNat cy.toNat _ hL2
      (fun u hu => by simp only [cfv, show ¬ u < cx.toNat by omega, ite_false]) hcx hcy _ _ t ht,
    cycC_cfv]
  exact (convScale_spec (A := A) i hi k hk).2 _

public theorem nttMulCyc_core (x : A) (xo nx : USize) (hx hxf) (y : A) (yo ny : USize) (hy hyf)
    (sq : Bool) (bits bw cx cy : USize) (k : Nat) (half : USize) (hL h1) (r : Nat)
    (z0 : A) (hz0f) (hgf) (out : A) (hof)
    (hk2 : 2 ≤ k) (hk : k ≤ N.maxK) (hhalf : half.toNat = 2 ^ (k - 1))
    (hb0 : 0 < bits.toNat) (hb : bits.toNat ≤ LA.w + N.lgMin) (hbw : bw.toNat = bits.toNat)
    (hcx : cx.toNat ≤ 2 * half.toNat) (hcy : cy.toNat ≤ 2 * half.toNat)
    (hsx : cx.toNat * bw.toNat < USize.size) (hsy : cy.toNat * bw.toNat < USize.size)
    (hsq : sq = true → LimbArray.valAt x xo.toNat nx.toNat = LimbArray.valAt y yo.toNat ny.toNat ∧
      cx = cy)
    (hr3 : 3 ≤ r) (hrc : r ≤ N.count) (hz0 : r * (2 * half.toNat) ≤ LA.size z0)
    (hbits : 2 * bits.toNat + k + 2 ≤ N.lgProd * r)
    (hX : LimbArray.valAt x xo.toNat nx.toNat < 2 ^ (bits.toNat * cx.toNat))
    (hY : LimbArray.valAt y yo.toNat ny.toNat < 2 ^ (bits.toNat * cy.toNat))
    (hs : bw.toNat * (2 * half.toNat) < USize.size) (hout : vall out = 0)
    (hW : bits.toNat * 2 ^ k + 2 * bits.toNat + k + 1 ≤ LA.w * LA.size out) :
    vall (hornerAll (garnerAll (convAll x xo nx hx hxf y yo ny hy hyf sq bits bw cx cy k half hL h1
      r z0 r) hz0f (half + half) r 0) hgf (half + half) (half + half) bw out hof r) %
        (2 ^ (bits.toNat * 2 ^ k) - 1) =
      LimbArray.valAt x xo.toNat nx.toNat * LimbArray.valAt y yo.toNat ny.toNat %
        (2 ^ (bits.toNat * 2 ^ k) - 1) := by
  have eL : (half + half).toNat = 2 * half.toNat := by
    rw [toNat_add_of_lt_size (by have := maxBytes_lt; omega)]; omega
  have hL2 : 2 * half.toNat = 2 ^ k := by
    rw [hhalf, show k = k - 1 + 1 by omega, Nat.pow_succ]; simp only [Nat.add_sub_cancel]; omega
  have hL0 : 0 < 2 * half.toNat := by omega
  have hcs := fun i (hi : i < r) => convPrimeCyc_spec (A := A) i (by omega) x xo nx hx hxf y yo ny
    hy hyf sq bits bw cx cy k half hL h1 hk2 hk hhalf hb0 hb hbw hcx hcy hsx hsy hsq
  have hz0f' : Fits z0 := by
    have := hz0f; unfold Fits at this ⊢; rw [size_convAll] at this; exact this
  have hcd := convAll_dg x xo nx hx hxf y yo ny hy hyf sq bits bw cx cy k half hL h1 r
    (fun i hi => (hcs i hi).1) r z0 (Nat.le_refl _) hz0 hz0f'
  have hCb : ∀ t, cycC (coefN (LimbArray.valAt x xo.toNat nx.toNat) bits.toNat cx.toNat)
      (coefN (LimbArray.valAt y yo.toNat ny.toNat) bits.toNat cy.toNat) cy.toNat (2 * half.toNat) t <
        2 ^ (2 * bits.toNat + k + 1) :=
    fun t => cycC_coefN_lt _ _ _ _ _ k _ (Nat.le_trans hcy (Nat.le_of_eq hL2)) t
  generalize hC : (fun t => cycC (coefN (LimbArray.valAt x xo.toNat nx.toNat) bits.toNat cx.toNat)
    (coefN (LimbArray.valAt y yo.toNat ny.toNat) bits.toNat cy.toNat) cy.toNat (2 * half.toNat) t) = C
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
  have hPP : 2 ^ (2 * bits.toNat + k + 1) ≤ primeProd A N.P r := by
    have := N.prod_gt r hr3 hrc
    have : 2 ^ (2 * bits.toNat + k + 1) ≤ 2 ^ (N.lgProd * r - 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_sub_of_add_le hbits)
    omega
  have hout' : LA.w * LA.size out = LA.w * LA.size out := rfl
  rw [hornerAll_spec _ _ _ _ _ r (by rw [size_garnerAll, eL, hAn]; exact hz0) (Nat.le_refl _)
    (by rw [eL]; exact hs) r out hof (Nat.le_refl _), hout, Nat.zero_mul, Nat.zero_add, eL]
  rw [hsum_congr r (V' := fun l => pev (fun u => gv A (C u) l) (2 ^ bw.toNat) (2 * half.toNat))
    (fun l hl => pev_congr _ _ (fun u hu => hga l hl u hu)), hsum_gv,
    pev_congr _ _ (g := C) (fun u _ => by
      rw [gS_eq, Nat.mod_eq_of_lt (by rw [← hC]; exact Nat.lt_of_lt_of_le (hCb u) hPP)])]
  have hbnd := pev_lt_mul C (2 ^ bw.toNat) (2 ^ (2 * bits.toNat + k + 1))
    (by rw [hbw]; exact Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hb0))
    (fun u => by rw [← hC]; exact hCb u) (2 * half.toNat)
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hbnd (by
    rw [hbw, ← Nat.pow_mul, ← Nat.pow_add, hL2]
    exact Nat.pow_le_pow_right (by decide) (by omega)))]
  -- the product as the linear convolution of length 2L
  have hA0 : ∀ t, cx.toNat ≤ t →
      coefN (LimbArray.valAt x xo.toNat nx.toNat) bits.toNat cx.toNat t = 0 :=
    fun t ht => by simp only [coefN]; rw [ite_eq_right (by omega)]
  rw [← coefN_pev _ _ _ hX, ← coefN_pev _ _ _ hY,
    pev_pconv _ _ _ cx.toNat (2 * half.toNat + 2 * half.toNat) hA0 cy.toNat (by omega), pev_split,
    ← hC, hbw]
  rw [show (fun t => cycC (coefN (LimbArray.valAt x xo.toNat nx.toNat) bits.toNat cx.toNat)
      (coefN (LimbArray.valAt y yo.toNat ny.toNat) bits.toNat cy.toNat) cy.toNat (2 * half.toNat) t) =
      fun t => pconv (coefN (LimbArray.valAt x xo.toNat nx.toNat) bits.toNat cx.toNat)
        (coefN (LimbArray.valAt y yo.toNat ny.toNat) bits.toNat cy.toNat) cy.toNat t +
      pconv (coefN (LimbArray.valAt x xo.toNat nx.toNat) bits.toNat cx.toNat)
        (coefN (LimbArray.valAt y yo.toNat ny.toNat) bits.toNat cy.toNat) cy.toNat
          (t + 2 * half.toNat) from rfl,
    pev_add, ← Nat.pow_mul, hL2, mod_two_pow_fold]
  congr 2
  exact pev_congr _ _ (fun t _ => by rw [Nat.add_comm])

/-! ## Parameters -/

variable (A) in
/--
Whether `r` primes, length `2^k` and `bits`-bit coefficients fit a product modulo
`2^(bits 2^k) - 1` whose exponent is a multiple of the limb width: one more bit than `nttFits`, as
each coefficient of the product is the sum of two coefficients of the linear convolution.
-/
@[inline, expose] public def nttCycFits (r k bits : Nat) : Bool :=
  3 ≤ r && r ≤ N.count && 2 ≤ k && k ≤ N.maxK && 0 < bits && bits ≤ LA.w + N.lgMin &&
    (bits <<< k) % LA.w == 0 && 2 * bits + k + 2 ≤ N.lgProd * r

variable (A) in
/-- The least number of primes, from `3`, for which a cyclic product fits, or `0`. -/
@[inline, expose] public def nttCycPrimesFor (k bits : Nat) : Nat :=
  if nttCycFits A 3 k bits then 3 else if nttCycFits A 4 k bits then 4 else 0

variable (A) in
/--
`⌈s / L⌉`, the coefficient size of a cyclic product of `s` bits and length `L`, or `0` if it is too
large, so that it is a small `Nat`.
-/
@[inline, expose] public def nttCycBits (s L : UInt64) : Nat :=
  let b := (s + L - 1) / L
  if b.toNat ≤ LA.w + N.lgMin then b.toNat else 0

variable (A) in
/--
The search over the lengths `2^k`, for `k ≤ maxK` and `2^(k+6) ≤ maxBytes`, for the least work
`r 2^k (k + 4)` of a cyclic product of `s` bits, in `UInt64`s like `nttSearch`.
-/
@[expose] public def nttCycSearch (s : UInt64) (k : Nat) (best : Nat × Nat × Nat) (cost : UInt64) :
    Nat × Nat × Nat :=
  let L' : UInt64 := 1 <<< k.toUInt64
  if k ≤ N.maxK ∧ L' * 64 ≤ maxBytes.toUInt64 then
    let bits := nttCycBits A s L'
    let r := nttCycPrimesFor A k bits
    let c := nttWork r k false
    if r ≠ 0 ∧ (cost = 0 ∨ c < cost) then nttCycSearch s (k + 1) (r, k, bits) c
    else nttCycSearch s (k + 1) best cost
  else best
termination_by 33 - k
decreasing_by all_goals have := N.maxK_le; omega

variable (A) in
/--
`(r, k, bits)`: the parameters of a product modulo `2^(bits 2^k) - 1` for operands of `n` limbs,
with `r = 0` if there are none or `16 n > maxBytes`. The caller checks `w n ≤ bits 2^k`.
-/
@[inline, expose] public def nttCycParams (n : Nat) : Nat × Nat × Nat :=
  if n * 16 ≤ maxBytes ∧ N.count ≠ 0 then
    nttCycSearch A (LA.w.toUInt64 * n.toUInt64) 2 (0, 0, 0) 0
  else (0, 0, 0)

variable (A) in
/--
The number of limbs `N` of the modulus `β^N - 1` of a cyclic product with parameters `(r, k, bits)`,
`bits 2^k / w`.
-/
@[inline, expose] public def cycLimbs (k bits : Nat) : Nat := (bits <<< k) / LA.w

variable (A) in
/-- The limbs of the result of a cyclic product: room for `L` coefficients of `2 bits + k + 1` bits. -/
@[inline, expose] public def cycOut (k bits : Nat) : Nat :=
  cycLimbs A k bits + (2 * bits + k + 1 + LA.w - 1) / LA.w

/-! ## The product -/

/--
A number congruent to the product of `x[xo, xo + nx)` and `y[yo, yo + ny)` modulo
`2^(bits 2^k) - 1`, by the cyclic convolution of length `2^k` modulo `r` primes, or `none` if the
parameters or the sizes do not fit. The operands must be below `2^(bits 2^k)`.
-/
@[expose] public def nttMulCyc (x : A) (xo nx : USize) (hx : xo.toNat + nx.toNat ≤ LA.size x)
    (hxf : Fits x) (y : A) (yo ny : USize) (hy : yo.toNat + ny.toNat ≤ LA.size y) (hyf : Fits y)
    (r k b : Nat) : Option A :=
  let cx := nttCount LA.w nx.toNat b
  let cy := nttCount LA.w ny.toNat b
  if h : nttCycFits A r k b = true ∧ cx ≤ 2 ^ k ∧ cy ≤ 2 ^ k ∧ 2 ^ k * r * 16 ≤ maxBytes ∧
      cycOut A k b * 8 ≤ maxBytes then
    have hr : 0 < r := by simp only [nttCycFits, Bool.and_eq_true, decide_eq_true_eq] at h; omega
    have hk2 : 2 ≤ k := by simp only [nttCycFits, Bool.and_eq_true, decide_eq_true_eq] at h; omega
    have hk : 2 ^ (k - 1) * 16 ≤ maxBytes := by
      have : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have : 2 ^ k * 16 ≤ 2 ^ k * r * 16 :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hr)
      omega
    have hsz : 2 ^ (k - 1) < USize.size := by have := maxBytes_lt; omega
    let half := pow2USize (k - 1)
    have ehalf : half.toNat = 2 ^ (k - 1) := pow2USize_toNat (k - 1) hsz
    have h1 : 0 < half.toNat := by rw [ehalf]; exact Nat.two_pow_pos _
    let L' := half + half
    let res := convAll x xo nx hx hxf y yo ny hy hyf false b.toUSize b.toUSize cx.toUSize cy.toUSize
      k half (by rw [ehalf]; exact hk) h1 r (R.zeros (2 ^ k * r)) r
    have hres : Fits res := by
      unfold Fits res; rw [size_convAll, R.size_zeros]; have := maxBytes_lt; omega
    have hn : Fits (R.zeros (A := A) (cycOut A k b)) := fits_zeros h.2.2.2.2
    some (hornerAll (garnerAll res hres L' r 0) (by unfold Fits; rw [size_garnerAll]; exact hres)
      L' L' b.toUSize (R.zeros (cycOut A k b)) hn r)
  else none

public theorem fits_garnerAll {a : A} (hf : Fits a) (L' : USize) (r i : Nat) :
    Fits (garnerAll a hf L' r i) := by
  unfold Fits; rw [size_garnerAll]; exact hf

public theorem nttCycFits_spec {r k bits : Nat} (h : nttCycFits A r k bits = true) :
    3 ≤ r ∧ r ≤ N.count ∧ 2 ≤ k ∧ k ≤ N.maxK ∧ 0 < bits ∧ bits ≤ LA.w + N.lgMin ∧
      bits * 2 ^ k % LA.w = 0 ∧ 2 * bits + k + 2 ≤ N.lgProd * r := by
  simp only [nttCycFits, Nat.shiftLeft_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  omega

/-- The exponent of the modulus of a cyclic product is `w` times its limbs. -/
public theorem cycLimbs_spec {r k bits : Nat} (h : nttCycFits A r k bits = true) :
    LA.w * cycLimbs A k bits = bits * 2 ^ k := by
  have := (nttCycFits_spec h).2.2.2.2.2.2.1
  rw [cycLimbs, Nat.shiftLeft_eq]
  have := Nat.div_add_mod (bits * 2 ^ k) LA.w
  omega

/-- The product modulo `2^(bits 2^k) - 1` by the transforms is congruent to the product. -/
public theorem nttMulCyc_spec (x : A) (xo nx : USize) (hx hxf) (y : A) (yo ny : USize) (hy hyf)
    (r k b : Nat) (res : A) (h : nttMulCyc x xo nx hx hxf y yo ny hy hyf r k b = some res) :
    vall res % (2 ^ (LA.w * cycLimbs A k b) - 1) =
      LimbArray.valAt x xo.toNat nx.toNat * LimbArray.valAt y yo.toNat ny.toNat %
        (2 ^ (LA.w * cycLimbs A k b) - 1) := by
  have hm16 := maxBytes_mul16
  have hw64 := N.w_le
  have hw2 := R.w_ge
  have hlm := N.lgMin_le
  unfold nttMulCyc at h
  dsimp only at h
  split at h
  · rename_i hf
    injection h with h
    subst h
    obtain ⟨hfit, hcxL, hcyL, hkr, hout8⟩ := hf
    obtain ⟨hr3, hrc, hk2, hkm, hb0, hbw, hdvd, hbits⟩ := nttCycFits_spec hfit
    obtain ⟨cx1, cx2, -⟩ := nttCount_spec LA.w nx.toNat b hb0
    obtain ⟨cy1, cy2, -⟩ := nttCount_spec LA.w ny.toNat b hb0
    have hX := val_lt_of_count x xo.toNat nx.toNat b hb0
    have hY := val_lt_of_count y yo.toNat ny.toNat b hb0
    obtain ⟨cx, hcx⟩ : ∃ cx, nttCount LA.w nx.toNat b = cx := ⟨_, rfl⟩
    obtain ⟨cy, hcy⟩ : ∃ cy, nttCount LA.w ny.toNat b = cy := ⟨_, rfl⟩
    rw [hcx] at cx1 cx2 hX hcxL
    rw [hcy] at cy1 cy2 hY hcyL
    have hk1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have hk0 := Nat.two_pow_pos k
    have hmg := maxBytes_ge
    have hkr' : 2 ^ k * 3 * 16 ≤ 2 ^ k * r * 16 :=
      Nat.mul_le_mul_right 16 (Nat.mul_le_mul_left _ hr3)
    have hkb : b * 2 ^ k ≤ 128 * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
    have hcxb : cx * b ≤ 2 ^ k * 128 := Nat.mul_le_mul hcxL (by omega)
    have hcyb : cy * b ≤ 2 ^ k * 128 := Nat.mul_le_mul hcyL (by omega)
    have hcxs : cx < USize.size := by
      have : cx ≤ cx * b := Nat.le_mul_of_pos_right _ hb0
      omega
    have hcys : cy < USize.size := by
      have : cy ≤ cy * b := Nat.le_mul_of_pos_right _ hb0
      omega
    have ehalf : (pow2USize (k - 1)).toNat = 2 ^ (k - 1) :=
      pow2USize_toNat _ (by have := maxBytes_lt; omega)
    have ebw : b.toUSize.toNat = b := USize.toNat_ofNat_of_lt' (by omega)
    have ecx : (nttCount LA.w nx.toNat b).toUSize.toNat = cx := by
      rw [hcx]; exact USize.toNat_ofNat_of_lt' hcxs
    have ecy : (nttCount LA.w ny.toNat b).toUSize.toNat = cy := by
      rw [hcy]; exact USize.toNat_ofNat_of_lt' hcys
    have hW : b * 2 ^ k + 2 * b + k + 1 ≤ LA.w * LA.size (R.zeros (A := A) (cycOut A k b)) := by
      rw [R.size_zeros, cycOut, Nat.mul_add, cycLimbs_spec hfit]
      have := Nat.div_add_mod (2 * b + k + 1 + LA.w - 1) LA.w
      have := Nat.mod_lt (2 * b + k + 1 + LA.w - 1) (show 0 < LA.w by omega)
      omega
    have key := nttMulCyc_core x xo nx hx hxf y yo ny hy hyf false b.toUSize b.toUSize
      (nttCount LA.w nx.toNat b).toUSize (nttCount LA.w ny.toNat b).toUSize k (pow2USize (k - 1))
      (by rw [ehalf]; omega) (by rw [ehalf]; exact Nat.two_pow_pos _) r (R.zeros (2 ^ k * r))
      (by unfold Fits; rw [size_convAll, R.size_zeros]; have := maxBytes_lt; omega)
      (fits_garnerAll _ _ _ _)
      (R.zeros (cycOut A k b)) (fits_zeros hout8) hk2 hkm ehalf (by rw [ebw]; exact hb0) (by rw [ebw]; exact hbw) rfl
      (by rw [ecx, ehalf]; omega) (by rw [ecy, ehalf]; omega) (by rw [ecx, ebw]; omega)
      (by rw [ecy, ebw]; omega) (fun h => by simp at h) hr3 hrc
      (by rw [R.size_zeros, ehalf, ← hk1, Nat.mul_comm]; exact Nat.le_refl _)
      (by rw [ebw]; exact hbits) (by rw [ebw, ecx]; exact hX) (by rw [ebw, ecy]; exact hY)
      (by rw [ebw, ehalf, ← hk1]; omega) (vall_zeros _) (by rw [ebw]; exact hW)
    rw [ebw] at key
    rw [cycLimbs_spec hfit]
    exact key
  · contradiction

end Ntt

end MPN
