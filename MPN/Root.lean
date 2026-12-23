/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Integer

/-!
# k-th roots

`GNat.rootRem n k` is `(s, n - sᵏ)` for the integer `k`-th root `s` of `n`, the one with
`sᵏ ≤ n < (s + 1)ᵏ`, and `GInt.rootRem` is it on magnitudes, like GMP's `mpz_rootrem`.

The algorithm is Newton's iteration at growing precision, as in Paul Zimmermann's `mpn_rootrem`
(Brent and Zimmermann, *Modern Computer Arithmetic*, chapter 1). With `n = N 2ᵏᵇ + N'` for
`N' < 2ᵏᵇ`, the root `s'` of `N` and its remainder `r' = N - s'ᵏ` give the next `b` bits `q` of
the root of `n` as the quotient of `r' 2ᵇ + ⌊N' / 2⁽ᵏ⁻¹⁾ᵇ⌋` by `k s'ᵏ⁻¹`: the first term of the
binomial expansion of `(s' 2ᵇ + q)ᵏ` past `s'ᵏ 2ᵏᵇ`. The quotient is never below the right
digits, so `s' 2ᵇ + q` is never below the root; a final check of `sᵏ ≤ n` steps it down. The
number of bits `b` is about half the bits of `s'` less those of `k`, so that the quotient is
within one or two of the right digits; that matters only for speed, since the check proves the
result whatever the quotient. Roots of up to 50 bits start from a `Float` estimate instead,
stepped up and down to the root.

`k = 2` is the square root (`sqrtNewton`, or the instance's square root through `rootRemWith`).
-/

namespace MPN

/-! ## Natural-number lemmas -/

namespace Root

/-- Bernoulli's inequality on `Nat`: `aᵏ + k aᵏ⁻¹ t ≤ (a + t)ᵏ`. -/
public theorem pow_add_ge (a t : Nat) {k : Nat} (hk : 0 < k) :
    a ^ k + k * a ^ (k - 1) * t ≤ (a + t) ^ k := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    have ih := ih h
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by lia⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [Nat.pow_succ (a + t)]
    have h1 : (a ^ (j + 1) + (j + 1) * a ^ j * t) * (a + t) ≤ (a + t) ^ (j + 1) * (a + t) :=
      Nat.mul_le_mul_right _ ih
    have h2 : a ^ (j + 1) * a + (j + 1 + 1) * a ^ (j + 1) * t ≤
        (a ^ (j + 1) + (j + 1) * a ^ j * t) * (a + t) := by
      have e : (j + 1) * a ^ j * t * a = (j + 1) * a ^ (j + 1) * t := by
        rw [Nat.pow_succ]; ac_rfl
      have e2 : (a ^ (j + 1) + (j + 1) * a ^ j * t) * (a + t) =
          a ^ (j + 1) * a + (j + 1) * a ^ (j + 1) * t + a ^ (j + 1) * t +
            (j + 1) * a ^ j * t * t := by
        rw [← e]; simp only [Nat.add_mul, Nat.mul_add]; lia
      rw [e2, Nat.add_mul (j + 1) 1, Nat.one_mul, Nat.add_mul ((j + 1) * a ^ (j + 1))]
      lia
    rw [Nat.pow_succ a]
    exact Nat.le_trans h2 h1

/-- `x ≤ y → xᵏ ≤ yᵏ`. -/
theorem pow_le_pow {x y : Nat} (k : Nat) (h : x ≤ y) : x ^ k ≤ y ^ k := Nat.pow_le_pow_left h k

/--
One Newton step: if `s'` is the root of `⌊n / 2ᵏᵇ⌋`, the digits `q` of the quotient (capped at
`2ᵇ - 1`, and all ones when `s' = 0`) put `s' 2ᵇ + q` at or above the root of `n`.
-/
public theorem lt_step (n k b s' q : Nat) (hk : 0 < k)
    (hs : n / 2 ^ (k * b) < (s' + 1) ^ k) (hle : s' ^ k ≤ n / 2 ^ (k * b))
    (hq : q = 2 ^ b - 1 ∨
      (0 < s' ^ (k - 1) * k ∧
        q = (n / 2 ^ ((k - 1) * b) - s' ^ k * 2 ^ b) / (s' ^ (k - 1) * k))) :
    n < (s' * 2 ^ b + q + 1) ^ k := by
  have hkb : k * b = (k - 1) * b + b := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by lia⟩
    simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
  have hmain : n < (s' + 1) ^ k * 2 ^ (k * b) := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).1 hs
  -- The capped digits: `s' 2ᵇ + 2ᵇ = (s' + 1) 2ᵇ`.
  have hcap : n < (s' * 2 ^ b + (2 ^ b - 1) + 1) ^ k := by
    have : s' * 2 ^ b + (2 ^ b - 1) + 1 = (s' + 1) * 2 ^ b := by
      have := Nat.two_pow_pos b; rw [Nat.add_mul]; lia
    rw [this, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm b k]
    exact hmain
  rcases hq with hq | ⟨hD, hq⟩
  · subst hq; exact hcap
  by_cases hqc : 2 ^ b - 1 ≤ q
  · exact Nat.lt_of_lt_of_le hcap (pow_le_pow k (by lia))
  apply Nat.lt_of_not_le
  intro hc
  -- Bernoulli: `k aᵏ⁻¹ (q + 1) ≤ n - aᵏ` for `a = s' 2ᵇ`.
  have hb := pow_add_ge (s' * 2 ^ b) (q + 1) hk
  rw [Nat.add_assoc] at hc
  have hak : (s' * 2 ^ b) ^ k = s' ^ k * 2 ^ b * 2 ^ ((k - 1) * b) := by
    rw [Nat.mul_pow, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm b k, hkb,
      Nat.add_comm b]
  have hak1 : (s' * 2 ^ b) ^ (k - 1) = s' ^ (k - 1) * 2 ^ ((k - 1) * b) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm b]
  rw [hak, hak1] at hb
  have h3 : s' ^ (k - 1) * k * (q + 1) * 2 ^ ((k - 1) * b) ≤
      n - 2 ^ ((k - 1) * b) * (s' ^ k * 2 ^ b) := by
    have : k * (s' ^ (k - 1) * 2 ^ ((k - 1) * b)) * (q + 1) =
        s' ^ (k - 1) * k * (q + 1) * 2 ^ ((k - 1) * b) := by ac_rfl
    have : 2 ^ ((k - 1) * b) * (s' ^ k * 2 ^ b) = s' ^ k * 2 ^ b * 2 ^ ((k - 1) * b) := by ac_rfl
    lia
  have h4 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 h3
  rw [Nat.sub_mul_div] at h4
  have h5 := (Nat.le_div_iff_mul_le hD).2 (by rw [Nat.mul_comm]; exact h4)
  lia

/-- Steps `c` up while `(c + 1)ᵏ ≤ a`. -/
@[expose] public def fixUp (a k c : Nat) : Nat :=
  if _h : c < a ∧ (c + 1) ^ k ≤ a then fixUp a k (c + 1) else c
termination_by a - c

/-- Steps `c` down while `cᵏ > a`. -/
@[expose] public def fixDown (a k c : Nat) : Nat :=
  if _h : 0 < c ∧ a < c ^ k then fixDown a k (c - 1) else c
termination_by c

theorem fixUp_spec (a k c : Nat) (hk : 0 < k) : a < (fixUp a k c + 1) ^ k := by
  induction c using fixUp.induct a k with
  | case1 c h ih => rw [fixUp, dite_eq_left h]; exact ih
  | case2 c h =>
    rw [fixUp, dite_eq_right h]
    rcases Nat.lt_or_ge c a with hc | hc
    · exact Nat.lt_of_not_le fun h' => h ⟨hc, h'⟩
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hc) (Nat.le_self_pow (by lia) _)

theorem fixDown_spec (a k c : Nat) (hk : 0 < k) (hc : a < (c + 1) ^ k) :
    fixDown a k c ^ k ≤ a ∧ a < (fixDown a k c + 1) ^ k := by
  induction c using fixDown.induct a k with
  | case1 c h ih =>
    rw [fixDown, dite_eq_left h]
    exact ih (by rw [Nat.sub_add_cancel h.1]; exact h.2)
  | case2 c h =>
    rw [fixDown, dite_eq_right h]
    refine ⟨?_, hc⟩
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, Nat.zero_pow hk]; exact Nat.zero_le _
    · exact Nat.le_of_not_lt fun h' => h ⟨h0, h'⟩

/--
The root of a word `a`: from the `Float` estimate `a ^ (1 / k)`, stepped up and down to the
root, which only the speed depends on; `0` or `1` for `k ≥ 64`.
-/
@[expose] public def wordRoot (a k : Nat) : Nat :=
  if 64 ≤ k then (if a = 0 then 0 else 1)
  else
    let est := Float.pow a.toUInt64.toFloat (1 / k.toUInt64.toFloat)
    fixDown a k (fixUp a k est.toUInt64.toNat)

public theorem wordRoot_spec (a k : Nat) (hk : 0 < k) (ha : a < 2 ^ 64) :
    wordRoot a k ^ k ≤ a ∧ a < (wordRoot a k + 1) ^ k := by
  unfold wordRoot
  split
  · rename_i h
    have : a < 2 ^ k := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) h)
    split
    · rename_i h0; subst h0; rw [Nat.zero_pow hk]; exact ⟨Nat.le_refl _, by simp⟩
    · rename_i h0; rw [Nat.one_pow]; exact ⟨by lia, this⟩
  · exact fixDown_spec a k _ hk (fixUp_spec a k _ hk)

end Root

namespace GNat

variable {A : Type} [C : NatLimbs A]

/-- The spec of the root `s` and remainder `r` of `n`, with `p = sᵏ⁻¹`. -/
@[expose] public def RootSpec (n : Nat) (k : Nat) (t : GNat A × GNat A × GNat A) : Prop :=
  t.1.toNat ^ k ≤ n ∧ n < (t.1.toNat + 1) ^ k ∧ t.2.1.toNat = n - t.1.toNat ^ k ∧
    t.2.2.toNat = t.1.toNat ^ (k - 1)

/-- `(c, n - cᵏ, cᵏ⁻¹)`, after stepping `c` down while `cᵏ > n`. -/
@[expose, specialize] public def rootFix (n : GNat A) (k : Nat) (c : GNat A) :
    GNat A × GNat A × GNat A :=
  let p := pow c (k - 1)
  let ck := mul p c
  if _h : blt n ck = true ∧ blt (small 0) c = true then rootFix n k (subW c 1)
  else (c, sub n ck, p)
termination_by c.toNat
decreasing_by
  simp only [blt_iff, toNat_small] at _h
  rw [toNat_subW]
  simp only [UInt64.toNat_zero, UInt64.toNat_one] at *
  lia

theorem rootFix_spec (n : GNat A) (k : Nat) (hk : 0 < k) (c : GNat A)
    (hc : n.toNat < (c.toNat + 1) ^ k) : RootSpec n.toNat k (rootFix n k c) := by
  have hpc : ∀ x : Nat, x ^ (k - 1) * x = x ^ k := fun x => by
    rw [← Nat.pow_succ]; congr 1; lia
  induction c using rootFix.induct (C := C) n k with
  | case1 c p ck h ih =>
    rw [rootFix, dite_eq_left h]
    rw [blt_iff, blt_iff, toNat_small] at h
    simp only [ck, p, toNat_mul, toNat_pow, UInt64.toNat_zero, hpc] at h
    apply ih
    rw [toNat_subW]
    simp only [UInt64.toNat_one]
    rw [Nat.sub_add_cancel (by lia)]
    exact h.1
  | case2 c p ck h =>
    rw [rootFix, dite_eq_right h]
    rw [blt_iff, blt_iff, toNat_small] at h
    simp only [ck, p, toNat_mul, toNat_pow, UInt64.toNat_zero, hpc] at h
    refine ⟨?_, hc, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos c.toNat with h0 | h0
      · rw [h0, Nat.zero_pow hk]; exact Nat.zero_le _
      · lia
    · simp [hpc]
    · simp

/--
A `Float` estimate of the root of `n`: `2 ^ ((log₂ t + e) / k)` for the top 64 bits `t` of
`n ≈ t 2ᵉ`, within one or two of the root for roots of up to 50 bits.
-/
@[expose, specialize] public def rootEst (n : GNat A) (k : Nat) : UInt64 :=
  let e := log2 n - 63
  let t : UInt64 := match shiftRight n e with
    | small w => w
    | large _ _ => 0
  (Float.exp2 ((Float.log2 t.toFloat + e.toUInt64.toFloat) / k.toUInt64.toFloat)).toUInt64

/-- Steps `c` up while `(c + 1)ᵏ ≤ n`. -/
@[expose, specialize] public def rootUp (n : GNat A) (k : Nat) (c : GNat A) : GNat A :=
  if _h : blt c n = true ∧ blt n (pow (addW c 1) k) = false then rootUp n k (addW c 1) else c
termination_by n.toNat - c.toNat
decreasing_by
  rw [blt_iff] at _h
  rw [toNat_addW]
  simp only [UInt64.toNat_one]
  lia

theorem rootUp_spec (n : GNat A) (k : Nat) (hk : 0 < k) (c : GNat A) :
    n.toNat < ((rootUp n k c).toNat + 1) ^ k := by
  induction c using rootUp.induct (C := C) n k with
  | case1 c h ih => rw [rootUp, dite_eq_left h]; exact ih
  | case2 c h =>
    rw [rootUp, dite_eq_right h]
    rw [blt_iff, Bool.eq_false_iff, ne_eq, blt_iff, toNat_pow, toNat_addW,
      UInt64.toNat_one] at h
    rcases Nat.lt_or_ge c.toNat n.toNat with hc | hc
    · exact Nat.lt_of_not_le fun h' => h ⟨hc, by lia⟩
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hc) (Nat.le_self_pow (by lia) _)

/--
The root of `n` with `(s, n - sᵏ, sᵏ⁻¹)`: of a word by `Root.wordRoot`, else from the `Float`
estimate `rootEst`, stepped up and down to the root.
-/
@[expose, specialize] public def rootSmall (n : GNat A) (k : Nat) : GNat A × GNat A × GNat A :=
  match n with
  | small a =>
    let s : GNat A := ofNat (Root.wordRoot a.toNat k)
    let p := pow s (k - 1)
    (s, sub n (mul p s), p)
  | large _ _ => rootFix n k (rootUp n k (small (rootEst n k)))

theorem rootSmall_spec (n : GNat A) (k : Nat) (hk : 0 < k) :
    RootSpec n.toNat k (rootSmall n k) := by
  unfold rootSmall
  split
  · rename_i a
    have := Root.wordRoot_spec a.toNat k hk a.toNat_lt
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [toNat_ofNat, toNat_small, *]
  · exact rootFix_spec _ k hk _ (rootUp_spec _ k hk _)

/--
The Newton step: from the root `s'` of `⌊n / 2ᵏᵇ⌋`, its remainder `r'` and `s'ᵏ⁻¹` (in `t`), with
`m = ⌊n / 2⁽ᵏ⁻¹⁾ᵇ⌋` and `nh = ⌊m / 2ᵇ⌋`, `s' 2ᵇ + q` for the quotient `q` of `m - s'ᵏ 2ᵇ` by
`k s'ᵏ⁻¹`, capped at `2ᵇ - 1`: at or above the root of `n`.
-/
@[expose, specialize] public def rootNext (k b : Nat) (m nh : GNat A)
    (t : GNat A × GNat A × GNat A) : GNat A :=
  let num := sub m (shiftLeft (sub nh t.2.1) b)
  let d := mulW t.2.2 k.toUInt64
  let qmax := subW (shiftLeft (small 1) b) 1
  let q := if isZero d || k ≥ 2 ^ 64 then qmax else
    let q₀ := div num d
    if blt q₀ qmax then q₀ else qmax
  add (shiftLeft t.1 b) q

theorem rootNext_spec (n : Nat) (k b : Nat) (hk : 0 < k) (m nh : GNat A)
    (t : GNat A × GNat A × GNat A) (hm : m.toNat = n / 2 ^ ((k - 1) * b))
    (hnh : nh.toNat = n / 2 ^ (k * b)) (ht : RootSpec nh.toNat k t) :
    n < ((rootNext k b m nh t).toNat + 1) ^ k := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := ht
  rw [hnh] at h₁ h₂ h₃
  unfold rootNext
  simp only [toNat_add, toNat_shiftLeft]
  apply Root.lt_step n k b t.1.toNat _ hk h₂ h₁
  have hqmax : (subW (shiftLeft (small 1) b) 1 : GNat A).toNat = 2 ^ b - 1 := by
    simp [toNat_subW, toNat_shiftLeft, toNat_small]
  split
  · left; exact hqmax
  · rename_i hz
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hz
    obtain ⟨hz, hk64⟩ := hz
    have hd : (mulW t.2.2 k.toUInt64).toNat = t.1.toNat ^ (k - 1) * k := by
      rw [toNat_mulW, h₄, Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by lia)]
    rw [GNat.isZero_iff, hd] at hz
    split
    · right
      refine ⟨by lia, ?_⟩
      rw [toNat_div, hd, toNat_sub, toNat_shiftLeft, toNat_sub, hm, h₃, hnh,
        Nat.sub_sub_self h₁]
    · left; exact hqmax

/--
`(s, n - sᵏ, sᵏ⁻¹)` for the root `s` of `n`, for `k ≥ 1`: by `rootSmall` for words and roots
of at most 50 bits, else by one Newton step (`rootNext`) from the root of
`⌊n / 2ᵏᵇ⌋`, with `b` about half the bits of that root less those of `k`.
-/
@[expose, specialize] public def rootAux (k : Nat) (n : GNat A) : GNat A × GNat A × GNat A :=
  let L := log2 n
  let rb := L / k + 1
  if hb : L < 64 ∨ rb ≤ 50 ∨ rb ≤ k.log2 + 4 then rootSmall n k
  else
    let b := (rb - k.log2 - 2) / 2
    let m := shiftRight n ((k - 1) * b)
    let nh := shiftRight m b
    rootFix n k (rootNext k b m nh (rootAux k nh))
termination_by n.toNat
decreasing_by
  rw [toNat_shiftRight, toNat_shiftRight, Nat.div_div_eq_div_mul]
  have hL : L = n.toNat.log2 := log2_eq n
  have hn : 2 ^ 64 ≤ n.toNat := by
    rcases Nat.eq_zero_or_pos n.toNat with h0 | h0
    · exfalso; apply hb; left; rw [hL, h0]; decide
    refine Nat.le_of_not_lt fun h => hb (Or.inl ?_)
    rw [hL]; exact (Nat.log2_lt (by lia)).2 h
  apply Nat.div_lt_self (by lia)
  have : 1 ≤ b := by simp only [b]; lia
  have := Nat.pow_le_pow_right (n := 2) (by decide) this
  have := Nat.le_mul_of_pos_left (2 ^ b) (Nat.two_pow_pos ((k - 1) * b))
  lia

theorem rootAux_spec (k : Nat) (hk : 0 < k) (n : GNat A) : RootSpec n.toNat k (rootAux k n) := by
  induction n using rootAux.induct (C := C) k with
  | case1 n L rb hb =>
    rw [rootAux, dite_eq_left hb]
    exact rootSmall_spec n k hk
  | case2 n L rb hb b m nh ih =>
    rw [rootAux, dite_eq_right hb]
    show RootSpec _ k (rootFix n k (rootNext k b m nh (rootAux k nh)))
    have hkb : (k - 1) * b + b = k * b := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by lia⟩
      simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
    have hm : m.toNat = n.toNat / 2 ^ ((k - 1) * b) := by simp only [m, toNat_shiftRight]
    have hnh : nh.toNat = n.toNat / 2 ^ (k * b) := by
      simp only [nh, hm, toNat_shiftRight, Nat.div_div_eq_div_mul, ← Nat.pow_add, hkb]
    exact rootFix_spec n k hk _ (rootNext_spec n.toNat k b hk m nh _ hm hnh ih)

/--
`(s, n - sᵏ)` for the integer `k`-th root `s` of `n`, the one with `sᵏ ≤ n < (s + 1)ᵏ`, where
`sqrt` is a square root for `k = 2`; `(n, 0)` for `k ≤ 1`.
-/
@[expose, specialize] public def rootRemWith (sqrt : GNat A → GNat A) (n : GNat A) (k : Nat) :
    GNat A × GNat A :=
  if k ≤ 1 then (n, small 0)
  else if k = 2 then
    let s := sqrt n
    (s, sub n (sqr s))
  else
    let t := rootAux k n
    (t.1, t.2.1)

public theorem rootRemWith_spec (sqrt : GNat A → GNat A)
    (hsqrt : ∀ n, (sqrt n).toNat = _root_.Nat.sqrt n.toNat) (n : GNat A) {k : Nat} (hk : 0 < k) :
    (rootRemWith sqrt n k).1.toNat ^ k ≤ n.toNat ∧
      n.toNat < ((rootRemWith sqrt n k).1.toNat + 1) ^ k ∧
      (rootRemWith sqrt n k).2.toNat = n.toNat - (rootRemWith sqrt n k).1.toNat ^ k := by
  unfold rootRemWith
  split
  · rename_i h
    obtain rfl : k = 1 := by lia
    simp [toNat_small]
  split
  · rename_i h
    subst h
    simp only [toNat_sub, toNat_sqr, hsqrt, Nat.pow_two]
    exact ⟨Nat.sqrt_le _, Nat.lt_succ_sqrt _, by first | rfl | trivial⟩
  · obtain ⟨h₁, h₂, h₃, -⟩ := rootAux_spec k hk n
    exact ⟨h₁, h₂, h₃⟩

/-- `(s, n - sᵏ)` for the integer `k`-th root `s` of `n`; `(n, 0)` for `k ≤ 1`. -/
@[expose, specialize] public def rootRem (n : GNat A) (k : Nat) : GNat A × GNat A :=
  rootRemWith sqrtNewton n k

/-- The integer `k`-th root of `n`, the `s` with `sᵏ ≤ n < (s + 1)ᵏ`; `n` for `k ≤ 1`. -/
@[expose, specialize] public def root (n : GNat A) (k : Nat) : GNat A := (rootRem n k).1

public theorem rootRem_spec (n : GNat A) {k : Nat} (hk : 0 < k) :
    (rootRem n k).1.toNat ^ k ≤ n.toNat ∧ n.toNat < ((rootRem n k).1.toNat + 1) ^ k ∧
      (rootRem n k).2.toNat = n.toNat - (rootRem n k).1.toNat ^ k :=
  rootRemWith_spec _ toNat_sqrtNewton n hk

public theorem root_spec (n : GNat A) {k : Nat} (hk : 0 < k) :
    (root n k).toNat ^ k ≤ n.toNat ∧ n.toNat < ((root n k).toNat + 1) ^ k :=
  ⟨(rootRem_spec n hk).1, (rootRem_spec n hk).2.1⟩

end GNat

namespace GInt

open GNat Internal

variable {A : Type} [C : NatLimbs A]

/--
The root of `|x|` and its remainder, both with the sign of `x`, from `GNat.rootRemWith sqrt`: for
odd `k` or `x ≥ 0`, `(s, x - sᵏ)` for the root `s` of `x` rounded toward zero, like GMP's
`mpz_rootrem`, which has no answer for even `k` and `x < 0`.
-/
@[expose, specialize] public def rootRemWith (sqrt : GNat A → GNat A) (x : GInt A) (k : Nat) :
    GInt A × GInt A :=
  let p := GNat.rootRemWith sqrt x.natAbs k
  (ofSign x.isNeg p.1, ofSign x.isNeg p.2)

/-- `rootRemWith` with `GNat.sqrtNewton`. -/
@[expose, specialize] public def rootRem (x : GInt A) (k : Nat) : GInt A × GInt A :=
  rootRemWith GNat.sqrtNewton x k

public theorem rootRemWith_spec (sqrt : GNat A → GNat A)
    (hsqrt : ∀ n, (sqrt n).toNat = _root_.Nat.sqrt n.toNat) (x : GInt A) {k : Nat} (hk : 0 < k)
    (hx : 0 ≤ x.toInt ∨ k % 2 = 1) :
    (rootRemWith sqrt x k).1.toInt.natAbs ^ k ≤ x.toInt.natAbs ∧
      x.toInt.natAbs < ((rootRemWith sqrt x k).1.toInt.natAbs + 1) ^ k ∧
      (0 ≤ (rootRemWith sqrt x k).1.toInt ↔ 0 ≤ x.toInt) ∧
      (rootRemWith sqrt x k).2.toInt = x.toInt - (rootRemWith sqrt x k).1.toInt ^ k := by
  obtain ⟨h₁, h₂, h₃⟩ := GNat.rootRemWith_spec sqrt hsqrt x.natAbs hk
  simp only [rootRemWith, toInt_ofSign]
  generalize hp : GNat.rootRemWith sqrt x.natAbs k = p at h₁ h₂ h₃
  rw [toNat_natAbs] at h₁ h₂ h₃
  have hneg := isNeg_iff x
  cases hs : x.isNeg
  · have : 0 ≤ x.toInt := by
      rcases Int.lt_or_le x.toInt 0 with h | h
      · exact absurd (hneg.2 h) (by simp [hs])
      · exact h
    simp only [signed_false, Int.natAbs_natCast]
    refine ⟨h₁, h₂, by lia, ?_⟩
    rw [h₃, Int.natCast_sub h₁, Int.natCast_pow]
    lia
  · have hlt : x.toInt < 0 := hneg.1 hs
    have hodd : k % 2 = 1 := by lia
    simp only [signed_true, Int.natAbs_neg, Int.natAbs_natCast]
    refine ⟨h₁, h₂, ?_, ?_⟩
    · constructor
      · intro h
        have : p.1.toNat = 0 := by lia
        rw [this, Nat.zero_add, Nat.one_pow] at h₂
        lia
      · intro h; lia
    · rw [h₃, Int.natCast_sub h₁, Int.natCast_pow, Int.neg_pow, hodd]
      lia

public theorem rootRem_spec (x : GInt A) {k : Nat} (hk : 0 < k)
    (hx : 0 ≤ x.toInt ∨ k % 2 = 1) :
    (rootRem x k).1.toInt.natAbs ^ k ≤ x.toInt.natAbs ∧
      x.toInt.natAbs < ((rootRem x k).1.toInt.natAbs + 1) ^ k ∧
      (0 ≤ (rootRem x k).1.toInt ↔ 0 ≤ x.toInt) ∧
      (rootRem x k).2.toInt = x.toInt - (rootRem x k).1.toInt ^ k :=
  rootRemWith_spec _ toNat_sqrtNewton x hk hx

end GInt

end MPN
