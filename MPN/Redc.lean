/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Generic.OpsArray
public import MPN.Toom.Kernels
public import MPN.Generic.PowMod

/-!
# Montgomery's reduction on limbs

`redcF m n minv t` is GMP's `mpn_redc_1`: for an odd `m` of `n` limbs, `minv = -m⁻¹ mod 2ʷ` and
`t < m 2^(w n)`, it adds to `t` the multiple `q m` with `q < 2^(w n)` that clears its low `n`
limbs, one limb of `q` at a time, and returns the high limbs: `(t + q m) / 2^(w n)`, less than
`2 m`. Each row parks its carry in the limb it has cleared, and one pass adds them at the end.
`redcW` is the same reduction with each carry propagated through `addMulIntoL`: simpler, slower,
and `redcF`'s fallback when its windows don't fit a `USize`.

`negInvL` computes `minv` by Newton's iteration, unchecked: the callers check it
(`redcOK`), and the specification assumes it.
-/

namespace MPN.WordArray

open LimbArray

variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L] [F : WordFolds A L]

omit F in
variable (A) in
/-- `-x⁻¹ mod 2ʷ` for an odd limb `x` of up to 192 bits, by Newton's iteration from `x⁻¹ ≡ x mod 8`. -/
@[inline, expose] public def negInvL (x : L) : L :=
  let step := fun y => R.mul y (R.sub (R.add R.one R.one) (R.mul x y))
  R.sub R.zero (step (step (step (step (step (step x))))))

omit F in
variable (A) in
/-- Whether `x minv ≡ -1 (mod 2ʷ)`. -/
@[inline, expose] public def redcOK (x minv : L) : Bool :=
  LA.val (R.add (R.mul x minv) R.one) == 0

/-- The steps of the reduction from limb `i`, `k` of them. -/
@[specialize] public def redcLoop (m : A) (n : Nat) (minv : L) (d : A) (i : Nat) : Nat → A
  | 0 => d
  | k + 1 =>
    redcLoop m n minv (addMulIntoL d i (2 * n + 1 - i) m 0 n (R.mul (LA.get d i) minv)) (i + 1) k

/-- `(t + q m) / 2^(w n)` for the `q < 2^(w n)` that makes the division exact. -/
@[specialize] public def redcW (m : A) (n : Nat) (minv : L) (t : A) : A :=
  let d := addIntoK (R.zeros (2 * n + 1)) 0 (2 * n + 1) t 0 (LA.size t)
  hiA n (redcLoop m n minv d 0 n)

private theorem step_dvd (B g m0 mi M W : Nat) (hinv : (m0 * mi + 1) % B = 0)
    (hW : W % B = g) (hM : M % B = m0) : (W + M * (g * mi % B)) % B = 0 := by
  have e : (W + M * (g * mi % B)) % B = (g + m0 * (g * mi)) % B := by
    rw [Nat.add_mod, hW, Nat.mul_mod, hM, Nat.mod_mod, Nat.mul_mod_mod, Nat.add_mod_mod]
  have : g + m0 * (g * mi) = g * (m0 * mi + 1) := by grind
  rw [e, this, Nat.mul_mod, hinv, Nat.mul_zero, Nat.zero_mod]

omit R F in
/-- The value of limbs from `lo` modulo `2ʷ` is the limb at `lo`. -/
private theorem valAt_mod_B (a : A) (lo n : Nat) (hn : 0 < n) :
    valAt a lo n % 2 ^ LA.w = LA.val (LA.get a lo) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by lia⟩
  rw [valAt_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (LA.val_lt _)]

theorem redcLoop_spec (m : A) (n : Nat) (minv : L) (hmn : LA.size m = n)
    (hinv : (LA.val (LA.get m 0) * LA.val minv + 1) % 2 ^ LA.w = 0) (T : Nat)
    (hT : T < vA m * 2 ^ (LA.w * n)) :
    ∀ k i (d : A), i + k = n → LA.size d = 2 * n + 1 →
      (∃ Q, Q < 2 ^ (LA.w * i) ∧ valAt d 0 (2 * n + 1) = T + Q * vA m) →
      2 ^ (LA.w * i) ∣ valAt d 0 (2 * n + 1) →
      LA.size (redcLoop m n minv d i k) = 2 * n + 1 ∧
        (∃ Q, Q < 2 ^ (LA.w * n) ∧ valAt (redcLoop m n minv d i k) 0 (2 * n + 1) = T + Q * vA m) ∧
        2 ^ (LA.w * n) ∣ valAt (redcLoop m n minv d i k) 0 (2 * n + 1) := by
  intro k
  induction k with
  | zero =>
    intro i d hi hs hQ hdv
    rw [Nat.add_zero] at hi
    subst hi
    exact ⟨hs, hQ, hdv⟩
  | succ k ih =>
    intro i d hi hs hQ hdv
    obtain ⟨Q, hQlt, hV⟩ := hQ
    rw [redcLoop]
    have hB0 : 0 < 2 ^ LA.w := Nat.two_pow_pos _
    have h2B : 2 ≤ 2 ^ LA.w := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.1 LA.w_pos)
    have hPi : ∀ j, 2 ^ (LA.w * j) = (2 ^ LA.w) ^ j := fun j => by rw [Nat.pow_mul]
    have hmv : valAt m 0 n = vA m := by rw [vA, hmn]
    have hMm : vA m % 2 ^ LA.w = LA.val (LA.get m 0) := by
      rw [← hmv]; exact valAt_mod_B m 0 n (by lia)
    have hMB : vA m < 2 ^ (LA.w * n) := by rw [← hmv]; exact valAt_lt m 0 n
    generalize hBd : 2 ^ LA.w = B at *
    rw [hPi] at hQlt hdv hT hMB
    generalize hM : vA m = M at *
    generalize hq : R.mul (LA.get d i) minv = q
    have hqv : LA.val q = LA.val (LA.get d i) * LA.val minv % B := by rw [← hq, R.val_mul, hBd]
    have hqB : LA.val q < B := by rw [← hBd]; exact LA.val_lt q
    generalize hlen : 2 * n + 1 - i = len
    have hil : i + len = 2 * n + 1 := by lia
    have hsplit : ∀ x : A, valAt x 0 (2 * n + 1) = valAt x 0 i + B ^ i * valAt x i len := by
      intro x; rw [← hil, valAt_add, Nat.zero_add, hPi]
    have hWd : valAt d i len % B = LA.val (LA.get d i) := by
      rw [← hBd]; exact valAt_mod_B d i len (by lia)
    generalize hW : valAt d i len = W at hWd
    -- The low `i` limbs are zero.
    have hlow : valAt d 0 i = 0 := by
      have h₁ := valAt_lt d 0 i
      rw [hPi] at h₁
      have h₂ : valAt d 0 (2 * n + 1) % B ^ i = valAt d 0 i := by
        rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₁]
      rw [← h₂]; exact Nat.mod_eq_zero_of_dvd hdv
    have hVW : valAt d 0 (2 * n + 1) = B ^ i * W := by rw [hsplit, hlow, hW, Nat.zero_add]
    -- No overflow: the new value is less than `2 M Bⁿ ≤ B^(2n+1)`.
    have hQq : Q + B ^ i * LA.val q < B ^ n := by
      have h₁ : B ^ i * LA.val q + B ^ i ≤ B ^ i * B := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hqB
      have h₂ : B ^ i * B ≤ B ^ n := by rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by lia) (by lia)
      lia
    have hnew : B ^ i * (W + M * LA.val q) = T + (Q + B ^ i * LA.val q) * M := by
      rw [Nat.mul_add, ← hVW, hV, Nat.add_mul]; grind
    have hbig : T + (Q + B ^ i * LA.val q) * M < B ^ i * B ^ len := by
      have a₁ : (Q + B ^ i * LA.val q) * M ≤ M * B ^ n := by
        rw [Nat.mul_comm M]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt hQq)
      have a₂ : M * B ^ n ≤ B ^ n * B ^ n := Nat.mul_le_mul_right _ (Nat.le_of_lt hMB)
      have a₃ : B ^ n * B ^ n * 2 ≤ B ^ n * B ^ n * B := Nat.mul_le_mul_left _ h2B
      have a₄ : B ^ i * B ^ len = B ^ n * B ^ n * B := by
        rw [← Nat.pow_add, hil, ← Nat.pow_add, ← Nat.pow_succ]; congr 1; lia
      lia
    have hWq : W + M * LA.val q < B ^ len :=
      Nat.lt_of_mul_lt_mul_left (a := B ^ i) (by rw [hnew]; exact hbig)
    have hv : valAt d i len + valAt m 0 n * LA.val q < 2 ^ (LA.w * len) := by
      rw [hW, hmv, hPi]; exact hWq
    obtain ⟨w₁, w₂⟩ := addMulIntoL_spec d i len m 0 n q (by rw [hs]; lia) hv
    generalize addMulIntoL d i len m 0 n q = d₁ at w₁ w₂
    have hs₁ : LA.size d₁ = 2 * n + 1 := w₁.1.trans hs
    have hwhole := w₁.valAt_whole (by rw [hs]; lia)
    rw [hs₁, hs, hW, w₂, hW, hmv, hPi] at hwhole
    have hV₁ : valAt d₁ 0 (2 * n + 1) = B ^ i * (W + M * LA.val q) := by
      rw [hVW] at hwhole
      have : B ^ i * (W + M * LA.val q) = B ^ i * W + B ^ i * (M * LA.val q) := Nat.mul_add ..
      lia
    apply ih (i + 1) d₁ (by lia) hs₁
    · refine ⟨Q + B ^ i * LA.val q, ?_, by rw [hV₁, hnew]⟩
      rw [hPi, Nat.pow_succ]
      have : B ^ i * LA.val q + B ^ i ≤ B ^ i * B := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hqB
      lia
    · rw [hPi, hV₁, Nat.pow_succ]
      apply Nat.mul_dvd_mul_left
      apply Nat.dvd_of_mod_eq_zero
      rw [hqv]
      exact step_dvd B _ _ _ M W hinv hWd hMm

/--
`redcW` is a Montgomery reduction: `(t + q m) / 2^(w n)` exactly, less than `2 m`, for an `m` of
`n` limbs, a checked `minv` and `t < m 2^(w n)`.
-/
public theorem redcW_spec (m : A) (n : Nat) (minv : L) (hmn : LA.size m = n)
    (hinv : redcOK A (LA.get m 0) minv = true) (t : A) (ht : vA t < vA m * 2 ^ (LA.w * n)) :
    (∃ q, vA (redcW m n minv t) * 2 ^ (LA.w * n) = vA t + q * vA m) ∧
      vA (redcW m n minv t) < 2 * vA m := by
  have hinv' : (LA.val (LA.get m 0) * LA.val minv + 1) % 2 ^ LA.w = 0 := by
    simp only [redcOK, beq_iff_eq, R.val_add, R.val_mul, R.val_one] at hinv
    rwa [Nat.mod_add_mod] at hinv
  have hmv : valAt m 0 n = vA m := by rw [vA, hmn]
  have hMB : vA m < 2 ^ (LA.w * n) := by rw [← hmv]; exact valAt_lt m 0 n
  have hPn : 2 ^ (LA.w * n) * 2 ^ (LA.w * n) * 2 ≤ 2 ^ (LA.w * (2 * n + 1)) := by
    rw [show LA.w * (2 * n + 1) = LA.w * n + LA.w * n + LA.w by grind, Nat.pow_add, Nat.pow_add]
    exact Nat.mul_le_mul_left _ (Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.1 LA.w_pos))
  have hMP : vA m * 2 ^ (LA.w * n) ≤ 2 ^ (LA.w * n) * 2 ^ (LA.w * n) :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt hMB)
  have hz : valAt (R.zeros (2 * n + 1)) 0 (2 * n + 1) = 0 :=
    valAt_eq_zero _ fun i _ _ => R.val_get_zeros _ _
  obtain ⟨w₁, w₂⟩ := addIntoK_spec (R.zeros (2 * n + 1)) 0 (2 * n + 1) t 0 (LA.size t)
    (by rw [R.size_zeros]; lia) (by rw [hz, Nat.zero_add, ← vA]; lia)
  rw [hz, Nat.zero_add, ← vA] at w₂
  unfold redcW
  dsimp only
  generalize addIntoK (R.zeros (2 * n + 1)) 0 (2 * n + 1) t 0 (LA.size t) = d₀ at w₁ w₂
  have hs₀ : LA.size d₀ = 2 * n + 1 := by rw [w₁.1, R.size_zeros]
  obtain ⟨l₁, ⟨Q, hQ, hV⟩, l₃⟩ := redcLoop_spec m n minv hmn hinv' (vA t) ht n 0 d₀ (by lia) hs₀
    ⟨0, by rw [Nat.mul_zero, Nat.pow_zero]; exact Nat.one_pos, by rw [w₂, Nat.zero_mul,
      Nat.add_zero]⟩ (by rw [Nat.mul_zero, Nat.pow_zero]; exact Nat.one_dvd _)
  generalize redcLoop m n minv d₀ 0 n = d at l₁ hV l₃
  have hvd : vA d = valAt d 0 (2 * n + 1) := by rw [vA, l₁]
  rw [vA_hiA, hvd]
  refine ⟨⟨Q, by rw [Nat.div_mul_cancel l₃, hV]⟩, ?_⟩
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), hV]
  have : Q * vA m ≤ vA m * 2 ^ (LA.w * n) := by
    rw [Nat.mul_comm Q]; exact Nat.mul_le_mul_left _ (Nat.le_of_lt hQ)
  have : 2 * vA m * 2 ^ (LA.w * n) = vA m * 2 ^ (LA.w * n) + vA m * 2 ^ (LA.w * n) := by grind
  lia

/-! ## The fused reduction

`redcF` is the layout of GMP's `mpn_redc_1`: each row adds `q m` to the window `[i, i + n)` of
`t` in place, without carrying past it, and parks the carry out in limb `i`, which the row has
cleared. A last pass adds the parked carries, worth `2^(w n)` times the low `n` limbs, to the
high `n` limbs. Between rows the value `2^(w i) (limbs i to 2n) + 2^(w n) (limbs 0 to i)` is
`t + Q m` with `Q < 2^(w i)`.
-/

/-- The rows of `redcF` from row `i`, `k` of them; the window of `m` is checked once, by `hm`. -/
@[specialize] public def redcRows (m : A) (n : Nat) (minv : L) (hm : winOK m 0 n = true) :
    A → Nat → Nat → A
  | d, _, 0 => d
  | d, i, k + 1 =>
    if h : winOK d i n = true ∧ 0 < n then
      have hd := winOK_spec h.1
      have hs := winOK_spec hm
      have hi : i.toUSize.toNat < LA.size d := by
        rw [hd.2.1]; have := hd.1; have := h.2; lia
      F.foldThen n.toUSize (addMul1Step A m (0 : Nat).toUSize n.toUSize hs.2.2.2
          (R.mul (R.uget d i.toUSize hi) minv)) d i.toUSize hd.2.2.2 0 R.zero
        fun arr ha c => redcRows m n minv hm (R.uset arr i.toUSize c (by rw [ha]; exact hi))
          (i + 1) k
    else d

/-- `(t + q m) / 2^(w n)` for the `q < 2^(w n)` that makes the division exact, fused. -/
@[specialize] public def redcF (m : A) (n : Nat) (minv : L) (t : A) : A :=
  if hm : winOK m 0 n = true ∧ 2 * n < 4294967295 then
    let d := redcRows m n minv hm.1 (addIntoK (R.zeros (2 * n)) 0 (2 * n) t 0 (LA.size t)) 0 n
    addIntoK (addIntoK (R.zeros (n + 1)) 0 (n + 1) d n n) 0 (n + 1) d 0 n
  else redcW m n minv t

omit F in
/-- One row of `redcRows`, on values: the carry `c` parked in the cleared limb `i`. -/
private theorem row_step (d arr : A) (c : L) (n i : Nat) (hn : 0 < n) (hin : i + n ≤ 2 * n)
    (h : i.toUSize.toNat < LA.size arr) (hiU : i.toUSize.toNat = i)
    (a₂ : ∀ j, (j < i ∨ i + n ≤ j) → LA.get arr j = LA.get d j) (S : Nat)
    (a₃ : valAt arr i n + 2 ^ (LA.w * n) * LA.val c = valAt d i n + S)
    (hz : (valAt d i n + S) % 2 ^ LA.w = 0) :
    2 ^ (LA.w * (i + 1)) * valAt (R.uset arr i.toUSize c h) (i + 1) (2 * n - (i + 1)) +
        2 ^ (LA.w * n) * valAt (R.uset arr i.toUSize c h) 0 (i + 1) =
      2 ^ (LA.w * i) * valAt d i (2 * n - i) + 2 ^ (LA.w * n) * valAt d 0 i +
        2 ^ (LA.w * i) * S := by
  have e₁ : valAt (R.uset arr i.toUSize c h) (i + 1) (2 * n - (i + 1)) =
      valAt arr (i + 1) (n - 1) + 2 ^ (LA.w * (n - 1)) * valAt d (i + n) (n - i) := by
    rw [valAt_uset_of _ _ _ _ _ _ (by lia), show 2 * n - (i + 1) = (n - 1) + (n - i) by lia,
      valAt_add, show i + 1 + (n - 1) = i + n by lia]
    congr 2
    exact valAt_congr _ fun j h₁ _ => a₂ j (by lia)
  have e₂ : valAt (R.uset arr i.toUSize c h) 0 (i + 1) =
      valAt d 0 i + 2 ^ (LA.w * i) * LA.val c := by
    rw [valAt_add, valAt_uset_of _ _ _ _ _ _ (by lia), valAt_one, R.get_uset, ite_eq_left (by lia)]
    congr 1
    exact valAt_congr _ fun j _ h₂ => a₂ j (by lia)
  have e₃ : valAt arr i n = 2 ^ LA.w * valAt arr (i + 1) (n - 1) := by
    have h₁ : valAt arr i n = LA.val (LA.get arr i) + 2 ^ LA.w * valAt arr (i + 1) (n - 1) := by
      rw [show n = (n - 1) + 1 by lia, valAt_succ, Nat.add_sub_cancel]
    have h₂ : valAt arr i n % 2 ^ LA.w = 0 := by
      have : 2 ^ LA.w ∣ 2 ^ (LA.w * n) := Nat.pow_dvd_pow _ (Nat.le_mul_of_pos_right _ hn)
      obtain ⟨r, hr⟩ := this
      rw [← hz, ← a₃, hr, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    have h₃ : LA.val (LA.get arr i) = 0 := by
      rw [h₁, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (LA.val_lt _)] at h₂; exact h₂
    rw [h₁, h₃, Nat.zero_add]
  have e₄ : valAt d i (2 * n - i) = valAt d i n + 2 ^ (LA.w * n) * valAt d (i + n) (n - i) := by
    rw [show 2 * n - i = n + (n - i) by lia, valAt_add]
  have p₁ : 2 ^ (LA.w * (i + 1)) = 2 ^ (LA.w * i) * 2 ^ LA.w := by
    rw [Nat.mul_succ, Nat.pow_add]
  have p₂ : 2 ^ (LA.w * n) = 2 ^ LA.w * 2 ^ (LA.w * (n - 1)) := by
    rw [← Nat.pow_add]; congr 1
    rw [show n = (n - 1) + 1 by lia, Nat.add_sub_cancel, Nat.mul_succ]; lia
  rw [e₁, e₂, e₄, p₁]
  rw [e₃] at a₃
  generalize valAt arr (i + 1) (n - 1) = X at *
  generalize valAt d (i + n) (n - i) = Y at *
  generalize valAt d 0 i = Z at *
  generalize valAt d i n = W at *
  generalize LA.val c = C at *
  generalize 2 ^ (LA.w * n) = Bn at *
  generalize 2 ^ (LA.w * (n - 1)) = Bn1 at *
  generalize 2 ^ (LA.w * i) = P at *
  generalize 2 ^ LA.w = B at *
  subst p₂
  grind

theorem redcRows_spec (m : A) (n : Nat) (minv : L) (hm : winOK m 0 n = true)
    (hmn : LA.size m = n) (hn2 : 2 * n < 4294967295)
    (hinv : (LA.val (LA.get m 0) * LA.val minv + 1) % 2 ^ LA.w = 0) (T : Nat)
    (hT : T < vA m * 2 ^ (LA.w * n)) :
    ∀ k i (d : A), i + k = n → LA.size d = 2 * n →
      (∃ Q, Q < 2 ^ (LA.w * i) ∧
        2 ^ (LA.w * i) * valAt d i (2 * n - i) + 2 ^ (LA.w * n) * valAt d 0 i = T + Q * vA m) →
      LA.size (redcRows m n minv hm d i k) = 2 * n ∧
        ∃ Q, Q < 2 ^ (LA.w * n) ∧
          2 ^ (LA.w * n) * (valAt (redcRows m n minv hm d i k) n n +
            valAt (redcRows m n minv hm d i k) 0 n) = T + Q * vA m := by
  intro k
  induction k with
  | zero =>
    intro i d hi hs hQ
    rw [Nat.add_zero] at hi
    subst hi
    obtain ⟨Q, hQ, hV⟩ := hQ
    refine ⟨hs, Q, hQ, ?_⟩
    rw [redcRows, ← hV, show 2 * i - i = i by lia, Nat.mul_add]
  | succ k ih =>
    intro i d hi hs hQ
    obtain ⟨Q, hQlt, hV⟩ := hQ
    have hn : 0 < n := by lia
    have hw : winOK d i n = true := by
      simp only [winOK, Bool.and_eq_true, decide_eq_true_eq]
      lia
    rw [redcRows, dite_eq_left ⟨hw, hn⟩, F.foldThen_eq, foldUInPlaceThen]
    have hd := winOK_spec hw
    have hsm := winOK_spec hm
    have hmv : valAt m 0 n = vA m := by rw [vA, hmn]
    obtain ⟨a₁, a₂, a₃⟩ := addMul1Fold_spec m _ _ hsm.2.2.2
      (R.mul (R.uget d i.toUSize (by rw [hd.2.1]; lia)) minv) d i.toUSize hd.2.2.2 0 R.zero
    simp only [USize.toNat_zero, Nat.add_zero, Nat.sub_zero, hd.2.1, hd.2.2.1, hsm.2.1,
      R.val_zero] at a₂ a₃
    rw [hmv] at a₃
    have hqv : LA.val (R.mul (R.uget d i.toUSize (by rw [hd.2.1]; lia)) minv) =
        LA.val (LA.get d i) * LA.val minv % 2 ^ LA.w := by rw [R.val_mul, R.uget_eq, hd.2.1]
    have hqB := LA.val_lt (R.mul (R.uget d i.toUSize (by rw [hd.2.1]; lia)) minv)
    revert hqv hqB a₁ a₂ a₃
    generalize R.mul (R.uget d i.toUSize _) minv = q
    intro a₁ a₂ a₃ hqv hqB
    have hz : (valAt d i n + vA m * LA.val q) % 2 ^ LA.w = 0 := by
      rw [hqv]
      exact step_dvd _ _ _ _ _ _ hinv (valAt_mod_B d i n hn)
        (by rw [← hmv]; exact valAt_mod_B m 0 n hn)
    have hrow := row_step d _ _ n i hn (by lia) (by rw [a₁, hd.2.1]; lia) hd.2.1 a₂ _ a₃ hz
    apply ih (i + 1) _ (by lia) (by rw [R.size_uset, a₁, hs])
    refine ⟨Q + 2 ^ (LA.w * i) * LA.val q, ?_, ?_⟩
    · have : 2 ^ (LA.w * i) * LA.val q + 2 ^ (LA.w * i) ≤ 2 ^ (LA.w * i) * 2 ^ LA.w := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hqB
      rw [Nat.mul_succ, Nat.pow_add]; lia
    · rw [hrow, hV]; grind

/-- `redcF` is `redcW`'s Montgomery reduction, fused: same specification. -/
public theorem redcF_spec (m : A) (n : Nat) (minv : L) (hmn : LA.size m = n)
    (hinv : redcOK A (LA.get m 0) minv = true) (t : A) (ht : vA t < vA m * 2 ^ (LA.w * n)) :
    (∃ q, vA (redcF m n minv t) * 2 ^ (LA.w * n) = vA t + q * vA m) ∧
      vA (redcF m n minv t) < 2 * vA m := by
  unfold redcF
  split
  · rename_i hm
    have hinv' : (LA.val (LA.get m 0) * LA.val minv + 1) % 2 ^ LA.w = 0 := by
      simp only [redcOK, beq_iff_eq, R.val_add, R.val_mul, R.val_one] at hinv
      rwa [Nat.mod_add_mod] at hinv
    have hmv : valAt m 0 n = vA m := by rw [vA, hmn]
    have hMB : vA m < 2 ^ (LA.w * n) := by rw [← hmv]; exact valAt_lt m 0 n
    have hBB : 2 ^ (LA.w * (2 * n)) = 2 ^ (LA.w * n) * 2 ^ (LA.w * n) := by
      rw [← Nat.pow_add]; congr 1; lia
    have hB1 : 2 * 2 ^ (LA.w * n) ≤ 2 ^ (LA.w * (n + 1)) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.1 LA.w_pos))
    have hMP : vA m * 2 ^ (LA.w * n) ≤ 2 ^ (LA.w * n) * 2 ^ (LA.w * n) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hMB)
    have hz : ∀ k, valAt (R.zeros k) 0 k = 0 := fun k =>
      valAt_eq_zero _ fun i _ _ => R.val_get_zeros _ _
    obtain ⟨w₁, w₂⟩ := addIntoK_spec (R.zeros (2 * n)) 0 (2 * n) t 0 (LA.size t)
      (by rw [R.size_zeros]; lia) (by rw [hz, Nat.zero_add, ← vA, hBB]; lia)
    rw [hz, Nat.zero_add, ← vA] at w₂
    dsimp only
    generalize addIntoK (R.zeros (2 * n)) 0 (2 * n) t 0 (LA.size t) = d₀ at w₁ w₂
    have hs₀ : LA.size d₀ = 2 * n := by rw [w₁.1, R.size_zeros]
    obtain ⟨l₁, Q, hQ, hV⟩ := redcRows_spec m n minv hm.1 hmn hm.2 hinv' (vA t) ht n 0 d₀
      (by lia) hs₀ ⟨0, by rw [Nat.mul_zero, Nat.pow_zero]; exact Nat.one_pos, by
        rw [Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.sub_zero, w₂, valAt_zero, Nat.mul_zero,
          Nat.zero_mul]⟩
    generalize redcRows m n minv hm.1 d₀ 0 n = d at l₁ hV
    generalize hX : valAt d n n = X at hV
    generalize hY : valAt d 0 n = Y at hV
    have hXY : X + Y < 2 * vA m := by
      have : Q * vA m ≤ vA m * 2 ^ (LA.w * n) := by
        rw [Nat.mul_comm Q]; exact Nat.mul_le_mul_left _ (Nat.le_of_lt hQ)
      have : 2 ^ (LA.w * n) * (X + Y) < 2 ^ (LA.w * n) * (2 * vA m) := by
        rw [hV]; grind
      exact Nat.lt_of_mul_lt_mul_left this
    have hX1 : X < 2 ^ (LA.w * (n + 1)) := by
      have := valAt_lt d n n; rw [hX] at this; lia
    obtain ⟨u₁, u₂⟩ := addIntoK_spec (R.zeros (n + 1)) 0 (n + 1) d n n
      (by rw [R.size_zeros]; lia) (by rw [hz, hX, Nat.zero_add]; exact hX1)
    rw [hz, hX, Nat.zero_add] at u₂
    generalize addIntoK (R.zeros (n + 1)) 0 (n + 1) d n n = z at u₁ u₂
    obtain ⟨v₁, v₂⟩ := addIntoK_spec z 0 (n + 1) d 0 n
      (by rw [u₁.1, R.size_zeros]; lia) (by rw [u₂, hY]; lia)
    rw [u₂, hY] at v₂
    have hv : vA (addIntoK z 0 (n + 1) d 0 n) = X + Y := by
      rw [vA, v₁.1, u₁.1, R.size_zeros, v₂]
    rw [hv]
    exact ⟨⟨Q, by rw [Nat.mul_comm, hV]⟩, hXY⟩
  · exact redcW_spec m n minv hmn hinv t ht

variable [TB : Toom.ToomBase A L] [N : NttOps A L]

/--
Montgomery's reduction modulo `m` for `opsA`, by `redcW` with `R = 2^(w n)` for the `n` limbs of
`m`, when `m` is odd (`redcOK` of `negInvL`); none otherwise.
-/
@[specialize] public def redcA (k : Nat) (O : ArrayOps A) (cfg : Dispatch.MulConfig) (div : A → A → A × A)
    (hdiv : ∀ x y, vA y ≠ 0 → vA (div x y).1 = vA x / vA y ∧ vA (div x y).2 = vA x % vA y)
    (m : A) : Option ((opsA k O cfg div hdiv).Redc m) :=
  let minv := negInvL A (LA.get m 0)
  if h : redcOK A (LA.get m 0) minv = true then
    some {
      redc := redcF m (LA.size m) minv
      n := LA.size m
      lt := by
        show vA m < (2 ^ LA.w) ^ LA.size m
        rw [← Nat.pow_mul]; exact valAt_lt ..
      spec := fun t ht => by
        have e : (opsA k O cfg div hdiv).B ^ LA.size m = 2 ^ (LA.w * LA.size m) := by
          show (2 ^ LA.w) ^ LA.size m = _
          rw [Nat.pow_mul]
        rw [e] at ht ⊢
        exact redcF_spec m _ minv rfl h t ht }
  else none

end MPN.WordArray
