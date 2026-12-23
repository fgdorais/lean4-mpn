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

`montA` is Montgomery's multiplication (`NatOps.MontMul`) built on it. Below `lim` limbs it keeps
residues in `n + 1` limbs and works in place: a product into `2 n` zeros (the basecase of
`ToomBase`), the rows of `redcF`, and the sum of the halves written over the first operand
(`montFinW`), so that a step allocates only the product. Moduli of two to four limbs have their
own product in words, with no allocation at all: `mont2` (product, then reduction) and `mont3`,
`mont4` (rows that add `xᵢ y` and `q m` and drop a limb, `cios3`, `cios4`). Operands of other sizes go through `redcF` and the
generic product.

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

/-! ## Two rows at a time -/

variable (A) in
/-- One limb of the two-row pass: `z + y (q₀ + β q₁) + c₀ + β c₁`, the carry as two limbs. -/
@[inline, expose] public def addMul2Step (m : A) (ms n : USize) (hm : LoopBound m ms n)
    (q₀ q₁ : L) (j : USize) (h : j < n) (z c₀ c₁ : L) : L × L × L :=
  let y := R.uget m (ms + j) (hm.uset_bound h)
  let p := R.mulAdd2 y q₀ z c₀
  let r := R.mulAdd2 y q₁ p.2 c₁
  (p.1, r.1, r.2)

omit F in
/-- The two-row pass: `D + v (q₀ + β q₁) + c`, with the carry out as two limbs. -/
theorem addMul2Fold_spec (arr : A) (rs : USize) (v : A) (vs n : USize)
    (hv : LoopBound v vs n) (hr : LoopBound arr rs n) (q₀ q₁ : L) (c : L × L) :
    LA.size (foldUInPlace n (fun j h z c => addMul2Step A v vs n hv q₀ q₁ j h z c.1 c.2) arr rs
        hr 0 c).1 = LA.size arr ∧
      (∀ i, (i < rs.toNat ∨ rs.toNat + n.toNat ≤ i) →
        LA.get (foldUInPlace n (fun j h z c => addMul2Step A v vs n hv q₀ q₁ j h z c.1 c.2) arr
          rs hr 0 c).1 i = LA.get arr i) ∧
      LimbArray.valAt (foldUInPlace n (fun j h z c => addMul2Step A v vs n hv q₀ q₁ j h z c.1 c.2)
          arr rs hr 0 c).1 rs.toNat n.toNat + 2 ^ (LA.w * n.toNat) *
          (LA.val (foldUInPlace n (fun j h z c => addMul2Step A v vs n hv q₀ q₁ j h z c.1 c.2) arr
            rs hr 0 c).2.1 + 2 ^ LA.w * LA.val (foldUInPlace n
              (fun j h z c => addMul2Step A v vs n hv q₀ q₁ j h z c.1 c.2) arr rs hr 0 c).2.2) =
        LimbArray.valAt arr rs.toNat n.toNat +
          LimbArray.valAt v vs.toNat n.toNat * (LA.val q₀ + 2 ^ LA.w * LA.val q₁) +
          (LA.val c.1 + 2 ^ LA.w * LA.val c.2) := by
  obtain ⟨i₁, -, i₂, i₃⟩ := foldUInPlace_spec1 n
    (fun j h z c => addMul2Step A v vs n hv q₀ q₁ j h z c.1 c.2) v vs
    (fun c => LA.val c.1 + 2 ^ LA.w * LA.val c.2) (fun _ => 0) 1 0 0 1
    (LA.val q₀ + 2 ^ LA.w * LA.val q₁)
    (fun _ => True) (fun _ _ _ _ _ => trivial)
    (fun j h z c _ => by
      have e₁ := R.val_mulAdd2 (R.uget v (vs + j) (hv.uset_bound h)) q₀ z c.1
      have e₂ := R.val_mulAdd2 (R.uget v (vs + j) (hv.uset_bound h)) q₁
        (R.mulAdd2 (R.uget v (vs + j) (hv.uset_bound h)) q₀ z c.1).2 c.2
      rw [congrArg LA.val (show R.uget v (vs + j) (hv.uset_bound h) =
        LA.get v (vs.toNat + j.toNat) by rw [R.uget_eq, hv.toNat_add h])] at e₁ e₂
      simp only [addMul2Step]
      generalize LA.val (LA.get v (vs.toNat + j.toNat)) = y at *
      generalize 2 ^ LA.w = B at *
      generalize LA.val (R.mulAdd2 _ q₀ z c.1).1 = a at *
      generalize LA.val (R.mulAdd2 _ q₀ z c.1).2 = b at *
      generalize LA.val (R.mulAdd2 _ q₁ _ c.2).1 = c₁ at *
      generalize LA.val (R.mulAdd2 _ q₁ _ c.2).2 = c₂ at *
      rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.one_mul, Nat.one_mul]
      have : a + B * (c₁ + B * c₂) = a + B * b + B * (y * LA.val q₁ + LA.val c.2) := by
        rw [e₂]; grind
      rw [this, e₁]; grind) arr rs hr 0 c trivial
  simp only [USize.toNat_zero, Nat.add_zero, Nat.sub_zero, Nat.one_mul, Nat.zero_mul,
    Nat.mul_zero, Nat.add_zero] at i₂ i₃
  exact ⟨i₁, i₂, by grind⟩

private theorem toNat_toUSize'' {n : Nat} (h : n < 4294967295) : n.toUSize.toNat = n := by
  rw [Nat.toUSize_eq, USize.toNat_ofNat_of_lt' (by have := USize.size_eq; omega)]

/-- Two rows clear two limbs: `W + M (q₀ + β q₁)` is a multiple of `β²`. -/
private theorem two_rows_dvd (B d0 d1 W2 m0 m1 M2 q0 q1 t2 s1 s2 k : Nat)
    (ht : B * t2 = q0 * m0 + d0) (hs : s1 + B * s2 = q0 * m1 + d1 + t2)
    (hk : s1 + q1 * m0 = B * k) :
    d0 + B * d1 + B * B * W2 + (m0 + B * m1 + B * B * M2) * (q0 + B * q1) =
      B * B * (k + s2 + W2 + q0 * M2 + q1 * m1 + B * q1 * M2) := by
  have i₁ : d0 + B * d1 + B * B * W2 + (m0 + B * m1 + B * B * M2) * (q0 + B * q1) =
      (q0 * m0 + d0) + B * (q0 * m1 + d1) + B * (q1 * m0) +
        B * B * (W2 + q0 * M2 + q1 * m1 + B * q1 * M2) := by grind
  rw [i₁, ← ht]
  have i₂ : B * t2 + B * (q0 * m1 + d1) + B * (q1 * m0) +
      B * B * (W2 + q0 * M2 + q1 * m1 + B * q1 * M2) =
      B * (q0 * m1 + d1 + t2) + B * (q1 * m0) + B * B * (W2 + q0 * M2 + q1 * m1 + B * q1 * M2) := by
    grind
  rw [i₂, ← hs]
  have i₃ : B * (s1 + B * s2) + B * (q1 * m0) + B * B * (W2 + q0 * M2 + q1 * m1 + B * q1 * M2) =
      B * (s1 + q1 * m0) + B * B * (s2 + W2 + q0 * M2 + q1 * m1 + B * q1 * M2) := by grind
  rw [i₃, hk]
  grind

omit F in
/-- Two rows of `redcRows2`, on values: the carry `c₀ + β c₁` parked in the cleared limbs. -/
private theorem row2_step (d arr : A) (c₀ c₁ : L) (n i : Nat) (hn : 2 ≤ n) (hin : i + n ≤ 2 * n)
    (h₀ : i.toUSize.toNat < LA.size arr)
    (h₁ : (i + 1).toUSize.toNat < LA.size (R.uset arr i.toUSize c₀ h₀))
    (hiU : i.toUSize.toNat = i) (hiU₁ : (i + 1).toUSize.toNat = i + 1)
    (a₂ : ∀ j, (j < i ∨ i + n ≤ j) → LA.get arr j = LA.get d j) (S : Nat)
    (a₃ : valAt arr i n + 2 ^ (LA.w * n) * (LA.val c₀ + 2 ^ LA.w * LA.val c₁) = valAt d i n + S)
    (hz : (valAt d i n + S) % (2 ^ LA.w * 2 ^ LA.w) = 0) :
    2 ^ (LA.w * (i + 2)) *
        valAt (R.uset (R.uset arr i.toUSize c₀ h₀) (i + 1).toUSize c₁ h₁) (i + 2)
          (2 * n - (i + 2)) +
      2 ^ (LA.w * n) * valAt (R.uset (R.uset arr i.toUSize c₀ h₀) (i + 1).toUSize c₁ h₁) 0 (i + 2) =
      2 ^ (LA.w * i) * valAt d i (2 * n - i) + 2 ^ (LA.w * n) * valAt d 0 i +
        2 ^ (LA.w * i) * S := by
  have hBB : 2 ^ (LA.w * 2) = 2 ^ LA.w * 2 ^ LA.w := by rw [Nat.pow_mul, Nat.pow_two]
  have e₁ : valAt (R.uset (R.uset arr i.toUSize c₀ h₀) (i + 1).toUSize c₁ h₁) (i + 2)
      (2 * n - (i + 2)) = valAt arr (i + 2) (n - 2) + 2 ^ (LA.w * (n - 2)) * valAt d (i + n) (n - i) := by
    rw [valAt_uset_of _ _ _ _ _ _ (by lia), valAt_uset_of _ _ _ _ _ _ (by lia),
      show 2 * n - (i + 2) = (n - 2) + (n - i) by lia, valAt_add, show i + 2 + (n - 2) = i + n by lia]
    congr 2
    exact valAt_congr _ fun j h₁ _ => a₂ j (by lia)
  have e₂ : valAt (R.uset (R.uset arr i.toUSize c₀ h₀) (i + 1).toUSize c₁ h₁) 0 (i + 2) =
      valAt d 0 i + 2 ^ (LA.w * i) * (LA.val c₀ + 2 ^ LA.w * LA.val c₁) := by
    rw [valAt_add, valAt_uset_of _ _ _ _ _ _ (by lia), valAt_uset_of _ _ _ _ _ _ (by lia),
      valAt_succ, valAt_one, R.get_uset, R.get_uset, R.get_uset, Nat.zero_add]
    simp only [hiU, hiU₁, show ¬ i + 1 = i by lia, ↓reduceIte]
    congr 1
    exact valAt_congr _ fun j _ h₂ => a₂ j (by lia)
  have e₃ : valAt arr i n = 2 ^ LA.w * 2 ^ LA.w * valAt arr (i + 2) (n - 2) := by
    have h₁ : valAt arr i n = valAt arr i 2 + 2 ^ LA.w * 2 ^ LA.w * valAt arr (i + 2) (n - 2) := by
      rw [show n = 2 + (n - 2) by lia, valAt_add, hBB, Nat.add_sub_cancel_left]
    have h₂ : valAt arr i n % (2 ^ LA.w * 2 ^ LA.w) = 0 := by
      have : 2 ^ LA.w * 2 ^ LA.w ∣ 2 ^ (LA.w * n) := by
        rw [← hBB]; exact Nat.pow_dvd_pow _ (Nat.mul_le_mul_left _ hn)
      obtain ⟨r, hr⟩ := this
      rw [← hz, ← a₃, hr, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    have h₃ : valAt arr i 2 = 0 := by
      have := valAt_lt arr i 2
      rw [hBB] at this
      rw [h₁, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this] at h₂; exact h₂
    rw [h₁, h₃, Nat.zero_add]
  have e₄ : valAt d i (2 * n - i) = valAt d i n + 2 ^ (LA.w * n) * valAt d (i + n) (n - i) := by
    rw [show 2 * n - i = n + (n - i) by lia, valAt_add]
  have p₁ : 2 ^ (LA.w * (i + 2)) = 2 ^ (LA.w * i) * (2 ^ LA.w * 2 ^ LA.w) := by
    rw [Nat.mul_add, Nat.pow_add, hBB]
  have p₂ : 2 ^ (LA.w * n) = 2 ^ LA.w * 2 ^ LA.w * 2 ^ (LA.w * (n - 2)) := by
    rw [← hBB, ← Nat.pow_add]; congr 1
    rw [← Nat.mul_add]; congr 1; lia
  rw [e₁, e₂, e₄, p₁]
  rw [e₃] at a₃
  generalize valAt arr (i + 2) (n - 2) = X at *
  generalize valAt d (i + n) (n - i) = Y at *
  generalize valAt d 0 i = Z at *
  generalize valAt d i n = W at *
  generalize LA.val c₀ + 2 ^ LA.w * LA.val c₁ = C at *
  generalize 2 ^ (LA.w * n) = Bn at *
  generalize 2 ^ (LA.w * (n - 2)) = Bn2 at *
  generalize 2 ^ (LA.w * i) = P at *
  generalize 2 ^ LA.w * 2 ^ LA.w = BB at *
  subst p₂
  have : P * BB * (X + Bn2 * Y) + BB * Bn2 * (Z + P * C) =
      P * (BB * X + BB * Bn2 * C) + P * (BB * Bn2) * Y + BB * Bn2 * Z := by grind
  rw [this, a₃]; grind

/-- The rows of `redcF` two at a time from row `i`, `k` rows left. -/
@[specialize] public def redcRows2 (m : A) (n : Nat) (minv : L) (hm : winOK m 0 n = true) :
    A → Nat → Nat → A
  | d, _, 0 => d
  | d, i, 1 => redcRows m n minv hm d i 1
  | d, i, k + 2 =>
    if h : winOK d i n = true ∧ 2 ≤ n ∧ i + 1 < LA.size d then
      have hd := winOK_spec h.1
      have hs := winOK_spec hm
      have hi : i.toUSize.toNat < LA.size d := by
        rw [hd.2.1]; have := hd.1; have := h.2; lia
      have hi1 : (i + 1).toUSize.toNat < LA.size d := by
        have := hd.2.2.2.2; rw [hd.2.1, hd.2.2.1] at this
        rw [Nat.toUSize_eq, USize.toNat_ofNat_of_lt' (by lia)]; exact h.2.2
      let d₀ := R.uget d i.toUSize hi
      let d₁ := R.uget d (i + 1).toUSize hi1
      let m₀ := LA.get m 0
      let m₁ := LA.get m 1
      let q₀ := R.mul d₀ minv
      let t := R.mulAdd2 q₀ m₀ d₀ R.zero
      let q₁ := R.mul (R.mulAdd2 q₀ m₁ d₁ t.2).1 minv
      F.foldThen2 n.toUSize (addMul2Step A m (0 : Nat).toUSize n.toUSize hs.2.2.2 q₀ q₁) d
        i.toUSize hd.2.2.2 0 R.zero R.zero
        fun arr ha c₀ c₁ => redcRows2 m n minv hm
          (R.uset (R.uset arr i.toUSize c₀ (by rw [ha]; exact hi)) (i + 1).toUSize c₁
            (by rw [R.size_uset, ha]; exact hi1)) (i + 2) k
    else redcRows m n minv hm d i (k + 2)

theorem redcRows2_spec (m : A) (n : Nat) (minv : L) (hm : winOK m 0 n = true)
    (hmn : LA.size m = n) (hn2 : 2 * n < 4294967295)
    (hinv : (LA.val (LA.get m 0) * LA.val minv + 1) % 2 ^ LA.w = 0) (T : Nat)
    (hT : T < vA m * 2 ^ (LA.w * n)) :
    ∀ k i (d : A), i + k = n → LA.size d = 2 * n →
      (∃ Q, Q < 2 ^ (LA.w * i) ∧
        2 ^ (LA.w * i) * valAt d i (2 * n - i) + 2 ^ (LA.w * n) * valAt d 0 i = T + Q * vA m) →
      LA.size (redcRows2 m n minv hm d i k) = 2 * n ∧
        ∃ Q, Q < 2 ^ (LA.w * n) ∧
          2 ^ (LA.w * n) * (valAt (redcRows2 m n minv hm d i k) n n +
            valAt (redcRows2 m n minv hm d i k) 0 n) = T + Q * vA m := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro i d hi hs hQ
  have base : ∀ k, (∀ j (h : k = j + 2), False) →
      redcRows2 m n minv hm d i k = redcRows m n minv hm d i k := by
    intro k hk
    match k, hk with
    | 0, _ => rw [redcRows2, redcRows]
    | 1, _ => rw [redcRows2]
    | j + 2, hk => exact (hk j rfl).elim
  rcases k with _ | _ | k
  · rw [base 0 (by intro j h; lia)]
    exact redcRows_spec m n minv hm hmn hn2 hinv T hT 0 i d hi hs hQ
  · rw [base 1 (by intro j h; lia)]
    exact redcRows_spec m n minv hm hmn hn2 hinv T hT 1 i d hi hs hQ
  obtain ⟨Q, hQlt, hV⟩ := hQ
  have hn : 2 ≤ n := by lia
  have hw : winOK d i n = true := by
    simp only [winOK, Bool.and_eq_true, decide_eq_true_eq]
    lia
  have hd := winOK_spec hw
  have hsm := winOK_spec hm
  have hiU₁ : (i + 1).toUSize.toNat = i + 1 := toNat_toUSize'' (by lia)
  rw [redcRows2, dite_eq_left ⟨hw, hn, by lia⟩, F.foldThen2_eq, foldUInPlaceThen]
  rw [R.uget_eq, R.uget_eq, hd.2.1, hiU₁]
  have hmv : valAt m 0 n = vA m := by rw [vA, hmn]
  generalize hq₀ : R.mul (LA.get d i) minv = q₀
  generalize ht : R.mulAdd2 q₀ (LA.get m 0) (LA.get d i) R.zero = t
  generalize hs₁ : R.mulAdd2 q₀ (LA.get m 1) (LA.get d (i + 1)) t.2 = s
  generalize hq₁ : R.mul s.1 minv = q₁
  have vq₀ := congrArg LA.val hq₀
  have vt := R.val_mulAdd2 q₀ (LA.get m 0) (LA.get d i) R.zero
  have vs := R.val_mulAdd2 q₀ (LA.get m 1) (LA.get d (i + 1)) t.2
  have vq₁ := congrArg LA.val hq₁
  rw [ht] at vt
  rw [hs₁] at vs
  rw [R.val_mul] at vq₀ vq₁
  rw [R.val_zero, Nat.add_zero] at vt
  obtain ⟨a₁, a₂, a₃⟩ := addMul2Fold_spec d i.toUSize m (0 : Nat).toUSize n.toUSize hsm.2.2.2
    hd.2.2.2 q₀ q₁ (R.zero, R.zero)
  simp only [hd.2.1, hd.2.2.1, hsm.2.1, R.val_zero, Nat.mul_zero, Nat.add_zero, hmv] at a₂ a₃
  -- the two cleared limbs
  have hB := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.1 LA.w_pos)
  generalize hBdef : 2 ^ LA.w = B at *
  have hz : (valAt d i n + vA m * (LA.val q₀ + B * LA.val q₁)) % (B * B) = 0 := by
    have w₁ : valAt d i n = LA.val (LA.get d i) + B * (LA.val (LA.get d (i + 1)) +
        B * valAt d (i + 2) (n - 2)) := by
      rw [show n = n - 2 + 1 + 1 by lia, valAt_succ, valAt_succ, hBdef]
      simp only [show n - 2 + 1 + 1 - 2 = n - 2 by lia]
    have w₂ : vA m = LA.val (LA.get m 0) + B * (LA.val (LA.get m 1) +
        B * valAt m 2 (n - 2)) := by
      rw [← hmv, show n = n - 2 + 1 + 1 by lia, valAt_succ, valAt_succ, hBdef]
      simp only [show n - 2 + 1 + 1 - 2 = n - 2 by lia]
    have t0 : LA.val t.1 = 0 := by
      have h1 := step_dvd B (LA.val (LA.get d i)) (LA.val (LA.get m 0)) (LA.val minv)
        (LA.val (LA.get m 0)) (LA.val (LA.get d i)) hinv (Nat.mod_eq_of_lt (by rw [← hBdef]; exact LA.val_lt _))
        (Nat.mod_eq_of_lt (by rw [← hBdef]; exact LA.val_lt _))
      rw [vq₀] at h1
      have h2 : LA.val t.1 % B = LA.val t.1 := Nat.mod_eq_of_lt (by rw [← hBdef]; exact LA.val_lt _)
      have h3 : LA.val t.1 % B = (LA.val q₀ * LA.val (LA.get m 0) + LA.val (LA.get d i)) % B := by
        rw [← vt, Nat.add_mul_mod_self_left]
      rw [← h2, h3, ← h1]; congr 1; grind
    rw [t0, Nat.zero_add] at vt
    have hk := step_dvd B (LA.val s.1) (LA.val (LA.get m 0)) (LA.val minv)
        (LA.val (LA.get m 0)) (LA.val s.1) hinv (Nat.mod_eq_of_lt (by rw [← hBdef]; exact LA.val_lt _))
        (Nat.mod_eq_of_lt (by rw [← hBdef]; exact LA.val_lt _))
    rw [vq₁] at hk
    obtain ⟨k', hk'⟩ := Nat.dvd_of_mod_eq_zero hk
    rw [w₁, w₂]
    have := two_rows_dvd B (LA.val (LA.get d i)) (LA.val (LA.get d (i + 1)))
      (valAt d (i + 2) (n - 2)) (LA.val (LA.get m 0)) (LA.val (LA.get m 1)) (valAt m 2 (n - 2))
      (LA.val q₀) (LA.val q₁) (LA.val t.2) (LA.val s.1) (LA.val s.2) k' vt vs
      (by rw [← hk']; grind)
    have e : LA.val (LA.get d i) + B * (LA.val (LA.get d (i + 1)) + B * valAt d (i + 2) (n - 2)) +
        (LA.val (LA.get m 0) + B * (LA.val (LA.get m 1) + B * valAt m 2 (n - 2))) *
          (LA.val q₀ + B * LA.val q₁) =
        LA.val (LA.get d i) + B * LA.val (LA.get d (i + 1)) + B * B * valAt d (i + 2) (n - 2) +
          (LA.val (LA.get m 0) + B * LA.val (LA.get m 1) + B * B * valAt m 2 (n - 2)) *
            (LA.val q₀ + B * LA.val q₁) := by grind
    rw [e, this, Nat.mul_mod_right]
  subst hBdef
  have hrow := row2_step d _ _ _ n i hn (by lia) (by rw [a₁, hd.2.1]; lia)
    (by rw [R.size_uset, a₁, hiU₁]; lia) hd.2.1 hiU₁ a₂ _ a₃ hz
  apply ih k (by lia) (i + 2) _ (by lia) (by rw [R.size_uset, R.size_uset, a₁, hs])
  refine ⟨Q + 2 ^ (LA.w * i) * (LA.val q₀ + 2 ^ LA.w * LA.val q₁), ?_, ?_⟩
  · have h₀ := LA.val_lt q₀
    have h₁ := LA.val_lt q₁
    have c₁ : LA.val q₀ + 2 ^ LA.w * LA.val q₁ + 1 ≤ 2 ^ LA.w * 2 ^ LA.w := by
      have : 2 ^ LA.w * LA.val q₁ + 2 ^ LA.w ≤ 2 ^ LA.w * 2 ^ LA.w := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h₁
      lia
    have c₂ : 2 ^ (LA.w * i) * (LA.val q₀ + 2 ^ LA.w * LA.val q₁) + 2 ^ (LA.w * i) ≤
        2 ^ (LA.w * i) * (2 ^ LA.w * 2 ^ LA.w) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ c₁
    have c₃ : 2 ^ (LA.w * (i + 2)) = 2 ^ (LA.w * i) * (2 ^ LA.w * 2 ^ LA.w) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.pow_mul 2 _ 2, Nat.pow_two]
    rw [c₃]; lia
  · rw [hrow, hV]; grind

/-! ## Two limbs, in words -/

/-- `(x y + q m) / 2^(2w)` for two-limb `x`, `y` and odd `m`: the rows of `redcF` in words. -/
@[inline, expose] public def mont2 (m0 m1 minv x0 x1 y0 y1 : L) : L × L × L :=
  let p₀ := R.mulAdd2 x0 y0 R.zero R.zero
  let p₁ := R.mulAdd2 x1 y0 p₀.2 R.zero
  let p₂ := R.mulAdd2 x0 y1 p₁.1 R.zero
  let p₃ := R.mulAdd2 x1 y1 p₁.2 p₂.2
  let q₀ := R.mul p₀.1 minv
  let s₀ := R.mulAdd2 q₀ m0 p₀.1 R.zero
  let s₁ := R.mulAdd2 q₀ m1 p₂.1 s₀.2
  let q₁ := R.mul s₁.1 minv
  let u₀ := R.mulAdd2 q₁ m0 s₁.1 R.zero
  let u₁ := R.mulAdd2 q₁ m1 p₃.1 u₀.2
  let r₀ := R.mulAdd2 R.zero R.zero u₁.1 s₁.2
  let r₁ := R.mulAdd2 u₁.2 R.one p₃.2 r₀.2
  (r₀.1, r₁.1, r₁.2)

omit F in
/-- A row clears its limb: `(a + q m₀) mod 2ʷ = 0` for `q = a minv mod 2ʷ`. -/
private theorem row_zero (a m0 minv z k : L)
    (hinv : (LA.val m0 * LA.val minv + 1) % 2 ^ LA.w = 0)
    (h : LA.val z + 2 ^ LA.w * LA.val k = LA.val (R.mul a minv) * LA.val m0 + LA.val a) :
    LA.val z = 0 := by
  have hz := LA.val_lt z
  have e : (LA.val a + LA.val m0 * (LA.val a * LA.val minv % 2 ^ LA.w)) % 2 ^ LA.w = 0 :=
    step_dvd _ _ _ _ _ _ hinv (Nat.mod_eq_of_lt (LA.val_lt _)) (Nat.mod_eq_of_lt (LA.val_lt _))
  rw [R.val_mul] at h
  have : LA.val z = (LA.val a + LA.val m0 * (LA.val a * LA.val minv % 2 ^ LA.w)) % 2 ^ LA.w := by
    rw [show LA.val a + LA.val m0 * (LA.val a * LA.val minv % 2 ^ LA.w) =
      LA.val z + 2 ^ LA.w * LA.val k by rw [h]; grind, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hz]
  rw [this, e]

private theorem prod2 (B X0 X1 Y0 Y1 a0 c0 a1 a2 b1 d b2 a3 : Nat)
    (e0 : a0 + B * c0 = X0 * Y0) (e1 : a1 + B * a2 = X1 * Y0 + c0)
    (e2 : b1 + B * d = X0 * Y1 + a1) (e3 : b2 + B * a3 = X1 * Y1 + a2 + d) :
    (X0 + B * X1) * (Y0 + B * Y1) = a0 + B * b1 + B * B * b2 + B * B * B * a3 := by
  grind

private theorem fin2 (B T a0 b1 b2 a3 Q0 Q1 M0 M1 k0 w1 c1 k1 w2 c2 r0 k2 r1 r2 : Nat)
    (hT : T = a0 + B * b1 + B * B * b2 + B * B * B * a3)
    (f0 : B * k0 = Q0 * M0 + a0) (f1 : w1 + B * c1 = Q0 * M1 + b1 + k0)
    (g0 : B * k1 = Q1 * M0 + w1) (g1 : w2 + B * c2 = Q1 * M1 + b2 + k1)
    (h0 : r0 + B * k2 = w2 + c1) (h1 : r1 + B * r2 = c2 + a3 + k2) :
    B * B * (r0 + B * r1 + B * B * r2) = T + (Q0 + B * Q1) * (M0 + B * M1) := by
  subst hT
  have i₁ : a0 + B * b1 + B * B * b2 + B * B * B * a3 + (Q0 + B * Q1) * (M0 + B * M1) =
      (Q0 * M0 + a0) + B * (Q0 * M1 + b1) + B * (Q1 * M0) + B * B * (Q1 * M1 + b2) +
        B * B * B * a3 := by grind
  rw [i₁, ← f0]
  have i₂ : B * k0 + B * (Q0 * M1 + b1) + B * (Q1 * M0) + B * B * (Q1 * M1 + b2) + B * B * B * a3
      = B * (Q0 * M1 + b1 + k0) + B * (Q1 * M0) + B * B * (Q1 * M1 + b2) + B * B * B * a3 := by
    grind
  rw [i₂, ← f1]
  have i₃ : B * (w1 + B * c1) + B * (Q1 * M0) + B * B * (Q1 * M1 + b2) + B * B * B * a3 =
      B * (Q1 * M0 + w1) + B * B * (Q1 * M1 + b2 + c1) + B * B * B * a3 := by grind
  rw [i₃, ← g0]
  have i₄ : B * (B * k1) + B * B * (Q1 * M1 + b2 + c1) + B * B * B * a3 =
      B * B * (Q1 * M1 + b2 + k1) + B * B * c1 + B * B * B * a3 := by grind
  rw [i₄, ← g1]
  have i₅ : B * B * (w2 + B * c2) + B * B * c1 + B * B * B * a3 =
      B * B * (w2 + c1) + B * B * B * (c2 + a3) := by grind
  rw [i₅, ← h0]
  have i₆ : B * B * (r0 + B * k2) + B * B * B * (c2 + a3) =
      B * B * r0 + B * B * B * (c2 + a3 + k2) := by grind
  rw [i₆, ← h1]
  grind

omit F in
public theorem mont2_spec (m0 m1 minv x0 x1 y0 y1 : L)
    (hinv : (LA.val m0 * LA.val minv + 1) % 2 ^ LA.w = 0) :
    ∃ Q, Q < 2 ^ LA.w * 2 ^ LA.w ∧
      2 ^ LA.w * 2 ^ LA.w * (LA.val (mont2 (A := A) m0 m1 minv x0 x1 y0 y1).1 +
        2 ^ LA.w * LA.val (mont2 (A := A) m0 m1 minv x0 x1 y0 y1).2.1 +
        2 ^ LA.w * 2 ^ LA.w * LA.val (mont2 (A := A) m0 m1 minv x0 x1 y0 y1).2.2) =
      (LA.val x0 + 2 ^ LA.w * LA.val x1) * (LA.val y0 + 2 ^ LA.w * LA.val y1) +
        Q * (LA.val m0 + 2 ^ LA.w * LA.val m1) := by
  unfold mont2
  dsimp only
  have E := fun y x z c => R.val_mulAdd2 (A := A) y x z c
  have Z := R.val_zero (A := A)
  have O := R.val_one (A := A)
  generalize hp₀ : R.mulAdd2 x0 y0 R.zero R.zero = p₀
  have e₀ := E x0 y0 R.zero R.zero; rw [hp₀] at e₀
  generalize hp₁ : R.mulAdd2 x1 y0 p₀.2 R.zero = p₁
  have e₁ := E x1 y0 p₀.2 R.zero; rw [hp₁] at e₁
  generalize hp₂ : R.mulAdd2 x0 y1 p₁.1 R.zero = p₂
  have e₂ := E x0 y1 p₁.1 R.zero; rw [hp₂] at e₂
  generalize hp₃ : R.mulAdd2 x1 y1 p₁.2 p₂.2 = p₃
  have e₃ := E x1 y1 p₁.2 p₂.2; rw [hp₃] at e₃
  generalize hq₀ : R.mul p₀.1 minv = q₀
  generalize hs₀ : R.mulAdd2 q₀ m0 p₀.1 R.zero = s₀
  have f₀ := E q₀ m0 p₀.1 R.zero; rw [hs₀] at f₀
  have z₀ := row_zero p₀.1 m0 minv s₀.1 s₀.2 hinv (by rw [hq₀, f₀, Z, Nat.add_zero])
  generalize hs₁ : R.mulAdd2 q₀ m1 p₂.1 s₀.2 = s₁
  have f₁ := E q₀ m1 p₂.1 s₀.2; rw [hs₁] at f₁
  generalize hq₁ : R.mul s₁.1 minv = q₁
  generalize hu₀ : R.mulAdd2 q₁ m0 s₁.1 R.zero = u₀
  have g₀ := E q₁ m0 s₁.1 R.zero; rw [hu₀] at g₀
  have z₁ := row_zero s₁.1 m0 minv u₀.1 u₀.2 hinv (by rw [hq₁, g₀, Z, Nat.add_zero])
  generalize hu₁ : R.mulAdd2 q₁ m1 p₃.1 u₀.2 = u₁
  have g₁ := E q₁ m1 p₃.1 u₀.2; rw [hu₁] at g₁
  generalize hr₀ : R.mulAdd2 R.zero R.zero u₁.1 s₁.2 = r₀
  have h₀ := E R.zero R.zero u₁.1 s₁.2; rw [hr₀] at h₀
  generalize hr₁ : R.mulAdd2 u₁.2 R.one p₃.2 r₀.2 = r₁
  have h₁ := E u₁.2 R.one p₃.2 r₀.2; rw [hr₁] at h₁
  have hq₀B := LA.val_lt q₀
  have hq₁B := LA.val_lt q₁
  refine ⟨LA.val q₀ + 2 ^ LA.w * LA.val q₁, ?_, ?_⟩
  · have : 2 ^ LA.w * LA.val q₁ + 2 ^ LA.w ≤ 2 ^ LA.w * 2 ^ LA.w := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hq₁B
    lia
  · simp only [Z, O, z₀, z₁, Nat.zero_add, Nat.add_zero, Nat.mul_zero,
      Nat.mul_one] at e₀ e₁ e₂ e₃ f₀ f₁ g₀ g₁ h₀ h₁
    generalize 2 ^ LA.w = B at *
    generalize LA.val p₀.1 = a0 at *
    generalize LA.val p₀.2 = c0 at *
    generalize LA.val p₁.1 = a1 at *
    generalize LA.val p₁.2 = a2 at *
    generalize LA.val p₂.1 = b1 at *
    generalize LA.val p₂.2 = d at *
    generalize LA.val p₃.1 = b2 at *
    generalize LA.val p₃.2 = a3 at *
    generalize LA.val s₀.2 = k0 at *
    generalize LA.val s₁.1 = w1 at *
    generalize LA.val s₁.2 = c1 at *
    generalize LA.val u₀.2 = k1 at *
    generalize LA.val u₁.1 = w2 at *
    generalize LA.val u₁.2 = c2 at *
    generalize LA.val r₀.1 = r0 at *
    generalize LA.val r₀.2 = k2 at *
    generalize LA.val r₁.1 = r1 at *
    generalize LA.val r₁.2 = r2 at *
    generalize LA.val x0 = X0 at *
    generalize LA.val x1 = X1 at *
    generalize LA.val y0 = Y0 at *
    generalize LA.val y1 = Y1 at *
    generalize LA.val m0 = M0 at *
    generalize LA.val m1 = M1 at *
    generalize LA.val q₀ = Q0 at *
    generalize LA.val q₁ = Q1 at *
    exact fin2 B _ a0 b1 b2 a3 Q0 Q1 M0 M1 k0 w1 c1 k1 w2 c2 r0 k2 r1 r2
      (prod2 B X0 X1 Y0 Y1 a0 c0 a1 a2 b1 d b2 a3 e₀ e₁ e₂ e₃) f₀ f₁ g₀ g₁ h₀ h₁

/-- `z - m` when `m ≤ z`, otherwise `z`, on the `n + 1` limbs of `z`, in place. -/
@[inline] public def fixW (m : A) (n : Nat) (z : A) : A :=
  if ltWin z 0 (n + 1) m 0 n then z else subIntoK z 0 (n + 1) m 0 n

theorem fixW_spec (m : A) (n : Nat) (z : A) (hmn : LA.size m = n) (hz : LA.size z = n + 1)
    (h2 : valAt z 0 (n + 1) < 2 * vA m) :
    LA.size (fixW m n z) = n + 1 ∧ vA (fixW m n z) < vA m ∧
      vA (fixW m n z) % vA m = valAt z 0 (n + 1) % vA m := by
  have hmv : valAt m 0 n = vA m := by rw [vA, hmn]
  unfold fixW
  split
  · rename_i hlt
    rw [ltWin_iff, hmv] at hlt
    exact ⟨hz, by rw [vA, hz]; exact hlt, by rw [vA, hz]⟩
  · rename_i hlt
    rw [ltWin_iff, hmv] at hlt
    obtain ⟨w₁, w₂⟩ := subIntoK_spec z 0 (n + 1) m 0 n (by rw [hz]; lia) (by rw [hmv]; lia)
    rw [hmv] at w₂
    have e : vA (subIntoK z 0 (n + 1) m 0 n) = valAt z 0 (n + 1) - vA m := by
      rw [vA, w₁.1, hz, w₂]
    refine ⟨by rw [w₁.1, hz], by rw [e]; lia, ?_⟩
    rw [e]
    conv => rhs; rw [show valAt z 0 (n + 1) = valAt z 0 (n + 1) - vA m + vA m by lia]
    rw [Nat.add_mod_right]

/-- The three limbs of `r` over the three limbs of `x`. -/
@[inline] public def write3 (x : A) (r : L × L × L) (hx : LA.size x = 3) : A :=
  R.uset (R.uset (R.uset x 0 r.1 (by rw [hx]; decide)) 1 r.2.1
    (by rw [R.size_uset, hx]; simp)) 2 r.2.2 (by rw [R.size_uset, R.size_uset, hx]; simp)

omit F in
theorem write3_spec (x : A) (r : L × L × L) (hx : LA.size x = 3) :
    LA.size (write3 x r hx) = 3 ∧ valAt (write3 x r hx) 0 3 =
      LA.val r.1 + 2 ^ LA.w * LA.val r.2.1 + 2 ^ LA.w * 2 ^ LA.w * LA.val r.2.2 := by
  have hs : LA.size (write3 x r hx) = 3 := by
    rw [write3, R.size_uset, R.size_uset, R.size_uset, hx]
  refine ⟨hs, ?_⟩
  rw [valAt_succ, valAt_succ, valAt_one, write3]
  simp [R.get_uset]
  grind

/-- Whether the three limbs `r` are below the two limbs `m0`, `m1`. -/
@[inline, expose] public def lt3 (r : L × L × L) (m0 m1 : L) : Bool :=
  R.eqB r.2.2 R.zero && (R.ltB r.2.1 m1 || (R.eqB r.2.1 m1 && R.ltB r.1 m0))

omit F in
theorem lt3_iff (r : L × L × L) (m0 m1 : L) :
    lt3 (A := A) r m0 m1 = true ↔ LA.val r.1 + 2 ^ LA.w * LA.val r.2.1 +
      2 ^ LA.w * 2 ^ LA.w * LA.val r.2.2 < LA.val m0 + 2 ^ LA.w * LA.val m1 := by
  simp only [lt3, Bool.and_eq_true, Bool.or_eq_true, R.eqB_iff, R.ltB_iff, R.val_zero]
  have hr0 := LA.val_lt r.1
  have hr1 := LA.val_lt r.2.1
  have hm0 := LA.val_lt m0
  have hm1 := LA.val_lt m1
  generalize LA.val r.1 = r0 at *
  generalize LA.val r.2.1 = r1 at *
  generalize LA.val r.2.2 = r2 at *
  generalize LA.val m0 = m0' at *
  generalize LA.val m1 = m1' at *
  generalize 2 ^ LA.w = B at *
  have hM : m0' + B * m1' < B * B := by
    have : B * m1' + B ≤ B * B := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hm1
    lia
  constructor
  · rintro ⟨rfl, h | ⟨rfl, h⟩⟩
    · have : B * r1 + B ≤ B * m1' := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
      lia
    · lia
  · intro h
    have hr2 : r2 = 0 := by
      rcases Nat.eq_zero_or_pos r2 with h' | h'
      · exact h'
      · have : B * B ≤ B * B * r2 := Nat.le_mul_of_pos_right _ h'
        lia
    subst hr2
    refine ⟨rfl, ?_⟩
    rcases Nat.lt_trichotomy r1 m1' with h₁ | h₁ | h₁
    · exact .inl h₁
    · subst h₁; right; refine ⟨rfl, by lia⟩
    · have : B * m1' + B ≤ B * r1 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h₁
      lia

/-- Montgomery's product of the two-limb residues `x` and `y`, of three limbs, over `x`. -/
@[inline] public def montMul2 (m : A) (minv : L) (x y : A) (hx : LA.size x = 3) : A :=
  let r := mont2 (A := A) (LA.get m 0) (LA.get m 1) minv (LA.get x 0) (LA.get x 1)
    (LA.get y 0) (LA.get y 1)
  let z := write3 x r hx
  if lt3 (A := A) r (LA.get m 0) (LA.get m 1) then z else subIntoK z 0 3 m 0 2

omit R F in
private theorem val3 (x : A) (hx : LA.size x = 3) :
    vA x = LA.val (LA.get x 0) + 2 ^ LA.w * LA.val (LA.get x 1) +
      2 ^ LA.w * 2 ^ LA.w * LA.val (LA.get x 2) := by
  rw [vA, hx, valAt_succ, valAt_succ, valAt_one]; grind

omit R F in
private theorem val2 (x : A) (hx : LA.size x = 2) :
    vA x = LA.val (LA.get x 0) + 2 ^ LA.w * LA.val (LA.get x 1) := by
  rw [vA, hx, valAt_succ, valAt_one]

omit R F in
/-- A residue of three limbs below `m < 2^(2w)` has its top limb zero. -/
private theorem low3 (x : A) (hx : LA.size x = 3) (h : vA x < 2 ^ LA.w * 2 ^ LA.w) :
    vA x = LA.val (LA.get x 0) + 2 ^ LA.w * LA.val (LA.get x 1) := by
  have e := val3 x hx
  have : LA.val (LA.get x 2) = 0 := by
    rcases Nat.eq_zero_or_pos (LA.val (LA.get x 2)) with h' | h'
    · exact h'
    · have : 2 ^ LA.w * 2 ^ LA.w ≤ 2 ^ LA.w * 2 ^ LA.w * LA.val (LA.get x 2) :=
        Nat.le_mul_of_pos_right _ h'
      lia
  rw [e, this, Nat.mul_zero, Nat.add_zero]

theorem montMul2_spec (m : A) (minv : L) (x y : A) (hx : LA.size x = 3) (hy : LA.size y = 3)
    (hm : LA.size m = 2) (hinv : (LA.val (LA.get m 0) * LA.val minv + 1) % 2 ^ LA.w = 0)
    (hxm : vA x < vA m) (hym : vA y < vA m) :
    vA (montMul2 m minv x y hx) < vA m ∧
      vA (montMul2 m minv x y hx) * (2 ^ LA.w * 2 ^ LA.w) % vA m = vA x * vA y % vA m := by
  have hB : ∀ a b : L, LA.val a + 2 ^ LA.w * LA.val b < 2 ^ LA.w * 2 ^ LA.w := by
    intro a b
    have h₁ := LA.val_lt a
    have h₂ : 2 ^ LA.w * LA.val b + 2 ^ LA.w ≤ 2 ^ LA.w * 2 ^ LA.w := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (LA.val_lt b)
    lia
  have hMB : vA m < 2 ^ LA.w * 2 ^ LA.w := by rw [val2 m hm]; exact hB _ _
  have hxv := low3 x hx (by lia)
  have hyv := low3 y hy (by lia)
  obtain ⟨Q, hQ, hr⟩ := mont2_spec (A := A) (LA.get m 0) (LA.get m 1) minv (LA.get x 0)
    (LA.get x 1) (LA.get y 0) (LA.get y 1) hinv
  rw [← hxv, ← hyv, ← val2 m hm] at hr
  unfold montMul2
  dsimp only
  generalize mont2 (A := A) (LA.get m 0) (LA.get m 1) minv (LA.get x 0) (LA.get x 1)
    (LA.get y 0) (LA.get y 1) = r at hr
  obtain ⟨hzs, hzv⟩ := write3_spec x r hx
  generalize write3 x r hx = z at hzs hzv
  have heq : (if lt3 (A := A) r (LA.get m 0) (LA.get m 1) then z else subIntoK z 0 3 m 0 2) =
      fixW m 2 z := by
    unfold fixW
    have : lt3 (A := A) r (LA.get m 0) (LA.get m 1) = ltWin z 0 (2 + 1) m 0 2 := by
      rw [Bool.eq_iff_iff, lt3_iff, ltWin_iff, show 2 + 1 = 3 from rfl, hzv, ← val2 m hm, vA, hm]
    rw [this]
  rw [heq]
  rw [← hzv] at hr
  have hV : valAt z 0 (2 + 1) < 2 * vA m := by
    have h₁ : vA x * vA y ≤ vA m * vA m :=
      Nat.mul_le_mul (Nat.le_of_lt hxm) (Nat.le_of_lt hym)
    have h₂ : vA m * vA m < vA m * (2 ^ LA.w * 2 ^ LA.w) := Nat.mul_lt_mul_of_pos_left hMB (by lia)
    have h₃ : Q * vA m ≤ (2 ^ LA.w * 2 ^ LA.w) * vA m := Nat.mul_le_mul_right _ (Nat.le_of_lt hQ)
    have : 2 ^ LA.w * 2 ^ LA.w * valAt z 0 3 < 2 ^ LA.w * 2 ^ LA.w * (2 * vA m) := by
      rw [hr]; grind
    exact Nat.lt_of_mul_lt_mul_left this
  obtain ⟨f₁, f₂, f₃⟩ := fixW_spec m 2 z hm hzs hV
  refine ⟨f₂, ?_⟩
  rw [Nat.mul_mod, f₃, ← Nat.mul_mod, Nat.mul_comm, hr, Nat.add_mul_mod_self_right]

/-! ## Three limbs, in words

Montgomery's product by rows (CIOS, as GMP's `mpn_redc_1` interleaved with the product): a row adds
`xᵢ y` to the accumulator `t`, then `q m` for the `q` that clears its low limb, and drops that limb.
For `y < m`, `t` stays below `2 m`, in `n + 1` limbs, and the result is `t` or `t - m`. No arrays
but the result, which is written over `x`.
-/

/-- `t + a (y₀, y₁, y₂) + c` in four limbs. -/
@[inline, expose] public def amRow3 (a y0 y1 y2 t0 t1 t2 c : L) : L × L × L × L :=
  let p0 := R.mulAdd2 a y0 t0 c
  let p1 := R.mulAdd2 a y1 t1 p0.2
  let p2 := R.mulAdd2 a y2 t2 p1.2
  (p0.1, p1.1, p2.1, p2.2)

/-- The value of three limbs. -/
@[expose] public def v3 (x0 x1 x2 : L) : Nat :=
  LA.val x0 + 2 ^ LA.w * LA.val x1 + 2 ^ LA.w * 2 ^ LA.w * LA.val x2

/-- The value of four limbs. -/
@[expose] public def v4 (t : L × L × L × L) : Nat :=
  LA.val t.1 + 2 ^ LA.w * LA.val t.2.1 + 2 ^ LA.w * 2 ^ LA.w * LA.val t.2.2.1 +
    2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * LA.val t.2.2.2

private theorem chain3 (B a y0 y1 y2 t0 t1 t2 c a0 c0 a1 c1 a2 a3 : Nat)
    (e0 : a0 + B * c0 = a * y0 + t0 + c) (e1 : a1 + B * c1 = a * y1 + t1 + c0)
    (e2 : a2 + B * a3 = a * y2 + t2 + c1) :
    a0 + B * a1 + B * B * a2 + B * B * B * a3 =
      t0 + B * t1 + B * B * t2 + a * (y0 + B * y1 + B * B * y2) + c := by
  have i₁ : a0 + B * a1 + B * B * a2 + B * B * B * a3 = a0 + B * a1 + B * B * (a2 + B * a3) := by
    clear e0 e1 e2; grind
  rw [i₁, e2]
  have i₂ : a0 + B * a1 + B * B * (a * y2 + t2 + c1) =
      a0 + B * (a1 + B * c1) + B * B * (a * y2 + t2) := by clear e0 e1 e2; grind
  rw [i₂, e1]
  have i₃ : a0 + B * (a * y1 + t1 + c0) + B * B * (a * y2 + t2) =
      (a0 + B * c0) + B * (a * y1 + t1) + B * B * (a * y2 + t2) := by clear e0 e1 e2; grind
  rw [i₃, e0]
  clear e0 e1 e2; grind

omit F in
theorem amRow3_spec (a y0 y1 y2 t0 t1 t2 c : L) :
    v4 (A := A) (amRow3 (A := A) a y0 y1 y2 t0 t1 t2 c) =
      v3 (A := A) t0 t1 t2 + LA.val a * v3 (A := A) y0 y1 y2 + LA.val c := by
  simp only [amRow3, v4, v3]
  exact chain3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (R.val_mulAdd2 ..) (R.val_mulAdd2 ..)
    (R.val_mulAdd2 ..)


/--
One row of Montgomery's product on three limbs: `(t + xᵢ y + q m) / 2ʷ` for the `q` that clears the
low limb, with `t` in four limbs.
-/
@[inline, expose] public def cios3 (m0 m1 m2 minv y0 y1 y2 xi : L) (t : L × L × L × L) :
    L × L × L × L :=
  let u := amRow3 (A := A) xi y0 y1 y2 t.1 t.2.1 t.2.2.1 R.zero
  let s := R.addC u.2.2.2 t.2.2.2 R.zero
  let v := amRow3 (A := A) (R.mul u.1 minv) m0 m1 m2 u.1 u.2.1 u.2.2.1 R.zero
  let w := R.addC v.2.2.2 s.1 R.zero
  (v.2.1, v.2.2.1, w.1, R.add s.2 w.2)

private theorem cios3_alg (B T0 T1 T2 T3 XY QM u0 u1 u2 u3 s1 s2 v1 v2 v3 w1 w2 : Nat)
    (hU : u0 + B * u1 + B * B * u2 + B * B * B * u3 = T0 + B * T1 + B * B * T2 + XY)
    (hS : s1 + B * s2 = u3 + T3)
    (hV : 0 + B * v1 + B * B * v2 + B * B * B * v3 = u0 + B * u1 + B * B * u2 + QM)
    (hW : w1 + B * w2 = v3 + s1) :
    B * (v1 + B * v2 + B * B * w1 + B * B * B * (s2 + w2)) =
      T0 + B * T1 + B * B * T2 + B * B * B * T3 + XY + QM := by
  have i₁ : T0 + B * T1 + B * B * T2 + B * B * B * T3 + XY + QM =
      (T0 + B * T1 + B * B * T2 + XY) + B * B * B * T3 + QM := by clear hU hS hV hW; grind
  rw [i₁, ← hU]
  have i₂ : u0 + B * u1 + B * B * u2 + B * B * B * u3 + B * B * B * T3 + QM =
      (u0 + B * u1 + B * B * u2 + QM) + B * B * B * (u3 + T3) := by clear hU hS hV hW; grind
  rw [i₂, ← hV, ← hS]
  have i₃ : 0 + B * v1 + B * B * v2 + B * B * B * v3 + B * B * B * (s1 + B * s2) =
      B * v1 + B * B * v2 + B * B * B * (v3 + s1) + B * B * B * B * s2 := by
    clear hU hS hV hW; grind
  rw [i₃, ← hW]
  clear hU hS hV hW; grind

omit F in
/-- `cios3` divides `t + xᵢ y + q m` by `2ʷ` for some `q < 2ʷ`, and keeps `t < 2 m`. -/
theorem cios3_spec (m0 m1 m2 minv y0 y1 y2 xi : L) (t : L × L × L × L)
    (hinv : (LA.val m0 * LA.val minv + 1) % 2 ^ LA.w = 0)
    (hM : v3 (A := A) m0 m1 m2 < 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w)
    (hY : v3 (A := A) y0 y1 y2 < v3 (A := A) m0 m1 m2)
    (ht : v4 (A := A) t < 2 * v3 (A := A) m0 m1 m2) :
    (∃ q, q < 2 ^ LA.w ∧ 2 ^ LA.w * v4 (A := A) (cios3 (A := A) m0 m1 m2 minv y0 y1 y2 xi t) =
      v4 (A := A) t + LA.val xi * v3 (A := A) y0 y1 y2 + q * v3 (A := A) m0 m1 m2) ∧
      v4 (A := A) (cios3 (A := A) m0 m1 m2 minv y0 y1 y2 xi t) < 2 * v3 (A := A) m0 m1 m2 := by
  obtain ⟨t0, t1, t2, t3⟩ := t
  simp only [cios3]
  have hU := amRow3_spec (A := A) xi y0 y1 y2 t0 t1 t2 R.zero
  generalize amRow3 (A := A) xi y0 y1 y2 t0 t1 t2 R.zero = u at hU
  obtain ⟨u0, u1, u2, u3⟩ := u
  have hS := R.val_addC (A := A) u3 t3 R.zero
  generalize R.addC u3 t3 R.zero = s at hS
  have hV := amRow3_spec (A := A) (R.mul u0 minv) m0 m1 m2 u0 u1 u2 R.zero
  have hv0 : LA.val (amRow3 (A := A) (R.mul u0 minv) m0 m1 m2 u0 u1 u2 R.zero).1 = 0 :=
    row_zero u0 m0 minv _ _ hinv (by
      have := R.val_mulAdd2 (A := A) (R.mul u0 minv) m0 u0 R.zero
      rw [R.val_zero, Nat.add_zero] at this
      simp only [amRow3]; rw [this])
  generalize amRow3 (A := A) (R.mul u0 minv) m0 m1 m2 u0 u1 u2 R.zero = v at hV hv0
  obtain ⟨v0, v1, v2, v3'⟩ := v
  have hW := R.val_addC (A := A) v3' s.1 R.zero
  generalize R.addC v3' s.1 R.zero = w at hW
  have hq := LA.val_lt (R.mul u0 minv)
  have hxi := LA.val_lt xi
  have hB2 : 2 ≤ 2 ^ LA.w := Nat.le_self_pow (by have := LA.w_pos; lia) 2
  simp only [v4, v3] at *
  rw [R.val_add]
  rw [R.val_zero, Nat.add_zero] at hU hV hS hW
  rw [hv0] at hV
  generalize 2 ^ LA.w = B at *
  generalize LA.val m0 + B * LA.val m1 + B * B * LA.val m2 = M at *
  generalize LA.val y0 + B * LA.val y1 + B * B * LA.val y2 = Y at *
  have key := cios3_alg B _ _ _ _ (LA.val xi * Y) (LA.val (R.mul u0 minv) * M) _ _ _ _ _ _ _ _ _ _ _
    hU hS hV hW
  -- The total is below `2 B M`, so the top limb does not wrap.
  have hXY : LA.val xi * Y + LA.val (R.mul u0 minv) * M + 2 * M ≤ 2 * B * M := by
    have a₁ : LA.val xi * Y ≤ (B - 1) * M :=
      Nat.mul_le_mul (by lia) (by lia)
    have a₂ : LA.val (R.mul u0 minv) * M ≤ (B - 1) * M := Nat.mul_le_mul_right _ (by lia)
    have a₃ : (B - 1) * M + (B - 1) * M + 2 * M = 2 * B * M := by
      rcases B with _ | B
      · lia
      · simp only [Nat.add_sub_cancel]; grind
    lia
  generalize LA.val s.2 + LA.val w.2 = S at key ⊢
  generalize LA.val v1 + B * LA.val v2 + B * B * LA.val w.1 = Lo at key ⊢
  generalize LA.val t0 + B * LA.val t1 + B * B * LA.val t2 + B * B * B * LA.val t3 = T at ht key ⊢
  generalize LA.val xi * Y = XY at key hXY ⊢
  generalize LA.val (R.mul u0 minv) = q at key hXY hq ⊢
  have htot : B * (Lo + B * B * B * S) < B * (2 * M) := by
    rw [key, show B * (2 * M) = 2 * B * M by rw [← Nat.mul_assoc, Nat.mul_comm B 2]]; lia
  have hS2 : S < 2 := by
    refine Nat.lt_of_not_le fun h2 => ?_
    have c₁ : B * (B * B * B * 2) ≤ B * (Lo + B * B * B * S) :=
      Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left (B * B * B) h2; lia)
    have c₂ : B * (2 * M) ≤ B * (B * B * B * 2) :=
      Nat.mul_le_mul_left _ (by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_right _ (by lia))
    lia
  rw [Nat.mod_eq_of_lt (by lia)]
  exact ⟨⟨q, hq, key⟩, Nat.lt_of_mul_lt_mul_left htot⟩


/--
Montgomery's product of `x` and `y` on three limbs, before the last subtraction:
`(x y + q m) / 2^(3w)`.
-/
@[inline, expose] public def mont3 (m0 m1 m2 minv x0 x1 x2 y0 y1 y2 : L) : L × L × L × L :=
  let z : L × L × L × L := (R.zero, R.zero, R.zero, R.zero)
  cios3 (A := A) m0 m1 m2 minv y0 y1 y2 x2 (cios3 (A := A) m0 m1 m2 minv y0 y1 y2 x1
    (cios3 (A := A) m0 m1 m2 minv y0 y1 y2 x0 z))

private theorem mont3_alg (B X0 X1 X2 Y M q0 q1 q2 r1 r2 r3 : Nat)
    (h1 : B * r1 = 0 + X0 * Y + q0 * M) (h2 : B * r2 = r1 + X1 * Y + q1 * M)
    (h3 : B * r3 = r2 + X2 * Y + q2 * M) :
    B * B * B * r3 = (X0 + B * X1 + B * B * X2) * Y + (q0 + B * q1 + B * B * q2) * M := by
  have i₁ : B * B * B * r3 = B * B * (B * r3) := by clear h1 h2 h3; grind
  rw [i₁, h3]
  have i₂ : B * B * (r2 + X2 * Y + q2 * M) = B * (B * r2) + B * B * (X2 * Y + q2 * M) := by
    clear h1 h2 h3; grind
  rw [i₂, h2]
  have i₃ : B * (r1 + X1 * Y + q1 * M) + B * B * (X2 * Y + q2 * M) =
      B * r1 + B * (X1 * Y + q1 * M) + B * B * (X2 * Y + q2 * M) := by clear h1 h2 h3; grind
  rw [i₃, h1]
  clear h1 h2 h3; grind

omit F in
theorem mont3_spec (m0 m1 m2 minv x0 x1 x2 y0 y1 y2 : L)
    (hinv : (LA.val m0 * LA.val minv + 1) % 2 ^ LA.w = 0)
    (hM : v3 (A := A) m0 m1 m2 < 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w)
    (hY : v3 (A := A) y0 y1 y2 < v3 (A := A) m0 m1 m2) :
    (∃ Q, 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w *
        v4 (A := A) (mont3 (A := A) m0 m1 m2 minv x0 x1 x2 y0 y1 y2) =
      v3 (A := A) x0 x1 x2 * v3 (A := A) y0 y1 y2 + Q * v3 (A := A) m0 m1 m2) ∧
      v4 (A := A) (mont3 (A := A) m0 m1 m2 minv x0 x1 x2 y0 y1 y2) < 2 * v3 (A := A) m0 m1 m2 := by
  unfold mont3
  dsimp only
  have h0 : v4 (A := A) ((R.zero, R.zero, R.zero, R.zero) : L × L × L × L) = 0 := by
    simp [v4, R.val_zero]
  obtain ⟨⟨q0, -, e1⟩, b1⟩ := cios3_spec (A := A) m0 m1 m2 minv y0 y1 y2 x0 _ hinv hM hY
    (by rw [h0]; have := Nat.lt_of_le_of_lt (Nat.zero_le _) hY; lia)
  generalize cios3 (A := A) m0 m1 m2 minv y0 y1 y2 x0 _ = r1 at e1 b1
  obtain ⟨⟨q1, -, e2⟩, b2⟩ := cios3_spec (A := A) m0 m1 m2 minv y0 y1 y2 x1 r1 hinv hM hY b1
  generalize cios3 (A := A) m0 m1 m2 minv y0 y1 y2 x1 r1 = r2 at e2 b2
  obtain ⟨⟨q2, -, e3⟩, b3⟩ := cios3_spec (A := A) m0 m1 m2 minv y0 y1 y2 x2 r2 hinv hM hY b2
  generalize cios3 (A := A) m0 m1 m2 minv y0 y1 y2 x2 r2 = r3 at e3 b3
  rw [h0] at e1
  refine ⟨⟨q0 + 2 ^ LA.w * q1 + 2 ^ LA.w * 2 ^ LA.w * q2, ?_⟩, b3⟩
  rw [mont3_alg _ _ _ _ _ _ _ _ _ _ _ _ e1 e2 e3]
  simp only [v3]

/-- `t - m` when `m ≤ t`, else `t`, on four limbs, by one subtraction and its borrow. -/
@[inline, expose] public def fix4 (m0 m1 m2 : L) (t : L × L × L × L) : L × L × L × L :=
  let d0 := R.subC t.1 m0 R.zero
  let d1 := R.subC t.2.1 m1 d0.2
  let d2 := R.subC t.2.2.1 m2 d1.2
  let d3 := R.subC t.2.2.2 R.zero d2.2
  if R.eqB d3.2 R.zero then (d0.1, d1.1, d2.1, d3.1) else t

private theorem subChain4 (B r0 r1 r2 r3 n0 n1 n2 d0 d1 d2 d3 b0 b1 b2 b3 : Nat)
    (e0 : d0 + n0 + 0 = r0 + B * b0) (e1 : d1 + n1 + b0 = r1 + B * b1)
    (e2 : d2 + n2 + b1 = r2 + B * b2) (e3 : d3 + 0 + b2 = r3 + B * b3) :
    (d0 + B * d1 + B * B * d2 + B * B * B * d3) + (n0 + B * n1 + B * B * n2) =
      (r0 + B * r1 + B * B * r2 + B * B * B * r3) + B * B * B * B * b3 := by
  have i₁ : (d0 + B * d1 + B * B * d2 + B * B * B * d3) + (n0 + B * n1 + B * B * n2) =
      (d0 + n0 + 0) + B * d1 + B * B * d2 + B * B * B * d3 + B * n1 + B * B * n2 := by
    clear e0 e1 e2 e3; grind
  rw [i₁, e0]
  have i₂ : r0 + B * b0 + B * d1 + B * B * d2 + B * B * B * d3 + B * n1 + B * B * n2 =
      r0 + B * (d1 + n1 + b0) + B * B * d2 + B * B * B * d3 + B * B * n2 := by
    clear e0 e1 e2 e3; grind
  rw [i₂, e1]
  have i₃ : r0 + B * (r1 + B * b1) + B * B * d2 + B * B * B * d3 + B * B * n2 =
      r0 + B * r1 + B * B * (d2 + n2 + b1) + B * B * B * d3 := by clear e0 e1 e2 e3; grind
  rw [i₃, e2]
  have i₄ : r0 + B * r1 + B * B * (r2 + B * b2) + B * B * B * d3 =
      r0 + B * r1 + B * B * r2 + B * B * B * (d3 + 0 + b2) := by clear e0 e1 e2 e3; grind
  rw [i₄, e3]
  clear e0 e1 e2 e3; grind

omit F in
theorem fix4_spec (m0 m1 m2 : L) (t : L × L × L × L)
    (ht : v4 (A := A) t < 2 * v3 (A := A) m0 m1 m2) :
    v4 (A := A) (fix4 (A := A) m0 m1 m2 t) < v3 (A := A) m0 m1 m2 ∧
      v4 (A := A) (fix4 (A := A) m0 m1 m2 t) % v3 (A := A) m0 m1 m2 =
        v4 (A := A) t % v3 (A := A) m0 m1 m2 := by
  obtain ⟨t0, t1, t2, t3⟩ := t
  unfold fix4
  dsimp only
  have e0 := R.val_subC (A := A) t0 m0 R.zero
  generalize R.subC t0 m0 R.zero = d0 at *
  have e1 := R.val_subC (A := A) t1 m1 d0.2
  generalize R.subC t1 m1 d0.2 = d1 at *
  have e2 := R.val_subC (A := A) t2 m2 d1.2
  generalize R.subC t2 m2 d1.2 = d2 at *
  have e3 := R.val_subC (A := A) t3 R.zero d2.2
  generalize R.subC t3 R.zero d2.2 = d3 at *
  have hd3 := LA.val_lt d3.1
  have hd2 := LA.val_lt d2.1
  have hd1 := LA.val_lt d1.1
  have hd0 := LA.val_lt d0.1
  rw [R.val_zero] at e0 e3
  have key := subChain4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e0 e1 e2 e3
  split
  · rename_i hb
    rw [R.eqB_iff, R.val_zero] at hb
    simp only [v4, v3] at ht key ⊢
    rw [hb, Nat.mul_zero, Nat.add_zero] at key
    generalize 2 ^ LA.w = B at *
    generalize LA.val m0 + B * LA.val m1 + B * B * LA.val m2 = M at *
    generalize LA.val t0 + B * LA.val t1 + B * B * LA.val t2 + B * B * B * LA.val t3 = T at *
    generalize LA.val d0.1 + B * LA.val d1.1 + B * B * LA.val d2.1 +
      B * B * B * LA.val d3.1 = D at *
    refine ⟨by lia, ?_⟩
    rw [show T = D + M by lia, Nat.add_mod_right]
  · rename_i hb
    refine ⟨?_, rfl⟩
    have hb' : LA.val d3.2 ≠ 0 := fun h => hb (by rw [R.eqB_iff, R.val_zero, h])
    simp only [v4, v3] at ht key ⊢
    generalize 2 ^ LA.w = B at *
    generalize LA.val m0 + B * LA.val m1 + B * B * LA.val m2 = M at *
    generalize LA.val t0 + B * LA.val t1 + B * B * LA.val t2 + B * B * B * LA.val t3 = T at *
    -- `D < B⁴ ≤ B⁴ b`, so `T + B⁴ b = D + M` puts `T` below `M`.
    have hD : LA.val d0.1 + B * LA.val d1.1 + B * B * LA.val d2.1 + B * B * B * LA.val d3.1 <
        B * B * B * B := by
      have a₁ : LA.val d0.1 + B * LA.val d1.1 < B * B := by
        have : B * LA.val d1.1 + B ≤ B * B := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hd1
        lia
      have a₂ : LA.val d0.1 + B * LA.val d1.1 + B * B * LA.val d2.1 < B * B * B := by
        have : B * B * LA.val d2.1 + B * B ≤ B * B * B := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hd2
        lia
      have : B * B * B * LA.val d3.1 + B * B * B ≤ B * B * B * B := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hd3
      lia
    have : B * B * B * B ≤ B * B * B * B * LA.val d3.2 := Nat.le_mul_of_pos_right _ (by lia)
    lia


/-- The four limbs of `r` over the four limbs of `x`. -/
@[inline] public def write4 (x : A) (r : L × L × L × L) (hx : LA.size x = 4) : A :=
  R.uset (R.uset (R.uset (R.uset x 0 r.1 (by rw [hx]; decide)) 1 r.2.1
    (by rw [R.size_uset, hx]; simp)) 2 r.2.2.1 (by rw [R.size_uset, R.size_uset, hx]; simp))
    3 r.2.2.2 (by rw [R.size_uset, R.size_uset, R.size_uset, hx]; simp)

omit F in
theorem write4_spec (x : A) (r : L × L × L × L) (hx : LA.size x = 4) :
    LA.size (write4 x r hx) = 4 ∧ vA (write4 x r hx) = v4 (A := A) r := by
  have hs : LA.size (write4 x r hx) = 4 := by
    rw [write4, R.size_uset, R.size_uset, R.size_uset, R.size_uset, hx]
  refine ⟨hs, ?_⟩
  rw [vA, hs, valAt_succ, valAt_succ, valAt_succ, valAt_one, write4, v4]
  simp [R.get_uset]
  grind

omit R F in
private theorem val4 (x : A) (hx : LA.size x = 4) :
    vA x = LA.val (LA.get x 0) + 2 ^ LA.w * LA.val (LA.get x 1) +
      2 ^ LA.w * 2 ^ LA.w * LA.val (LA.get x 2) +
      2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * LA.val (LA.get x 3) := by
  rw [vA, hx, valAt_succ, valAt_succ, valAt_succ, valAt_one]; grind

omit R F in
/-- A residue of four limbs below `m < 2^(3w)` has its top limb zero. -/
private theorem low4 (x : A) (hx : LA.size x = 4) (h : vA x < 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w) :
    vA x = v3 (A := A) (LA.get x 0) (LA.get x 1) (LA.get x 2) := by
  have e := val4 x hx
  have : LA.val (LA.get x 3) = 0 := by
    rcases Nat.eq_zero_or_pos (LA.val (LA.get x 3)) with h' | h'
    · exact h'
    · have : 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w ≤
          2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * LA.val (LA.get x 3) := Nat.le_mul_of_pos_right _ h'
      lia
  rw [e, this, Nat.mul_zero, Nat.add_zero, v3]

/-- Montgomery's product of the three-limb residues `x` and `y`, of four limbs, over `x`. -/
@[inline] public def montMul3 (m : A) (minv : L) (x y : A) (hx : LA.size x = 4) : A :=
  write4 x (fix4 (A := A) (LA.get m 0) (LA.get m 1) (LA.get m 2)
    (mont3 (A := A) (LA.get m 0) (LA.get m 1) (LA.get m 2) minv (LA.get x 0) (LA.get x 1)
      (LA.get x 2) (LA.get y 0) (LA.get y 1) (LA.get y 2))) hx

omit F in
theorem montMul3_spec (m : A) (minv : L) (x y : A) (hx : LA.size x = 4) (hy : LA.size y = 4)
    (hm : LA.size m = 3) (hinv : (LA.val (LA.get m 0) * LA.val minv + 1) % 2 ^ LA.w = 0)
    (hxm : vA x < vA m) (hym : vA y < vA m) :
    vA (montMul3 m minv x y hx) < vA m ∧
      vA (montMul3 m minv x y hx) * (2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w) % vA m =
        vA x * vA y % vA m := by
  have hmv : vA m = v3 (A := A) (LA.get m 0) (LA.get m 1) (LA.get m 2) := by
    rw [vA, hm, valAt_succ, valAt_succ, valAt_one, v3]; grind
  have hMB : vA m < 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w := by
    have := valAt_lt m 0 3
    rw [← hm, ← vA, hm] at this
    rwa [show LA.w * 3 = LA.w + LA.w + LA.w by lia, Nat.pow_add, Nat.pow_add] at this
  have hxv := low4 x hx (by lia)
  have hyv := low4 y hy (by lia)
  obtain ⟨⟨Q, hQ⟩, hb⟩ := mont3_spec (A := A) (LA.get m 0) (LA.get m 1) (LA.get m 2) minv
    (LA.get x 0) (LA.get x 1) (LA.get x 2) (LA.get y 0) (LA.get y 1) (LA.get y 2) hinv
    (by rw [← hmv]; exact hMB) (by rw [← hyv, ← hmv]; exact hym)
  rw [← hxv, ← hyv, ← hmv] at hQ
  rw [← hmv] at hb
  unfold montMul3
  generalize mont3 (A := A) (LA.get m 0) (LA.get m 1) (LA.get m 2) minv (LA.get x 0) (LA.get x 1)
    (LA.get x 2) (LA.get y 0) (LA.get y 1) (LA.get y 2) = r at hQ hb
  obtain ⟨f₁, f₂⟩ := fix4_spec (A := A) (LA.get m 0) (LA.get m 1) (LA.get m 2) r
    (by rw [← hmv]; exact hb)
  rw [← hmv] at f₁ f₂
  rw [(write4_spec x _ hx).2]
  refine ⟨f₁, ?_⟩
  rw [Nat.mul_mod, f₂, ← Nat.mul_mod, Nat.mul_comm, hQ, Nat.add_mul_mod_self_right]


/-! ## Four limbs, in words

The same rows as `mont3`, on four limbs and an accumulator of five.
-/

/-- The value of five limbs. -/
@[expose] public def v5 (t : L × L × L × L × L) : Nat :=
  LA.val t.1 + 2 ^ LA.w * LA.val t.2.1 + 2 ^ LA.w * 2 ^ LA.w * LA.val t.2.2.1 +
    2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * LA.val t.2.2.2.1 +
    2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * LA.val t.2.2.2.2

/-- `t + a (y₀, y₁, y₂, y₃) + c` in five limbs. -/
@[inline, expose] public def amRow4 (a y0 y1 y2 y3 t0 t1 t2 t3 c : L) : L × L × L × L × L :=
  let p0 := R.mulAdd2 a y0 t0 c
  let p1 := R.mulAdd2 a y1 t1 p0.2
  let p2 := R.mulAdd2 a y2 t2 p1.2
  let p3 := R.mulAdd2 a y3 t3 p2.2
  (p0.1, p1.1, p2.1, p3.1, p3.2)

private theorem chain4 (B a y0 y1 y2 y3 t0 t1 t2 t3 c a0 c0 a1 c1 a2 c2 a3 a4 : Nat)
    (e0 : a0 + B * c0 = a * y0 + t0 + c) (e1 : a1 + B * c1 = a * y1 + t1 + c0)
    (e2 : a2 + B * c2 = a * y2 + t2 + c1) (e3 : a3 + B * a4 = a * y3 + t3 + c2) :
    a0 + B * a1 + B * B * a2 + B * B * B * a3 + B * B * B * B * a4 =
      t0 + B * t1 + B * B * t2 + B * B * B * t3 +
        a * (y0 + B * y1 + B * B * y2 + B * B * B * y3) + c := by
  have i₀ : a0 + B * a1 + B * B * a2 + B * B * B * a3 + B * B * B * B * a4 =
      a0 + B * a1 + B * B * a2 + B * B * B * (a3 + B * a4) := by clear e0 e1 e2 e3; grind
  rw [i₀, e3]
  have i₁ : a0 + B * a1 + B * B * a2 + B * B * B * (a * y3 + t3 + c2) =
      a0 + B * a1 + B * B * (a2 + B * c2) + B * B * B * (a * y3 + t3) := by
    clear e0 e1 e2 e3; grind
  rw [i₁, e2]
  have i₂ : a0 + B * a1 + B * B * (a * y2 + t2 + c1) + B * B * B * (a * y3 + t3) =
      a0 + B * (a1 + B * c1) + B * B * (a * y2 + t2) + B * B * B * (a * y3 + t3) := by
    clear e0 e1 e2 e3; grind
  rw [i₂, e1]
  have i₃ : a0 + B * (a * y1 + t1 + c0) + B * B * (a * y2 + t2) + B * B * B * (a * y3 + t3) =
      (a0 + B * c0) + B * (a * y1 + t1) + B * B * (a * y2 + t2) + B * B * B * (a * y3 + t3) := by
    clear e0 e1 e2 e3; grind
  rw [i₃, e0]
  clear e0 e1 e2 e3; grind

omit F in
theorem amRow4_spec (a y0 y1 y2 y3 t0 t1 t2 t3 c : L) :
    v5 (A := A) (amRow4 (A := A) a y0 y1 y2 y3 t0 t1 t2 t3 c) =
      v4 (A := A) (t0, t1, t2, t3) + LA.val a * v4 (A := A) (y0, y1, y2, y3) + LA.val c := by
  simp only [amRow4, v5, v4]
  exact chain4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (R.val_mulAdd2 ..) (R.val_mulAdd2 ..)
    (R.val_mulAdd2 ..) (R.val_mulAdd2 ..)

/-- One row of Montgomery's product on four limbs, as `cios3`, with `t` in five limbs. -/
@[inline, expose] public def cios4 (m0 m1 m2 m3 minv y0 y1 y2 y3 xi : L)
    (t : L × L × L × L × L) : L × L × L × L × L :=
  let u := amRow4 (A := A) xi y0 y1 y2 y3 t.1 t.2.1 t.2.2.1 t.2.2.2.1 R.zero
  let s := R.addC u.2.2.2.2 t.2.2.2.2 R.zero
  let v := amRow4 (A := A) (R.mul u.1 minv) m0 m1 m2 m3 u.1 u.2.1 u.2.2.1 u.2.2.2.1 R.zero
  let w := R.addC v.2.2.2.2 s.1 R.zero
  (v.2.1, v.2.2.1, v.2.2.2.1, w.1, R.add s.2 w.2)

private theorem cios4_alg (B T0 T1 T2 T3 T4 XY QM u0 u1 u2 u3 u4 s1 s2 v1 v2 v3 v4 w1 w2 : Nat)
    (hU : u0 + B * u1 + B * B * u2 + B * B * B * u3 + B * B * B * B * u4 =
      T0 + B * T1 + B * B * T2 + B * B * B * T3 + XY)
    (hS : s1 + B * s2 = u4 + T4)
    (hV : 0 + B * v1 + B * B * v2 + B * B * B * v3 + B * B * B * B * v4 =
      u0 + B * u1 + B * B * u2 + B * B * B * u3 + QM)
    (hW : w1 + B * w2 = v4 + s1) :
    B * (v1 + B * v2 + B * B * v3 + B * B * B * w1 + B * B * B * B * (s2 + w2)) =
      T0 + B * T1 + B * B * T2 + B * B * B * T3 + B * B * B * B * T4 + XY + QM := by
  have i₁ : T0 + B * T1 + B * B * T2 + B * B * B * T3 + B * B * B * B * T4 + XY + QM =
      (T0 + B * T1 + B * B * T2 + B * B * B * T3 + XY) + B * B * B * B * T4 + QM := by
    clear hU hS hV hW; grind
  rw [i₁, ← hU]
  have i₂ : u0 + B * u1 + B * B * u2 + B * B * B * u3 + B * B * B * B * u4 + B * B * B * B * T4 +
      QM = (u0 + B * u1 + B * B * u2 + B * B * B * u3 + QM) + B * B * B * B * (u4 + T4) := by
    clear hU hS hV hW; grind
  rw [i₂, ← hV, ← hS]
  have i₃ : 0 + B * v1 + B * B * v2 + B * B * B * v3 + B * B * B * B * v4 +
      B * B * B * B * (s1 + B * s2) =
      B * v1 + B * B * v2 + B * B * B * v3 + B * B * B * B * (v4 + s1) +
        B * B * B * B * B * s2 := by
    clear hU hS hV hW; grind
  rw [i₃, ← hW]
  clear hU hS hV hW; grind

omit F in
/-- `cios4` divides `t + xᵢ y + q m` by `2ʷ` for some `q < 2ʷ`, and keeps `t < 2 m`. -/
theorem cios4_spec (m0 m1 m2 m3 minv y0 y1 y2 y3 xi : L) (t : L × L × L × L × L)
    (hinv : (LA.val m0 * LA.val minv + 1) % 2 ^ LA.w = 0)
    (hM : v4 (A := A) (m0, m1, m2, m3) < 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w)
    (hY : v4 (A := A) (y0, y1, y2, y3) < v4 (A := A) (m0, m1, m2, m3))
    (ht : v5 (A := A) t < 2 * v4 (A := A) (m0, m1, m2, m3)) :
    (∃ q, q < 2 ^ LA.w ∧
      2 ^ LA.w * v5 (A := A) (cios4 (A := A) m0 m1 m2 m3 minv y0 y1 y2 y3 xi t) =
        v5 (A := A) t + LA.val xi * v4 (A := A) (y0, y1, y2, y3) +
          q * v4 (A := A) (m0, m1, m2, m3)) ∧
      v5 (A := A) (cios4 (A := A) m0 m1 m2 m3 minv y0 y1 y2 y3 xi t) <
        2 * v4 (A := A) (m0, m1, m2, m3) := by
  obtain ⟨t0, t1, t2, t3, t4⟩ := t
  simp only [cios4]
  have hU := amRow4_spec (A := A) xi y0 y1 y2 y3 t0 t1 t2 t3 R.zero
  generalize amRow4 (A := A) xi y0 y1 y2 y3 t0 t1 t2 t3 R.zero = u at hU
  obtain ⟨u0, u1, u2, u3, u4⟩ := u
  have hS := R.val_addC (A := A) u4 t4 R.zero
  generalize R.addC u4 t4 R.zero = s at hS
  have hV := amRow4_spec (A := A) (R.mul u0 minv) m0 m1 m2 m3 u0 u1 u2 u3 R.zero
  have hv0 : LA.val (amRow4 (A := A) (R.mul u0 minv) m0 m1 m2 m3 u0 u1 u2 u3 R.zero).1 = 0 :=
    row_zero u0 m0 minv _ _ hinv (by
      have := R.val_mulAdd2 (A := A) (R.mul u0 minv) m0 u0 R.zero
      rw [R.val_zero, Nat.add_zero] at this
      simp only [amRow4]; rw [this])
  generalize amRow4 (A := A) (R.mul u0 minv) m0 m1 m2 m3 u0 u1 u2 u3 R.zero = v at hV hv0
  obtain ⟨v0, v1, v2, v3', v4'⟩ := v
  have hW := R.val_addC (A := A) v4' s.1 R.zero
  generalize R.addC v4' s.1 R.zero = w at hW
  have hq := LA.val_lt (R.mul u0 minv)
  have hxi := LA.val_lt xi
  have hB2 : 2 ≤ 2 ^ LA.w := Nat.le_self_pow (by have := LA.w_pos; lia) 2
  simp only [v5, v4] at *
  rw [R.val_add]
  rw [R.val_zero, Nat.add_zero] at hU hV hS hW
  rw [hv0] at hV
  generalize 2 ^ LA.w = B at *
  generalize LA.val m0 + B * LA.val m1 + B * B * LA.val m2 + B * B * B * LA.val m3 = M at *
  generalize LA.val y0 + B * LA.val y1 + B * B * LA.val y2 + B * B * B * LA.val y3 = Y at *
  have key := cios4_alg B _ _ _ _ _ (LA.val xi * Y) (LA.val (R.mul u0 minv) * M) _ _ _ _ _ _ _ _ _
    _ _ _ _ hU hS hV hW
  have hXY : LA.val xi * Y + LA.val (R.mul u0 minv) * M + 2 * M ≤ 2 * B * M := by
    have a₁ : LA.val xi * Y ≤ (B - 1) * M :=
      Nat.mul_le_mul (by lia) (by lia)
    have a₂ : LA.val (R.mul u0 minv) * M ≤ (B - 1) * M := Nat.mul_le_mul_right _ (by lia)
    have a₃ : (B - 1) * M + (B - 1) * M + 2 * M = 2 * B * M := by
      rcases B with _ | B
      · lia
      · simp only [Nat.add_sub_cancel]; grind
    lia
  generalize LA.val s.2 + LA.val w.2 = S at key ⊢
  generalize LA.val v1 + B * LA.val v2 + B * B * LA.val v3' + B * B * B * LA.val w.1 = Lo at key ⊢
  generalize LA.val t0 + B * LA.val t1 + B * B * LA.val t2 + B * B * B * LA.val t3 +
    B * B * B * B * LA.val t4 = T at ht key ⊢
  generalize LA.val xi * Y = XY at key hXY ⊢
  generalize LA.val (R.mul u0 minv) = q at key hXY hq ⊢
  have htot : B * (Lo + B * B * B * B * S) < B * (2 * M) := by
    rw [key, show B * (2 * M) = 2 * B * M by rw [← Nat.mul_assoc, Nat.mul_comm B 2]]; lia
  have hS2 : S < 2 := by
    refine Nat.lt_of_not_le fun h2 => ?_
    have c₁ : B * (B * B * B * B * 2) ≤ B * (Lo + B * B * B * B * S) :=
      Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left (B * B * B * B) h2; lia)
    have c₂ : B * (2 * M) ≤ B * (B * B * B * B * 2) :=
      Nat.mul_le_mul_left _ (by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_right _ (by lia))
    lia
  rw [Nat.mod_eq_of_lt (by lia)]
  exact ⟨⟨q, hq, key⟩, Nat.lt_of_mul_lt_mul_left htot⟩

/-- Montgomery's product of `x` and `y` on four limbs, before the last subtraction. -/
@[inline, expose] public def mont4 (m0 m1 m2 m3 minv x0 x1 x2 x3 y0 y1 y2 y3 : L) :
    L × L × L × L × L :=
  let z : L × L × L × L × L := (R.zero, R.zero, R.zero, R.zero, R.zero)
  let c := cios4 (A := A) m0 m1 m2 m3 minv y0 y1 y2 y3
  c x3 (c x2 (c x1 (c x0 z)))

private theorem mont4_alg (B X0 X1 X2 X3 Y M q0 q1 q2 q3 r1 r2 r3 r4 : Nat)
    (h1 : B * r1 = 0 + X0 * Y + q0 * M) (h2 : B * r2 = r1 + X1 * Y + q1 * M)
    (h3 : B * r3 = r2 + X2 * Y + q2 * M) (h4 : B * r4 = r3 + X3 * Y + q3 * M) :
    B * B * B * B * r4 = (X0 + B * X1 + B * B * X2 + B * B * B * X3) * Y +
      (q0 + B * q1 + B * B * q2 + B * B * B * q3) * M := by
  have i₀ : B * B * B * B * r4 = B * B * B * (B * r4) := by clear h1 h2 h3 h4; grind
  rw [i₀, h4]
  have i₁ : B * B * B * (r3 + X3 * Y + q3 * M) =
      B * B * (B * r3) + B * B * B * (X3 * Y + q3 * M) := by
    clear h1 h2 h3 h4; grind
  rw [i₁, h3]
  have i₂ : B * B * (r2 + X2 * Y + q2 * M) + B * B * B * (X3 * Y + q3 * M) =
      B * (B * r2) + B * B * (X2 * Y + q2 * M) + B * B * B * (X3 * Y + q3 * M) := by
    clear h1 h2 h3 h4; grind
  rw [i₂, h2]
  have i₃ : B * (r1 + X1 * Y + q1 * M) + B * B * (X2 * Y + q2 * M) + B * B * B * (X3 * Y + q3 * M) =
      B * r1 + B * (X1 * Y + q1 * M) + B * B * (X2 * Y + q2 * M) +
        B * B * B * (X3 * Y + q3 * M) := by
    clear h1 h2 h3 h4; grind
  rw [i₃, h1]
  clear h1 h2 h3 h4; grind

omit F in
theorem mont4_spec (m0 m1 m2 m3 minv x0 x1 x2 x3 y0 y1 y2 y3 : L)
    (hinv : (LA.val m0 * LA.val minv + 1) % 2 ^ LA.w = 0)
    (hM : v4 (A := A) (m0, m1, m2, m3) < 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w)
    (hY : v4 (A := A) (y0, y1, y2, y3) < v4 (A := A) (m0, m1, m2, m3)) :
    (∃ Q, 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w *
        v5 (A := A) (mont4 (A := A) m0 m1 m2 m3 minv x0 x1 x2 x3 y0 y1 y2 y3) =
      v4 (A := A) (x0, x1, x2, x3) * v4 (A := A) (y0, y1, y2, y3) +
        Q * v4 (A := A) (m0, m1, m2, m3)) ∧
      v5 (A := A) (mont4 (A := A) m0 m1 m2 m3 minv x0 x1 x2 x3 y0 y1 y2 y3) <
        2 * v4 (A := A) (m0, m1, m2, m3) := by
  unfold mont4
  dsimp only
  have h0 : v5 (A := A) ((R.zero, R.zero, R.zero, R.zero, R.zero) : L × L × L × L × L) = 0 := by
    simp [v5, R.val_zero]
  obtain ⟨⟨q0, -, e1⟩, b1⟩ := cios4_spec (A := A) m0 m1 m2 m3 minv y0 y1 y2 y3 x0 _ hinv hM hY
    (by rw [h0]; have := Nat.lt_of_le_of_lt (Nat.zero_le _) hY; lia)
  generalize cios4 (A := A) m0 m1 m2 m3 minv y0 y1 y2 y3 x0 _ = r1 at e1 b1
  obtain ⟨⟨q1, -, e2⟩, b2⟩ := cios4_spec (A := A) m0 m1 m2 m3 minv y0 y1 y2 y3 x1 r1 hinv hM hY b1
  generalize cios4 (A := A) m0 m1 m2 m3 minv y0 y1 y2 y3 x1 r1 = r2 at e2 b2
  obtain ⟨⟨q2, -, e3⟩, b3⟩ := cios4_spec (A := A) m0 m1 m2 m3 minv y0 y1 y2 y3 x2 r2 hinv hM hY b2
  generalize cios4 (A := A) m0 m1 m2 m3 minv y0 y1 y2 y3 x2 r2 = r3 at e3 b3
  obtain ⟨⟨q3, -, e4⟩, b4⟩ := cios4_spec (A := A) m0 m1 m2 m3 minv y0 y1 y2 y3 x3 r3 hinv hM hY b3
  generalize cios4 (A := A) m0 m1 m2 m3 minv y0 y1 y2 y3 x3 r3 = r4 at e4 b4
  rw [h0] at e1
  refine ⟨⟨q0 + 2 ^ LA.w * q1 + 2 ^ LA.w * 2 ^ LA.w * q2 + 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * q3, ?_⟩,
    b4⟩
  rw [mont4_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e1 e2 e3 e4]
  simp only [v4]

/-- `t - m` when `m ≤ t`, else `t`, on five limbs, by one subtraction and its borrow. -/
@[inline, expose] public def fix5 (m0 m1 m2 m3 : L) (t : L × L × L × L × L) : L × L × L × L × L :=
  let d0 := R.subC t.1 m0 R.zero
  let d1 := R.subC t.2.1 m1 d0.2
  let d2 := R.subC t.2.2.1 m2 d1.2
  let d3 := R.subC t.2.2.2.1 m3 d2.2
  let d4 := R.subC t.2.2.2.2 R.zero d3.2
  if R.eqB d4.2 R.zero then (d0.1, d1.1, d2.1, d3.1, d4.1) else t

private theorem subChain5 (B r0 r1 r2 r3 r4 n0 n1 n2 n3 d0 d1 d2 d3 d4 b0 b1 b2 b3 b4 : Nat)
    (e0 : d0 + n0 + 0 = r0 + B * b0) (e1 : d1 + n1 + b0 = r1 + B * b1)
    (e2 : d2 + n2 + b1 = r2 + B * b2) (e3 : d3 + n3 + b2 = r3 + B * b3)
    (e4 : d4 + 0 + b3 = r4 + B * b4) :
    (d0 + B * d1 + B * B * d2 + B * B * B * d3 + B * B * B * B * d4) +
        (n0 + B * n1 + B * B * n2 + B * B * B * n3) =
      (r0 + B * r1 + B * B * r2 + B * B * B * r3 + B * B * B * B * r4) +
        B * B * B * B * B * b4 := by
  have i₁ : (d0 + B * d1 + B * B * d2 + B * B * B * d3 + B * B * B * B * d4) +
      (n0 + B * n1 + B * B * n2 + B * B * B * n3) =
      (d0 + n0 + 0) + B * d1 + B * B * d2 + B * B * B * d3 + B * B * B * B * d4 + B * n1 +
        B * B * n2 + B * B * B * n3 := by
    clear e0 e1 e2 e3 e4; grind
  rw [i₁, e0]
  have i₂ : r0 + B * b0 + B * d1 + B * B * d2 + B * B * B * d3 + B * B * B * B * d4 + B * n1 +
      B * B * n2 + B * B * B * n3 =
      r0 + B * (d1 + n1 + b0) + B * B * d2 + B * B * B * d3 + B * B * B * B * d4 + B * B * n2 +
        B * B * B * n3 := by
    clear e0 e1 e2 e3 e4; grind
  rw [i₂, e1]
  have i₃ : r0 + B * (r1 + B * b1) + B * B * d2 + B * B * B * d3 + B * B * B * B * d4 +
      B * B * n2 + B * B * B * n3 =
      r0 + B * r1 + B * B * (d2 + n2 + b1) + B * B * B * d3 + B * B * B * B * d4 +
        B * B * B * n3 := by
    clear e0 e1 e2 e3 e4; grind
  rw [i₃, e2]
  have i₄ : r0 + B * r1 + B * B * (r2 + B * b2) + B * B * B * d3 + B * B * B * B * d4 +
      B * B * B * n3 =
      r0 + B * r1 + B * B * r2 + B * B * B * (d3 + n3 + b2) + B * B * B * B * d4 := by
    clear e0 e1 e2 e3 e4; grind
  rw [i₄, e3]
  have i₅ : r0 + B * r1 + B * B * r2 + B * B * B * (r3 + B * b3) + B * B * B * B * d4 =
      r0 + B * r1 + B * B * r2 + B * B * B * r3 + B * B * B * B * (d4 + 0 + b3) := by
    clear e0 e1 e2 e3 e4; grind
  rw [i₅, e4]
  clear e0 e1 e2 e3 e4; grind

omit F in
theorem fix5_spec (m0 m1 m2 m3 : L) (t : L × L × L × L × L)
    (ht : v5 (A := A) t < 2 * v4 (A := A) (m0, m1, m2, m3)) :
    v5 (A := A) (fix5 (A := A) m0 m1 m2 m3 t) < v4 (A := A) (m0, m1, m2, m3) ∧
      v5 (A := A) (fix5 (A := A) m0 m1 m2 m3 t) % v4 (A := A) (m0, m1, m2, m3) =
        v5 (A := A) t % v4 (A := A) (m0, m1, m2, m3) := by
  obtain ⟨t0, t1, t2, t3, t4⟩ := t
  unfold fix5
  dsimp only
  have e0 := R.val_subC (A := A) t0 m0 R.zero
  generalize R.subC t0 m0 R.zero = d0 at *
  have e1 := R.val_subC (A := A) t1 m1 d0.2
  generalize R.subC t1 m1 d0.2 = d1 at *
  have e2 := R.val_subC (A := A) t2 m2 d1.2
  generalize R.subC t2 m2 d1.2 = d2 at *
  have e3 := R.val_subC (A := A) t3 m3 d2.2
  generalize R.subC t3 m3 d2.2 = d3 at *
  have e4 := R.val_subC (A := A) t4 R.zero d3.2
  generalize R.subC t4 R.zero d3.2 = d4 at *
  have hd4 := LA.val_lt d4.1
  have hd3 := LA.val_lt d3.1
  have hd2 := LA.val_lt d2.1
  have hd1 := LA.val_lt d1.1
  have hd0 := LA.val_lt d0.1
  rw [R.val_zero] at e0 e4
  have key := subChain5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e0 e1 e2 e3 e4
  split
  · rename_i hb
    rw [R.eqB_iff, R.val_zero] at hb
    simp only [v5, v4] at ht key ⊢
    rw [hb, Nat.mul_zero, Nat.add_zero] at key
    generalize 2 ^ LA.w = B at *
    generalize LA.val m0 + B * LA.val m1 + B * B * LA.val m2 + B * B * B * LA.val m3 = M at *
    generalize LA.val t0 + B * LA.val t1 + B * B * LA.val t2 + B * B * B * LA.val t3 +
      B * B * B * B * LA.val t4 = T at *
    generalize LA.val d0.1 + B * LA.val d1.1 + B * B * LA.val d2.1 + B * B * B * LA.val d3.1 +
      B * B * B * B * LA.val d4.1 = D at *
    refine ⟨by lia, ?_⟩
    rw [show T = D + M by lia, Nat.add_mod_right]
  · rename_i hb
    refine ⟨?_, rfl⟩
    have hb' : LA.val d4.2 ≠ 0 := fun h => hb (by rw [R.eqB_iff, R.val_zero, h])
    simp only [v5, v4] at ht key ⊢
    generalize 2 ^ LA.w = B at *
    generalize LA.val m0 + B * LA.val m1 + B * B * LA.val m2 + B * B * B * LA.val m3 = M at *
    generalize LA.val t0 + B * LA.val t1 + B * B * LA.val t2 + B * B * B * LA.val t3 +
      B * B * B * B * LA.val t4 = T at *
    have hD : LA.val d0.1 + B * LA.val d1.1 + B * B * LA.val d2.1 + B * B * B * LA.val d3.1 +
        B * B * B * B * LA.val d4.1 < B * B * B * B * B := by
      have a₁ : LA.val d0.1 + B * LA.val d1.1 < B * B := by
        have : B * LA.val d1.1 + B ≤ B * B := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hd1
        lia
      have a₂ : LA.val d0.1 + B * LA.val d1.1 + B * B * LA.val d2.1 < B * B * B := by
        have : B * B * LA.val d2.1 + B * B ≤ B * B * B := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hd2
        lia
      have a₃ : LA.val d0.1 + B * LA.val d1.1 + B * B * LA.val d2.1 + B * B * B * LA.val d3.1 <
          B * B * B * B := by
        have : B * B * B * LA.val d3.1 + B * B * B ≤ B * B * B * B := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hd3
        lia
      have : B * B * B * B * LA.val d4.1 + B * B * B * B ≤ B * B * B * B * B := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hd4
      lia
    have : B * B * B * B * B ≤ B * B * B * B * B * LA.val d4.2 := Nat.le_mul_of_pos_right _ (by lia)
    lia

/-- The five limbs of `r` over the five limbs of `x`. -/
@[inline] public def write5 (x : A) (r : L × L × L × L × L) (hx : LA.size x = 5) : A :=
  R.uset (R.uset (R.uset (R.uset (R.uset x 0 r.1 (by rw [hx]; decide)) 1 r.2.1
    (by rw [R.size_uset, hx]; simp)) 2 r.2.2.1 (by rw [R.size_uset, R.size_uset, hx]; simp))
    3 r.2.2.2.1 (by rw [R.size_uset, R.size_uset, R.size_uset, hx]; simp))
    4 r.2.2.2.2 (by rw [R.size_uset, R.size_uset, R.size_uset, R.size_uset, hx]; simp)

omit F in
theorem write5_spec (x : A) (r : L × L × L × L × L) (hx : LA.size x = 5) :
    LA.size (write5 x r hx) = 5 ∧ vA (write5 x r hx) = v5 (A := A) r := by
  have hs : LA.size (write5 x r hx) = 5 := by
    rw [write5, R.size_uset, R.size_uset, R.size_uset, R.size_uset, R.size_uset, hx]
  refine ⟨hs, ?_⟩
  rw [vA, hs, valAt_succ, valAt_succ, valAt_succ, valAt_succ, valAt_one, write5, v5]
  simp [R.get_uset]
  grind

omit R F in
private theorem val5 (x : A) (hx : LA.size x = 5) :
    vA x = v4 (A := A) (LA.get x 0, LA.get x 1, LA.get x 2, LA.get x 3) +
      2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * LA.val (LA.get x 4) := by
  rw [vA, hx, valAt_succ, valAt_succ, valAt_succ, valAt_succ, valAt_one, v4]; grind

omit R F in
/-- A residue of five limbs below `m < 2^(4w)` has its top limb zero. -/
private theorem low5 (x : A) (hx : LA.size x = 5)
    (h : vA x < 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w) :
    vA x = v4 (A := A) (LA.get x 0, LA.get x 1, LA.get x 2, LA.get x 3) := by
  have e := val5 x hx
  have : LA.val (LA.get x 4) = 0 := by
    rcases Nat.eq_zero_or_pos (LA.val (LA.get x 4)) with h' | h'
    · exact h'
    · have : 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w ≤
          2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * LA.val (LA.get x 4) :=
        Nat.le_mul_of_pos_right _ h'
      lia
  rw [e, this, Nat.mul_zero, Nat.add_zero]

/-- Montgomery's product of the four-limb residues `x` and `y`, of five limbs, over `x`. -/
@[inline] public def montMul4 (m : A) (minv : L) (x y : A) (hx : LA.size x = 5) : A :=
  write5 x (fix5 (A := A) (LA.get m 0) (LA.get m 1) (LA.get m 2) (LA.get m 3)
    (mont4 (A := A) (LA.get m 0) (LA.get m 1) (LA.get m 2) (LA.get m 3) minv (LA.get x 0)
      (LA.get x 1) (LA.get x 2) (LA.get x 3) (LA.get y 0) (LA.get y 1) (LA.get y 2) (LA.get y 3)))
    hx

omit F in
theorem montMul4_spec (m : A) (minv : L) (x y : A) (hx : LA.size x = 5) (hy : LA.size y = 5)
    (hm : LA.size m = 4) (hinv : (LA.val (LA.get m 0) * LA.val minv + 1) % 2 ^ LA.w = 0)
    (hxm : vA x < vA m) (hym : vA y < vA m) :
    vA (montMul4 m minv x y hx) < vA m ∧
      vA (montMul4 m minv x y hx) * (2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w) % vA m =
        vA x * vA y % vA m := by
  have hmv : vA m = v4 (A := A) (LA.get m 0, LA.get m 1, LA.get m 2, LA.get m 3) := by
    rw [vA, hm, valAt_succ, valAt_succ, valAt_succ, valAt_one, v4]; grind
  have hMB : vA m < 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w := by
    have := valAt_lt m 0 4
    rw [← hm, ← vA, hm] at this
    rwa [show LA.w * 4 = LA.w + LA.w + LA.w + LA.w by lia, Nat.pow_add, Nat.pow_add,
      Nat.pow_add] at this
  have hxv := low5 x hx (by lia)
  have hyv := low5 y hy (by lia)
  obtain ⟨⟨Q, hQ⟩, hb⟩ := mont4_spec (A := A) (LA.get m 0) (LA.get m 1) (LA.get m 2) (LA.get m 3)
    minv (LA.get x 0) (LA.get x 1) (LA.get x 2) (LA.get x 3) (LA.get y 0) (LA.get y 1)
    (LA.get y 2) (LA.get y 3) hinv (by rw [← hmv]; exact hMB) (by rw [← hyv, ← hmv]; exact hym)
  rw [← hxv, ← hyv, ← hmv] at hQ
  rw [← hmv] at hb
  unfold montMul4
  generalize mont4 (A := A) (LA.get m 0) (LA.get m 1) (LA.get m 2) (LA.get m 3) minv (LA.get x 0)
    (LA.get x 1) (LA.get x 2) (LA.get x 3) (LA.get y 0) (LA.get y 1) (LA.get y 2)
    (LA.get y 3) = r at hQ hb
  obtain ⟨f₁, f₂⟩ := fix5_spec (A := A) (LA.get m 0) (LA.get m 1) (LA.get m 2) (LA.get m 3) r
    (by rw [← hmv]; exact hb)
  rw [← hmv] at f₁ f₂
  rw [(write5_spec x _ hx).2]
  refine ⟨f₁, ?_⟩
  rw [Nat.mul_mod, f₂, ← Nat.mul_mod, Nat.mul_comm, hQ, Nat.add_mul_mod_self_right]

/-! ## Montgomery's multiplication in place

Residues of `n + 1` limbs, below `m`: a product into `2 n` zeros, the rows of `redcF` on it, and
the sum of its halves written over the first operand, less `m` when it is not below it. Only the
product allocates.
-/

/-- The end of a product `t` of `2 n` limbs, in the `n + 1` limbs of `x`. -/
@[specialize] public def montFinW (m : A) (n : Nat) (minv : L) (hm : winOK m 0 n = true)
    (x t : A) : A :=
  let t := redcRows2 m n minv hm t 0 n
  let z := if h : LA.size x = n + 1 ∧ n < 4294967295 then
      R.uset x n.toUSize R.zero (by rw [toNat_toUSize'' h.2, h.1]; lia)
    else R.zeros (n + 1)
  let z := sumK z t n n t 0 n
  if ltWin z 0 (n + 1) m 0 n then z else subIntoK z 0 (n + 1) m 0 n

theorem montFinW_spec (m : A) (n : Nat) (minv : L) (hm : winOK m 0 n = true)
    (hmn : LA.size m = n) (hn2 : 2 * n < 4294967295)
    (hinv : (LA.val (LA.get m 0) * LA.val minv + 1) % 2 ^ LA.w = 0) (x t : A)
    (hts : LA.size t = 2 * n) (ht : valAt t 0 (2 * n) < vA m * 2 ^ (LA.w * n)) :
    LA.size (montFinW m n minv hm x t) = n + 1 ∧
      valAt (montFinW m n minv hm x t) 0 (n + 1) < vA m ∧
      valAt (montFinW m n minv hm x t) 0 (n + 1) * 2 ^ (LA.w * n) % vA m =
        valAt t 0 (2 * n) % vA m := by
  have hmv : valAt m 0 n = vA m := by rw [vA, hmn]
  have hMB : vA m < 2 ^ (LA.w * n) := by rw [← hmv]; exact valAt_lt m 0 n
  obtain ⟨l₁, Q, hQ, hV⟩ := redcRows2_spec m n minv hm hmn hn2 hinv _ ht n 0 t (by lia) hts
    ⟨0, by rw [Nat.mul_zero, Nat.pow_zero]; exact Nat.one_pos, by
      rw [Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.sub_zero, valAt_zero, Nat.mul_zero,
        Nat.zero_mul]⟩
  unfold montFinW
  dsimp only
  generalize redcRows2 m n minv hm t 0 n = d at l₁ hV
  generalize hX : valAt d n n = X at hV
  generalize hY : valAt d 0 n = Y at hV
  have hXY : X + Y < 2 * vA m := by
    have : Q * vA m ≤ vA m * 2 ^ (LA.w * n) := by
      rw [Nat.mul_comm Q]; exact Nat.mul_le_mul_left _ (Nat.le_of_lt hQ)
    have : 2 ^ (LA.w * n) * (X + Y) < 2 ^ (LA.w * n) * (2 * vA m) := by
      rw [hV]; grind
    exact Nat.lt_of_mul_lt_mul_left this
  -- The limbs of the sum: `n + 1`, the top one zero.
  have hz : ∀ z : A, LA.size z = n + 1 → LA.val (LA.get z n) = 0 →
      LA.size (sumK z d n n d 0 n) = n + 1 ∧ valAt (sumK z d n n d 0 n) 0 (n + 1) = X + Y := by
    intro z h₁ h₂
    have := sumK_spec z d n n d 0 n (Nat.le_refl _) h₁ h₂
    rwa [hX, hY] at this
  obtain ⟨s₁, s₂⟩ : LA.size (sumK (if h : LA.size x = n + 1 ∧ n < 4294967295 then
      R.uset x n.toUSize R.zero (by rw [toNat_toUSize'' h.2, h.1]; lia)
    else R.zeros (n + 1)) d n n d 0 n) = n + 1 ∧ valAt (sumK (if h : LA.size x = n + 1 ∧
      n < 4294967295 then R.uset x n.toUSize R.zero (by rw [toNat_toUSize'' h.2, h.1]; lia)
    else R.zeros (n + 1)) d n n d 0 n) 0 (n + 1) = X + Y := by
    split
    · rename_i h
      apply hz
      · rw [R.size_uset, h.1]
      · rw [R.get_uset, ite_eq_left (toNat_toUSize'' h.2), R.val_zero]
    · exact hz _ (R.size_zeros _) (R.val_get_zeros _ _)
  generalize sumK _ d n n d 0 n = z at s₁ s₂
  have hcong : (X + Y) * 2 ^ (LA.w * n) % vA m = valAt t 0 (2 * n) % vA m := by
    rw [Nat.mul_comm, hV, Nat.add_mul_mod_self_right]
  split
  · rename_i hlt
    rw [ltWin_iff, s₂, hmv] at hlt
    exact ⟨s₁, by rw [s₂]; exact hlt, by rw [s₂]; exact hcong⟩
  · rename_i hlt
    rw [ltWin_iff, s₂, hmv] at hlt
    obtain ⟨w₁, w₂⟩ := subIntoK_spec z 0 (n + 1) m 0 n (by rw [s₁]; lia) (by rw [s₂, hmv]; lia)
    rw [s₂, hmv] at w₂
    refine ⟨by rw [w₁.1, s₁], by rw [w₂]; lia, ?_⟩
    rw [w₂, ← hcong, Nat.sub_mul]
    conv => rhs; rw [show (X + Y) * 2 ^ (LA.w * n) =
      ((X + Y) * 2 ^ (LA.w * n) - vA m * 2 ^ (LA.w * n)) + 2 ^ (LA.w * n) * vA m by
        have : vA m * 2 ^ (LA.w * n) ≤ (X + Y) * 2 ^ (LA.w * n) :=
          Nat.mul_le_mul_right _ (by lia)
        rw [Nat.mul_comm (2 ^ _)]; lia]
    rw [Nat.add_mul_mod_self_right]

variable [TB : Toom.ToomBase A L] [N : NttOps A L]

/-- The reduction of `redcF` modulo `m` for `opsA`, for a checked `minv`, with `R = 2^(w n)`. -/
@[specialize] public def redcOf (k : Nat) (O : ArrayOps A) (cfg : Dispatch.MulConfig)
    (div : A → A → A × A)
    (hdiv : ∀ x y, vA y ≠ 0 → vA (div x y).1 = vA x / vA y ∧ vA (div x y).2 = vA x % vA y)
    (m : A) (minv : L) (h : redcOK A (LA.get m 0) minv = true) : (opsA k O cfg div hdiv).Redc m where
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
    exact redcF_spec m _ minv rfl h t ht

/--
Montgomery's reduction modulo `m` for `opsA`, by `redcF` with `R = 2^(w n)` for the `n` limbs of
`m`, when `m` is odd (`redcOK` of `negInvL`); none otherwise.
-/
@[specialize] public def redcA (k : Nat) (O : ArrayOps A) (cfg : Dispatch.MulConfig)
    (div : A → A → A × A)
    (hdiv : ∀ x y, vA y ≠ 0 → vA (div x y).1 = vA x / vA y ∧ vA (div x y).2 = vA x % vA y)
    (m : A) : Option ((opsA k O cfg div hdiv).Redc m) :=
  let minv := negInvL A (LA.get m 0)
  if h : redcOK A (LA.get m 0) minv = true then some (redcOf k O cfg div hdiv m minv h)
  else none

end MPN.WordArray

namespace MPN.WordArray

open LimbArray

variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L] [F : WordFolds A L]
variable [TB : Toom.ToomBase A L] [N : NttOps A L]

/-- Montgomery's product of the low `n` limbs of `x` and `y`, over `x`. -/
@[specialize] public def montMulW (m : A) (n : Nat) (minv : L) (hm : winOK m 0 n = true)
    (x y : A) : A :=
  montFinW m n minv hm x (TB.mulBase (R.zeros (2 * n)) 0 x 0 n y 0 n)

/-- Montgomery's square of the low `n` limbs of `x`, over `x`. -/
@[specialize] public def montSqrW (m : A) (n : Nat) (minv : L) (hm : winOK m 0 n = true)
    (x : A) : A :=
  montFinW m n minv hm x (TB.sqrBase (R.zeros (2 * n)) 0 x 0 n)

omit R F TB N in
/-- A value of `n + 1` limbs below `2^(w n)` is in its low `n` limbs. -/
private theorem low_eq (x : A) (n : Nat) (hs : LA.size x = n + 1) (h : vA x < 2 ^ (LA.w * n)) :
    valAt x 0 n = vA x := by
  have e : vA x = valAt x 0 n + 2 ^ (LA.w * n) * valAt x n 1 := by
    rw [vA, hs, valAt_add, Nat.zero_add]
  have : valAt x n 1 = 0 := by
    rcases Nat.eq_zero_or_pos (valAt x n 1) with h' | h'
    · exact h'
    · have : 2 ^ (LA.w * n) ≤ 2 ^ (LA.w * n) * valAt x n 1 := Nat.le_mul_of_pos_right _ h'
      lia
  rw [e, this, Nat.mul_zero, Nat.add_zero]

omit F TB N in
/-- A product into `2 n` zeros by `TB`: `2 n` limbs and the product of the low `n` limbs. -/
private theorem prodW (p : A) (x y : A) (n : Nat)
    (hp : Toom.Writes p (R.zeros (2 * n)) 0 (n + n) ∧ valAt p 0 (n + n) = valAt x 0 n * valAt y 0 n) :
    LA.size p = 2 * n ∧ valAt p 0 (2 * n) = valAt x 0 n * valAt y 0 n := by
  refine ⟨by rw [hp.1.1, R.size_zeros], by rw [show 2 * n = n + n by lia]; exact hp.2⟩

omit TB N in
theorem montW_spec (m : A) (n : Nat) (minv : L) (hm : winOK m 0 n = true)
    (hmn : LA.size m = n) (hn2 : 2 * n < 4294967295)
    (hinv : (LA.val (LA.get m 0) * LA.val minv + 1) % 2 ^ LA.w = 0) (x y t : A)
    (hx : LA.size x = n + 1) (hy : LA.size y = n + 1) (hxm : vA x < vA m) (hym : vA y < vA m)
    (ht : LA.size t = 2 * n ∧ valAt t 0 (2 * n) = valAt x 0 n * valAt y 0 n) :
    vA (montFinW m n minv hm x t) < vA m ∧
      vA (montFinW m n minv hm x t) * 2 ^ (LA.w * n) % vA m = vA x * vA y % vA m := by
  have hmv : valAt m 0 n = vA m := by rw [vA, hmn]
  have hMB : vA m < 2 ^ (LA.w * n) := by rw [← hmv]; exact valAt_lt m 0 n
  rw [low_eq x n hx (by lia), low_eq y n hy (by lia)] at ht
  have hT : valAt t 0 (2 * n) < vA m * 2 ^ (LA.w * n) := by
    rw [ht.2]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hxm (Nat.le_of_lt hym) (by lia))
      (Nat.mul_le_mul_left _ (Nat.le_of_lt hMB))
  obtain ⟨f₁, f₂, f₃⟩ := montFinW_spec m n minv hm hmn hn2 hinv x t ht.1 hT
  have e : vA (montFinW m n minv hm x t) = valAt (montFinW m n minv hm x t) 0 (n + 1) := by
    rw [vA, f₁]
  rw [e, f₃, ht.2]
  exact ⟨f₂, rfl⟩

/--
Montgomery's product for `montA`: `montMul2`, `montMul3`, `montMul4` on two to four limbs,
`montMulW` on `n + 1` limbs, else `fb`.
-/
@[inline] public def montMulSel (m : A) (n : Nat) (minv : L) (hm : winOK m 0 n = true)
    (fb : A → A → A) (x y : A) : A :=
  if h2 : n = 2 ∧ LA.size x = 3 ∧ LA.size y = 3 then montMul2 m minv x y h2.2.1
  else if h3 : n = 3 ∧ LA.size x = 4 ∧ LA.size y = 4 then montMul3 m minv x y h3.2.1
  else if h4 : n = 4 ∧ LA.size x = 5 ∧ LA.size y = 5 then montMul4 m minv x y h4.2.1
  else if LA.size x = n + 1 ∧ LA.size y = n + 1 then montMulW m n minv hm x y
  else fb x y

/--
Montgomery's square for `montA`: `montMul2`, `montMul3`, `montMul4` on two to four limbs,
`montSqrW` on `n + 1` limbs, else `fb`.
-/
@[inline] public def montSqrSel (m : A) (n : Nat) (minv : L) (hm : winOK m 0 n = true)
    (fb : A → A) (x : A) : A :=
  if h2 : n = 2 ∧ LA.size x = 3 then montMul2 m minv x x h2.2
  else if h3 : n = 3 ∧ LA.size x = 4 then montMul3 m minv x x h3.2
  else if h4 : n = 4 ∧ LA.size x = 5 then montMul4 m minv x x h4.2
  else if LA.size x = n + 1 then montSqrW m n minv hm x else fb x

/--
Montgomery's multiplication modulo an odd `m` for `opsA`; none for an even `m`. Below `lim` limbs,
on residues of `n + 1` limbs in place (`montMulW`, `montSqrW`); otherwise, and for operands of
another size, by `redcOf`.
-/
@[specialize] public def montA (k : Nat) (O : ArrayOps A) (cfg : Dispatch.MulConfig)
    (div : A → A → A × A)
    (hdiv : ∀ x y, vA y ≠ 0 → vA (div x y).1 = vA x / vA y ∧ vA (div x y).2 = vA x % vA y)
    (lim : Nat) (m : A) : Option ((opsA k O cfg div hdiv).MontMul m) :=
  let n := LA.size m
  let minv := negInvL A (LA.get m 0)
  if h : redcOK A (LA.get m 0) minv = true then
    let fb := NatOps.Redc.toMont (opsA k O cfg div hdiv) (redcOf k O cfg div hdiv m minv h)
    if hw : n < lim ∧ winOK m 0 n = true ∧ 2 * n < 4294967295 then
      have hinv : (LA.val (LA.get m 0) * LA.val minv + 1) % 2 ^ LA.w = 0 := by
        simp only [redcOK, beq_iff_eq, R.val_add, R.val_mul, R.val_one] at h
        rwa [Nat.mod_add_mod] at h
      have eB : (opsA k O cfg div hdiv).B ^ n = 2 ^ (LA.w * n) := by
        show (2 ^ LA.w) ^ n = _
        rw [Nat.pow_mul]
      some {
        n := n
        mul := montMulSel m n minv hw.2.1 fb.mul
        sqr := montSqrSel m n minv hw.2.1 fb.sqr
        toM := fun x => addIntoK (R.zeros (n + 1)) 0 (n + 1) (fb.toM x) 0 (LA.size (fb.toM x))
        pow := NatOps.powWith (montSqrSel m n minv hw.2.1 fb.sqr) (montMulSel m n minv hw.2.1 fb.mul)
        pow_eq := fun _ _ _ => rfl
        mul_spec := fun x y hx hy => by
          unfold montMulSel
          split
          · rename_i h2
            have e2 : (opsA k O cfg div hdiv).B ^ n = 2 ^ LA.w * 2 ^ LA.w := by
              show (2 ^ LA.w) ^ n = _; rw [h2.1, Nat.pow_two]
            rw [e2]
            exact montMul2_spec m minv x y h2.2.1 h2.2.2 h2.1 hinv hx hy
          split
          · rename_i h3
            have e3 : (opsA k O cfg div hdiv).B ^ n = 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w := by
              show (2 ^ LA.w) ^ n = _; rw [h3.1, Nat.pow_succ, Nat.pow_two]
            rw [e3]
            exact montMul3_spec m minv x y h3.2.1 h3.2.2 h3.1 hinv hx hy
          split
          · rename_i h4
            have e4 : (opsA k O cfg div hdiv).B ^ n =
                2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w := by
              show (2 ^ LA.w) ^ n = _; rw [h4.1, Nat.pow_succ, Nat.pow_succ, Nat.pow_two]
            rw [e4]
            exact montMul4_spec m minv x y h4.2.1 h4.2.2 h4.1 hinv hx hy
          split
          · rename_i hs
            rw [eB]
            exact montW_spec m n minv hw.2.1 rfl hw.2.2 hinv x y _ hs.1 hs.2 hx hy
              (prodW _ x y n (TB.mulBase_spec _ 0 x 0 n y 0 n (by rw [R.size_zeros]; lia)))
          · exact fb.mul_spec x y hx hy
        sqr_spec := fun x hx => by
          unfold montSqrSel
          split
          · rename_i h2
            have e2 : (opsA k O cfg div hdiv).B ^ n = 2 ^ LA.w * 2 ^ LA.w := by
              show (2 ^ LA.w) ^ n = _; rw [h2.1, Nat.pow_two]
            rw [e2]
            exact montMul2_spec m minv x x h2.2 h2.2 h2.1 hinv hx hx
          split
          · rename_i h3
            have e3 : (opsA k O cfg div hdiv).B ^ n = 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w := by
              show (2 ^ LA.w) ^ n = _; rw [h3.1, Nat.pow_succ, Nat.pow_two]
            rw [e3]
            exact montMul3_spec m minv x x h3.2 h3.2 h3.1 hinv hx hx
          split
          · rename_i h4
            have e4 : (opsA k O cfg div hdiv).B ^ n =
                2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w * 2 ^ LA.w := by
              show (2 ^ LA.w) ^ n = _; rw [h4.1, Nat.pow_succ, Nat.pow_succ, Nat.pow_two]
            rw [e4]
            exact montMul4_spec m minv x x h4.2 h4.2 h4.1 hinv hx hx
          split
          · rename_i hs
            rw [eB]
            exact montW_spec m n minv hw.2.1 rfl hw.2.2 hinv x x _ hs hs hx hx
              (prodW _ x x n (TB.sqrBase_spec _ 0 x 0 n (by rw [R.size_zeros]; lia)))
          · exact fb.sqr_spec x hx
        toM_spec := fun x hm => by
          have ⟨t₁, t₂⟩ := fb.toM_spec x hm
          have hz : valAt (R.zeros (n + 1)) 0 (n + 1) = 0 :=
            valAt_eq_zero _ fun i _ _ => R.val_get_zeros _ _
          have hMB : vA m < 2 ^ (LA.w * n) := by
            have := valAt_lt m 0 n; rwa [← vA] at this
          have hfit : vA (fb.toM x) < 2 ^ (LA.w * (n + 1)) := by
            have : 2 ^ (LA.w * n) ≤ 2 ^ (LA.w * (n + 1)) :=
              Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by lia))
            change vA (fb.toM x) < vA m at t₁; lia
          obtain ⟨w₁, w₂⟩ := addIntoK_spec (R.zeros (n + 1)) 0 (n + 1) (fb.toM x) 0
            (LA.size (fb.toM x)) (by rw [R.size_zeros]; lia) (by rw [hz, Nat.zero_add]; exact hfit)
          rw [hz, Nat.zero_add] at w₂
          have e : vA (addIntoK (R.zeros (n + 1)) 0 (n + 1) (fb.toM x) 0
              (LA.size (fb.toM x))) = vA (fb.toM x) := by
            rw [vA, w₁.1, R.size_zeros, w₂]
          change vA _ < vA m ∧ vA _ % vA m = _
          rw [e]; exact ⟨t₁, t₂⟩ }
    else some fb
  else none

end MPN.WordArray
