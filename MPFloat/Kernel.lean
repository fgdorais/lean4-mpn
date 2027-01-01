/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPFloat.Spec

/-!
# The rounding kernel

Every operation of `GFloat` computes an integer `M` and an exponent `E` with the exact magnitude `v`
in `[M 2ᴱ, (M + 1) 2ᴱ)`, and a sticky bit that says whether `v` is above `M 2ᴱ`, and then calls
`roundNat` (on `GNat`, `GFloat.roundMag`), which keeps the top `p` bits of `M` and rounds them by
the next bit and the rest. When the sticky bit is set, `M` must have at least `p + 1` bits, so that
the midpoint between the two floats around `v` is a multiple of `2ᴱ`, which the sticky bit compares
exactly with `v`.

`roundNat_spec` proves that the result is the correct rounding (`FloatSpec.PosRounds`) and that
the returned ordering is the ternary value, the comparison of the result with `v`.
-/

namespace MPN

namespace FloatSpec

/-! ### Powers of two -/

public theorem pow2_pos (e : Int) : 0 < pow2 e := Rat.zpow_pos (by decide)

public theorem pow2_ne_zero (e : Int) : pow2 e ≠ 0 := Rat.ne_of_gt (pow2_pos e)

public theorem pow2_add (a b : Int) : pow2 (a + b) = pow2 a * pow2 b :=
  Rat.zpow_add (by decide) a b

public theorem pow2_natCast (n : Nat) : pow2 n = ((2 ^ n : Nat) : Rat) := by
  rw [pow2, Rat.zpow_natCast, Rat.natCast_pow]; rfl

/-- A multiple of `2ᴱ⁺ˢ` as a multiple of `2ᴱ`. -/
public theorem natCast_mul_pow2_add (a s : Nat) (E : Int) :
    (a : Rat) * pow2 (E + s) = ((a * 2 ^ s : Nat) : Rat) * pow2 E := by
  rw [pow2_add, pow2_natCast, Rat.natCast_mul, Rat.mul_comm (pow2 E), Rat.mul_assoc]

public theorem mul_pow2_lt_iff {a b : Rat} (E : Int) : a * pow2 E < b * pow2 E ↔ a < b :=
  Rat.mul_lt_mul_right (pow2_pos E)

public theorem mul_pow2_le_iff {a b : Rat} (E : Int) : a * pow2 E ≤ b * pow2 E ↔ a ≤ b := by
  rw [← Rat.not_lt, mul_pow2_lt_iff, Rat.not_lt]

public theorem mul_pow2_inj {a b : Rat} (E : Int) : a * pow2 E = b * pow2 E ↔ a = b := by
  constructor
  · intro h
    exact Rat.le_antisymm ((mul_pow2_le_iff E).1 (by rw [h]; exact Rat.le_refl))
      ((mul_pow2_le_iff E).1 (by rw [h]; exact Rat.le_refl))
  · intro h; rw [h]

public theorem natCast_mul_pow2_lt_iff {a b : Nat} (E : Int) :
    (a : Rat) * pow2 E < b * pow2 E ↔ a < b := by
  rw [mul_pow2_lt_iff, Rat.natCast_lt_natCast]

public theorem natCast_mul_pow2_le_iff {a b : Nat} (E : Int) :
    (a : Rat) * pow2 E ≤ b * pow2 E ↔ a ≤ b := by
  rw [mul_pow2_le_iff, Rat.natCast_le_natCast]

public theorem natCast_mul_pow2_inj {a b : Nat} (E : Int) :
    (a : Rat) * pow2 E = b * pow2 E ↔ a = b := by
  rw [mul_pow2_inj, Rat.natCast_inj]

public theorem natCast_mul_pow2_nonneg (a : Nat) (E : Int) : 0 ≤ (a : Rat) * pow2 E :=
  Rat.mul_nonneg (Rat.natCast_nonneg) (Rat.le_of_lt (pow2_pos E))

public theorem natCast_mul_pow2_pos {a : Nat} (h : 0 < a) (E : Int) : 0 < (a : Rat) * pow2 E :=
  Rat.mul_pos (Rat.natCast_pos.2 h) (pow2_pos E)

/-- Writes an integer `e` as `k + d` or `k - d` for a natural number `d`. -/
private theorem int_cases (e k : Int) : (∃ d : Nat, e = k + d) ∨ (∃ d : Nat, k = e + d ∧ 0 < d) := by
  by_cases h : k ≤ e
  · exact .inl ⟨(e - k).toNat, by lia⟩
  · exact .inr ⟨(k - e).toNat, by lia, by lia⟩

/-! ### Floats -/

public theorem isFloat_nat {p T : Nat} (h : T < 2 ^ p) (k : Int) : IsFloat p (T * pow2 k) :=
  ⟨T, k, by simpa using h, by rw [Rat.intCast_natCast]⟩

/-- A positive float as a natural number times a power of two. -/
private theorem isFloat_pos {p : Nat} {g : Rat} (hg : IsFloat p g) (h : 0 < g) :
    ∃ (a : Nat) (e : Int), a < 2 ^ p ∧ g = a * pow2 e := by
  obtain ⟨m, e, hm, rfl⟩ := hg
  have hm0 : 0 < m := by
    apply Classical.byContradiction
    intro hm0
    have : (m : Rat) ≤ 0 := Rat.intCast_nonpos.2 (by lia)
    have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt (pow2_pos e))
    rw [Rat.zero_mul] at this
    exact absurd h (Rat.not_lt.2 this)
  refine ⟨m.natAbs, e, hm, ?_⟩
  have : ((m.natAbs : Nat) : Int) = m := Int.natAbs_of_nonneg (by lia)
  rw [← Rat.intCast_natCast, this]

/--
No float of precision `p` lies strictly between `T 2ᵏ` and `(T + 1) 2ᵏ` when `T` has `p` bits: the
floats of the binade of `T 2ᵏ` are the multiples of `2ᵏ`.
-/
public theorem succ_le_of_lt {p T : Nat} (hT : 2 ^ (p - 1) ≤ T) {k : Int} {g : Rat}
    (hg : IsFloat p g) (h : T * pow2 k < g) : (T + 1 : Nat) * pow2 k ≤ g := by
  have hT0 : 0 < T := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hT
  obtain ⟨a, e, ha, rfl⟩ := isFloat_pos hg
    (by have := natCast_mul_pow2_nonneg T k; grind)
  rcases int_cases e k with ⟨d, rfl⟩ | ⟨d, rfl, hd⟩
  · rw [natCast_mul_pow2_add] at *
    rw [natCast_mul_pow2_lt_iff] at h
    rw [natCast_mul_pow2_le_iff]
    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have := Nat.mul_le_mul_left (T + 1) this
    lia
  · rw [natCast_mul_pow2_add, natCast_mul_pow2_lt_iff] at h
    have h2 : 2 ≤ 2 ^ d := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) hd
      simpa using this
    have := Nat.mul_le_mul hT h2
    have hp : 2 ^ (p - 1) * 2 ≥ 2 ^ p := by
      rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by lia)
    lia

/-- `(T + 1) 2ᵏ` is a float when `T < 2ᵖ`, at the next exponent when `T + 1 = 2ᵖ`. -/
public theorem isFloat_succ {p T : Nat} (hp : 0 < p) (h : T < 2 ^ p) (k : Int) :
    IsFloat p ((T + 1 : Nat) * pow2 k) := by
  by_cases h' : T + 1 < 2 ^ p
  · exact isFloat_nat h' k
  · have hT : T + 1 = 2 ^ (p - 1) * 2 ^ 1 := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hp]; lia
    have : ((T + 1 : Nat) : Rat) * pow2 k = ((2 ^ (p - 1) : Nat) : Rat) * pow2 (k + (1 : Nat)) := by
      rw [natCast_mul_pow2_add, hT]
    rw [this]
    exact isFloat_nat (Nat.pow_lt_pow_right (by decide) (by lia)) _

/--
A float `T 2ᵏ` with `T` of `p` bits is a float of precision `p - 1` exactly when `T` is even: this is
the "even significand" of the rule of ties to even.
-/
public theorem isFloat_pred_iff {p T : Nat} (hT : 2 ^ (p - 1) ≤ T) (hTp : T < 2 ^ p) (k : Int) :
    IsFloat (p - 1) (T * pow2 k) ↔ T % 2 = 0 := by
  have hT0 : 0 < T := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hT
  have hp : 0 < p := by
    apply Classical.byContradiction; intro h
    have : p = 0 := by lia
    subst this; simp at hT hTp; lia
  constructor
  · intro hg
    obtain ⟨a, e, ha, hae⟩ := isFloat_pos hg (natCast_mul_pow2_pos hT0 k)
    rcases int_cases e k with ⟨d, rfl⟩ | ⟨d, rfl, hd⟩
    · rw [natCast_mul_pow2_add, natCast_mul_pow2_inj] at hae
      cases d with
      | zero => simp at hae; lia
      | succ d =>
        rw [hae, Nat.pow_succ, ← Nat.mul_assoc]; simp
    · rw [natCast_mul_pow2_add, natCast_mul_pow2_inj] at hae
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have := Nat.mul_le_mul_left T this
      lia
  · intro he
    have h2 : T = T / 2 * 2 ^ 1 := by lia
    have : (T : Rat) * pow2 k = ((T / 2 : Nat) : Rat) * pow2 (k + (1 : Nat)) := by
      rw [natCast_mul_pow2_add, ← h2]
    rw [this]
    apply isFloat_nat
    have : 2 ^ p = 2 ^ (p - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; lia
    lia

/-! ### Rounding of a positive value between two consecutive floats -/

public theorem isDown_of_lt {p T : Nat} (hT : 2 ^ (p - 1) ≤ T) (hTp : T < 2 ^ p) {c : Cut} {k : Int}
    (h1 : c.cmp (T * pow2 k) ≠ .gt) (h2 : c.cmp ((T + 1 : Nat) * pow2 k) = .gt) :
    IsDown p c (T * pow2 k) := by
  refine ⟨isFloat_nat hTp k, h1, fun g hg hcg => ?_⟩
  apply Rat.not_lt.1
  intro hlt
  exact hcg (c.gt_of_le _ _ (succ_le_of_lt hT hg hlt) h2)

public theorem isUp_of_lt {p T : Nat} (hp : 0 < p) (hT : 2 ^ (p - 1) ≤ T) (hTp : T < 2 ^ p)
    {c : Cut} {k : Int} (h1 : c.cmp (T * pow2 k) = .lt)
    (h2 : c.cmp ((T + 1 : Nat) * pow2 k) ≠ .lt) : IsUp p c ((T + 1 : Nat) * pow2 k) := by
  refine ⟨isFloat_succ hp hTp k, h2, fun g hg hcg => ?_⟩
  apply Rat.not_lt.1
  intro hlt
  have : g ≤ T * pow2 k := by
    apply Rat.not_lt.1
    intro h
    exact absurd (succ_le_of_lt hT hg h) (Rat.not_le.2 hlt)
  exact hcg (c.lt_of_le _ _ this h1)

public theorem isDown_of_eq {p : Nat} {c : Cut} {f : Rat} (hf : IsFloat p f) (h : c.cmp f = .eq) :
    IsDown p c f := by
  refine ⟨hf, by rw [h]; decide, fun g _ hcg => ?_⟩
  apply Rat.not_lt.1
  intro hlt
  exact hcg (c.gt_of_lt hlt (by rw [h]; decide))

public theorem isUp_of_eq {p : Nat} {c : Cut} {f : Rat} (hf : IsFloat p f) (h : c.cmp f = .eq) :
    IsUp p c f := by
  refine ⟨hf, by rw [h]; decide, fun g _ hcg => ?_⟩
  apply Rat.not_lt.1
  intro hlt
  exact hcg (c.lt_of_lt hlt (by rw [h]; decide))

public theorem isNearest_of_eq {p : Nat} {c : Cut} {f : Rat} (hf : IsFloat p f)
    (h : c.cmp f = .eq) : IsNearest p c f := by
  refine ⟨f, f, isDown_of_eq hf h, isUp_of_eq hf h, ?_⟩
  have : (f + f) / 2 = f := by grind
  rw [this, h]
  exact ⟨fun _ => rfl, fun _ => rfl⟩

/-! ### The kernel on natural numbers -/

/--
The rounding of a magnitude in `[M 2ᴱ, (M + 1) 2ᴱ)`, above `M 2ᴱ` when `sticky`, to `p` bits:
`(T, k, o)` with the result `T 2ᵏ` and the ternary value `o`. `dir` is `some true` to round up,
`some false` down and `none` to the nearest. `T` has exactly `p` bits.
-/
@[expose] public def roundNat (dir : Option Bool) (p M : Nat) (E : Int) (sticky : Bool) :
    Nat × Int × Ordering :=
  let n := M.log2 + 1
  if n ≤ p then
    (M * 2 ^ (p - n), E - (p - n : Nat), if sticky then .lt else .eq)
  else
    let s := n - p
    let T := M / 2 ^ s
    let L := M % 2 ^ s
    let half := 2 ^ (s - 1)
    let inexact := L != 0 || sticky
    let up := match dir with
      | some true => inexact
      | some false => false
      | none => decide (half < L) || (L == half && (sticky || T % 2 == 1))
    if up then
      if T + 1 = 2 ^ p then (2 ^ (p - 1), E + s + 1, .gt) else (T + 1, E + s, .gt)
    else (T, E + s, if inexact then .lt else .eq)

/-- The direction of rounding in `roundNat` when `M` has more than `p` bits. -/
@[expose] public def roundUp (dir : Option Bool) (T L half : Nat) (sticky : Bool) : Bool :=
  match dir with
  | some true => L != 0 || sticky
  | some false => false
  | none => decide (half < L) || (L == half && (sticky || T % 2 == 1))

public theorem roundNat_of_le {dir : Option Bool} {p M : Nat} {E : Int} {sticky : Bool}
    (h : M.log2 + 1 ≤ p) :
    roundNat dir p M E sticky =
      (M * 2 ^ (p - (M.log2 + 1)), E - (p - (M.log2 + 1) : Nat), if sticky then .lt else .eq) := by
  simp only [roundNat, h, ↓reduceIte]

public theorem roundNat_of_lt {dir : Option Bool} {p M : Nat} {E : Int} {sticky : Bool}
    (h : p < M.log2 + 1) :
    roundNat dir p M E sticky =
      let s := M.log2 + 1 - p
      let T := M / 2 ^ s
      let L := M % 2 ^ s
      if roundUp dir T L (2 ^ (s - 1)) sticky then
        if T + 1 = 2 ^ p then (2 ^ (p - 1), E + s + 1, .gt) else (T + 1, E + s, .gt)
      else (T, E + s, if L != 0 || sticky then .lt else .eq) := by
  simp only [roundNat, Nat.not_le.2 h, ↓reduceIte]
  rcases dir with _ | ⟨_ | _⟩ <;> rfl

/-- The result of `PosRounds` for a direction. -/
@[expose] public def DirRounds (dir : Option Bool) (p : Nat) (c : Cut) (f : Rat) : Prop :=
  match dir with
  | none => IsNearest p c f
  | some false => IsDown p c f
  | some true => IsUp p c f

public theorem posRounds_iff (m : RoundMode) (p : Nat) (c : Cut) (f : Rat) :
    PosRounds m p c f ↔ DirRounds m.dirPos p c f := by
  cases m <;> rfl

private theorem log2_bounds {M : Nat} (hM : 0 < M) :
    2 ^ (M.log2 + 1 - 1) ≤ M ∧ M < 2 ^ (M.log2 + 1) :=
  ⟨by simpa using Nat.log2_self_le (Nat.pos_iff_ne_zero.1 hM), Nat.lt_log2_self⟩

/--
The kernel is correct: for a positive value in `[M 2ᴱ, (M + 1) 2ᴱ)`, equal to `M 2ᴱ` unless
`sticky`, and `M` of more than `p` bits when `sticky`, `roundNat` returns the rounding of the value
in the direction `dir`, with `p` bits, and its comparison with the value.
-/
public theorem roundNat_spec (dir : Option Bool) {p : Nat} (hp : 0 < p) {c : Cut} {M : Nat}
    (hM : 0 < M) {E : Int} {sticky : Bool}
    (hlo : c.cmp (M * pow2 E) = if sticky then .lt else .eq)
    (hhi : sticky = true → c.cmp ((M + 1 : Nat) * pow2 E) = .gt)
    (hbits : sticky = true → 2 ^ p ≤ M) :
    DirRounds dir p c ((roundNat dir p M E sticky).1 * pow2 (roundNat dir p M E sticky).2.1) ∧
    (roundNat dir p M E sticky).2.2 =
      c.cmp ((roundNat dir p M E sticky).1 * pow2 (roundNat dir p M E sticky).2.1) ∧
    2 ^ (p - 1) ≤ (roundNat dir p M E sticky).1 ∧ (roundNat dir p M E sticky).1 < 2 ^ p := by
  obtain ⟨hlM, hMl⟩ := log2_bounds hM
  -- The value is above `M 2ᴱ` only when `sticky`, and below `(M + 1) 2ᴱ`.
  have hnotgt : c.cmp (M * pow2 E) ≠ .gt := by rw [hlo]; split <;> decide
  have hsucc : c.cmp ((M + 1 : Nat) * pow2 E) = .gt := by
    cases sticky
    · apply c.gt_of_lt ((natCast_mul_pow2_lt_iff E).2 (Nat.lt_succ_self M))
      rw [hlo]; decide
    · exact hhi rfl
  by_cases hn : M.log2 + 1 ≤ p
  · -- Exact: `M` fits in `p` bits.
    rw [roundNat_of_le hn]
    have hs : sticky = false := by
      cases sticky
      · rfl
      · have h1 := hbits rfl
        have h2 := Nat.pow_le_pow_right (n := 2) (by decide) hn
        exact absurd (Nat.lt_of_lt_of_le hMl h2) (Nat.not_lt.2 h1)
    subst hs
    simp only [Bool.false_eq_true, ↓reduceIte] at hlo ⊢
    have hval : ((M * 2 ^ (p - (M.log2 + 1)) : Nat) : Rat) * pow2 (E - (p - (M.log2 + 1) : Nat)) =
        M * pow2 E := by
      rw [← natCast_mul_pow2_add, Int.sub_add_cancel]
    have hpow : 2 ^ (M.log2 + 1) * 2 ^ (p - (M.log2 + 1)) = 2 ^ p := by
      rw [← Nat.pow_add]; congr 1; lia
    have hpow' : 2 ^ (M.log2 + 1 - 1) * 2 ^ (p - (M.log2 + 1)) = 2 ^ (p - 1) := by
      rw [← Nat.pow_add]; congr 1; lia
    have hT : M * 2 ^ (p - (M.log2 + 1)) < 2 ^ p := by
      rw [← hpow]; exact Nat.mul_lt_mul_of_pos_right hMl (Nat.two_pow_pos _)
    have hT' : 2 ^ (p - 1) ≤ M * 2 ^ (p - (M.log2 + 1)) := by
      rw [← hpow']; exact Nat.mul_le_mul_right _ hlM
    rw [hval]
    have hf : IsFloat p (M * pow2 E) := by
      rw [← hval]; exact isFloat_nat hT _
    refine ⟨?_, hlo.symm, hT', hT⟩
    rcases dir with _ | ⟨_ | _⟩
    · exact isNearest_of_eq hf hlo
    · exact isDown_of_eq hf hlo
    · exact isUp_of_eq hf hlo
  · -- Rounding: `M = T 2ˢ + L` with `T` of `p` bits.
    have hn' : p < M.log2 + 1 := Nat.lt_of_not_le hn
    rw [roundNat_of_lt hn']
    dsimp only
    generalize hs : M.log2 + 1 - p = s
    have hs1 : 1 ≤ s := by lia
    have hMs : 2 ^ s * (M / 2 ^ s) + M % 2 ^ s = M := Nat.div_add_mod M (2 ^ s)
    generalize hT : M / 2 ^ s = T at hMs
    generalize hL : M % 2 ^ s = L at hMs
    have hLs : L < 2 ^ s := by rw [← hL]; exact Nat.mod_lt _ (Nat.two_pow_pos s)
    have h2s : 2 ^ s = 2 * 2 ^ (s - 1) := by
      rw [← Nat.pow_succ']; congr 1; lia
    have hps : 2 ^ p * 2 ^ s = 2 ^ (M.log2 + 1) := by rw [← Nat.pow_add]; congr 1; lia
    have hps' : 2 ^ (p - 1) * 2 ^ s = 2 ^ (M.log2 + 1 - 1) := by
      rw [← Nat.pow_add]; congr 1; lia
    have hTp : T < 2 ^ p := by
      rw [← hT, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), hps]; exact hMl
    have hTl : 2 ^ (p - 1) ≤ T := by
      rw [← hT, Nat.le_div_iff_mul_le (Nat.two_pow_pos s), hps']; exact hlM
    -- The floats around the value and their midpoint, as multiples of `2ᴱ`.
    have hd : (T : Rat) * pow2 (E + s) = ((T * 2 ^ s : Nat) : Rat) * pow2 E :=
      natCast_mul_pow2_add T s E
    have hu : ((T + 1 : Nat) : Rat) * pow2 (E + s) = (((T + 1) * 2 ^ s : Nat) : Rat) * pow2 E :=
      natCast_mul_pow2_add (T + 1) s E
    have hmid : ((T : Rat) * pow2 (E + s) + ((T + 1 : Nat) : Rat) * pow2 (E + s)) / 2 =
        ((T * 2 ^ s + 2 ^ (s - 1) : Nat) : Rat) * pow2 E := by
      rw [hd, hu, ← Rat.add_mul]
      have : ((T * 2 ^ s : Nat) : Rat) + (((T + 1) * 2 ^ s : Nat) : Rat) =
          2 * ((T * 2 ^ s + 2 ^ (s - 1) : Nat) : Rat) := by
        have : T * 2 ^ s + (T + 1) * 2 ^ s = 2 * (T * 2 ^ s + 2 ^ (s - 1)) := by
          rw [h2s]; grind
        rw [← Rat.natCast_add, this, Rat.natCast_mul]; rfl
      rw [this]; grind
    have hdu : c.cmp (((T + 1 : Nat) : Rat) * pow2 (E + s)) = .gt := by
      rw [hu]
      apply c.gt_of_le _ _ _ hsucc
      rw [natCast_mul_pow2_le_iff]; grind
    have hdlt : (L != 0 || sticky) = true → c.cmp ((T : Rat) * pow2 (E + s)) = .lt := by
      intro hi
      rw [hd]
      by_cases hL0 : L = 0
      · have hst : sticky = true := by simpa [hL0] using hi
        subst hst
        have : T * 2 ^ s = M := by lia
        rw [this, hlo]; rfl
      · apply c.lt_of_lt _ hnotgt
        rw [natCast_mul_pow2_lt_iff]; lia
    have hdeq : (L != 0 || sticky) = false → c.cmp ((T : Rat) * pow2 (E + s)) = .eq := by
      intro hi
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hi
      obtain ⟨hL0, hst⟩ := hi
      subst hst
      rw [hd]
      have : T * 2 ^ s = M := by lia
      rw [this, hlo]; rfl
    have hdng : c.cmp ((T : Rat) * pow2 (E + s)) ≠ .gt := by
      cases hi : (L != 0 || sticky)
      · rw [hdeq hi]; decide
      · rw [hdlt hi]; decide
    -- The result, as `d` or `u`.
    have hup : ∀ b : Bool,
        (if b then
          (if T + 1 = 2 ^ p then ((2 ^ (p - 1) : Nat), E + s + 1, Ordering.gt)
          else (T + 1, E + s, Ordering.gt))
        else (T, E + s, if (L != 0 || sticky) then Ordering.lt else Ordering.eq)) =
        (if b then
          (if T + 1 = 2 ^ p then ((2 ^ (p - 1) : Nat), E + s + 1, Ordering.gt)
          else (T + 1, E + s, Ordering.gt))
        else (T, E + s, if (L != 0 || sticky) then Ordering.lt else Ordering.eq)) := fun _ => rfl
    clear hup
    have hres_up : ∀ r : Nat × Int × Ordering,
        r = (if T + 1 = 2 ^ p then ((2 ^ (p - 1) : Nat), E + s + 1, Ordering.gt)
          else (T + 1, E + s, Ordering.gt)) →
        (r.1 : Rat) * pow2 r.2.1 = ((T + 1 : Nat) : Rat) * pow2 (E + s) ∧ r.2.2 = .gt ∧
          2 ^ (p - 1) ≤ r.1 ∧ r.1 < 2 ^ p := by
      intro r hr
      split at hr
      · subst hr
        refine ⟨?_, rfl, Nat.le_refl _, Nat.pow_lt_pow_right (by decide) (by lia)⟩
        have : E + s + 1 = (E + s) + (1 : Nat) := by lia
        rw [this, natCast_mul_pow2_add, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp,
          ← ‹T + 1 = 2 ^ p›]
      · subst hr
        exact ⟨rfl, rfl, by lia, by lia⟩
    split
    · -- Rounded up.
      rename_i hupb
      obtain ⟨hv, ho, hn1, hn2⟩ := hres_up _ rfl
      rw [hv, ho, hdu]
      refine ⟨?_, rfl, hn1, hn2⟩
      have hi : (L != 0 || sticky) = true := by
        rcases dir with _ | ⟨_ | _⟩ <;> simp only [roundUp] at hupb
        · cases hi : (L != 0 || sticky)
          · simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hi
            obtain ⟨hL0, hst⟩ := hi
            subst hL0 hst
            simp at hupb
            have := Nat.two_pow_pos (s - 1)
            lia
          · rfl
        · simp at hupb
        · exact hupb
      have hdl := hdlt hi
      have hU := isUp_of_lt hp hTl hTp hdl (by rw [hdu]; decide)
      rcases dir with _ | ⟨_ | _⟩
      · refine ⟨_, _, isDown_of_lt hTl hTp hdng hdu, hU, ?_⟩
        rw [hmid]
        simp only [roundUp, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hupb
        rcases hupb with hlt | ⟨heq, hst⟩
        · have : c.cmp (((T * 2 ^ s + 2 ^ (s - 1) : Nat) : Rat) * pow2 E) = .lt :=
            c.lt_of_lt ((natCast_mul_pow2_lt_iff E).2 (by lia)) hnotgt
          rw [this]
        · have : T * 2 ^ s + 2 ^ (s - 1) = M := by lia
          rw [this, hlo]
          cases sticky
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun h => ?_, fun _ => by trivial⟩
            have := (isFloat_pred_iff hTl hTp (E + s)).1 h
            simp at hst; lia
          · rfl
      · simp [roundUp] at hupb
      · exact hU
    · -- Rounded down.
      rename_i hupb
      refine ⟨?_, ?_, hTl, hTp⟩
      · rcases dir with _ | ⟨_ | _⟩
        · cases hi : (L != 0 || sticky)
          · exact isNearest_of_eq (isFloat_nat hTp _) (hdeq hi)
          · refine ⟨_, _, isDown_of_lt hTl hTp hdng hdu,
              isUp_of_lt hp hTl hTp (hdlt hi) (by rw [hdu]; decide), ?_⟩
            rw [hmid]
            simp only [roundUp, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
              not_or, not_and, Bool.not_eq_true] at hupb
            obtain ⟨hnl, hne⟩ := hupb
            by_cases hLh : L = 2 ^ (s - 1)
            · have hb := hne hLh
              obtain ⟨hst, hodd⟩ := hb
              subst hst
              have : T * 2 ^ s + 2 ^ (s - 1) = M := by lia
              rw [this, hlo]
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨fun _ => trivial, fun h => absurd ((isFloat_pred_iff hTl hTp (E + s)).2 ?_) h⟩
              simp at hodd; lia
            · have : c.cmp (((T * 2 ^ s + 2 ^ (s - 1) : Nat) : Rat) * pow2 E) = .gt :=
                c.gt_of_le _ _ ((natCast_mul_pow2_le_iff E).2 (by lia)) hsucc
              rw [this]
        · exact isDown_of_lt hTl hTp hdng hdu
        · simp only [roundUp, Bool.not_eq_true] at hupb
          exact isUp_of_eq (isFloat_nat hTp _) (hdeq hupb)
      · cases hi : (L != 0 || sticky)
        · rw [hdeq hi]; rfl
        · rw [hdlt hi]; rfl

end FloatSpec

end MPN
