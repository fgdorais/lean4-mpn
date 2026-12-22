/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Generic.PowMod

/-!
# Lucas sequences

`Prime.lucas P Q k` is `(Uₖ, Vₖ)`, the Lucas sequences of `P` and `Q`, by their recurrence, with
the identities that the fast ladders need (`lucas_succ`, `lucas_double`, `lucas_odd`).

`NatOps.lucasV` computes `(V_d, V_(d+1), Qᵈ)` for `P = 1` modulo an odd `m` in Montgomery's form,
over the bits of `d` (`val_lucasV`).
-/

namespace MPN.Prime

/-- The Lucas sequences `(Uₖ, Vₖ)` of `P` and `Q`: `U₀ = 0`, `U₁ = 1`, `V₀ = 2`, `V₁ = P`, and
`Xₖ₊₂ = P Xₖ₊₁ - Q Xₖ`. -/
@[expose] public def lucas (P Q : Int) : Nat → Int × Int
  | 0 => (0, 2)
  | 1 => (1, P)
  | k + 2 => (P * (lucas P Q (k + 1)).1 - Q * (lucas P Q k).1,
      P * (lucas P Q (k + 1)).2 - Q * (lucas P Q k).2)

/-! ## Lucas sequences -/

section Lucas
variable (P Q : Int)

@[simp] public theorem lucas_zero : lucas P Q 0 = (0, 2) := rfl
@[simp] public theorem lucas_one : lucas P Q 1 = (1, P) := rfl
public theorem lucas_fst_add_two (k : Nat) :
    (lucas P Q (k + 2)).1 = P * (lucas P Q (k + 1)).1 - Q * (lucas P Q k).1 := rfl
public theorem lucas_snd_add_two (k : Nat) :
    (lucas P Q (k + 2)).2 = P * (lucas P Q (k + 1)).2 - Q * (lucas P Q k).2 := rfl

/-- One step: `2Uₖ₊₁ = P Uₖ + Vₖ` and `2Vₖ₊₁ = D Uₖ + P Vₖ`, with `D = P² - 4Q`. -/
public theorem lucas_succ (k : Nat) :
    2 * (lucas P Q (k + 1)).1 = P * (lucas P Q k).1 + (lucas P Q k).2 ∧
      2 * (lucas P Q (k + 1)).2 = (P * P - 4 * Q) * (lucas P Q k).1 + P * (lucas P Q k).2 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k, ih with
    | 0, _ => simp; grind
    | 1, _ =>
      show 2 * (P * 1 - Q * 0) = P * 1 + P ∧ 2 * (P * P - Q * 2) = (P * P - 4 * Q) * 1 + P * P
      constructor <;> grind
    | k + 2, ih =>
      obtain ⟨a₁, b₁⟩ := ih (k + 1) (by lia)
      obtain ⟨a₀, b₀⟩ := ih k (by lia)
      simp only [lucas_fst_add_two, lucas_snd_add_two] at a₁ b₁ ⊢
      generalize (lucas P Q k).1 = u₀ at *
      generalize (lucas P Q k).2 = v₀ at *
      generalize (lucas P Q (k + 1)).1 = u₁ at *
      generalize (lucas P Q (k + 1)).2 = v₁ at *
      constructor <;> grind

/-- `Vₖ² - D Uₖ² = 4Qᵏ`. -/
public theorem lucas_norm (k : Nat) :
    (lucas P Q k).2 * (lucas P Q k).2 - (P * P - 4 * Q) * ((lucas P Q k).1 * (lucas P Q k).1) =
      4 * Q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, b⟩ := lucas_succ P Q k
    have h4 : (4 : Int) * ((lucas P Q (k + 1)).2 * (lucas P Q (k + 1)).2 -
        (P * P - 4 * Q) * ((lucas P Q (k + 1)).1 * (lucas P Q (k + 1)).1)) =
        (2 * (lucas P Q (k + 1)).2) * (2 * (lucas P Q (k + 1)).2) -
          (P * P - 4 * Q) * ((2 * (lucas P Q (k + 1)).1) * (2 * (lucas P Q (k + 1)).1)) := by
      grind
    rw [a, b] at h4
    generalize (lucas P Q (k + 1)).1 = u' at h4
    generalize (lucas P Q (k + 1)).2 = v' at h4
    generalize hu : (lucas P Q k).1 = u at h4 ih
    generalize hv : (lucas P Q k).2 = v at h4 ih
    have e : ((P * P - 4 * Q) * u + P * v) * ((P * P - 4 * Q) * u + P * v) -
        (P * P - 4 * Q) * ((P * u + v) * (P * u + v)) =
        4 * Q * (v * v - (P * P - 4 * Q) * (u * u)) := by grind
    rw [e, ih] at h4
    rw [Int.pow_succ]
    have : (4 : Int) * (v' * v' - (P * P - 4 * Q) * (u' * u')) = 4 * (4 * (Q ^ k * Q)) := by
      rw [h4]; grind
    exact Int.eq_of_mul_eq_mul_left (show (4 : Int) ≠ 0 by decide) this

/-- `2Uₘ₊ₙ = Uₘ Vₙ + Uₙ Vₘ` and `2Vₘ₊ₙ = Vₘ Vₙ + D Uₘ Uₙ`. -/
public theorem lucas_add (m n : Nat) :
    2 * (lucas P Q (m + n)).1 = (lucas P Q m).1 * (lucas P Q n).2 +
        (lucas P Q n).1 * (lucas P Q m).2 ∧
      2 * (lucas P Q (m + n)).2 = (lucas P Q m).2 * (lucas P Q n).2 +
        (P * P - 4 * Q) * ((lucas P Q m).1 * (lucas P Q n).1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n, ih with
    | 0, _ => simp; grind
    | 1, _ =>
      obtain ⟨a, b⟩ := lucas_succ P Q m
      simp only [lucas_one]
      rw [a, b]; grind
    | n + 2, ih =>
      obtain ⟨a₁, b₁⟩ := ih (n + 1) (by lia)
      obtain ⟨a₀, b₀⟩ := ih n (by lia)
      rw [show m + (n + 2) = (m + n) + 2 by lia]
      rw [show m + (n + 1) = m + n + 1 by lia] at a₁ b₁
      simp only [lucas_fst_add_two, lucas_snd_add_two]
      generalize (lucas P Q (m + n)).1 = x₀ at *
      generalize (lucas P Q (m + n)).2 = y₀ at *
      generalize (lucas P Q (m + n + 1)).1 = x₁ at *
      generalize (lucas P Q (m + n + 1)).2 = y₁ at *
      generalize (lucas P Q n).1 = u₀ at *
      generalize (lucas P Q n).2 = v₀ at *
      generalize (lucas P Q (n + 1)).1 = u₁ at *
      generalize (lucas P Q (n + 1)).2 = v₁ at *
      generalize (lucas P Q m).1 = um at *
      generalize (lucas P Q m).2 = vm at *
      constructor <;> grind

/-- Doubling: `U₂ₖ = Uₖ Vₖ` and `V₂ₖ = Vₖ² - 2Qᵏ`. -/
public theorem lucas_double (k : Nat) :
    (lucas P Q (2 * k)).1 = (lucas P Q k).1 * (lucas P Q k).2 ∧
      (lucas P Q (2 * k)).2 = (lucas P Q k).2 * (lucas P Q k).2 - 2 * Q ^ k := by
  obtain ⟨a, b⟩ := lucas_add P Q k k
  have hn := lucas_norm P Q k
  rw [show k + k = 2 * k by lia] at a b
  constructor
  · apply Int.eq_of_mul_eq_mul_left (show (2 : Int) ≠ 0 by decide)
    rw [a]; grind
  · apply Int.eq_of_mul_eq_mul_left (show (2 : Int) ≠ 0 by decide)
    rw [b]
    have : (lucas P Q k).2 * (lucas P Q k).2 + (P * P - 4 * Q) * ((lucas P Q k).1 * (lucas P Q k).1) =
        2 * ((lucas P Q k).2 * (lucas P Q k).2) -
          ((lucas P Q k).2 * (lucas P Q k).2 - (P * P - 4 * Q) * ((lucas P Q k).1 * (lucas P Q k).1))
        := by grind
    rw [this, hn]; grind

/-- `V₂ₖ₊₁ = Vₖ Vₖ₊₁ - P Qᵏ`. -/
public theorem lucas_odd (k : Nat) :
    (lucas P Q (2 * k + 1)).2 = (lucas P Q k).2 * (lucas P Q (k + 1)).2 - P * Q ^ k := by
  obtain ⟨-, a⟩ := lucas_add P Q k (k + 1)
  obtain ⟨s₁, s₂⟩ := lucas_succ P Q k
  have hn := lucas_norm P Q k
  rw [show k + (k + 1) = 2 * k + 1 by lia] at a
  generalize (lucas P Q (2 * k + 1)).2 = W at *
  generalize (lucas P Q k).1 = u at *
  generalize (lucas P Q k).2 = v at *
  generalize (lucas P Q (k + 1)).1 = u₁ at *
  generalize (lucas P Q (k + 1)).2 = v₁ at *
  generalize Q ^ k = q at *
  apply Int.eq_of_mul_eq_mul_left (show (4 : Int) ≠ 0 by decide)
  have e₁ : 4 * W = 2 * v * v₁ + (P * P - 4 * Q) * u * (2 * u₁) := by rw [← Int.mul_assoc, show (4 : Int) = 2 * 2 from rfl, Int.mul_assoc, a]; grind
  have e₂ : 4 * (v * v₁ - P * q) = 2 * v * v₁ + v * (2 * v₁) - P * (4 * q) := by grind
  rw [e₁, e₂, s₁, s₂, ← hn]
  grind

end Lucas

end MPN.Prime

namespace MPN.NatOps

variable {α : Type} (o : NatOps α)

/-! ## The ladder in Montgomery's form -/

/-- `x + y mod m`, for `x, y < m`. -/
@[inline] public def addMod (m x y : α) : α :=
  let s := o.add x y
  if o.le m s then o.sub s m else s

/-- `x - y mod m`, for `x, y < m`. -/
@[inline] public def subMod (m x y : α) : α :=
  if o.le y x then o.sub x y else o.sub (o.add x m) y

/-- `c x mod m`, for `x < m`, by doubling and adding. -/
@[specialize] public def smulMod (m x : α) : Nat → α
  | 0 => o.sub o.one o.one
  | c + 1 =>
    let h := smulMod m x ((c + 1) / 2)
    let h₂ := o.addMod m h h
    if (c + 1) % 2 = 1 then o.addMod m h₂ x else h₂
decreasing_by lia

/-- `Q x mod m` for a small integer `Q`, for `x < m`. -/
@[inline] public def zmulMod (m : α) (Q : Int) (x : α) : α :=
  let y := o.smulMod m x Q.natAbs
  if Q < 0 then o.subMod m (o.sub o.one o.one) y else y

/--
One bit of the ladder on `(Vₖ, Vₖ₊₁, Qᵏ)`, `P = 1`, in Montgomery's form: to `k' = 2k + bit`.
`one` is `1` in Montgomery's form, which is `Q²ᵏ` when `Q = ±1`.
-/
@[inline] public def lucasVStep (m : α) (mm : MontMul o m) (Q : Int) (one : α) (bit : Bool)
    (st : α × α × α) : α × α × α :=
  let w := o.subMod m (mm.mul st.1 st.2.1) st.2.2
  let q₂ := if Q.natAbs = 1 then one else mm.sqr st.2.2
  if bit then
    let q₁ := o.zmulMod m Q st.2.2
    (w, o.subMod m (mm.sqr st.2.1) (o.addMod m q₁ q₁), o.zmulMod m Q q₂)
  else
    (o.subMod m (mm.sqr st.1) (o.addMod m st.2.2 st.2.2), w, q₂)

/-- The ladder over the bits of `d` below bit `i`. -/
@[specialize] public def lucasVLadder (m : α) (mm : MontMul o m) (Q : Int) (one : α) (d : Nat) :
    Nat → α × α × α → α × α × α
  | 0, st => st
  | i + 1, st => lucasVLadder m mm Q one d i (o.lucasVStep m mm Q one (d.testBit i) st)

/-- `(V_d, V_(d+1), Qᵈ) mod m` for `P = 1` and a small `Q`, in Montgomery's form. -/
@[specialize] public def lucasV (m : α) (mm : MontMul o m) (Q : Int) (d : Nat) : α × α × α :=
  let one := mm.toM o.one
  let st := o.lucasVLadder m mm Q one d (d.log2 + 1) (mm.toM (o.add o.one o.one), one, one)
  (mm.mul st.1 o.one, mm.mul st.2.1 o.one, mm.mul st.2.2 o.one)

private theorem mod_of_lt2 {a M : Nat} (h : M ≤ a) (h2 : a < 2 * M) : a % M = a - M := by
  rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by lia)]

public theorem val_addMod (m x y : α) (hx : o.val x < o.val m) (hy : o.val y < o.val m) :
    o.val (o.addMod m x y) = (o.val x + o.val y) % o.val m := by
  unfold addMod; dsimp only
  split
  · rename_i h; rw [o.le_iff, o.val_add] at h
    rw [o.val_sub _ _ (by rw [o.val_add]; exact h), o.val_add, mod_of_lt2 h (by lia)]
  · rename_i h; rw [o.le_iff, o.val_add] at h
    rw [o.val_add, Nat.mod_eq_of_lt (by lia)]

public theorem val_subMod (m x y : α) (hx : o.val x < o.val m) (hy : o.val y < o.val m) :
    o.val (o.subMod m x y) = (o.val x + o.val m - o.val y) % o.val m := by
  unfold subMod
  split
  · rename_i h; rw [o.le_iff] at h
    rw [o.val_sub _ _ h, mod_of_lt2 (by lia) (by lia)]; lia
  · rename_i h; rw [o.le_iff] at h
    rw [o.val_sub _ _ (by rw [o.val_add]; lia), o.val_add, Nat.mod_eq_of_lt (by lia)]

public theorem val_smulMod (m x : α) (c : Nat) (hx : o.val x < o.val m) :
    o.val (o.smulMod m x c) = c * o.val x % o.val m := by
  have hm : 0 < o.val m := by lia
  induction c using Nat.strongRecOn with
  | ind c ih =>
    unfold smulMod
    split
    · rw [o.val_sub _ _ (by lia)]; simp
    · rename_i c
      have h := ih ((c + 1) / 2) (by lia)
      have hh : o.val (o.smulMod m x ((c + 1) / 2)) < o.val m := by rw [h]; exact Nat.mod_lt _ hm
      dsimp only
      have h2 := o.val_addMod m _ _ hh hh
      split
      · rw [o.val_addMod m _ _ (by rw [h2]; exact Nat.mod_lt _ hm) hx, h2, h, ← Nat.add_mod,
          Nat.mod_add_mod]
        have e : c + 1 = 2 * ((c + 1) / 2) + 1 := by lia
        generalize (c + 1) / 2 = k at *
        rw [Nat.succ_eq_add_one, e]; congr 1; grind
      · rw [h2, h, ← Nat.add_mod]
        have e : c + 1 = 2 * ((c + 1) / 2) := by lia
        generalize (c + 1) / 2 = k at *
        rw [Nat.succ_eq_add_one, e]; congr 1; grind

private theorem eq_emod_of_dvd {v t M : Int} (h0 : 0 ≤ v) (h1 : v < M) (h : M ∣ v - t) :
    v = t % M := by
  rw [← Int.emod_eq_of_lt h0 h1]
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)

public theorem val_zmulMod (m : α) (Q : Int) (x : α) (hx : o.val x < o.val m) :
    (o.val (o.zmulMod m Q x) : Int) = Q * o.val x % o.val m := by
  have hm : 0 < o.val m := by lia
  unfold zmulMod; dsimp only
  have h := o.val_smulMod m x Q.natAbs hx
  have h0 : o.val (o.sub o.one o.one) = 0 := by rw [o.val_sub _ _ (by lia)]; simp
  split
  · rename_i hQ
    have hr := Nat.mod_lt (Q.natAbs * o.val x) hm
    rw [o.val_subMod m _ _ (by lia) (by rw [h]; exact hr), h0, h, Nat.zero_add]
    apply eq_emod_of_dvd (by lia) (by have := Nat.mod_lt (o.val m - Q.natAbs * o.val x % o.val m) hm; lia)
    have d₁ := Int.dvd_self_sub_of_emod_eq (a := ((o.val m - Q.natAbs * o.val x % o.val m : Nat) : Int))
      (b := (o.val m : Int)) (c := ((o.val m - Q.natAbs * o.val x % o.val m) % o.val m : Nat)) (by push_cast; rfl)
    have d₂ := Int.dvd_self_sub_of_emod_eq (a := ((Q.natAbs * o.val x : Nat) : Int))
      (b := (o.val m : Int)) (c := (Q.natAbs * o.val x % o.val m : Nat)) (by push_cast; rfl)
    generalize ((o.val m - Q.natAbs * o.val x % o.val m) % o.val m : Nat) = v at *
    generalize hr' : Q.natAbs * o.val x % o.val m = r at *
    have e : ((o.val m - r : Nat) : Int) = o.val m - r := by lia
    rw [e] at d₁
    have e2 : (v : Int) - Q * o.val x = o.val m - (o.val m - r - v) + ((Q.natAbs * o.val x : Nat) - r) := by
      push_cast; rw [show (Q.natAbs : Int) = -Q by lia]; grind
    rw [e2]
    exact Int.dvd_add (Int.dvd_sub (Int.dvd_refl _) d₁) d₂
  · rename_i hQ
    rw [h]; push_cast
    rw [show (Q.natAbs : Int) = Q by lia]

section Rel
variable {o} {m : α} (mm : MontMul o m)

/-- `x` is `a` in Montgomery's form modulo `m`. -/
private def MRel (x : α) (a : Int) : Prop :=
  (o.val x : Int) = a * ((o.B ^ mm.n : Nat) : Int) % (o.val m : Int)

private theorem MRel.lt {x : α} {a : Int} (hm : 0 < o.val m) (h : MRel mm x a) : o.val x < o.val m := by
  have := Int.emod_lt_of_pos (a * ((o.B ^ mm.n : Nat) : Int)) (b := (o.val m : Int)) (by lia)
  unfold MRel at h; lia

private theorem emod_fix {v t M : Int} (h0 : 0 ≤ v) (h1 : v < M) (h : v % M = t % M) : v = t % M := by
  rw [← h, Int.emod_eq_of_lt h0 h1]

private theorem cancel_R {v w : Int} {R M : Nat} (hR : Nat.Coprime R M)
    (h : v * R % M = w * R % M) : v % M = w % M := by
  have h1 : (M : Int) ∣ (v - w) * R := by
    rw [Int.sub_mul]; exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
  rw [Int.ofNat_dvd_left, Int.natAbs_mul, Int.natAbs_natCast] at h1
  have h2 := Nat.Coprime.dvd_of_dvd_mul_right hR.symm h1
  rw [← Int.ofNat_dvd_left] at h2
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h2)

variable (hm : 1 < o.val m) (hR : Nat.Coprime (o.B ^ mm.n) (o.val m))
include hm hR

private theorem MRel.mul {x y : α} {a b : Int} (hx : MRel mm x a) (hy : MRel mm y b) :
    MRel mm (mm.mul x y) (a * b) := by
  have hm0 : 0 < o.val m := by lia
  obtain ⟨h1, h2⟩ := mm.mul_spec x y (hx.lt mm hm0) (hy.lt mm hm0)
  unfold MRel at *
  apply emod_fix (by lia) (by lia)
  apply cancel_R hR
  have h2' : ((o.val (mm.mul x y) * o.B ^ mm.n % o.val m : Nat) : Int) = ((o.val x * o.val y % o.val m : Nat) : Int) := by rw [h2]
  simp only [Int.natCast_emod, Int.natCast_mul] at h2'
  rw [h2', hx, hy, ← Int.mul_emod]; congr 1; grind

private theorem MRel.sqr {x : α} {a : Int} (hx : MRel mm x a) : MRel mm (mm.sqr x) (a * a) := by
  have hm0 : 0 < o.val m := by lia
  obtain ⟨h1, h2⟩ := mm.sqr_spec x (hx.lt mm hm0)
  unfold MRel at *
  apply emod_fix (by lia) (by lia)
  apply cancel_R hR
  have h2' : ((o.val (mm.sqr x) * o.B ^ mm.n % o.val m : Nat) : Int) = ((o.val x * o.val x % o.val m : Nat) : Int) := by rw [h2]
  simp only [Int.natCast_emod, Int.natCast_mul] at h2'
  rw [h2', hx, ← Int.mul_emod]; congr 1; grind

omit hR in
private theorem MRel.toM (x : α) : MRel mm (mm.toM x) (o.val x) := by
  have hm0 : 0 < o.val m := by lia
  obtain ⟨h1, h2⟩ := mm.toM_spec x hm0
  unfold MRel
  apply emod_fix (by lia) (by lia)
  have h2' : ((o.val (mm.toM x) % o.val m : Nat) : Int) = ((o.val x * o.B ^ mm.n % o.val m : Nat) : Int) := by rw [h2]
  push_cast at h2'; exact h2'

private theorem MRel.fromM {x : α} {a : Int} (hx : MRel mm x a) :
    (o.val (mm.mul x o.one) : Int) = a % o.val m := by
  have hm0 : 0 < o.val m := by lia
  obtain ⟨h1, h2⟩ := mm.mul_spec x o.one (hx.lt mm hm0) (by rw [o.val_one]; exact hm)
  unfold MRel at hx
  apply emod_fix (by lia) (by lia)
  apply cancel_R hR
  have h2' : ((o.val (mm.mul x o.one) * o.B ^ mm.n % o.val m : Nat) : Int) = ((o.val x * o.val o.one % o.val m : Nat) : Int) := by rw [h2]
  simp only [Int.natCast_emod, Int.natCast_mul] at h2'
  rw [h2', o.val_one, Int.natCast_one, Int.mul_one, hx, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]

omit hR in
private theorem MRel.addMod {x y : α} {a b : Int} (hx : MRel mm x a) (hy : MRel mm y b) :
    MRel mm (o.addMod m x y) (a + b) := by
  have hm0 : 0 < o.val m := by lia
  have := o.val_addMod m x y (hx.lt mm hm0) (hy.lt mm hm0)
  unfold MRel at *
  rw [this, Int.natCast_emod, Int.natCast_add, hx, hy, ← Int.add_emod, Int.add_mul]

omit hR in
private theorem MRel.subMod {x y : α} {a b : Int} (hx : MRel mm x a) (hy : MRel mm y b) :
    MRel mm (o.subMod m x y) (a - b) := by
  have hm0 : 0 < o.val m := by lia
  have hy' := hy.lt mm hm0
  have := o.val_subMod m x y (hx.lt mm hm0) hy'
  unfold MRel at *
  rw [this, Int.natCast_emod, Int.natCast_sub (by lia), Int.natCast_add]
  rw [show (o.val x : Int) + o.val m - o.val y = o.val x - o.val y + o.val m by lia, Int.add_emod_right,
    hx, hy, ← Int.sub_emod, Int.sub_mul]

omit hR in
private theorem MRel.zmulMod {x : α} {a : Int} (Q : Int) (hx : MRel mm x a) :
    MRel mm (o.zmulMod m Q x) (Q * a) := by
  have hm0 : 0 < o.val m := by lia
  have := o.val_zmulMod m Q x (hx.lt mm hm0)
  unfold MRel at *
  rw [this, hx, Int.mul_emod, Int.emod_emod_of_dvd _ (Int.dvd_refl _), ← Int.mul_emod, Int.mul_assoc]

omit hm hR in
private theorem MRel.of_eq {x : α} {a b : Int} (hx : MRel mm x a) (h : a = b) : MRel mm x b := h ▸ hx

private theorem MRel.step (Q : Int) (one : α) (hone : MRel mm one 1) (bit : Bool) (k : Nat)
    (st : α × α × α) (h1 : MRel mm st.1 (Prime.lucas 1 Q k).2)
    (h2 : MRel mm st.2.1 (Prime.lucas 1 Q (k + 1)).2) (h3 : MRel mm st.2.2 (Q ^ k)) :
    MRel mm (o.lucasVStep m mm Q one bit st).1 (Prime.lucas 1 Q (2 * k + bit.toNat)).2 ∧
      MRel mm (o.lucasVStep m mm Q one bit st).2.1 (Prime.lucas 1 Q (2 * k + bit.toNat + 1)).2 ∧
      MRel mm (o.lucasVStep m mm Q one bit st).2.2 (Q ^ (2 * k + bit.toNat)) := by
  have hw : MRel mm (o.subMod m (mm.mul st.1 st.2.1) st.2.2) (Prime.lucas 1 Q (2 * k + 1)).2 :=
    ((h1.mul mm hm hR h2).subMod mm hm h3).of_eq mm (by rw [Prime.lucas_odd]; grind)
  have hq : MRel mm (if Q.natAbs = 1 then one else mm.sqr st.2.2) (Q ^ (2 * k)) := by
    split
    · rename_i hQ
      apply hone.of_eq mm
      rw [Int.pow_mul]
      rcases Int.natAbs_eq Q with e | e <;> rw [e, hQ] <;> simp [Int.one_pow]
    · exact (h3.sqr mm hm hR).of_eq mm (by rw [← Int.pow_add]; congr 1; lia)
  unfold lucasVStep
  cases bit
  · refine ⟨?_, hw, hq⟩
    exact ((h1.sqr mm hm hR).subMod mm hm (h3.addMod mm hm h3)).of_eq mm
      (by rw [show 2 * k + false.toNat = 2 * k by simp, (Prime.lucas_double 1 Q k).2]; grind)
  · have hq1 := h3.zmulMod mm hm Q
    refine ⟨hw, ?_, ?_⟩
    · exact ((h2.sqr mm hm hR).subMod mm hm (hq1.addMod mm hm hq1)).of_eq mm
        (by rw [show 2 * k + true.toNat + 1 = 2 * (k + 1) by simp; lia,
          (Prime.lucas_double 1 Q (k + 1)).2, Int.pow_succ]; grind)
    · exact (hq.zmulMod mm hm Q).of_eq mm (by simp [Int.pow_succ]; grind)

omit hm hR in
private theorem shr_split (d i : Nat) : d >>> i = 2 * (d >>> (i + 1)) + (d.testBit i).toNat := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ,
    ← Nat.div_div_eq_div_mul]
  generalize d / 2 ^ i = t
  by_cases h : t % 2 = 1 <;> simp [h] <;> lia

private theorem MRel.ladder (Q : Int) (one : α) (hone : MRel mm one 1) (d i : Nat) (st : α × α × α)
    (h1 : MRel mm st.1 (Prime.lucas 1 Q (d >>> i)).2)
    (h2 : MRel mm st.2.1 (Prime.lucas 1 Q (d >>> i + 1)).2) (h3 : MRel mm st.2.2 (Q ^ (d >>> i))) :
    MRel mm (o.lucasVLadder m mm Q one d i st).1 (Prime.lucas 1 Q d).2 ∧
      MRel mm (o.lucasVLadder m mm Q one d i st).2.1 (Prime.lucas 1 Q (d + 1)).2 ∧
      MRel mm (o.lucasVLadder m mm Q one d i st).2.2 (Q ^ d) := by
  induction i generalizing st with
  | zero => simp only [Nat.shiftRight_zero] at h1 h2 h3; exact ⟨h1, h2, h3⟩
  | succ i ih =>
    unfold lucasVLadder
    have := MRel.step mm hm hR Q one hone (d.testBit i) _ st h1 h2 h3
    rw [← shr_split] at this
    exact ih _ this.1 this.2.1 this.2.2

private theorem val_lucasV' (Q : Int) (d : Nat) :
    (o.val (o.lucasV m mm Q d).1 : Int) = (Prime.lucas 1 Q d).2 % o.val m ∧
      (o.val (o.lucasV m mm Q d).2.1 : Int) = (Prime.lucas 1 Q (d + 1)).2 % o.val m ∧
      (o.val (o.lucasV m mm Q d).2.2 : Int) = Q ^ d % o.val m := by
  have hone : MRel mm (mm.toM o.one) 1 := (MRel.toM mm hm _).of_eq mm (by rw [o.val_one]; rfl)
  have htwo : MRel mm (mm.toM (o.add o.one o.one)) 2 :=
    (MRel.toM mm hm _).of_eq mm (by rw [o.val_add, o.val_one]; rfl)
  have h0 : d >>> (d.log2 + 1) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt Nat.lt_log2_self
  have := MRel.ladder mm hm hR Q _ hone d (d.log2 + 1) (mm.toM (o.add o.one o.one), mm.toM o.one, mm.toM o.one)
    (by rw [h0]; exact htwo) (by rw [h0]; exact hone) (by rw [h0]; exact hone.of_eq mm (by simp))
  unfold lucasV
  exact ⟨this.1.fromM mm hm hR, this.2.1.fromM mm hm hR, this.2.2.fromM mm hm hR⟩

end Rel

public theorem val_lucasV (m : α) (mm : MontMul o m) (Q : Int) (d : Nat)
    (hm : 1 < o.val m) (hR : Nat.Coprime (o.B ^ mm.n) (o.val m)) :
    (o.val (o.lucasV m mm Q d).1 : Int) = (Prime.lucas 1 Q d).2 % o.val m ∧
      (o.val (o.lucasV m mm Q d).2.1 : Int) = (Prime.lucas 1 Q (d + 1)).2 % o.val m ∧
      (o.val (o.lucasV m mm Q d).2.2 : Int) = Q ^ d % o.val m := by
  exact val_lucasV' mm hm hR Q d

end MPN.NatOps
