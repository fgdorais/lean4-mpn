/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Generic.HGCD
import all MPN.Generic.HGCD

/-!
# Extended greatest common divisor, at any base

The greatest common divisor `g` of `a` and `b` with a cofactor `s` of `a`: `s a ≡ g (mod b)`, up
to a sign, after GMP's `mpn_gcdext`. The pair is reduced as for the greatest common divisor, by
half-gcd (`hgcd`, of the top third of the limbs, as `hgcdReduceP`) on long numbers, by the
instance's base case (Lehmer's steps, for one) on short ones and by Euclid's algorithm on natural
numbers (`natEuclid`) on one limb, with a step of Euclid's algorithm when none makes progress. Each reduction comes with a matrix `S` of determinant `±1` that takes
the new pair to the old one; the product `M` of these matrices takes the final pair `(g, 0)` to
`(a, b)`, so that `m₂₂ a - m₁₂ b = ±g`. Only the second row of `M` is kept, which the reductions
update on their own (the rows of `M S` are those of `M` times `S`), and `s = ±m₂₂`.
-/

namespace MPN

namespace NatOps

variable {α : Type} (o : NatOps α)

/--
`(a, b) = M (x, y)` for a matrix `M` of determinant `±1`, with the sign of `neg`, whose second row
is `(r₁, r₂)`.
-/
@[expose] public def ExtInv (a b x y r₁ r₂ : α) (neg : Bool) : Prop :=
  ∃ M : Mat2 α, o.Unimodular M ∧ o.Fwd M a b x y ∧ o.val M.m21 = o.val r₁ ∧
    o.val M.m22 = o.val r₂ ∧ M.neg = neg

/-- Euclid's algorithm on natural numbers with the matrix `M` of its steps, until `y = 0`. -/
public def natEuclid (x y m₁₁ m₁₂ m₂₁ m₂₂ : Nat) (neg : Bool) :
    Nat × Nat × Nat × Nat × Nat × Bool :=
  if _h : y = 0 then (x, m₁₁, m₁₂, m₂₁, m₂₂, neg)
  else
    let q := x / y
    natEuclid y (x % y) (m₁₁ * q + m₁₂) m₁₁ (m₂₁ * q + m₂₂) m₂₁ (!neg)
termination_by y
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

public theorem natEuclid_spec (a b : Nat) : ∀ (x y m₁₁ m₁₂ m₂₁ m₂₂ : Nat) (neg : Bool),
    a = m₁₁ * x + m₁₂ * y → b = m₂₁ * x + m₂₂ * y →
    (m₁₁ * m₂₂ : Int) - m₁₂ * m₂₁ = (if neg then -1 else 1) →
    let r := natEuclid x y m₁₁ m₁₂ m₂₁ m₂₂ neg
    a = r.2.1 * r.1 ∧ b = r.2.2.2.1 * r.1 ∧
      (r.2.1 * r.2.2.2.2.1 : Int) - r.2.2.1 * r.2.2.2.1 = (if r.2.2.2.2.2 then -1 else 1) := by
  intro x y m₁₁ m₁₂ m₂₁ m₂₂ neg ha hb hd
  induction y using Nat.strongRecOn generalizing x m₁₁ m₁₂ m₂₁ m₂₂ neg with
  | ind y ih =>
    rw [natEuclid]
    split
    · rename_i h
      subst h
      simp only [Nat.mul_zero, Nat.add_zero] at ha hb
      exact ⟨ha, hb, hd⟩
    · rename_i h
      have hxy := Nat.div_add_mod x y
      apply ih _ (Nat.mod_lt _ (by lia))
      · rw [ha]; conv => lhs; rw [← hxy]
        grind
      · rw [hb]; conv => lhs; rw [← hxy]
        grind
      · push_cast
        cases neg <;> simp at hd ⊢ <;> grind

/-- `(a, b) = M (x, 0)` with `det M = ε = ±1` makes `x = gcd(a, b)` and `ε m₂₂ a ≡ x (mod b)`. -/
public theorem gcdExt_of_mat (a b x m₁₁ m₁₂ m₂₁ m₂₂ : Nat) (neg : Bool) (ha : a = m₁₁ * x)
    (hb : b = m₂₁ * x) (hd : (m₁₁ * m₂₂ : Int) - m₁₂ * m₂₁ = if neg then -1 else 1) :
    x = Nat.gcd a b ∧ ((b : Int) ∣ (x : Int) - (if neg then -1 else 1) * m₂₂ * a) := by
  have hbez : (x : Int) - (if neg then -1 else 1) * m₂₂ * a =
      b * (-(if neg then -1 else 1) * (m₁₂ : Int)) := by
    rw [ha, hb]
    push_cast
    cases neg <;> simp at hd ⊢ <;> grind
  refine ⟨?_, ⟨_, hbez⟩⟩
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd ⟨m₁₁, by rw [ha, Nat.mul_comm]⟩ ⟨m₂₁, by rw [hb, Nat.mul_comm]⟩
  · have h₁ : (Nat.gcd a b : Int) ∣ a := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)
    have h₂ : (Nat.gcd a b : Int) ∣ b := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
    have : (x : Int) = (if neg then -1 else 1) * m₂₂ * a +
        b * (-(if neg then -1 else 1) * (m₁₂ : Int)) := by
      rw [← hbez]; grind
    have hx : (Nat.gcd a b : Int) ∣ x := by
      rw [this]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_right h₁) (Int.dvd_mul_of_dvd_left h₂)
    exact Int.natCast_dvd_natCast.1 hx

/-- `(g, s, neg)` as in `gcdExt`, on natural numbers, by `natEuclid`. -/
public def natGcdExt (a b : Nat) : Nat × Nat × Bool :=
  let r := natEuclid a b 1 0 0 1 false
  (r.1, r.2.2.2.2.1, r.2.2.2.2.2)

public theorem natGcdExt_spec (a b : Nat) :
    (natGcdExt a b).1 = Nat.gcd a b ∧
      ((b : Int) ∣ ((natGcdExt a b).1 : Int) -
        (if (natGcdExt a b).2.2 then -1 else 1) * (natGcdExt a b).2.1 * a) := by
  have h := natEuclid_spec a b a b 1 0 0 1 false (by lia) (by lia) (by simp)
  unfold natGcdExt
  generalize natEuclid a b 1 0 0 1 false = r at h
  obtain ⟨ha, hb, hd⟩ := h
  exact gcdExt_of_mat a b _ _ _ _ _ _ ha hb hd

/--
`natEuclid` on words: the entries of the matrix never pass `max a b` for the `a` and `b` it
started from, so that they are words too, and nothing is allocated.
-/
public def wordEuclid (x y m₁₁ m₁₂ m₂₁ m₂₂ : UInt64) (neg : Bool) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Bool :=
  if _h : y = 0 then (x, m₁₁, m₁₂, m₂₁, m₂₂, neg)
  else
    let q := x / y
    wordEuclid y (x % y) (m₁₁ * q + m₁₂) m₁₁ (m₂₁ * q + m₂₂) m₂₁ (!neg)
termination_by y.toNat
decreasing_by
  rw [UInt64.toNat_mod]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero fun e => _h (UInt64.toNat_inj.1 (by simpa using e)))

/-- `m q + m'` on words, when the value of `m (q y + r) + m' y` with `0 < y` is a word. -/
private theorem toNat_mulAdd {m q m' : UInt64} {y r a : Nat} (hy : 0 < y) (ha : a < 2 ^ 64)
    (e : a = m.toNat * (q.toNat * y + r) + m'.toNat * y) :
    (m * q + m').toNat = m.toNat * q.toNat + m'.toNat := by
  have : m.toNat * q.toNat + m'.toNat ≤ a := by
    have h₁ : (m.toNat * q.toNat + m'.toNat) * 1 ≤ (m.toNat * q.toNat + m'.toNat) * y :=
      Nat.mul_le_mul_left _ hy
    have h₂ : (m.toNat * q.toNat + m'.toNat) * y ≤ a := by rw [e]; grind
    lia
  rw [UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt (show m.toNat * q.toNat < 2 ^ 64 by lia),
    Nat.mod_eq_of_lt (by lia)]

public theorem wordEuclid_spec (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ∀ (x y m₁₁ m₁₂ m₂₁ m₂₂ : UInt64) (neg : Bool),
    a = m₁₁.toNat * x.toNat + m₁₂.toNat * y.toNat → b = m₂₁.toNat * x.toNat + m₂₂.toNat * y.toNat →
    (m₁₁.toNat * m₂₂.toNat : Int) - m₁₂.toNat * m₂₁.toNat = (if neg then -1 else 1) →
    let r := wordEuclid x y m₁₁ m₁₂ m₂₁ m₂₂ neg
    a = r.2.1.toNat * r.1.toNat ∧ b = r.2.2.2.1.toNat * r.1.toNat ∧
      (r.2.1.toNat * r.2.2.2.2.1.toNat : Int) - r.2.2.1.toNat * r.2.2.2.1.toNat =
        (if r.2.2.2.2.2 then -1 else 1) := by
  intro x y m₁₁ m₁₂ m₂₁ m₂₂ neg hA hB hd
  induction hn : y.toNat using Nat.strongRecOn generalizing x y m₁₁ m₁₂ m₂₁ m₂₂ neg with
  | ind n ih =>
    rw [wordEuclid]
    split
    · rename_i h
      subst h
      simp only [UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero] at hA hB
      exact ⟨hA, hB, hd⟩
    · rename_i h
      have hy : 0 < y.toNat := Nat.pos_of_ne_zero fun e => h (UInt64.toNat_inj.1 (by simpa using e))
      have hxy := Nat.div_add_mod x.toNat y.toNat
      have eq : (x / y).toNat = x.toNat / y.toNat := UInt64.toNat_div ..
      have er : (x % y).toNat = x.toNat % y.toNat := UInt64.toNat_mod ..
      have hx : x.toNat = (x / y).toNat * y.toNat + (x % y).toNat := by
        rw [eq, er, Nat.mul_comm]; exact hxy.symm
      have e₁ := toNat_mulAdd (m := m₁₁) (q := x / y) (m' := m₁₂) hy ha
        (by rw [hA, hx])
      have e₂ := toNat_mulAdd (m := m₂₁) (q := x / y) (m' := m₂₂) hy hb
        (by rw [hB, hx])
      apply ih (x % y).toNat (by rw [er, ← hn]; exact Nat.mod_lt _ hy) _ _ _ _ _ _ _ _ _ _ rfl
      · rw [e₁, hA, hx]; grind
      · rw [e₂, hB, hx]; grind
      · rw [e₁, e₂]
        push_cast
        cases neg <;> simp at hd ⊢ <;> grind

/-- `natGcdExt` on words, by `wordEuclid`. -/
public def wordGcdExt (a b : UInt64) : UInt64 × UInt64 × Bool :=
  let r := wordEuclid a b 1 0 0 1 false
  (r.1, r.2.2.2.2.1, r.2.2.2.2.2)

public theorem wordGcdExt_spec (a b : UInt64) :
    (wordGcdExt a b).1.toNat = Nat.gcd a.toNat b.toNat ∧
      ((b.toNat : Int) ∣ ((wordGcdExt a b).1.toNat : Int) -
        (if (wordGcdExt a b).2.2 then -1 else 1) * (wordGcdExt a b).2.1.toNat * a.toNat) := by
  have h := wordEuclid_spec a.toNat b.toNat a.toNat_lt b.toNat_lt a b 1 0 0 1 false
    (by simp) (by simp) (by simp)
  unfold wordGcdExt
  generalize wordEuclid a b 1 0 0 1 false = r at h
  obtain ⟨ha, hb, hd⟩ := h
  exact gcdExt_of_mat _ _ _ _ _ _ _ _ ha hb hd

/--
The reduction of `a` and `b` to `(gcd(a, b), 0)` by `natEuclid` on their values, for short numbers:
`toN` reads a number and `ofN` writes one.
-/
@[specialize o ofN toN]
public def natTail (ofN : Nat → α) (toN : α → Nat) (a b : α) : Mat2 α × α × α :=
  let r := natEuclid (toN a) (toN b) 1 0 0 1 false
  (⟨ofN r.2.1, ofN r.2.2.1, ofN r.2.2.2.1, ofN r.2.2.2.2.1, r.2.2.2.2.2⟩, ofN r.1, o.zero)

public theorem natTail_ok (ofN : Nat → α) (hofN : ∀ n, o.val (ofN n) = n) (toN : α → Nat)
    (htoN : ∀ a, toN a = o.val a) (a b : α) : o.HgcdOK a b (o.natTail ofN toN a b) := by
  have h := natEuclid_spec (o.val a) (o.val b) (o.val a) (o.val b) 1 0 0 1 false
    (by lia) (by lia) (by simp)
  rw [← htoN, ← htoN] at h
  unfold natTail
  generalize natEuclid (toN a) (toN b) 1 0 0 1 false = r at h
  obtain ⟨ha, hb, hd⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simp only [Unimodular, hofN]; exact hd
  · simp only [hofN, val_zero, Nat.mul_zero, Nat.add_zero]; rw [← htoN, ha, Nat.mul_comm]
  · simp only [hofN, val_zero, Nat.mul_zero, Nat.add_zero]; rw [← htoN, hb, Nat.mul_comm]

/--
One reduction of `x` and `y`, with its matrix (`HgcdOK`): `tail` on one limb, which should bring
`y` down to `0`, Lehmer's steps of the base case down to one limb up to `T` limbs, and half-gcd
above, of the top third of the limbs, or of all of them when the
matrix of the top third went too far. The caller checks that `y` got smaller.
-/
@[specialize o base tail]
public def extReduce (base : Nat → α → α → Mat2 α × α × α) (T : Nat)
    (tail : α → α → Mat2 α × α × α) (x y : α) : Mat2 α × α × α :=
  let n := o.size x
  if n ≤ 1 then tail x y
  else if n ≤ T then base 1 x y
  else
    let p := 2 * n / 3
    let R := o.hgcd base T (o.hi p x) (o.hi p y)
    match o.applySplit R.1 R.2.1 R.2.2 x y p with
    | none => o.hgcd base T x y
    | some q => o.orient R.1 q

public theorem extReduce_ok (base : Nat → α → α → Mat2 α × α × α)
    (hbase : ∀ s a b, o.HgcdOK a b (base s a b)) (T : Nat) (tail : α → α → Mat2 α × α × α)
    (htail : ∀ a b, o.HgcdOK a b (tail a b)) (x y : α) :
    o.HgcdOK x y (o.extReduce base T tail x y) := by
  unfold extReduce
  dsimp only
  split
  · exact htail _ _
  split
  · exact hbase _ _ _
  split
  · exact o.hgcd_ok base hbase T x y
  · rename_i q hq
    obtain ⟨hM, hF⟩ := o.hgcd_ok base hbase T (o.hi (2 * o.size x / 3) x)
      (o.hi (2 * o.size x / 3) y)
    have hF' := o.fwd_applySplit _ hM _ _ x y _ hF q hq
    exact ⟨o.unimodular_orient _ hM q, o.fwd_orient _ x y q hF'⟩

/-- The second row of `M S` from the second row `(r₁, r₂)` of `M`. -/
@[specialize o]
public def rowMul (r₁ r₂ : α) (S : Mat2 α) : α × α :=
  (o.add (o.mul r₁ S.m11) (o.mul r₂ S.m21), o.add (o.mul r₁ S.m12) (o.mul r₂ S.m22))

private theorem extInv_step (a b x y r₁ r₂ : α) (neg : Bool) (h : o.ExtInv a b x y r₁ r₂ neg)
    (S : Mat2 α) (hS : o.Unimodular S) (x' y' : α) (hF : o.Fwd S x y x' y') :
    o.ExtInv a b x' y' (o.rowMul r₁ r₂ S).1 (o.rowMul r₁ r₂ S).2 (neg != S.neg) := by
  obtain ⟨M, hM, hFM, h₁, h₂, hn⟩ := h
  refine ⟨o.matMul M S, o.unimodular_matMul _ _ hM hS, o.fwd_matMul _ _ a b x y x' y' hFM hF,
    ?_, ?_, ?_⟩
  · simp only [matMul, rowMul, o.val_add, o.val_mul, h₁, h₂]
  · simp only [matMul, rowMul, o.val_add, o.val_mul, h₁, h₂]
  · simp only [matMul, hn]

/--
The extended greatest common divisor from `(x, y)` with the second row `(r₁, r₂)` and sign `neg`
of the matrix so far: `(g, r₂, neg)` once `y = 0`.
-/
@[specialize o base tail]
public def extLoop (base : Nat → α → α → Mat2 α × α × α) (T : Nat)
    (tail : α → α → Mat2 α × α × α) (x y r₁ r₂ : α) (neg : Bool) : α × α × Bool :=
  if _hy : o.le y o.zero then (x, r₂, neg)
  else
    let R := o.extReduce base T tail x y
    if _hr : o.le y R.2.2 then
      -- No progress: one step of Euclid's algorithm. The second row of `M (q, 1; 1, 0)` is
      -- `(r₁ q + r₂, r₁)`.
      let qr := o.divRem x y
      extLoop base T tail y qr.2 (o.add (o.mul r₁ qr.1) r₂) r₁ (!neg)
    else if o.le R.2.2 o.zero then
      -- The last step: only the second entry of the new row is returned.
      (R.2.1, o.add (o.mul r₁ R.1.m12) (o.mul r₂ R.1.m22), neg != R.1.neg)
    else
      let r := o.rowMul r₁ r₂ R.1
      extLoop base T tail R.2.1 R.2.2 r.1 r.2 (neg != R.1.neg)
termination_by o.val y
decreasing_by
  · have hy' : ¬ o.val y ≤ 0 := by
      intro h; apply _hy; rw [o.le_iff, o.val_zero]; exact h
    rw [(o.val_divRem x y (by lia)).2]
    exact Nat.mod_lt _ (by lia)
  · have : ¬ o.val y ≤ o.val R.2.2 := by
      intro h; exact _hr ((o.le_iff _ _).2 h)
    lia

private theorem fwd_euclid (x y : α) (hy : o.val y ≠ 0) :
    o.Fwd (o.matStep (o.divRem x y).1) x y y (o.divRem x y).2 := by
  obtain ⟨hq, hr⟩ := o.val_divRem x y hy
  refine ⟨?_, ?_⟩
  · simp only [matStep, val_one, hq, hr]
    rw [Nat.mul_comm (o.val x / o.val y), Nat.one_mul]
    exact (Nat.div_add_mod _ _).symm
  · simp [matStep, val_one, val_zero]

private theorem ExtInv.congr {a b x y r₁ r₂ r₁' r₂' : α} {neg : Bool}
    (h : o.ExtInv a b x y r₁ r₂ neg) (h₁ : o.val r₁ = o.val r₁') (h₂ : o.val r₂ = o.val r₂') :
    o.ExtInv a b x y r₁' r₂' neg := by
  obtain ⟨M, hM, hF, e₁, e₂, hn⟩ := h
  exact ⟨M, hM, hF, e₁.trans h₁, e₂.trans h₂, hn⟩

/-- At `y = 0`, `x` is the gcd and `r₂` its cofactor. -/
private theorem ExtInv.done {a b x y r₁ r₂ : α} {neg : Bool} (h : o.ExtInv a b x y r₁ r₂ neg)
    (hy0 : o.val y = 0) :
    o.val x = Nat.gcd (o.val a) (o.val b) ∧
      ((o.val b : Int) ∣ (o.val x : Int) - (if neg then -1 else 1) * o.val r₂ * o.val a) := by
  obtain ⟨M, hM, hF, h₁, h₂, hneg⟩ := h
  obtain ⟨ha, hb⟩ := hF
  rw [hy0, Nat.mul_zero, Nat.add_zero] at ha hb
  unfold Unimodular at hM
  rw [hneg] at hM
  have h := gcdExt_of_mat _ _ _ _ _ _ _ neg ha hb hM
  rw [h₂] at h
  exact ⟨h.1, h.2⟩

public theorem extLoop_spec (base : Nat → α → α → Mat2 α × α × α)
    (hbase : ∀ s a b, o.HgcdOK a b (base s a b)) (T : Nat) (tail : α → α → Mat2 α × α × α)
    (htail : ∀ a b, o.HgcdOK a b (tail a b)) (a b : α) :
    ∀ (x y r₁ r₂ : α) (neg : Bool), o.ExtInv a b x y r₁ r₂ neg →
      let r := o.extLoop base T tail x y r₁ r₂ neg
      o.val r.1 = Nat.gcd (o.val a) (o.val b) ∧
        ((o.val b : Int) ∣ (o.val r.1 : Int) - (if r.2.2 then -1 else 1) * o.val r.2.1 * o.val a) := by
  intro x y r₁ r₂ neg h
  induction hn : o.val y using Nat.strongRecOn generalizing x y r₁ r₂ neg with
  | ind n ih =>
    rw [extLoop]
    split
    · rename_i hy
      exact ExtInv.done o h (by rw [o.le_iff, o.val_zero] at hy; lia)
    · rename_i hy
      have hy' : o.val y ≠ 0 := by
        intro h0; apply hy; rw [o.le_iff, o.val_zero]; lia
      dsimp only
      split
      · rename_i hr
        apply ih (o.val (o.divRem x y).2) _ _ _ _ _ _ _ rfl
        · rw [(o.val_divRem x y hy').2, ← hn]; exact Nat.mod_lt _ (by lia)
        · have := o.extInv_step a b x y r₁ r₂ neg h _ (o.unimodular_matStep _) _ _
            (o.fwd_euclid x y hy')
          refine ExtInv.congr o (by simpa [matStep] using this) ?_ ?_
          · simp [rowMul, o.val_add, o.val_mul, o.val_one, Nat.mul_comm]
          · simp [rowMul, o.val_add, o.val_mul, o.val_one, o.val_zero]
      split
      · rename_i hr hz
        obtain ⟨hM, hF⟩ := o.extReduce_ok base hbase T tail htail x y
        have := o.extInv_step a b x y r₁ r₂ neg h _ hM _ _ hF
        exact ExtInv.done o (ExtInv.congr o this rfl
          (by simp [rowMul, o.val_add, o.val_mul])) (by rw [o.le_iff, o.val_zero] at hz; lia)
      · rename_i hr hz
        obtain ⟨hM, hF⟩ := o.extReduce_ok base hbase T tail htail x y
        apply ih (o.val (o.extReduce base T tail x y).2.2) _ _ _ _ _ _ _ rfl
        · have : ¬ o.val y ≤ o.val (o.extReduce base T tail x y).2.2 := by
            intro h'; exact hr ((o.le_iff _ _).2 h')
          lia
        · exact o.extInv_step a b x y r₁ r₂ neg h _ hM _ _ hF

/--
`(g, s, neg)` with `g = gcd(a, b)` and `±s a ≡ g (mod b)`, the sign `-` when `neg`: GMP's
`mpn_gcdext`, without the cofactor of `b`.
-/
@[specialize o base tail]
public def gcdExt (base : Nat → α → α → Mat2 α × α × α) (T : Nat)
    (tail : α → α → Mat2 α × α × α) (a b : α) : α × α × Bool :=
  -- The first step of `extLoop`, whose second row `(0, 1)` makes the new one that of the step.
  if o.le b o.zero then (a, o.one, false)
  else
    let R := o.extReduce base T tail a b
    if o.le b R.2.2 then
      let qr := o.divRem a b
      o.extLoop base T tail b qr.2 o.one o.zero true
    else if o.le R.2.2 o.zero then (R.2.1, R.1.m22, R.1.neg)
    else
      o.extLoop base T tail R.2.1 R.2.2 R.1.m21 R.1.m22 R.1.neg


public theorem gcdExt_spec (base : Nat → α → α → Mat2 α × α × α)
    (hbase : ∀ s a b, o.HgcdOK a b (base s a b)) (T : Nat) (tail : α → α → Mat2 α × α × α)
    (htail : ∀ a b, o.HgcdOK a b (tail a b)) (a b : α) :
    o.val (o.gcdExt base T tail a b).1 = Nat.gcd (o.val a) (o.val b) ∧
      ((o.val b : Int) ∣ (o.val (o.gcdExt base T tail a b).1 : Int) -
        (if (o.gcdExt base T tail a b).2.2 then -1 else 1) *
          o.val (o.gcdExt base T tail a b).2.1 * o.val a) := by
  have h0 : o.ExtInv a b a b o.zero o.one false :=
    ⟨o.matId, o.unimodular_matId, o.fwd_matId a b, by simp [matId], by simp [matId], rfl⟩
  unfold gcdExt
  split
  · rename_i hb
    exact ExtInv.done o h0 (by rw [o.le_iff, o.val_zero] at hb; lia)
  · rename_i hb
    dsimp only
    split
    · rename_i hr
      have hb' : o.val b ≠ 0 := by
        intro h0; apply hb; rw [o.le_iff, o.val_zero]; lia
      have := o.extInv_step a b a b o.zero o.one false h0 _ (o.unimodular_matStep _) _ _
        (o.fwd_euclid a b hb')
      refine o.extLoop_spec base hbase T tail htail a b b (o.divRem a b).2 o.one o.zero true ?_
      refine ExtInv.congr o (by simpa [matStep] using this) ?_ ?_
      · simp [rowMul, o.val_add, o.val_mul, o.val_zero, o.val_one]
      · simp [rowMul, o.val_add, o.val_mul, o.val_zero, o.val_one]
    · rename_i hr
      obtain ⟨hM, hF⟩ := o.extReduce_ok base hbase T tail htail a b
      have := o.extInv_step a b a b o.zero o.one false h0 _ hM _ _ hF
      have h' : o.ExtInv a b (o.extReduce base T tail a b).2.1 (o.extReduce base T tail a b).2.2
          (o.extReduce base T tail a b).1.m21 (o.extReduce base T tail a b).1.m22
          (o.extReduce base T tail a b).1.neg := by
        refine ExtInv.congr o (by simpa using this) ?_ ?_
        · simp [rowMul, o.val_add, o.val_mul, o.val_zero, o.val_one]
        · simp [rowMul, o.val_add, o.val_mul, o.val_zero, o.val_one]
      split
      · rename_i hz
        exact ExtInv.done o h' (by rw [o.le_iff, o.val_zero] at hz; lia)
      · exact o.extLoop_spec base hbase T tail htail a b _ _ _ _ _ h'

end NatOps

end MPN
