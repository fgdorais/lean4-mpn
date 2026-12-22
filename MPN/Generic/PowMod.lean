/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Generic.Ops

/-!
# Modular powers, at any base

`b ^ e mod m` by a fixed window over the bits of `e` (`powWith`): the powers `b⁰, …, b^(2ʷ - 1)`
modulo `m` in a table, then, from the top window of `e` down, `w` squarings and one product by an
entry of the table, each followed by a reduction. The width `w` grows with the exponent as in
GMP's `mpz_powm` (`windowBits`).

`powWith` takes the reduction as an argument, any `red` with `red a = a mod M`; `powModO` reduces
by `divRem`. Single words have their own binary powering on `Nat`
(`natPowMod`).
-/

namespace MPN

namespace NatOps

variable {α : Type} (o : NatOps α)

/-! ## The window method -/

/-- `x ^ (2ᵏ)` modulo `M` by `k` squarings, each reduced by `red`. -/
@[specialize o red]
public def sqrN (red : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => sqrN red k (red (o.sqr x))

public theorem val_sqrN (red : α → α) (M : Nat) (hred : ∀ a, o.val (red a) = o.val a % M) :
    ∀ k x, o.val (o.sqrN red k x) % M = o.val x ^ (2 ^ k) % M := by
  intro k
  induction k with
  | zero => intro x; simp [sqrN]
  | succ k ih =>
    intro x
    rw [sqrN, ih, hred, o.val_sqr, ← Nat.pow_mod, Nat.pow_succ, Nat.pow_mul, Nat.pow_two, Nat.mul_pow]

/-- The powers `b⁰, …, b^(k - 1)`, each reduced by `red`. -/
@[specialize o red]
public def powTable (red : α → α) (b : α) : Nat → Array α
  | 0 => #[]
  | 1 => #[red o.one]
  | k + 2 =>
    let T := powTable red b (k + 1)
    T.push (red (o.mul (T.getD k o.one) b))

public theorem powTable_spec (red : α → α) (M : Nat) (hred : ∀ a, o.val (red a) = o.val a % M)
    (b : α) : ∀ k, (o.powTable red b k).size = k ∧
      ∀ i < k, o.val ((o.powTable red b k).getD i o.one) = o.val b ^ i % M := by
  intro k
  induction k with
  | zero => simp [powTable]
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨rfl, fun i hi => ?_⟩
      have : i = 0 := by lia
      subst this
      simp [powTable, hred, o.val_one]
    | succ k =>
      obtain ⟨hs, hv⟩ := ih
      rw [powTable]
      dsimp only
      generalize o.powTable red b (k + 1) = T at hs hv
      refine ⟨by rw [Array.size_push, hs], fun i hi => ?_⟩
      rw [← Array.getElem_eq_getD (h := by rw [Array.size_push, hs]; lia), Array.getElem_push]
      split
      · rename_i h
        rw [Array.getElem_eq_getD o.one]
        exact hv i (by lia)
      · have : i = k + 1 := by lia
        subst this
        rw [hred, o.val_mul, ← Array.getElem_eq_getD (h := by lia), Array.getElem_eq_getD o.one,
          hv k (by lia), Nat.mod_mul_mod, Nat.pow_succ]

/-- `e >>> (w j)` from the next window up and the window itself. -/
private theorem shr_window (e w j : Nat) :
    e >>> (w * j) = (e >>> (w * (j + 1))) * 2 ^ w + (e >>> (w * j)) % 2 ^ w := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.mul_succ, Nat.pow_add,
    ← Nat.div_div_eq_div_mul]
  exact (Nat.div_add_mod' _ _).symm

/--
The windows `j - 1, …, 0` of `w` bits of `e`, from `acc`: `w` squarings, then the product by the
entry of the window.
-/
@[specialize o red]
public def powLoop (red : α → α) (T : Array α) (w e : Nat) (acc : α) : Nat → α
  | 0 => acc
  | j + 1 =>
    let s := o.sqrN red w acc
    powLoop red T w e (red (o.mul s (T.getD ((e >>> (w * j)) % 2 ^ w) o.one))) j

public theorem val_powLoop (red : α → α) (M : Nat) (hred : ∀ a, o.val (red a) = o.val a % M)
    (b : α) (w e : Nat) (T : Array α)
    (hTv : ∀ i < 2 ^ w, o.val (T.getD i o.one) = o.val b ^ i % M) :
    ∀ j (acc : α), o.val acc % M = o.val b ^ (e >>> (w * j)) % M →
      o.val (o.powLoop red T w e acc j) % M = o.val b ^ e % M := by
  intro j
  induction j with
  | zero => intro acc h; simpa [powLoop] using h
  | succ j ih =>
    intro acc h
    rw [powLoop]
    apply ih
    have hd : (e >>> (w * j)) % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
    rw [hred, Nat.mod_mod, o.val_mul, Nat.mul_mod, o.val_sqrN red M hred, hTv _ hd, Nat.mod_mod,
      Nat.pow_mod (o.val acc), h, ← Nat.pow_mod, ← Nat.pow_mul, ← Nat.mul_mod, ← Nat.pow_add,
      ← shr_window]

theorem val_powLoop_lt (red : α → α) (M : Nat) (hred : ∀ a, o.val (red a) = o.val a % M)
    (hM : 0 < M) (T : Array α) (w e : Nat) :
    ∀ j (acc : α), o.val acc < M → o.val (o.powLoop red T w e acc j) < M := by
  intro j
  induction j with
  | zero => intro acc h; simpa [powLoop] using h
  | succ j ih => intro acc _; rw [powLoop]; exact ih _ (by rw [hred]; exact Nat.mod_lt _ hM)

/-- The width of the window for an exponent of `k` bits, as GMP's `mpz_powm`. -/
@[expose] public def windowBits (k : Nat) : Nat :=
  if k ≤ 7 then 1 else if k ≤ 25 then 2 else if k ≤ 81 then 3 else if k ≤ 241 then 4
  else if k ≤ 673 then 5 else if k ≤ 1793 then 6 else 7

/-- `bᵉ`, reduced by `red` after each product: the window method, with a window of `windowBits`. -/
@[specialize o red]
public def powWith (red : α → α) (b : α) (e : Nat) : α :=
  let w := windowBits (e.log2 + 1)
  let T := o.powTable red (red b) (2 ^ w)
  o.powLoop red T w e (red o.one) (e.log2 / w + 1)

/-- `b ^ e mod m` for `m ≠ 0`: the window method, with the reductions of `divRem`. -/
@[specialize o]
public def powModO (b : α) (e : Nat) (m : α) : α := o.powWith (fun a => (o.divRem a m).2) b e

theorem windowBits_pos (k : Nat) : 0 < windowBits k := by
  unfold windowBits; repeat (first | decide | split)

theorem shr_top (e w : Nat) (hw : 0 < w) : e >>> (w * (e.log2 / w + 1)) = 0 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (Nat.lt_mul_div_succ _ hw))

public theorem val_powWith (red : α → α) (M : Nat) (hred : ∀ a, o.val (red a) = o.val a % M)
    (hM : 0 < M) (b : α) (e : Nat) : o.val (o.powWith red b e) = o.val b ^ e % M := by
  unfold powWith
  dsimp only
  have hw := windowBits_pos (e.log2 + 1)
  generalize windowBits (e.log2 + 1) = w at hw
  obtain ⟨-, hTv⟩ := o.powTable_spec red M hred (red b) (2 ^ w)
  rw [← Nat.mod_eq_of_lt (o.val_powLoop_lt red M hred hM _ _ _ _ (red o.one)
      (by rw [hred]; exact Nat.mod_lt _ hM)),
    o.val_powLoop red M hred (red b) w e _ hTv (e.log2 / w + 1) (red o.one)
      (by rw [shr_top e w hw, hred, o.val_one, Nat.pow_zero, Nat.mod_mod]),
    hred, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]

public theorem val_powModO (b : α) (e : Nat) (m : α) (hm : 0 < o.val m) :
    o.val (o.powModO b e m) = o.val b ^ e % o.val m :=
  o.val_powWith _ _ (fun a => (o.val_divRem a m (by lia)).2) hm b e

/-! ## On words -/

/-- `acc bᵉ mod m` by binary powering, on `Nat`. -/
@[expose] public def natPowModGo (m : Nat) (b e acc : Nat) : Nat :=
  if e = 0 then acc
  else natPowModGo m (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)
termination_by e

public theorem natPowModGo_spec (m : Nat) (e : Nat) :
    ∀ b acc, acc < m → natPowModGo m b e acc = acc * b ^ e % m := by
  induction e using Nat.strongRecOn with
  | _ e ih =>
  intro b acc hacc
  rw [natPowModGo]
  split
  · rename_i he
    rw [he, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hacc]
  · rename_i he
    have hm : 0 < m := by lia
    rw [ih (e / 2) (by lia) _ _ (by split <;> first | exact Nat.mod_lt _ hm | exact hacc),
      Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
    have he2 : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
    split
    · rename_i h
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      congr 1
      rw [he2, h, Nat.pow_succ, Nat.pow_mul, Nat.pow_two]
      grind
    · have h0 : e % 2 = 0 := by lia
      conv => rhs; rw [he2, h0, Nat.add_zero, Nat.pow_mul, Nat.pow_two]

/-- `bᵉ mod m` on `Nat`, by binary powering: for words. -/
@[expose] public def natPowMod (b e m : Nat) : Nat := natPowModGo m (b % m) e (1 % m)

public theorem natPowMod_spec (b e m : Nat) (hm : 0 < m) : natPowMod b e m = b ^ e % m := by
  rw [natPowMod, natPowModGo_spec _ _ _ _ (Nat.mod_lt _ hm), Nat.mul_mod, Nat.mod_mod,
    ← Nat.pow_mod, ← Nat.mul_mod, Nat.one_mul]

end NatOps

end MPN
