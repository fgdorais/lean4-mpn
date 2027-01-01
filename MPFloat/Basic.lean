/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPFloat.Kernel
public import MPN.NatGcd

/-!
# Floats of any precision

`GFloat A` is a binary floating-point number over `GNat A`, like MPFR's `mpfr_t` without its
precision: NaN, a signed infinity, a signed zero, or `±m 2ᵉ` for a natural number `m` and an
integer `e`. The exponent is unbounded. The precision is not part of a value: each operation takes
the precision of its result, and returns a significand of exactly that many bits. A `num` with a
zero significand is a zero of its sign; the operations never return one.

`round` is the last step of every operation: it rounds a magnitude given by the kernel's inputs
(`FloatSpec.roundNat`) with a sign, and returns the ternary value, MPFR's return value: the
comparison of the result with the exact value.
-/

namespace MPN

open FloatSpec

/-- A binary floating-point number: NaN, `±∞`, `±0` or `±m 2ᵉ`. -/
public inductive GFloat (A : Type) [NatLimbs A] where
  /-- Not a number. -/
  | nan
  /-- `-∞` when `neg`, `+∞` otherwise. -/
  | inf (neg : Bool)
  /-- `-0` when `neg`, `+0` otherwise. -/
  | zero (neg : Bool)
  /-- `-m 2ᵉ` when `neg`, `m 2ᵉ` otherwise. -/
  | num (neg : Bool) (m : GNat A) (e : Int)

namespace GFloat

variable {A : Type} [C : NatLimbs A]

/-- `-q` when `neg`, `q` otherwise. -/
@[expose] public def signed (neg : Bool) (q : Rat) : Rat := if neg then -q else q

/-- The value of a finite float, and `0` for NaN and the infinities. -/
@[expose] public def toRat : GFloat A → Rat
  | num neg m e => signed neg (m.toNat * pow2 e)
  | _ => 0

/-- Whether a float is neither NaN nor an infinity. -/
@[expose] public def isFinite : GFloat A → Bool
  | nan => false
  | inf _ => false
  | _ => true

/-- Whether a float is NaN. -/
@[expose] public def isNaN : GFloat A → Bool
  | nan => true
  | _ => false

/-- Whether a float is an infinity. -/
@[expose] public def isInf : GFloat A → Bool
  | inf _ => true
  | _ => false

/-- The sign bit: `true` for the negative numbers, infinity and zero; `false` for NaN. -/
@[expose] public def isNeg : GFloat A → Bool
  | nan => false
  | inf neg => neg
  | zero neg => neg
  | num neg _ _ => neg

/-! ### The kernel on `GNat` -/

/-- `roundUp` on `GNat`. -/
@[expose, specialize] public def roundUpG (dir : Option Bool) (T L half : GNat A) (sticky : Bool) :
    Bool :=
  match dir with
  | some true => !L.isZero || sticky
  | some false => false
  | none => GNat.blt half L || (decide (L = half) && (sticky || !(T % 2).isZero))

/-- `roundNat` on `GNat`. -/
@[expose, specialize] public def roundMag (dir : Option Bool) (p : Nat) (M : GNat A) (E : Int)
    (sticky : Bool) : GNat A × Int × Ordering :=
  let n := M.log2 + 1
  if n ≤ p then
    (M <<< (p - n), E - (p - n : Nat), if sticky then .lt else .eq)
  else
    let s := n - p
    let T := M >>> s
    let L := M - (T <<< s)
    if roundUpG dir T L ((1 : GNat A) <<< (s - 1)) sticky then
      let T1 := T + 1
      if decide (T1 = (1 : GNat A) <<< p) then ((1 : GNat A) <<< (p - 1), E + s + 1, .gt)
      else (T1, E + s, .gt)
    else (T, E + s, if !L.isZero || sticky then .lt else .eq)

private theorem bne_zero_iff (L : GNat A) : (!L.isZero) = (L.toNat != 0) := by
  have := GNat.isZero_iff L
  cases h : L.isZero <;> cases h' : (L.toNat != 0) <;> simp_all

@[simp] private theorem toNat_shiftLeft' (x : GNat A) (n : Nat) : (x <<< n).toNat = x.toNat * 2 ^ n :=
  GNat.toNat_shiftLeft x n

@[simp] private theorem toNat_shiftRight' (x : GNat A) (n : Nat) :
    (x >>> n).toNat = x.toNat / 2 ^ n :=
  GNat.toNat_shiftRight x n

@[simp] private theorem toNat_one : (1 : GNat A).toNat = 1 := GNat.toNat_ofNat 1

@[simp] private theorem toNat_two : (2 : GNat A).toNat = 2 := GNat.toNat_ofNat 2

public theorem roundUpG_eq (dir : Option Bool) (T L half : GNat A) (sticky : Bool) :
    roundUpG dir T L half sticky = roundUp dir T.toNat L.toNat half.toNat sticky := by
  rcases dir with _ | ⟨_ | _⟩
  · simp only [roundUpG, roundUp]
    congr 1
    · exact Bool.eq_iff_iff.2 (by rw [GNat.blt_iff]; simp)
    · congr 1
      · exact Bool.eq_iff_iff.2 (by simp [← GNat.toNat_inj])
      · congr 1
        rw [bne_zero_iff]
        simp only [GNat.toNat_hMod, toNat_two]
        cases Nat.mod_two_eq_zero_or_one T.toNat <;> simp_all
  · rfl
  · simp only [roundUpG, roundUp, bne_zero_iff]

public theorem roundMag_eq (dir : Option Bool) (p : Nat) (M : GNat A) (E : Int) (sticky : Bool) :
    ((roundMag dir p M E sticky).1.toNat, (roundMag dir p M E sticky).2) =
      roundNat dir p M.toNat E sticky := by
  simp only [roundMag, roundNat, GNat.log2_eq]
  split
  · simp
  · rename_i h
    have hT : (M >>> (M.toNat.log2 + 1 - p) : GNat A).toNat =
        M.toNat / 2 ^ (M.toNat.log2 + 1 - p) := toNat_shiftRight' _ _
    have hL : (M - (M >>> (M.toNat.log2 + 1 - p)) <<< (M.toNat.log2 + 1 - p) : GNat A).toNat =
        M.toNat % 2 ^ (M.toNat.log2 + 1 - p) := by
      simp only [GNat.toNat_hSub, toNat_shiftLeft', hT]
      rw [Nat.mod_eq_sub_mul_div, Nat.mul_comm]
    have hdec : ∀ T : GNat A,
        decide (T + 1 = (1 : GNat A) <<< p) = decide (T.toNat + 1 = 2 ^ p) := by
      intro T
      apply Bool.eq_iff_iff.2
      simp only [decide_eq_true_eq, ← GNat.toNat_inj, GNat.toNat_hAdd, toNat_shiftLeft', toNat_one,
        Nat.one_mul]
    rw [roundUpG_eq, hT, hL]
    simp only [hdec, hT, toNat_shiftLeft', toNat_one, Nat.one_mul, bne_zero_iff, hL]
    split <;> (try split) <;> simp_all

/-! ### Rounding with a sign -/

/--
The rounding of `±v` for a magnitude `v` in `[M 2ᴱ, (M + 1) 2ᴱ)`, above `M 2ᴱ` when `sticky`, to
`p` bits in the mode `mode`, and its ternary value. `M` must have more than `p` bits when `sticky`.
-/
@[expose, specialize] public def round (p : Nat) (mode : RoundMode) (neg : Bool) (M : GNat A)
    (E : Int) (sticky : Bool) : GFloat A × Ordering :=
  if M.isZero then (zero neg, .eq)
  else
    let r := roundMag (mode.dirMag neg) p M E sticky
    (num neg r.1 r.2.1, if neg then r.2.2.swap else r.2.2)

/-- The value, or its negative when `neg`. -/
@[expose] public def signedCut (neg : Bool) (c : Cut) : Cut := if neg then c.neg else c

public theorem cmp_zero_of_pos {c : Cut} {q : Rat} (hq : 0 < q) (h : c.cmp q ≠ .gt) :
    c.cmp 0 = .lt := c.lt_of_lt hq h

public theorem neg_neg_cut_cmp (c : Cut) (q : Rat) : c.neg.cmp (-q) = (c.cmp q).swap := by
  simp [Rat.neg_neg]

/--
`round` is correct: for an exact value `v` whose magnitude is in `[M 2ᴱ, (M + 1) 2ᴱ)` and of the
sign `neg`, with the conditions of the kernel, the result is the rounding of `v` (`RoundsTo`) and the
ternary value is its comparison with `v`.
-/
public theorem round_spec {p : Nat} (hp : 0 < p) (mode : RoundMode) (c : Cut) (neg : Bool)
    (M : GNat A) (E : Int) (sticky : Bool)
    (hlo : (signedCut neg c).cmp (M.toNat * pow2 E) = if sticky then .lt else .eq)
    (hhi : sticky = true → (signedCut neg c).cmp ((M.toNat + 1 : Nat) * pow2 E) = .gt)
    (hbits : sticky = true → 2 ^ p ≤ M.toNat) :
    RoundsTo mode p c (round p mode neg M E sticky).1.toRat ∧
      (round p mode neg M E sticky).2 = c.cmp (round p mode neg M E sticky).1.toRat := by
  unfold round
  split
  · rename_i hz
    have hM : M.toNat = 0 := (GNat.isZero_iff M).1 hz
    have hs : sticky = false := by
      cases sticky
      · rfl
      · have := hbits rfl; have := Nat.two_pow_pos p; lia
    subst hs
    have h00 : ((M.toNat : Nat) : Rat) * pow2 E = 0 := by rw [hM]; simp
    simp only [h00, Bool.false_eq_true, ↓reduceIte] at hlo
    have h0 : c.cmp 0 = .eq := by
      cases neg
      · exact hlo
      · simp only [signedCut, ↓reduceIte, Cut.cmp_neg, Rat.neg_zero] at hlo
        cases h : c.cmp 0 <;> simp_all [Ordering.swap]
    simp only [toRat, RoundsTo, h0]
    exact ⟨trivial, trivial⟩
  · rename_i hz
    have hM : 0 < M.toNat := by
      apply Nat.pos_of_ne_zero
      intro h; exact hz ((GNat.isZero_iff M).2 h)
    have hk := roundNat_spec (mode.dirMag neg) hp hM hlo hhi hbits
    rw [← roundMag_eq] at hk
    dsimp only at hk
    obtain ⟨hr, ho, -, -⟩ := hk
    generalize roundMag (mode.dirMag neg) p M E sticky = r at hr ho
    have hpos : 0 < (M.toNat : Rat) * pow2 E := natCast_mul_pow2_pos hM E
    have hng : (signedCut neg c).cmp (M.toNat * pow2 E) ≠ .gt := by
      rw [hlo]; split <;> decide
    cases neg
    · simp only [signedCut, Bool.false_eq_true, ↓reduceIte] at hr ho hng
      have h0 : c.cmp 0 = .lt := cmp_zero_of_pos hpos hng
      simp only [toRat, signed, Bool.false_eq_true, ↓reduceIte, RoundsTo, h0]
      refine ⟨?_, ho⟩
      rw [posRounds_iff]
      exact hr
    · simp only [signedCut, ↓reduceIte] at hr ho hng
      have h0 : c.cmp 0 = .gt := by
        have := cmp_zero_of_pos hpos hng
        simp only [Cut.cmp_neg, Rat.neg_zero] at this
        cases h : c.cmp 0 <;> simp_all [Ordering.swap]
      simp only [toRat, signed, ↓reduceIte, RoundsTo, h0, Rat.neg_neg]
      refine ⟨?_, ?_⟩
      · rw [posRounds_iff]
        exact hr
      · rw [ho, Cut.cmp_neg, Ordering.swap_swap]

end GFloat

end MPN
