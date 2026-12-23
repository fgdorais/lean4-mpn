/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.NatGcd
import MPN.Generic.GcdExt

/-!
# Integers

`GInt A` is an integer as a sign and a magnitude `GNat A`, like GMP's `mpz`: `nonneg n` is `n` and
`negative n` is `-n`, for `n ≠ 0`, so that each integer has exactly one representation: `toInt` and
`ofInt` are inverse bijections between `GInt A` and `Int`, and equality, comparison and hashing work
on the representation.

Every operation works on the magnitudes with the operations of `GNat`, and is proved correct
against `Int`. The three divisions are those of `Int`: `/` and `%` round the quotient down for a
positive divisor and make the remainder nonnegative (`Int.ediv`, `Int.emod`), `tdiv` and `tmod`
round toward zero (`Int.tdiv`, `Int.tmod`, GMP's `mpz_tdiv_q` and `mpz_tdiv_r`), and `fdiv` and
`fmod` round down (`Int.fdiv`, `Int.fmod`, GMP's `mpz_fdiv_q` and `mpz_fdiv_r`). GMP's rounding up,
`mpz_cdiv_q` and `mpz_cdiv_r`, which `Int` lacks, is `cdiv` and `cmod`.
-/

namespace MPN

namespace GNat

variable {A : Type} [C : NatLimbs A]

/-- Whether a `GNat` is one. -/
@[inline, expose] public def isOne : GNat A → Bool
  | .small w => w == 1
  | .large _ _ => false

public theorem isOne_iff (n : GNat A) : isOne n = true ↔ n.toNat = 1 := by
  cases n with
  | small w =>
    simp only [isOne, beq_iff_eq, toNat_small]
    constructor
    · intro h; subst h; rfl
    · intro h; exact UInt64.toNat_inj.1 (by simpa using h)
  | large a h =>
    simp only [isOne, Bool.false_eq_true, false_iff]
    have := h.2
    simp only [toNat]
    lia

/-! ### With a word

`addW`, `subW` and `mulW` are `+`, `-` and `*` with a word as the second operand, which they take
unboxed: the same code as the word cases of `add`, `sub` and `mul`, without building the `GNat`
of the word.
-/

/-- `x + w`. -/
@[expose, specialize] public def addW (x : GNat A) (w : UInt64) : GNat A :=
  match x with
  | small a =>
    let s := a + w
    if s < a then wideOf s 1 else small s
  | large a _ => ofLimbs (C.mulAddW a 1 w) (C.trimmed_mulAddW _ _ _)

/-- `x - w`, truncated like `Nat`'s. -/
@[expose, specialize] public def subW (x : GNat A) (w : UInt64) : GNat A :=
  match x with
  | small a => if w ≤ a then small (a - w) else small 0
  | large a _ => ofLimbs (C.subW a w) (C.trimmed_subW _ _)

/-- `x * w`. -/
@[expose, specialize] public def mulW (x : GNat A) (w : UInt64) : GNat A :=
  match x with
  | small a =>
    if a < 4294967296 ∧ w < 4294967296 then small (a * w)
    else wideOf (mulWide a w).1 (mulWide a w).2
  | large a _ => ofLimbs (C.mulAddW a w 0) (C.trimmed_mulAddW _ _ _)

public theorem addW_eq (x : GNat A) (w : UInt64) : addW x w = x + small w := by
  cases x <;> rfl

public theorem subW_eq (x : GNat A) (w : UInt64) : subW x w = x - small w := by
  cases x <;> rfl

public theorem mulW_eq (x : GNat A) (w : UInt64) : mulW x w = x * small w := by
  cases x <;> rfl

@[simp] public theorem toNat_addW (x : GNat A) (w : UInt64) :
    (addW x w).toNat = x.toNat + w.toNat := by
  rw [addW_eq, toNat_hAdd, toNat_small]

@[simp] public theorem toNat_subW (x : GNat A) (w : UInt64) :
    (subW x w).toNat = x.toNat - w.toNat := by
  rw [subW_eq, toNat_hSub, toNat_small]

@[simp] public theorem toNat_mulW (x : GNat A) (w : UInt64) :
    (mulW x w).toNat = x.toNat * w.toNat := by
  rw [mulW_eq, toNat_hMul, toNat_small]

/-! ### Trailing zeros -/

private theorem xor_pred_aux (z : Nat) (hz : z ≠ 0) :
    ∃ t, z ^^^ (z - 1) = 2 ^ (t + 1) - 1 ∧ z.testBit t = true ∧ ∀ j < t, z.testBit j = false := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    rcases Nat.mod_two_eq_zero_or_one z with h | h
    · obtain ⟨t, h₁, h₂, h₃⟩ := ih (z / 2) (by omega) (by omega)
      refine ⟨t + 1, ?_, ?_, ?_⟩
      · apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero =>
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_two_pow_sub_one]
          have : (z - 1) % 2 = 1 - z % 2 := by omega
          rw [this]; cases h' : z % 2 <;> simp_all
        | succ i =>
          rw [Nat.testBit_xor, Nat.testBit_add_one, Nat.testBit_add_one, Nat.testBit_two_pow_sub_one,
            show (z - 1) / 2 = z / 2 - 1 by omega, ← Nat.testBit_xor, h₁, Nat.testBit_two_pow_sub_one]
          simp
      · rwa [Nat.testBit_add_one]
      · intro j hj
        cases j with
        | zero => rw [Nat.testBit_zero]; simp [h]
        | succ j => rw [Nat.testBit_add_one]; exact h₃ j (by omega)
    · refine ⟨0, ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      · apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero =>
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_two_pow_sub_one]
          have : (z - 1) % 2 = 1 - z % 2 := by omega
          rw [this]; cases h' : z % 2 <;> simp_all
        | succ i =>
          rw [Nat.testBit_xor, Nat.testBit_add_one, Nat.testBit_add_one, Nat.testBit_two_pow_sub_one,
            show (z - 1) / 2 = z / 2 by omega]
          simp
      · rw [Nat.testBit_zero]; simp [h]

private theorem log2_two_pow_sub_one (t : Nat) : (2 ^ (t + 1) - 1).log2 = t := by
  have := Nat.two_pow_pos t
  rw [Nat.log2_eq_iff (by rw [Nat.pow_succ]; omega)]
  rw [Nat.pow_succ]; omega


/-- `(z ^^^ (z - 1)).log2`, the number of trailing zeros of `z ≠ 0`. -/
private def ctzN (z : Nat) : Nat := (z ^^^ (z - 1)).log2

private theorem ctzN_spec {z : Nat} (hz : z ≠ 0) :
    z ^^^ (z - 1) = 2 ^ (ctzN z + 1) - 1 ∧ z.testBit (ctzN z) = true ∧
      ∀ j < ctzN z, z.testBit j = false := by
  obtain ⟨t, h₁, h₂, h₃⟩ := xor_pred_aux z hz
  have : ctzN z = t := by rw [ctzN, h₁, log2_two_pow_sub_one]
  rw [this]; exact ⟨h₁, h₂, h₃⟩

/-- The bits of `z - 1`: those of `z` with the lowest `ctzN z + 1` flipped. -/
private theorem testBit_predN {z : Nat} (hz : z ≠ 0) (j : Nat) :
    (z - 1).testBit j = (z.testBit j ^^ decide (j < ctzN z + 1)) := by
  have := congrArg (Nat.testBit · j) (ctzN_spec hz).1
  simp only [Nat.testBit_xor, Nat.testBit_two_pow_sub_one] at this
  rw [← this]; cases z.testBit j <;> simp

/-- `(z ^^^ (z - 1)).log2` is the position of the lowest one bit of `z ≠ 0`. -/
public theorem testBit_log2_xor_sub_one {z : Nat} (hz : z ≠ 0) :
    z.testBit (z ^^^ (z - 1)).log2 = true ∧ ∀ j < (z ^^^ (z - 1)).log2, z.testBit j = false :=
  (ctzN_spec hz).2

/--
The number of trailing zero bits of `x ≠ 0`, the exponent of `2` in `x`: `x ^ (x - 1)` is
`2ᵗ⁺¹ - 1` for `t` of them.
-/
@[expose, specialize] public def ctz (x : GNat A) : Nat := (x.xor (x - 1)).log2

/-- Bit `ctz x` of `x ≠ 0` is its lowest one. -/
public theorem ctz_spec (x : GNat A) (hx : x.toNat ≠ 0) :
    x.toNat.testBit x.ctz = true ∧ ∀ j < x.ctz, x.toNat.testBit j = false := by
  have h : x.ctz = ctzN x.toNat := by
    rw [ctz, ctzN, log2_eq, toNat_xor, toNat_hSub, toNat_ofNat']
  rw [h]; exact (ctzN_spec hx).2

/-- The bits of `x - 1`, for `x ≠ 0`: those of `x` with the lowest `ctz x + 1` flipped. -/
public theorem testBit_sub_one (x : GNat A) (hx : x.toNat ≠ 0) (j : Nat) :
    (x.toNat - 1).testBit j = (x.toNat.testBit j ^^ decide (j < x.ctz + 1)) := by
  have h : x.ctz = ctzN x.toNat := by
    rw [ctz, ctzN, log2_eq, toNat_xor, toNat_hSub, toNat_ofNat']
  rw [h]; exact testBit_predN hx j

end GNat

/-- An integer: a sign and a magnitude, the magnitude of a negative integer being nonzero. -/
public inductive GInt (A : Type) [NatLimbs A] where
  /-- The integer `n`. -/
  | nonneg (n : GNat A)
  /-- The integer `-n`, for `n ≠ 0`. -/
  | negative (n : GNat A) (h : n.toNat ≠ 0)

namespace GInt

variable {A : Type} [C : NatLimbs A]

/-- The integer that a `GInt` denotes. -/
@[expose] public def toInt : GInt A → Int
  | nonneg n => n.toNat
  | negative n _ => -(n.toNat : Int)

/-- `-n` if `s`, else `n`. -/
@[expose] public def Internal.signed (s : Bool) (n : Nat) : Int := if s then -(n : Int) else n

open Internal

@[simp] public theorem Internal.signed_false (n : Nat) : signed false n = n := rfl
@[simp] public theorem Internal.signed_true (n : Nat) : signed true n = -(n : Int) := rfl

/-- Whether the integer is negative. -/
@[expose, specialize] public def isNeg : GInt A → Bool
  | nonneg _ => false
  | negative _ _ => true

/-- The magnitude, `|x|`, as a `GNat`. -/
@[expose, specialize] public def natAbs : GInt A → GNat A
  | nonneg n => n
  | negative n _ => n

public theorem Internal.toInt_eq_signed (x : GInt A) : x.toInt = signed x.isNeg x.natAbs.toNat := by
  cases x <;> rfl

@[simp] public theorem toNat_natAbs (x : GInt A) : x.natAbs.toNat = x.toInt.natAbs := by
  cases x <;> simp [natAbs, toInt]

public theorem isNeg_iff (x : GInt A) : x.isNeg = true ↔ x.toInt < 0 := by
  cases x with
  | nonneg n => simp [isNeg, toInt]
  | negative n h => simp only [isNeg, toInt, true_iff]; lia

/-- `toInt` is injective, since each integer has one representation. -/
public theorem toInt_inj {x y : GInt A} : x.toInt = y.toInt ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  cases x with
  | nonneg m =>
    cases y with
    | nonneg n => exact congrArg nonneg (GNat.toNat_inj.1 (by simp only [toInt] at h; lia))
    | negative n hn => simp only [toInt] at h; lia
  | negative m hm =>
    cases y with
    | nonneg n => simp only [toInt] at h; lia
    | negative n hn =>
      have : m = n := GNat.toNat_inj.1 (by simp only [toInt] at h; lia)
      subst this
      rfl

/-- The integer `-n` if `s`, else `n`. -/
@[expose, specialize] public def Internal.ofSign (s : Bool) (n : GNat A) : GInt A :=
  if s then
    if h : GNat.isZero n then nonneg n else negative n (fun e => h ((GNat.isZero_iff n).2 e))
  else nonneg n

@[simp] public theorem Internal.toInt_ofSign (s : Bool) (n : GNat A) :
    (ofSign s n).toInt = signed s n.toNat := by
  unfold ofSign
  cases s with
  | false => rfl
  | true =>
    simp only [ite_true]
    split
    · rename_i h
      rw [(GNat.isZero_iff n).1 h]
      simp [toInt, (GNat.isZero_iff n).1 h]
    · rfl

@[simp] public theorem Internal.ofSign_false (n : GNat A) : ofSign false n = nonneg n := rfl

/-! ## Conversions -/

/-- The `GInt` of an integer. -/
@[expose, specialize] public def ofInt : Int → GInt A
  | .ofNat n => nonneg (GNat.ofNat n)
  | .negSucc n => negative (GNat.ofNat (n + 1)) (by simp)

@[simp] public theorem toInt_ofInt (i : Int) : (ofInt i : GInt A).toInt = i := by
  cases i with
  | ofNat n => simp [ofInt, toInt]
  | negSucc n => simp [ofInt, toInt]; lia

@[simp] public theorem ofInt_toInt (x : GInt A) : ofInt x.toInt = x :=
  toInt_inj.1 (toInt_ofInt _)

/-- The `GInt` of a natural number. -/
@[expose, specialize] public def ofNat (n : Nat) : GInt A := nonneg (GNat.ofNat n)

@[simp] public theorem toInt_ofNat (n : Nat) : (ofNat n : GInt A).toInt = n := by
  simp [ofNat, toInt]

@[simp] public theorem toInt_nonneg (n : GNat A) : (nonneg n).toInt = n.toNat := rfl

/-! ## Arithmetic -/

/-- `-x`. -/
@[expose, specialize] public def neg : GInt A → GInt A
  | nonneg n => ofSign true n
  | negative n _ => nonneg n

@[simp] public theorem toInt_neg (x : GInt A) : (neg x).toInt = -x.toInt := by
  cases x with
  | nonneg n => rw [neg, toInt_ofSign]; rfl
  | negative n h => simp [neg, toInt]

/-- `|x|`. -/
@[expose, specialize] public def abs (x : GInt A) : GInt A := nonneg x.natAbs

@[simp] public theorem toInt_abs (x : GInt A) : (abs x).toInt = (x.toInt.natAbs : Int) := by
  simp [abs]

/-- `signed sa a + signed sb b`: the sum of the magnitudes, or the difference from the larger. -/
@[expose, specialize] public def Internal.addSigned (sa : Bool) (a : GNat A) (sb : Bool)
    (b : GNat A) : GInt A :=
  if sa == sb then ofSign sa (a + b)
  else if GNat.blt a b then ofSign sb (b - a)
  else ofSign sa (a - b)

@[simp] public theorem Internal.toInt_addSigned (sa : Bool) (a : GNat A) (sb : Bool) (b : GNat A) :
    (addSigned sa a sb b).toInt = signed sa a.toNat + signed sb b.toNat := by
  unfold addSigned
  have hlt := GNat.blt_iff a b
  by_cases h : GNat.blt a b = true
  · have := hlt.1 h
    cases sa <;> cases sb <;> simp [h, signed] <;> lia
  · have : ¬ a.toNat < b.toNat := fun h' => h (hlt.2 h')
    cases sa <;> cases sb <;> simp [h, signed] <;> lia

/-- `x + y`. -/
@[expose, specialize] public def add (x y : GInt A) : GInt A :=
  addSigned x.isNeg x.natAbs y.isNeg y.natAbs

/-- `x - y`. -/
@[expose, specialize] public def sub (x y : GInt A) : GInt A :=
  addSigned x.isNeg x.natAbs (!y.isNeg) y.natAbs

@[simp] public theorem toInt_add (x y : GInt A) : (add x y).toInt = x.toInt + y.toInt := by
  rw [add, toInt_addSigned, toInt_eq_signed x, toInt_eq_signed y]

@[simp] public theorem toInt_sub (x y : GInt A) : (sub x y).toInt = x.toInt - y.toInt := by
  rw [sub, toInt_addSigned, toInt_eq_signed x, toInt_eq_signed y]
  cases y.isNeg <;> simp <;> lia

/-- `x * y`. -/
@[expose, specialize] public def mul (x y : GInt A) : GInt A :=
  ofSign (x.isNeg != y.isNeg) (x.natAbs * y.natAbs)

@[simp] public theorem toInt_mul (x y : GInt A) : (mul x y).toInt = x.toInt * y.toInt := by
  rw [mul, toInt_ofSign, toInt_eq_signed x, toInt_eq_signed y, GNat.toNat_hMul]
  cases x.isNeg <;> cases y.isNeg <;> simp [Int.neg_mul, Int.mul_neg]

/-- `x * x`. -/
@[expose, specialize] public def sqr (x : GInt A) : GInt A := nonneg (GNat.sqr x.natAbs)

@[simp] public theorem toInt_sqr (x : GInt A) : (sqr x).toInt = x.toInt * x.toInt := by
  rw [sqr, toInt_nonneg, GNat.toNat_sqr, toNat_natAbs, Int.natAbs_mul_self]

/-- `xⁿ`. -/
@[expose, specialize] public def pow (x : GInt A) (n : Nat) : GInt A :=
  ofSign (x.isNeg && n % 2 == 1) (GNat.pow x.natAbs n)

@[simp] public theorem toInt_pow (x : GInt A) (n : Nat) : (pow x n).toInt = x.toInt ^ n := by
  rw [pow, toInt_ofSign, toInt_eq_signed x, GNat.toNat_pow]
  cases x.isNeg with
  | false => simp
  | true =>
    simp only [Bool.true_and, signed_true]
    rw [Int.neg_pow]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-! ## Division -/

@[simp] public theorem toInt_negative (n : GNat A) (h : n.toNat ≠ 0) :
    (negative n h).toInt = -(n.toNat : Int) := rfl

/-- The quotient rounded toward zero, like `Int.tdiv`: `tdiv x 0 = 0`. -/
@[expose, specialize] public def tdiv (x y : GInt A) : GInt A :=
  ofSign (x.isNeg != y.isNeg) (x.natAbs / y.natAbs)

/-- The remainder of `tdiv`, like `Int.tmod`: the sign of `x`. -/
@[expose, specialize] public def tmod (x y : GInt A) : GInt A :=
  ofSign x.isNeg (x.natAbs % y.natAbs)

@[simp] public theorem toInt_tdiv (x y : GInt A) : (tdiv x y).toInt = x.toInt.tdiv y.toInt := by
  rw [tdiv, toInt_ofSign, toInt_eq_signed x, toInt_eq_signed y, GNat.toNat_hDiv]
  cases x.isNeg <;> cases y.isNeg <;> simp [signed]

@[simp] public theorem toInt_tmod (x y : GInt A) : (tmod x y).toInt = x.toInt.tmod y.toInt := by
  rw [tmod, toInt_ofSign, toInt_eq_signed x, toInt_eq_signed y, GNat.toNat_hMod]
  cases x.isNeg <;> cases y.isNeg <;> simp [signed, Int.tmod_eq_emod_of_nonneg]

@[simp] private theorem gnat_toNat_one : (1 : GNat A).toNat = 1 := GNat.toNat_ofNat 1
@[simp] private theorem gnat_toNat_zero : (0 : GNat A).toNat = 0 := GNat.toNat_ofNat 0

private theorem ne_zero_of_isZero {n : GNat A} (h : GNat.isZero n = false) : n.toNat ≠ 0 :=
  fun e => by rw [(GNat.isZero_iff n).2 e] at h; contradiction

/--
`⌈m / n⌉` for `n ≠ 0`, the magnitude of the quotient of `-m` by `n` rounded down, from `m / n` and
whether `m % n = 0`.
-/
@[inline, expose] public def Internal.ceilDiv (m n : GNat A) : GNat A :=
  let p := GNat.divMod m n
  bif GNat.isZero p.2 then p.1 else p.1 + 1

@[simp] public theorem Internal.toNat_ceilDiv (m n : GNat A) :
    (ceilDiv m n).toNat = m.toNat / n.toNat + if n.toNat ∣ m.toNat then 0 else 1 := by
  unfold ceilDiv
  rw [GNat.divMod_eq]
  show (bif GNat.isZero (m % n) then m / n else m / n + 1).toNat = _
  by_cases h : n.toNat ∣ m.toNat
  · have : GNat.isZero (m % n) = true := by
      rw [GNat.isZero_iff, GNat.toNat_hMod]; exact Nat.mod_eq_zero_of_dvd h
    simp [this, h]
  · have : GNat.isZero (m % n) = false := by
      rw [← Bool.not_eq_true, GNat.isZero_iff, GNat.toNat_hMod]
      exact fun e => h (Nat.dvd_of_mod_eq_zero e)
    simp [this, h, gnat_toNat_one]

private theorem neg_ediv_nat (m n : Nat) (hn : n ≠ 0) :
    -(m : Int) / n = -((m / n + if n ∣ m then 0 else 1 : Nat) : Int) := by
  rw [Int.neg_ediv, Int.sign_natCast_of_ne_zero hn]
  by_cases h : n ∣ m
  · simp [h, Int.natCast_dvd_natCast.2 h]
  · have : ¬ (n : Int) ∣ m := fun e => h (Int.natCast_dvd_natCast.1 e)
    simp [h, this]; lia

private theorem neg_emod_nat (m n : Nat) (hn : n ≠ 0) :
    -(m : Int) % n = ((if n ∣ m then 0 else n - m % n : Nat) : Int) := by
  rw [Int.neg_emod]
  have := Nat.mod_lt m (Nat.pos_of_ne_zero hn)
  by_cases h : n ∣ m
  · simp [h, Int.natCast_dvd_natCast.2 h]
  · have : ¬ (n : Int) ∣ m := fun e => h (Int.natCast_dvd_natCast.1 e)
    simp [h, this]; lia

/--
The quotient, like `Int`'s `/` (`Int.ediv`): rounded down for a positive divisor and up for a
negative one, so that the remainder is nonnegative; `x / 0 = 0`.
-/
@[expose, specialize] public def ediv (x y : GInt A) : GInt A :=
  match x with
  | nonneg m => ofSign y.isNeg (m / y.natAbs)
  | negative m _ =>
    bif GNat.isZero y.natAbs then nonneg 0 else ofSign (!y.isNeg) (ceilDiv m y.natAbs)

/-- The remainder, like `Int`'s `%` (`Int.emod`): nonnegative, and `x % 0 = x`. -/
@[expose, specialize] public def emod (x y : GInt A) : GInt A :=
  match x with
  | nonneg m => nonneg (m % y.natAbs)
  | negative m h =>
    let r := m % y.natAbs
    bif GNat.isZero y.natAbs then negative m h
    else bif GNat.isZero r then nonneg 0 else nonneg (y.natAbs - r)

@[simp] public theorem toInt_ediv (x y : GInt A) : (ediv x y).toInt = x.toInt / y.toInt := by
  cases x with
  | nonneg m =>
    cases y with
    | nonneg n => simp [ediv, isNeg, natAbs]
    | negative n hn => simp [ediv, isNeg, natAbs]
  | negative m hm =>
    cases y with
    | nonneg n =>
      cases hz : GNat.isZero n with
      | true => simp [ediv, natAbs, hz, (GNat.isZero_iff n).1 hz]
      | false =>
        dsimp only [ediv, isNeg, natAbs]
        simp only [hz, Bool.cond_false, toInt_ofSign, Bool.not_false, signed_true, toNat_ceilDiv,
          toInt_negative, toInt_nonneg, neg_ediv_nat _ _ (ne_zero_of_isZero hz)]
    | negative n hn =>
      have hz : GNat.isZero n = false := by
        rw [← Bool.not_eq_true, GNat.isZero_iff]; exact hn
      dsimp only [ediv, isNeg, natAbs]
      simp only [hz, Bool.cond_false, toInt_ofSign, Bool.not_true, signed_false, toNat_ceilDiv,
        toInt_negative, Int.ediv_neg, neg_ediv_nat _ _ hn, Int.neg_neg]

private theorem emod_key (m n : GNat A) (hn : n.toNat ≠ 0) :
    (bif GNat.isZero (m % n) then (nonneg 0 : GInt A) else nonneg (n - m % n)).toInt =
      -(m.toNat : Int) % n.toNat := by
  rw [neg_emod_nat _ _ hn]
  have := Nat.mod_lt m.toNat (Nat.pos_of_ne_zero hn)
  by_cases h : n.toNat ∣ m.toNat
  · have : GNat.isZero (m % n) = true := by
      rw [GNat.isZero_iff, GNat.toNat_hMod]; exact Nat.mod_eq_zero_of_dvd h
    simp [this, h]
  · have : GNat.isZero (m % n) = false := by
      rw [← Bool.not_eq_true, GNat.isZero_iff, GNat.toNat_hMod]
      exact fun e => h (Nat.dvd_of_mod_eq_zero e)
    simp [this, h]

@[simp] public theorem toInt_emod (x y : GInt A) : (emod x y).toInt = x.toInt % y.toInt := by
  cases x with
  | nonneg m =>
    cases y with
    | nonneg n => simp [emod, natAbs]
    | negative n hn => simp [emod, natAbs]
  | negative m hm =>
    cases y with
    | nonneg n =>
      cases hz : GNat.isZero n with
      | true => simp [emod, natAbs, hz, (GNat.isZero_iff n).1 hz]
      | false =>
        dsimp only [emod, isNeg, natAbs]
        simp only [hz, Bool.cond_false]
        rw [emod_key m n (ne_zero_of_isZero hz)]
        rfl
    | negative n hn =>
      have hz : GNat.isZero n = false := by
        rw [← Bool.not_eq_true, GNat.isZero_iff]; exact hn
      dsimp only [emod, isNeg, natAbs]
      simp only [hz, Bool.cond_false]
      rw [emod_key m n hn, toInt_negative, toInt_negative, Int.emod_neg]

/-- The quotient rounded down, like `Int.fdiv`: `fdiv x 0 = 0`. -/
@[expose, specialize] public def fdiv (x y : GInt A) : GInt A :=
  bif x.isNeg == y.isNeg then nonneg (x.natAbs / y.natAbs)
  else bif GNat.isZero y.natAbs then nonneg 0
  else ofSign true (ceilDiv x.natAbs y.natAbs)

/-- The remainder of `fdiv`, like `Int.fmod`: the sign of `y`, and `fmod x 0 = x`. -/
@[expose, specialize] public def fmod (x y : GInt A) : GInt A :=
  let r := x.natAbs % y.natAbs
  bif GNat.isZero y.natAbs then x
  else bif x.isNeg == y.isNeg then ofSign y.isNeg r
  else bif GNat.isZero r then nonneg 0
  else ofSign y.isNeg (y.natAbs - r)

@[simp] public theorem toInt_fdiv (x y : GInt A) : (fdiv x y).toInt = x.toInt.fdiv y.toInt := by
  rw [Int.fdiv_eq_ediv]
  cases x with
  | nonneg m =>
    cases y with
    | nonneg n => simp [fdiv, isNeg, natAbs]
    | negative n hn =>
      have hz : GNat.isZero n = false := by
        rw [← Bool.not_eq_true, GNat.isZero_iff]; exact hn
      have : ¬ (0 : Int) ≤ -(n.toNat : Int) := by lia
      dsimp only [fdiv, isNeg, natAbs]
      simp only [hz, Bool.cond_false, toInt_nonneg, toInt_negative, Int.ediv_neg, this, false_or]
      by_cases h : n.toNat ∣ m.toNat
      · simp [h, Int.natCast_dvd_natCast.2 h]
      · have : ¬ (n.toNat : Int) ∣ m.toNat := fun e => h (Int.natCast_dvd_natCast.1 e)
        simp [h, this]; lia
  | negative m hm =>
    cases y with
    | nonneg n =>
      cases hz : GNat.isZero n with
      | true => simp [fdiv, isNeg, natAbs, hz, (GNat.isZero_iff n).1 hz]
      | false =>
        have hn := ne_zero_of_isZero hz
        have : (0 : Int) ≤ n.toNat := by lia
        dsimp only [fdiv, isNeg, natAbs]
        simp only [hz, Bool.cond_false, toInt_nonneg, toInt_negative, this, true_or,
          neg_ediv_nat _ _ hn]
        simp
    | negative n hn =>
      have : ¬ (0 : Int) ≤ -(n.toNat : Int) := by lia
      dsimp only [fdiv, isNeg, natAbs]
      simp only [toInt_negative, Int.ediv_neg, neg_ediv_nat _ _ hn, Int.neg_neg, Int.neg_dvd,
        Int.dvd_neg, this, false_or]
      by_cases h : n.toNat ∣ m.toNat
      · simp [h, Int.natCast_dvd_natCast.2 h]
      · have : ¬ (n.toNat : Int) ∣ m.toNat := fun e => h (Int.natCast_dvd_natCast.1 e)
        simp [h, this]

@[simp] public theorem toInt_fmod (x y : GInt A) : (fmod x y).toInt = x.toInt.fmod y.toInt := by
  rw [Int.fmod_eq_emod]
  cases x with
  | nonneg m =>
    cases y with
    | nonneg n =>
      cases hz : GNat.isZero n with
      | true => simp [fmod, natAbs, hz, (GNat.isZero_iff n).1 hz]
      | false => simp [fmod, isNeg, natAbs, hz]
    | negative n hn =>
      have hz : GNat.isZero n = false := by
        rw [← Bool.not_eq_true, GNat.isZero_iff]; exact hn
      have : ¬ (0 : Int) ≤ -(n.toNat : Int) := by lia
      have := Nat.mod_lt m.toNat (Nat.pos_of_ne_zero hn)
      dsimp only [fmod, isNeg, natAbs]
      simp only [hz, Bool.cond_false, toInt_nonneg, toInt_negative, Int.emod_neg]
      by_cases h : n.toNat ∣ m.toNat
      · have h' : GNat.isZero (m % n) = true := by
          rw [GNat.isZero_iff, GNat.toNat_hMod]; exact Nat.mod_eq_zero_of_dvd h
        simp [h', Int.natCast_dvd_natCast.2 h,
          Int.emod_eq_zero_of_dvd (Int.natCast_dvd_natCast.2 h)]
      · have h' : GNat.isZero (m % n) = false := by
          rw [← Bool.not_eq_true, GNat.isZero_iff, GNat.toNat_hMod]
          exact fun e => h (Nat.dvd_of_mod_eq_zero e)
        have : ¬ (n.toNat : Int) ∣ m.toNat := fun e => h (Int.natCast_dvd_natCast.1 e)
        simp [h', this, GNat.toNat_hSub]
        lia
  | negative m hm =>
    cases y with
    | nonneg n =>
      cases hz : GNat.isZero n with
      | true => simp [fmod, natAbs, hz, (GNat.isZero_iff n).1 hz]
      | false =>
        have hn := ne_zero_of_isZero hz
        have : (0 : Int) ≤ n.toNat := by lia
        dsimp only [fmod, isNeg, natAbs]
        simp only [hz, Bool.cond_false, toInt_nonneg, toInt_negative, this, true_or, ite_true,
          Int.add_zero]
        rw [← emod_key m n hn]
        simp
    | negative n hn =>
      have hz : GNat.isZero n = false := by
        rw [← Bool.not_eq_true, GNat.isZero_iff]; exact hn
      have : ¬ (0 : Int) ≤ -(n.toNat : Int) := by lia
      have := Nat.mod_lt m.toNat (Nat.pos_of_ne_zero hn)
      dsimp only [fmod, isNeg, natAbs]
      simp only [hz, Bool.cond_false, toInt_negative, Int.emod_neg, neg_emod_nat _ _ hn,
        Int.neg_dvd, Int.dvd_neg]
      by_cases h : n.toNat ∣ m.toNat
      · simp [h, Int.natCast_dvd_natCast.2 h, Nat.mod_eq_zero_of_dvd h]
      · have : ¬ (n.toNat : Int) ∣ m.toNat := fun e => h (Int.natCast_dvd_natCast.1 e)
        simp [h, this]
        lia


/-- The quotient rounded up, GMP's `mpz_cdiv_q`: `cdiv x 0 = 0`. -/
@[inline, expose] public def cdiv (x y : GInt A) : GInt A := neg (fdiv (neg x) y)

/-- The remainder of `cdiv`, GMP's `mpz_cdiv_r`: the opposite sign of `y`, and `cmod x 0 = x`. -/
@[inline, expose] public def cmod (x y : GInt A) : GInt A := neg (fmod (neg x) y)

@[simp] public theorem toInt_cdiv (x y : GInt A) :
    (cdiv x y).toInt = -((-x.toInt).fdiv y.toInt) := by
  simp [cdiv]

@[simp] public theorem toInt_cmod (x y : GInt A) :
    (cmod x y).toInt = -((-x.toInt).fmod y.toInt) := by
  simp [cmod]

/-! ## Quotient and remainder together, by one division -/

/-- `(tdiv x y, tmod x y)` by one division of the magnitudes. -/
@[expose, specialize] public def tdivMod (x y : GInt A) : GInt A × GInt A :=
  let p := GNat.divMod x.natAbs y.natAbs
  (ofSign (x.isNeg != y.isNeg) p.1, ofSign x.isNeg p.2)

public theorem tdivMod_eq (x y : GInt A) : tdivMod x y = (tdiv x y, tmod x y) := by
  unfold tdivMod
  rw [GNat.divMod_eq]
  rfl

/-- `(fdiv x y, fmod x y)` by one division of the magnitudes. -/
@[expose, specialize] public def fdivMod (x y : GInt A) : GInt A × GInt A :=
  let p := GNat.divMod x.natAbs y.natAbs
  bif x.isNeg == y.isNeg then (nonneg p.1, bif GNat.isZero y.natAbs then x else ofSign y.isNeg p.2)
  else bif GNat.isZero y.natAbs then (nonneg 0, x)
  else bif GNat.isZero p.2 then (ofSign true p.1, nonneg 0)
  else (ofSign true (p.1 + 1), ofSign y.isNeg (y.natAbs - p.2))

public theorem fdivMod_eq (x y : GInt A) : fdivMod x y = (fdiv x y, fmod x y) := by
  unfold fdivMod fdiv fmod Internal.ceilDiv
  rw [GNat.divMod_eq]
  generalize hz : GNat.isZero y.natAbs = z
  generalize he : (x.isNeg == y.isNeg) = e
  cases hr : GNat.isZero (GNat.mod x.natAbs y.natAbs) <;>
  have hr' : GNat.isZero (x.natAbs % y.natAbs) = _ := hr <;>
  cases z <;> cases e <;> simp only [Bool.cond_true, Bool.cond_false, hr, hr'] <;> rfl

/-- `(cdiv x y, cmod x y)` by one division of the magnitudes. -/
@[inline, expose] public def cdivMod (x y : GInt A) : GInt A × GInt A :=
  let p := fdivMod (neg x) y
  (neg p.1, neg p.2)

public theorem cdivMod_eq (x y : GInt A) : cdivMod x y = (cdiv x y, cmod x y) := by
  unfold cdivMod
  rw [fdivMod_eq]
  rfl

public theorem toInt_cdiv_mul_add_cmod (x y : GInt A) :
    y.toInt * (cdiv x y).toInt + (cmod x y).toInt = x.toInt := by
  have := Int.mul_fdiv_add_fmod (-x.toInt) y.toInt
  simp only [toInt_cdiv, toInt_cmod]
  lia

/-! ## Products and quotients by natural numbers -/

/-- `n / g`, without dividing when `g = 1`. -/
@[inline, expose] public def divN (n g : GNat A) : GNat A :=
  bif GNat.isOne g then n else n / g

@[simp] public theorem toNat_divN (n g : GNat A) : (divN n g).toNat = n.toNat / g.toNat := by
  unfold divN
  cases h : GNat.isOne g
  · simp
  · simp [(GNat.isOne_iff g).1 h]

/-- `x n`, for a natural number `n`. -/
@[expose, specialize] public def mulN (x : GInt A) (n : GNat A) : GInt A :=
  ofSign x.isNeg (x.natAbs * n)

@[simp] public theorem toInt_mulN (x : GInt A) (n : GNat A) :
    (mulN x n).toInt = x.toInt * n.toNat := by
  rw [mulN, toInt_ofSign, toInt_eq_signed x, GNat.toNat_hMul]
  cases x.isNeg <;> simp [Int.neg_mul]

/--
`x / g` rounded toward zero, without dividing when `g = 1`: the exact quotient when `g ∣ x`.
-/
@[expose, specialize] public def divExactN (x : GInt A) (g : GNat A) : GInt A :=
  bif GNat.isOne g then x else ofSign x.isNeg (x.natAbs / g)

@[simp] public theorem toInt_divExactN (x : GInt A) (g : GNat A) :
    (divExactN x g).toInt = x.toInt.tdiv g.toNat := by
  unfold divExactN
  cases h : GNat.isOne g
  · have h2 : tdiv x (nonneg g) = ofSign x.isNeg (x.natAbs / g) := by
      rw [tdiv]; congr 1; cases x.isNeg <;> rfl
    have := toInt_tdiv x (nonneg g)
    rw [h2, toInt_nonneg] at this
    simpa using this
  · simp [(GNat.isOne_iff g).1 h]

/-- Whether the integer is zero. -/
@[expose, specialize] public def isZero : GInt A → Bool
  | nonneg n => GNat.isZero n
  | negative _ _ => false

public theorem isZero_iff (x : GInt A) : x.isZero = true ↔ x.toInt = 0 := by
  cases x with
  | nonneg n => simp [isZero, GNat.isZero_iff]
  | negative n h => simp only [isZero, toInt_negative, Bool.false_eq_true, false_iff]; lia

/-! ## Comparison -/

/-- Whether `x < y`. -/
@[expose, specialize] public def blt : GInt A → GInt A → Bool
  | nonneg a, nonneg b => GNat.blt a b
  | nonneg _, negative _ _ => false
  | negative _ _, nonneg _ => true
  | negative a _, negative b _ => GNat.blt b a

public theorem blt_iff (x y : GInt A) : blt x y = true ↔ x.toInt < y.toInt := by
  cases x with
  | nonneg a =>
    cases y with
    | nonneg b => simp only [blt, GNat.blt_iff, toInt]; lia
    | negative b hb => simp only [blt, toInt, Bool.false_eq_true, false_iff]; lia
  | negative a ha =>
    cases y with
    | nonneg b => simp only [blt, toInt, true_iff]; lia
    | negative b hb => simp only [blt, GNat.blt_iff, toInt]; lia

/-- Decides equality on the representation, which is unique. -/
@[expose, specialize] public def decEq : (x y : GInt A) → Decidable (x = y)
  | nonneg a, nonneg b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun h' => h (by cases h'; rfl)
  | nonneg _, negative _ _ => isFalse fun h' => by cases h'
  | negative _ _, nonneg _ => isFalse fun h' => by cases h'
  | negative a _, negative b _ =>
    if h : a = b then isTrue (by subst h; rfl) else isFalse fun h' => h (by cases h'; rfl)

/-- The sign, like `Int.sign`: `-1`, `0` or `1`. -/
@[expose, specialize] public def sign : GInt A → Int
  | nonneg n => if GNat.isZero n then 0 else 1
  | negative _ _ => -1

@[simp] public theorem sign_eq (x : GInt A) : x.sign = x.toInt.sign := by
  cases x with
  | nonneg n =>
    simp only [sign, toInt]
    split
    · rename_i h; rw [(GNat.isZero_iff n).1 h]; rfl
    · rename_i h
      rw [GNat.isZero_iff] at h
      rw [Int.sign_natCast_of_ne_zero h]
  | negative n h =>
    simp only [sign, toInt]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [hk]
    rfl

/-! ## Shifts -/

/-- `x <<< n = x * 2ⁿ`. -/
@[expose, specialize] public def shiftLeft (x : GInt A) (n : Nat) : GInt A :=
  ofSign x.isNeg (GNat.shiftLeft x.natAbs n)

/-- `x >>> n = ⌊x / 2ⁿ⌋`, like `Int`'s: `-m >>> n = -(⌊(m - 1) / 2ⁿ⌋ + 1)`. -/
@[expose, specialize] public def shiftRight (x : GInt A) (n : Nat) : GInt A :=
  match x with
  | nonneg m => nonneg (GNat.shiftRight m n)
  | negative m _ => negative (GNat.shiftRight (m - 1) n + 1) (by simp)

@[simp] public theorem toInt_shiftLeft (x : GInt A) (n : Nat) :
    (shiftLeft x n).toInt = x.toInt <<< n := by
  rw [shiftLeft, toInt_ofSign, toInt_eq_signed x, Int.shiftLeft_eq, GNat.toNat_shiftLeft]
  cases x.isNeg <;> simp [Int.neg_mul]

@[simp] public theorem toInt_shiftRight (x : GInt A) (n : Nat) :
    (shiftRight x n).toInt = x.toInt >>> n := by
  cases x with
  | nonneg m =>
    rw [shiftRight, toInt_nonneg, toInt_nonneg, GNat.toNat_shiftRight, Int.shiftRight_eq_div_pow,
      Int.natCast_ediv]
  | negative m h =>
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos n))
    rw [shiftRight, toInt_negative, toInt_negative, Int.shiftRight_eq_div_pow, GNat.toNat_hAdd,
      GNat.toNat_shiftRight, GNat.toNat_hSub, GNat.toNat_ofNat', hk, hb,
      show -((k.succ : Nat) : Int) = Int.negSucc k by rw [Int.negSucc_eq]; simp,
      Int.negSucc_ediv_ofNat_succ, Int.negSucc_eq]
    simp

/-! ## Bits, in two's complement

An integer is an infinite sequence of bits in two's complement, like GMP's and `Int`'s `~~~` and
`>>>`: bit `i` of `x` is `(x >>> i) % 2`, and a negative `-m` is `~(m - 1)`, all bits of `m - 1`
flipped. The operations work on magnitudes: `a & ~b = a ^ (a & b)`, `~a & ~b = ~(a | b)`,
`a | ~b = ~(b ^ (b & a))`, `~a | ~b = ~(a & b)`, `a ^ ~b = ~(a ^ b)` and `~a ^ ~b = a ^ b`.
Each operation is specified bit by bit, and `eq_of_bits` says that the bits determine an integer.
-/

/-- `~n = -n - 1`, for a magnitude `n`. -/
@[expose, specialize] public def Internal.notN (n : GNat A) : GInt A :=
  negative (n + 1) (by simp)

/-- `~x = -x - 1`, flipping every bit. -/
@[expose, specialize] public def not : GInt A → GInt A
  | nonneg n => notN n
  | negative m _ => nonneg (m - 1)

/-- `x & y`, bit by bit. -/
@[expose, specialize] public def land : GInt A → GInt A → GInt A
  | nonneg x, nonneg y => nonneg (x.land y)
  | nonneg x, negative y _ => nonneg (x.xor (x.land (y - 1)))
  | negative x _, nonneg y => nonneg (y.xor (y.land (x - 1)))
  | negative x _, negative y _ => notN ((x - 1).lor (y - 1))

/-- `x | y`, bit by bit. -/
@[expose, specialize] public def lor : GInt A → GInt A → GInt A
  | nonneg x, nonneg y => nonneg (x.lor y)
  | nonneg x, negative y _ => notN ((y - 1).xor ((y - 1).land x))
  | negative x _, nonneg y => notN ((x - 1).xor ((x - 1).land y))
  | negative x _, negative y _ => notN ((x - 1).land (y - 1))

/-- `x ^ y`, bit by bit. -/
@[expose, specialize] public def xor : GInt A → GInt A → GInt A
  | nonneg x, nonneg y => nonneg (x.xor y)
  | nonneg x, negative y _ => notN (x.xor (y - 1))
  | negative x _, nonneg y => notN ((x - 1).xor y)
  | negative x _, negative y _ => nonneg ((x - 1).xor (y - 1))

/-- Bit `i` of `x`, in two's complement, like GMP's `mpz_tstbit`. -/
@[expose, specialize] public def testBit (x : GInt A) (i : Nat) : Bool :=
  match x with
  | nonneg m => !(GNat.land (GNat.shiftRight m i) (GNat.ofNat 1)).isZero
  | negative m _ => (GNat.land (GNat.shiftRight (m - 1) i) (GNat.ofNat 1)).isZero

/-- Bit `i` of an integer, in two's complement. -/
private theorem bit_ofNat (n i : Nat) : ((n : Int) >>> i) % 2 = 1 ↔ n.testBit i = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, ← Int.natCast_shiftRight, Nat.shiftRight_eq_div_pow]
  lia

private theorem bit_negSucc (n i : Nat) : (Int.negSucc n >>> i) % 2 = 1 ↔ n.testBit i = false := by
  rw [Int.negSucc_shiftRight, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not,
    Nat.shiftRight_eq_div_pow, Int.negSucc_eq]
  lia

/-- Two integers with the same bits are equal. -/
public theorem eq_of_bits {x y : Int} (h : ∀ i : Nat, (x >>> i) % 2 = 1 ↔ (y >>> i) % 2 = 1) : x = y := by
  have big : ∀ n i : Nat, n < i → n.testBit i = false := fun n i hi =>
    Nat.testBit_lt_two_pow (Nat.lt_trans hi (Nat.lt_two_pow_self))
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      congr 1; apply Nat.eq_of_testBit_eq; intro i
      have := h i; rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, bit_ofNat, bit_ofNat] at this
      cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
    | negSucc b =>
      have := h (a + b + 1)
      rw [Int.ofNat_eq_natCast, bit_ofNat, bit_negSucc, big a (a + b + 1) (by lia), big b (a + b + 1) (by lia)] at this
      simp at this
  | negSucc a =>
    cases y with
    | ofNat b =>
      have := h (a + b + 1)
      rw [Int.ofNat_eq_natCast, bit_ofNat, bit_negSucc, big a (a + b + 1) (by lia), big b (a + b + 1) (by lia)] at this
      simp at this
    | negSucc b =>
      congr 1; apply Nat.eq_of_testBit_eq; intro i
      have := h i; rw [bit_negSucc, bit_negSucc] at this
      cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

private theorem toInt_negative_eq (m : GNat A) (h : m.toNat ≠ 0) :
    (negative m h).toInt = Int.negSucc (m - 1).toNat := by
  rw [toInt_negative, GNat.toNat_hSub, GNat.toNat_ofNat', Int.negSucc_eq]; lia

private theorem toInt_notN (n : GNat A) : (notN n).toInt = Int.negSucc n.toNat := by
  rw [notN, toInt_negative, GNat.toNat_hAdd, GNat.toNat_ofNat', Int.negSucc_eq]; lia

/-- The bits of `x`, through the magnitudes. -/
private theorem bit_toInt (x : GInt A) (i : Nat) : (x.toInt >>> i) % 2 = 1 ↔
    match x with
    | nonneg m => m.toNat.testBit i = true
    | negative m _ => (m - 1).toNat.testBit i = false := by
  cases x with
  | nonneg m => rw [toInt_nonneg, bit_ofNat]
  | negative m h => rw [toInt_negative_eq, bit_negSucc]

@[simp] public theorem toInt_not (x : GInt A) : (not x).toInt = ~~~x.toInt := by
  cases x with
  | nonneg n => rw [not, toInt_notN, toInt_nonneg, Int.not_eq_neg_sub_one, Int.negSucc_eq]; lia
  | negative m h =>
    rw [not, toInt_nonneg, toInt_negative_eq, Int.not_eq_neg_sub_one, Int.negSucc_eq]; lia

public theorem bit_land (x y : GInt A) (i : Nat) : ((land x y).toInt >>> i) % 2 = 1 ↔
    (x.toInt >>> i) % 2 = 1 ∧ (y.toInt >>> i) % 2 = 1 := by
  cases x <;> cases y <;>
    simp only [land, bit_toInt, toInt_notN, bit_negSucc, GNat.toNat_land, GNat.toNat_lor,
      GNat.toNat_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] <;>
    grind

public theorem bit_lor (x y : GInt A) (i : Nat) : ((lor x y).toInt >>> i) % 2 = 1 ↔
    (x.toInt >>> i) % 2 = 1 ∨ (y.toInt >>> i) % 2 = 1 := by
  cases x <;> cases y <;>
    simp only [lor, bit_toInt, toInt_notN, bit_negSucc, GNat.toNat_land, GNat.toNat_lor,
      GNat.toNat_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] <;>
    grind

public theorem bit_xor (x y : GInt A) (i : Nat) : ((xor x y).toInt >>> i) % 2 = 1 ↔
    ¬((x.toInt >>> i) % 2 = 1 ↔ (y.toInt >>> i) % 2 = 1) := by
  cases x <;> cases y <;>
    simp only [xor, bit_toInt, toInt_notN, bit_negSucc, GNat.toNat_xor, Nat.testBit_xor] <;>
    grind

public theorem testBit_iff (x : GInt A) (i : Nat) : x.testBit i = true ↔ (x.toInt >>> i) % 2 = 1 := by
  rw [bit_toInt]
  cases x with
  | nonneg m =>
    simp only [testBit, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, GNat.isZero_iff,
      GNat.toNat_land, GNat.toNat_shiftRight, GNat.toNat_ofNat, Nat.and_one_is_mod,
      Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    lia
  | negative m h =>
    simp only [testBit, GNat.isZero_iff, GNat.toNat_land, GNat.toNat_shiftRight, GNat.toNat_ofNat,
      Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
    lia

/-! ### Scanning for a bit -/

/--
The first bit `r ≥ s` of `x` that is one, like GMP's `mpz_scan1`, or none when there is none, for
`x ≥ 0` (`scan1_some`, `scan1_none`): the trailing zeros of `x >>> s`, through the magnitudes.
-/
@[expose, specialize] public def scan1 (x : GInt A) (s : Nat) : Option Nat :=
  match x with
  | nonneg m =>
    let y := GNat.shiftRight m s
    if y.isZero then none else some (s + y.ctz)
  | negative m _ => some (s + (GNat.shiftRight (m - 1) s + 1).ctz)

/--
The first bit `r ≥ s` of `x` that is zero, like GMP's `mpz_scan0`, or none when there is none, for
`x < 0` (`scan0_some`, `scan0_none`).
-/
@[expose, specialize] public def scan0 (x : GInt A) (s : Nat) : Option Nat :=
  match x with
  | nonneg m => some (s + (GNat.shiftRight m s + 1).ctz)
  | negative m _ =>
    let y := GNat.shiftRight (m - 1) s
    if y.isZero then none else some (s + y.ctz)

/-- The first one bit of `n` from `s`, from the trailing zeros of `y = n >>> s ≠ 0`. -/
private theorem first_one (n s : Nat) (y : GNat A) (hy : y.toNat = n >>> s) (h0 : y.toNat ≠ 0) :
    n.testBit (s + y.ctz) = true ∧ ∀ k, s ≤ k → k < s + y.ctz → n.testBit k = false := by
  obtain ⟨h₁, h₂⟩ := GNat.ctz_spec y h0
  rw [hy, Nat.testBit_shiftRight] at h₁
  refine ⟨h₁, fun k hk hk' => ?_⟩
  have := h₂ (k - s) (by lia)
  rwa [hy, Nat.testBit_shiftRight, Nat.add_sub_cancel' hk] at this

/-- The first zero bit of `n` from `s`, from the trailing zeros of `y = (n >>> s) + 1`. -/
private theorem first_zero (n s : Nat) (y : GNat A) (hy : y.toNat = (n >>> s) + 1) :
    n.testBit (s + y.ctz) = false ∧ ∀ k, s ≤ k → k < s + y.ctz → n.testBit k = true := by
  have h0 : y.toNat ≠ 0 := by lia
  obtain ⟨h₁, h₂⟩ := GNat.ctz_spec y h0
  have e : ∀ j, n.testBit (s + j) = (y.toNat.testBit j ^^ decide (j < y.ctz + 1)) := by
    intro j; rw [← GNat.testBit_sub_one y h0, hy, Nat.add_sub_cancel, Nat.testBit_shiftRight]
  refine ⟨by rw [e, h₁]; simp, fun k hk hk' => ?_⟩
  have := e (k - s)
  rw [Nat.add_sub_cancel' hk, h₂ (k - s) (by lia)] at this
  rw [this]; simp; lia

/-- No bit of `n` from `s` is one when `n >>> s = 0`. -/
private theorem no_one (n s : Nat) (h : n >>> s = 0) (k : Nat) (hk : s ≤ k) : n.testBit k = false := by
  have := congrArg (Nat.testBit · (k - s)) h
  simp only [Nat.testBit_shiftRight, Nat.add_sub_cancel' hk, Nat.zero_testBit] at this
  exact this

public theorem scan1_some {x : GInt A} {s r : Nat} (h : x.scan1 s = some r) :
    s ≤ r ∧ (x.toInt >>> r) % 2 = 1 ∧ ∀ k, s ≤ k → k < r → ¬(x.toInt >>> k) % 2 = 1 := by
  cases x with
  | nonneg m =>
    simp only [scan1] at h
    split at h
    · cases h
    · rename_i h0
      cases h
      rw [GNat.isZero_iff] at h0
      obtain ⟨h₁, h₂⟩ := first_one m.toNat s _ (by rw [GNat.toNat_shiftRight, Nat.shiftRight_eq_div_pow]) h0
      refine ⟨by lia, ?_, fun k hk hk' => ?_⟩
      · rw [bit_toInt]; dsimp only; exact h₁
      · rw [bit_toInt]; dsimp only; rw [h₂ k hk hk']; simp
  | negative m hm =>
    simp only [scan1, Option.some.injEq] at h
    subst h
    obtain ⟨h₁, h₂⟩ := first_zero (m - 1).toNat s (GNat.shiftRight (m - 1) s + 1)
      (by rw [GNat.toNat_hAdd, GNat.toNat_shiftRight, GNat.toNat_ofNat', Nat.shiftRight_eq_div_pow])
    refine ⟨by lia, ?_, fun k hk hk' => ?_⟩
    · rw [bit_toInt]; dsimp only; exact h₁
    · rw [bit_toInt]; dsimp only; rw [h₂ k hk hk']; simp

public theorem scan1_none {x : GInt A} {s : Nat} (h : x.scan1 s = none) (k : Nat) (hk : s ≤ k) :
    ¬(x.toInt >>> k) % 2 = 1 := by
  cases x with
  | nonneg m =>
    simp only [scan1] at h
    split at h
    · rename_i h0
      rw [GNat.isZero_iff, GNat.toNat_shiftRight, ← Nat.shiftRight_eq_div_pow] at h0
      rw [bit_toInt]; dsimp only; rw [no_one _ s h0 k hk]; simp
    · cases h
  | negative m hm => simp [scan1] at h

public theorem scan0_some {x : GInt A} {s r : Nat} (h : x.scan0 s = some r) :
    s ≤ r ∧ ¬(x.toInt >>> r) % 2 = 1 ∧ ∀ k, s ≤ k → k < r → (x.toInt >>> k) % 2 = 1 := by
  cases x with
  | nonneg m =>
    simp only [scan0, Option.some.injEq] at h
    subst h
    obtain ⟨h₁, h₂⟩ := first_zero m.toNat s (GNat.shiftRight m s + 1)
      (by rw [GNat.toNat_hAdd, GNat.toNat_shiftRight, GNat.toNat_ofNat', Nat.shiftRight_eq_div_pow])
    refine ⟨by lia, ?_, fun k hk hk' => ?_⟩
    · rw [bit_toInt]; dsimp only; rw [h₁]; simp
    · rw [bit_toInt]; dsimp only; exact h₂ k hk hk'
  | negative m hm =>
    simp only [scan0] at h
    split at h
    · cases h
    · rename_i h0
      cases h
      rw [GNat.isZero_iff] at h0
      obtain ⟨h₁, h₂⟩ := first_one (m - 1).toNat s _ (by rw [GNat.toNat_shiftRight, Nat.shiftRight_eq_div_pow]) h0
      refine ⟨by lia, ?_, fun k hk hk' => ?_⟩
      · rw [bit_toInt]; dsimp only; rw [h₁]; simp
      · rw [bit_toInt]; dsimp only; exact h₂ k hk hk'

public theorem scan0_none {x : GInt A} {s : Nat} (h : x.scan0 s = none) (k : Nat) (hk : s ≤ k) :
    (x.toInt >>> k) % 2 = 1 := by
  cases x with
  | nonneg m => simp [scan0] at h
  | negative m hm =>
    simp only [scan0] at h
    split at h
    · rename_i h0
      rw [GNat.isZero_iff, GNat.toNat_shiftRight, ← Nat.shiftRight_eq_div_pow] at h0
      rw [bit_toInt]; dsimp only; rw [no_one _ s h0 k hk]
    · cases h

/-! ## Greatest common divisor -/

section Gcd

variable [GcdLimbs A]

/-- The greatest common divisor of the magnitudes, like `Int.gcd`. -/
@[expose, specialize] public def gcd (x y : GInt A) : GNat A := GNat.gcd x.natAbs y.natAbs

@[simp] public theorem toNat_gcd (x y : GInt A) : (gcd x y).toNat = x.toInt.gcd y.toInt := by
  rw [gcd, GNat.toNat_gcd, toNat_natAbs, toNat_natAbs]
  rfl

/-- The least common multiple of the magnitudes, like `Int.lcm`. -/
@[expose, specialize] public def lcm (x y : GInt A) : GNat A := GNat.lcm x.natAbs y.natAbs

@[simp] public theorem toNat_lcm (x y : GInt A) : (lcm x y).toNat = x.toInt.lcm y.toInt := by
  rw [lcm, GNat.toNat_lcm, toNat_natAbs, toNat_natAbs]
  rfl

end Gcd

/-- Bezout's identity from a cofactor `S` of `X` modulo `|Y| / G`, with `t` by exact division. -/
private theorem bezout_of_cong (X Y S₀ S : Int) (G : Nat) (hG : G = Nat.gcd X.natAbs Y.natAbs)
    (hd : (Y.natAbs : Int) ∣ G - S₀ * X)
    (hS : ∃ k : Int, S = S₀ + k * ((Y.natAbs / G : Nat) : Int)) :
    S * X + (G - S * X).tdiv Y * Y = G := by
  obtain ⟨k, hk⟩ := hS
  -- `|Y| / G * X = |Y| * (X / G)`, as `G` divides both.
  obtain ⟨u, hu⟩ : (G : Int) ∣ X := by
    rw [hG]; exact Int.ofNat_dvd_left.2 (Nat.gcd_dvd_left _ _)
  have hGY : Y.natAbs / G * G = Y.natAbs := by
    rw [hG]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hBX : ((Y.natAbs / G : Nat) : Int) * X = Y.natAbs * u := by
    rw [hu, ← Int.mul_assoc, ← Int.natCast_mul, hGY]
  have hd' : (Y.natAbs : Int) ∣ G - S * X := by
    have : (G : Int) - S * X = (G - S₀ * X) + Y.natAbs * (-(k * u)) := by
      rw [hk, Int.add_mul, Int.mul_assoc, hBX]; grind
    rw [this]
    exact Int.dvd_add hd (Int.dvd_mul_right _ _)
  have hY : Y ∣ G - S * X := Int.natAbs_dvd.1 hd'
  rw [Int.tdiv_mul_cancel hY]
  grind

section GcdExt

variable [G : GcdLimbs A]

/--
`±m mod B`, the sign `-` when `neg`, for `0 < B`: without a division when `m < B`, as the
cofactor of `gcdExt` is but at the end of Euclid's algorithm.
-/
@[expose, specialize] public def Internal.signedMod (neg : Bool) (m B : GNat A) : GInt A :=
  if GNat.blt m B then bif neg then nonneg (GNat.sub B m) else nonneg m
  else emod (ofSign neg m) (nonneg B)

omit G in
/-- `signedMod` differs from `±m` by a multiple of `B`. -/
public theorem Internal.signedMod_cong (neg : Bool) (m B : GNat A) :
    ∃ k : Int, (signedMod neg m B).toInt = (ofSign neg m).toInt + k * (B.toNat : Int) := by
  unfold signedMod
  split
  · rename_i hlt
    rw [GNat.blt_iff] at hlt
    rw [toInt_ofSign]
    cases neg
    · exact ⟨0, by simp [signed, toInt_nonneg]⟩
    · refine ⟨1, ?_⟩
      simp only [Bool.cond_true, toInt_nonneg, GNat.toNat_sub, signed, ite_true]
      lia
  · refine ⟨-((ofSign neg m).toInt / (B.toNat : Int)), ?_⟩
    rw [toInt_emod, toInt_nonneg, Int.emod_def]
    grind

/--
`gcdExt` from the cofactor `s` of the instance's `gcdExt`, with `|y| / g` and `t` by divisions:
`(g, s, t)` with `g = gcd(x, y)` and `s x + t y = g`, normalized like GMP's `mpz_gcdext`: `s` in
`(-|y| / 2g, |y| / 2g]`, `-1` rather than `1` at the top when `|y| = 2g` and `x < 0`, and `t` from
it; `(0, 0, 0)` for `x = y = 0`.
-/
@[expose, specialize] public def Internal.gcdExtDiv (x y : GInt A) : GNat A × GInt A × GInt A :=
  let r := G.gcdExt x.natAbs y.natAbs
  let g := r.1
  if g.isZero then (g, nonneg g, nonneg g)
  else
    let B : GInt A := nonneg (GNat.div y.natAbs g)
    let s₁ := Internal.signedMod (r.2.2 != x.isNeg) r.2.1 (GNat.div y.natAbs g)
    let s₂ := add s₁ s₁
    let s := bif blt B s₂ || (!blt s₂ B && x.isNeg) then sub s₁ B else s₁
    (g, s, tdiv (sub (nonneg g) (mul s x)) y)

/--
`gcdExt` from the matrix `M` of Euclid's algorithm on `|x|` and `|y|` (`GcdMat`), for `g ≠ 0` and
`m₂₂ < m₂₁`: `s` as in `gcdExtDiv`, with `|y| / g = m₂₁`, and `t` from `t₀ = ∓m₁₂`, the cofactor
of `y` that goes with `s₀ = ±m₂₂`, without a product or a division, as `s = s₀ + k |y| / g` with
`k ∈ {-1, 0, 1}` makes `t = t₀ - k x / g · sign y`.
-/
@[expose, specialize] public def Internal.gcdExtMat (x y : GInt A) (r : GcdMat A) :
    GNat A × GInt A × GInt A :=
  let B : GInt A := nonneg r.m21
  let k₁ := r.neg != x.isNeg
  let s₁ : GInt A := bif k₁ then nonneg (GNat.sub r.m21 r.m22) else nonneg r.m22
  let s₂ := add s₁ s₁
  let c := blt B s₂ || (!blt s₂ B && x.isNeg)
  let s := bif c then sub s₁ B else s₁
  let t₀ := ofSign (r.neg == y.isNeg) r.m12
  let adj := ofSign (x.isNeg != y.isNeg) r.m11
  let t := bif k₁ && !c then sub t₀ adj else bif !k₁ && c then add t₀ adj else t₀
  (r.g, s, t)

/--
`(g, s, t)` with `g = gcd(x, y)` and `s x + t y = g`, normalized like GMP's `mpz_gcdext`: `s` in
`(-|y| / 2g, |y| / 2g]`, `-1` rather than `1` at the top when `|y| = 2g` and `x < 0`, and `t` from
it; `(0, 0, 0)` for `x = y = 0`. From the instance's matrix (`gcdExtMat`) when it has one and
`s` needs no division, and otherwise by `gcdExtDiv`.
-/
@[expose, specialize] public def gcdExt (x y : GInt A) : GNat A × GInt A × GInt A :=
  match G.gcdExtM x.natAbs y.natAbs with
  | some r => if !r.g.isZero && GNat.blt r.m22 r.m21 then gcdExtMat x y r else gcdExtDiv x y
  | none => gcdExtDiv x y

omit G in
private theorem toInt_ofSign_mul (n : Bool) (m : GNat A) (x : GInt A) :
    (ofSign (n != x.isNeg) m).toInt * x.toInt =
      (if n then -1 else 1) * (m.toNat : Int) * (x.toInt.natAbs : Int) := by
  rw [toInt_ofSign, ← toNat_natAbs, toInt_eq_signed x]
  cases n <;> cases x.isNeg <;> simp [signed] <;> grind

public theorem Internal.gcdExtDiv_spec (x y : GInt A) :
    (gcdExtDiv x y).1.toNat = x.toInt.gcd y.toInt ∧
      (gcdExtDiv x y).2.1.toInt * x.toInt + (gcdExtDiv x y).2.2.toInt * y.toInt =
        (gcdExtDiv x y).1.toNat := by
  obtain ⟨hg, hd⟩ := G.gcdExt_spec x.natAbs y.natAbs
  rw [toNat_natAbs, toNat_natAbs] at hg hd
  unfold gcdExtDiv
  generalize G.gcdExt x.natAbs y.natAbs = r at hg hd
  obtain ⟨g, m, n⟩ := r
  dsimp only at hg hd ⊢
  have hgcd : g.toNat = x.toInt.gcd y.toInt := hg
  split
  · rename_i h0
    have : g.toNat = 0 := (GNat.isZero_iff g).1 h0
    refine ⟨hgcd, ?_⟩
    simp [toInt_nonneg, this]
  · rename_i h0
    have hG0 : g.toNat ≠ 0 := fun e => h0 ((GNat.isZero_iff g).2 e)
    refine ⟨hgcd, ?_⟩
    rw [toInt_tdiv, toInt_sub, toInt_mul, toInt_nonneg]
    apply bezout_of_cong x.toInt y.toInt ((ofSign (n != x.isNeg) m).toInt) _ g.toNat hg
    · rw [toInt_ofSign_mul]; exact hd
    · -- `s ≡ s₀ (mod B)`.
      have hB : (nonneg (GNat.div y.natAbs g) : GInt A).toInt =
          ((y.toInt.natAbs / g.toNat : Nat) : Int) := by
        rw [toInt_nonneg, GNat.toNat_div, toNat_natAbs]
      obtain ⟨k, hk⟩ := Internal.signedMod_cong (n != x.isNeg) m (GNat.div y.natAbs g)
      rw [GNat.toNat_div, toNat_natAbs] at hk
      dsimp only
      rw [Bool.cond_eq_ite]
      split
      · refine ⟨k - 1, ?_⟩
        rw [toInt_sub, hk, hB]
        grind
      · exact ⟨k, hk⟩

omit G in
/-- The algebra of `gcdExtMat`. -/
private theorem bezout_mat (X Y : Int) (g A B m₁₂ m₂₂ : Nat) (ε xn yn : Bool)
    (hX : X = signed xn (A * g)) (hY : Y = signed yn (B * g))
    (hd : (A * m₂₂ : Int) - m₁₂ * B = if ε then -1 else 1) (k s t : Int)
    (hs : s = signed (ε != xn) m₂₂ + k * B)
    (ht : t = signed (ε == yn) m₁₂ - k * signed (xn != yn) A) :
    s * X + t * Y = g := by
  subst hX hY hs ht
  cases ε <;> cases xn <;> cases yn <;> simp [signed] at hd ⊢ <;> push_cast <;> grind

omit G in
public theorem Internal.gcdExtMat_spec (x y : GInt A) (r : GcdMat A)
    (h : r.OK x.natAbs.toNat y.natAbs.toNat) (hl : r.m22.toNat < r.m21.toNat) :
    (gcdExtMat x y r).2.1.toInt * x.toInt + (gcdExtMat x y r).2.2.toInt * y.toInt =
      (gcdExtMat x y r).1.toNat := by
  obtain ⟨hx, hy, hd⟩ := h
  unfold gcdExtMat
  dsimp only
  generalize hk₁ : (r.neg != x.isNeg) = k₁
  generalize hc : (blt (nonneg r.m21) (add (bif k₁ then nonneg (GNat.sub r.m21 r.m22) else nonneg r.m22)
    (bif k₁ then nonneg (GNat.sub r.m21 r.m22) else nonneg r.m22)) ||
      (!blt (add (bif k₁ then nonneg (GNat.sub r.m21 r.m22) else nonneg r.m22)
        (bif k₁ then nonneg (GNat.sub r.m21 r.m22) else nonneg r.m22)) (nonneg r.m21) &&
        x.isNeg)) = c
  apply bezout_mat x.toInt y.toInt r.g.toNat r.m11.toNat r.m21.toNat r.m12.toNat r.m22.toNat
    r.neg x.isNeg y.isNeg (by rw [toInt_eq_signed, ← hx]) (by rw [toInt_eq_signed, ← hy]) hd
    ((if k₁ then 1 else 0) - (if c then 1 else 0))
  · rw [← hk₁]
    cases (r.neg != x.isNeg) <;> cases c <;>
      simp [toInt_sub, toInt_nonneg, GNat.toNat_sub, signed] <;> lia
  · rw [← hk₁]
    cases (r.neg != x.isNeg) <;> cases c <;>
      simp [toInt_sub, toInt_add, toInt_ofSign]

public theorem gcdExt_spec (x y : GInt A) :
    (gcdExt x y).1.toNat = x.toInt.gcd y.toInt ∧
      (gcdExt x y).2.1.toInt * x.toInt + (gcdExt x y).2.2.toInt * y.toInt =
        (gcdExt x y).1.toNat := by
  unfold gcdExt
  split
  · rename_i r hr
    have hok := G.gcdExtM_spec _ _ r hr
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', GNat.blt_iff] at hc
      refine ⟨?_, gcdExtMat_spec x y r hok hc.2⟩
      obtain ⟨hx, hy, hd⟩ := hok
      have := (NatOps.gcdExt_of_mat _ _ _ _ _ _ _ r.neg hx hy hd).1
      rw [toNat_natAbs, toNat_natAbs] at this
      exact this
    · exact gcdExtDiv_spec x y
  · exact gcdExtDiv_spec x y

private theorem pow_emod_emod (a n : Int) : ∀ e : Nat, (a % n) ^ e % n = a ^ e % n
  | 0 => by rw [Int.pow_zero, Int.pow_zero]
  | e + 1 => by rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, pow_emod_emod a n e, Int.emod_emod,
      ← Int.mul_emod]

/--
`xᵉ mod m`, in `[0, m)`, for `0 < m`, like GMP's `mpz_powm` with `e ≥ 0` (`GNat.powMod` on
`x % m`). The result for `m = 0` is unspecified.
-/
@[expose, specialize] public def powMod (x : GInt A) (e : Nat) (m : GNat A) : GNat A :=
  GNat.powMod (emod x (nonneg m)).natAbs e m

public theorem toNat_powMod (x : GInt A) (e : Nat) (m : GNat A) (hm : 0 < m.toNat) :
    ((powMod x e m).toNat : Int) = x.toInt ^ e % m.toNat := by
  have hm' : (m.toNat : Int) ≠ 0 := by lia
  rw [powMod, GNat.toNat_powMod _ _ _ hm, toNat_natAbs, toInt_emod, toInt_nonneg, Int.natCast_emod,
    Int.natCast_pow, Int.natAbs_of_nonneg (Int.emod_nonneg _ hm'), pow_emod_emod]

end GcdExt


/-! ## Decimal strings -/

/-- The decimal digits, with `-` in front of a negative integer, like `Int.repr`. -/
@[expose, specialize] public def repr : GInt A → String
  | nonneg n => n.repr
  | negative n _ => "-" ++ n.repr

public theorem repr_eq (x : GInt A) : x.repr = x.toInt.repr := by
  rw [Int.repr_eq_ite]
  cases x with
  | nonneg n => simp [repr, GNat.repr_eq]
  | negative n h =>
    have : ¬ (0 : Int) ≤ -(n.toNat : Int) := by lia
    simp [repr, GNat.repr_eq, h]

/-! ## Instances -/

public instance : DecidableEq (GInt A) := decEq
public instance : Neg (GInt A) := ⟨neg⟩
public instance : Add (GInt A) := ⟨add⟩
public instance : Sub (GInt A) := ⟨sub⟩
public instance : Mul (GInt A) := ⟨mul⟩
public instance : Div (GInt A) := ⟨ediv⟩
public instance : Mod (GInt A) := ⟨emod⟩
public instance : Pow (GInt A) Nat := ⟨pow⟩
public instance : LT (GInt A) := ⟨fun x y => x.toInt < y.toInt⟩
public instance : LE (GInt A) := ⟨fun x y => x.toInt ≤ y.toInt⟩
public instance (x y : GInt A) : Decidable (x < y) :=
  decidable_of_iff (blt x y = true) (blt_iff x y)
public instance (x y : GInt A) : Decidable (x ≤ y) :=
  decidable_of_iff (blt y x = false) (by
    show blt y x = false ↔ x.toInt ≤ y.toInt
    rw [← Bool.not_eq_true, blt_iff]
    lia)
public instance : Ord (GInt A) := ⟨fun x y => compareOfLessAndEq x y⟩
public instance : HShiftLeft (GInt A) Nat (GInt A) := ⟨shiftLeft⟩
public instance : HShiftRight (GInt A) Nat (GInt A) := ⟨shiftRight⟩
public instance : Complement (GInt A) := ⟨not⟩
public instance : AndOp (GInt A) := ⟨land⟩
public instance : OrOp (GInt A) := ⟨lor⟩
public instance : XorOp (GInt A) := ⟨xor⟩
public instance (n : Nat) : OfNat (GInt A) n := ⟨ofNat n⟩
public instance : IntCast (GInt A) := ⟨ofInt⟩
public instance : NatCast (GInt A) := ⟨ofNat⟩
public instance : Inhabited (GInt A) := ⟨nonneg (.small 0)⟩
public instance : Hashable (GInt A) where
  hash
    | nonneg n => hash n
    | negative n _ => mixHash 1 (hash n)
public instance : ToString (GInt A) := ⟨repr⟩
public instance : Repr (GInt A) where
  reprPrec x prec := if x.isNeg then Repr.addAppParen x.repr prec else x.repr

@[simp] public theorem toInt_hNeg (x : GInt A) : (-x).toInt = -x.toInt := toInt_neg x
@[simp] public theorem toInt_hAdd (x y : GInt A) : (x + y).toInt = x.toInt + y.toInt :=
  toInt_add x y
@[simp] public theorem toInt_hSub (x y : GInt A) : (x - y).toInt = x.toInt - y.toInt :=
  toInt_sub x y
@[simp] public theorem toInt_hMul (x y : GInt A) : (x * y).toInt = x.toInt * y.toInt :=
  toInt_mul x y
@[simp] public theorem toInt_hDiv (x y : GInt A) : (x / y).toInt = x.toInt / y.toInt :=
  toInt_ediv x y
@[simp] public theorem toInt_hMod (x y : GInt A) : (x % y).toInt = x.toInt % y.toInt :=
  toInt_emod x y
@[simp] public theorem toInt_hPow (x : GInt A) (n : Nat) : (x ^ n).toInt = x.toInt ^ n :=
  toInt_pow x n
@[simp] public theorem toInt_hShiftLeft (x : GInt A) (n : Nat) :
    (x <<< n).toInt = x.toInt <<< n := toInt_shiftLeft x n
@[simp] public theorem toInt_hShiftRight (x : GInt A) (n : Nat) :
    (x >>> n).toInt = x.toInt >>> n := toInt_shiftRight x n
@[simp] public theorem toInt_ofNat' (n : Nat) : (OfNat.ofNat n : GInt A).toInt = n :=
  toInt_ofNat n
@[simp] public theorem toInt_zero : (0 : GInt A).toInt = 0 := toInt_ofNat 0
@[simp] public theorem toInt_one : (1 : GInt A).toInt = 1 := toInt_ofNat 1
@[simp] public theorem toInt_intCast (i : Int) : ((i : GInt A)).toInt = i := toInt_ofInt i
@[simp] public theorem toInt_natCast (n : Nat) : ((n : GInt A)).toInt = n := toInt_ofNat n
public theorem lt_iff_toInt_lt {x y : GInt A} : x < y ↔ x.toInt < y.toInt := Iff.rfl
public theorem le_iff_toInt_le {x y : GInt A} : x ≤ y ↔ x.toInt ≤ y.toInt := Iff.rfl

/-! ## With a word

`x + w`, `x - w` and `x * w` for a word `w`, taken unboxed, for the `_ui` functions of the C API:
no `GInt` or `GNat` of the word is built.
-/

/-- `x + w`. -/
@[expose, specialize] public def addW (x : GInt A) (w : UInt64) : GInt A :=
  match x with
  | nonneg n => nonneg (n.addW w)
  | negative n _ =>
    match n with
    | .small a => if a ≤ w then nonneg (.small (w - a)) else ofSign true (.small (a - w))
    | .large a h => ofSign true (GNat.subW (.large a h) w)

/-- `x - w`. -/
@[expose, specialize] public def subW (x : GInt A) (w : UInt64) : GInt A :=
  match x with
  | negative n _ => ofSign true (n.addW w)
  | nonneg n =>
    match n with
    | .small a => if w ≤ a then nonneg (.small (a - w)) else ofSign true (.small (w - a))
    | .large a h => nonneg (GNat.subW (.large a h) w)

/-- `x * w`. -/
@[expose, specialize] public def mulW (x : GInt A) (w : UInt64) : GInt A :=
  ofSign x.isNeg (x.natAbs.mulW w)

private theorem large_ge (a : A) (h : C.trimmed a = true ∧ 2 ^ 64 ≤ C.val a) (w : UInt64) :
    w.toNat ≤ (GNat.large a h : GNat A).toNat := by
  have := w.toNat_lt
  simp only [GNat.toNat]
  lia

@[simp] public theorem toInt_addW (x : GInt A) (w : UInt64) :
    (addW x w).toInt = x.toInt + w.toNat := by
  cases x with
  | nonneg n => simp [addW]
  | negative n _ =>
    cases n with
    | small a =>
      simp only [addW]
      split
      · rename_i h
        have := UInt64.le_iff_toNat_le.1 h
        simp [UInt64.toNat_sub_of_le _ _ h, GNat.toNat_small]
        lia
      · rename_i h
        have h' : w ≤ a := UInt64.le_of_lt (UInt64.not_le.1 h)
        have := UInt64.lt_iff_toNat_lt.1 (UInt64.not_le.1 h)
        simp [UInt64.toNat_sub_of_le _ _ h', GNat.toNat_small, signed]
        lia
    | large a h =>
      have := large_ge a h w
      simp [addW, signed]
      lia

@[simp] public theorem toInt_subW (x : GInt A) (w : UInt64) :
    (subW x w).toInt = x.toInt - w.toNat := by
  cases x with
  | negative n _ => simp [subW, signed]; lia
  | nonneg n =>
    cases n with
    | small a =>
      simp only [subW]
      split
      · rename_i h
        have := UInt64.le_iff_toNat_le.1 h
        simp [UInt64.toNat_sub_of_le _ _ h, GNat.toNat_small]
        lia
      · rename_i h
        have h' : a ≤ w := UInt64.le_of_lt (UInt64.not_le.1 h)
        have := UInt64.lt_iff_toNat_lt.1 (UInt64.not_le.1 h)
        simp [UInt64.toNat_sub_of_le _ _ h', GNat.toNat_small, signed]
        lia
    | large a h =>
      have := large_ge a h w
      simp [subW]
      lia

@[simp] public theorem toInt_mulW (x : GInt A) (w : UInt64) :
    (mulW x w).toInt = x.toInt * w.toNat := by
  rw [mulW, toInt_ofSign, GNat.toNat_mulW, toInt_eq_signed x]
  cases x.isNeg <;> simp [Int.neg_mul]

end GInt

end MPN
