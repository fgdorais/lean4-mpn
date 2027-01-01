/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Correct rounding: the specification

A binary floating-point number of precision `p` is `m 2ᵉ` for an integer `m` with `|m| < 2ᵖ` and
an integer exponent `e` (`IsFloat p`): the exponent is unbounded, as in MPFR before its exponent
range is applied. A correctly rounded operation returns the float that a rounding mode picks
around the exact result, as if that result had been computed with infinite precision.

The exact result need not be rational (a square root), so it is given by a `Cut`: how it compares
with each rational number. `RoundsTo mode p c f` says that `f` is the rounding of the value of the
cut `c` to precision `p` in the mode `mode`:

* `down` and `up`: the largest float at most the value, and the smallest at least the value;
* `zero` and `away`: toward zero and away from zero;
* `nearest`: the nearer of the two floats around the value; on a tie, the one that is also a float
  of precision `p - 1`, that is the one whose significand of `p` bits is even, as in MPFR and in
  IEEE 754's roundTiesToEven. At precision `1`, where neither is, a tie goes away from zero, as in
  MPFR (the larger float is `10` times a power of two in binary).

The ternary value of an operation, MPFR's return value, is the comparison of the float it returns
with the exact value, that is `c.cmp f`.
-/

namespace MPN

namespace FloatSpec

/-- `2ᵉ` as a rational number. -/
@[expose] public def pow2 (e : Int) : Rat := (2 : Rat) ^ e

/-- The comparison of two rational numbers. -/
@[expose] public def cmpRat (a b : Rat) : Ordering :=
  if a < b then .lt else if a = b then .eq else .gt

public theorem cmpRat_eq_lt {a b : Rat} : cmpRat a b = .lt ↔ a < b := by
  unfold cmpRat; split <;> (try split) <;> simp_all <;> grind

public theorem cmpRat_eq_eq {a b : Rat} : cmpRat a b = .eq ↔ a = b := by
  unfold cmpRat; split <;> (try split) <;> simp_all <;> grind

public theorem cmpRat_eq_gt {a b : Rat} : cmpRat a b = .gt ↔ b < a := by
  unfold cmpRat; split <;> (try split) <;> simp_all <;> grind

/-- Whether `q` is a float of precision `p`: `m 2ᵉ` for an integer `m` with `|m| < 2ᵖ`. -/
@[expose] public def IsFloat (p : Nat) (q : Rat) : Prop :=
  ∃ m e : Int, m.natAbs < 2 ^ p ∧ q = m * pow2 e

/--
An exact value, given by how it compares with each rational number: `cmp q` is `compare q v` for
the value `v`. The laws say that it behaves as the comparison with one number.
-/
public structure Cut where
  /-- The comparison of a rational number with the value. -/
  cmp : Rat → Ordering
  /-- Below a number that is below the value. -/
  lt_of_le : ∀ a b, a ≤ b → cmp b = .lt → cmp a = .lt
  /-- Above a number that is above the value. -/
  gt_of_le : ∀ a b, a ≤ b → cmp a = .gt → cmp b = .gt
  /-- Only one number is the value. -/
  eq_unique : ∀ a b, cmp a = .eq → cmp b = .eq → a = b

/-- The rounding modes of MPFR, less its faithful rounding `MPFR_RNDF`. -/
public inductive RoundMode where
  /-- To the nearest float, ties to even (`MPFR_RNDN`). -/
  | nearest
  /-- Toward zero (`MPFR_RNDZ`). -/
  | zero
  /-- Toward `+∞` (`MPFR_RNDU`). -/
  | up
  /-- Toward `-∞` (`MPFR_RNDD`). -/
  | down
  /-- Away from zero (`MPFR_RNDA`). -/
  | away
  deriving DecidableEq, Repr, Inhabited

namespace Cut

/-- The exact value of a rational number. -/
@[expose] public def ofRat (q : Rat) : Cut where
  cmp r := cmpRat r q
  lt_of_le a b h hb := by
    rw [cmpRat_eq_lt] at *
    grind
  gt_of_le a b h ha := by
    rw [cmpRat_eq_gt] at *
    grind
  eq_unique a b ha hb := by
    rw [cmpRat_eq_eq] at *
    rw [ha, hb]

/-- The negative of the value. -/
@[expose] public def neg (c : Cut) : Cut where
  cmp r := (c.cmp (-r)).swap
  lt_of_le a b h hb := by
    have := c.gt_of_le (-b) (-a) (Rat.neg_le_neg h)
    cases hb' : c.cmp (-b) <;> simp_all [Ordering.swap]
  gt_of_le a b h ha := by
    have := c.lt_of_le (-b) (-a) (Rat.neg_le_neg h)
    cases ha' : c.cmp (-a) <;> simp_all [Ordering.swap]
  eq_unique a b ha hb := by
    have h := c.eq_unique (-a) (-b)
    simp only [Ordering.swap_eq_eq] at ha hb
    have := h ha hb
    rw [← Rat.neg_neg a, this, Rat.neg_neg]

@[simp] public theorem cmp_ofRat (q r : Rat) : (ofRat q).cmp r = cmpRat r q := rfl

@[simp] public theorem cmp_neg (c : Cut) (r : Rat) : c.neg.cmp r = (c.cmp (-r)).swap := rfl

/-- Below a number that is at most the value. -/
public theorem lt_of_lt (c : Cut) {a b : Rat} (h : a < b) (hb : c.cmp b ≠ .gt) : c.cmp a = .lt := by
  cases hb' : c.cmp b
  · exact c.lt_of_le a b (Rat.le_of_lt h) hb'
  · cases ha : c.cmp a
    · rfl
    · exact absurd (c.eq_unique a b ha hb') (Rat.ne_of_lt h)
    · exact absurd (c.gt_of_le a b (Rat.le_of_lt h) ha) (by rw [hb']; decide)
  · exact absurd hb' hb

/-- Above a number that is at least the value. -/
public theorem gt_of_lt (c : Cut) {a b : Rat} (h : a < b) (ha : c.cmp a ≠ .lt) : c.cmp b = .gt := by
  cases ha' : c.cmp a
  · exact absurd ha' ha
  · cases hb : c.cmp b
    · exact absurd (c.lt_of_le a b (Rat.le_of_lt h) hb) (by rw [ha']; decide)
    · exact absurd (c.eq_unique a b ha' hb) (Rat.ne_of_lt h)
    · rfl
  · exact c.gt_of_le a b (Rat.le_of_lt h) ha'

end Cut

namespace RoundMode

/-- The mode that rounds a magnitude as `m` rounds a negative number. -/
@[expose] public def flip : RoundMode → RoundMode
  | up => down
  | down => up
  | m => m

/-- Whether the mode rounds a positive number up (`some true`), down (`some false`), or to the
nearest (`none`). -/
@[expose] public def dirPos : RoundMode → Option Bool
  | nearest => none
  | zero => some false
  | up => some true
  | down => some false
  | away => some true

/-- `dirPos`, for a number of the sign `neg`. -/
@[expose] public def dirMag (m : RoundMode) (neg : Bool) : Option Bool :=
  if neg then m.flip.dirPos else m.dirPos

end RoundMode

/-- `f` is the largest float of precision `p` at most the value of `c`. -/
@[expose] public def IsDown (p : Nat) (c : Cut) (f : Rat) : Prop :=
  IsFloat p f ∧ c.cmp f ≠ .gt ∧ ∀ g, IsFloat p g → c.cmp g ≠ .gt → g ≤ f

/-- `f` is the smallest float of precision `p` at least the value of `c`. -/
@[expose] public def IsUp (p : Nat) (c : Cut) (f : Rat) : Prop :=
  IsFloat p f ∧ c.cmp f ≠ .lt ∧ ∀ g, IsFloat p g → c.cmp g ≠ .lt → f ≤ g

/--
`f` is the float of precision `p` nearest to the value of `c`, for a positive value: of the
floats `d` below and `u` above, the one on the side of the value from their midpoint; on a tie,
`d` if it is a float of precision `p - 1`, and `u` otherwise.
-/
@[expose] public def IsNearest (p : Nat) (c : Cut) (f : Rat) : Prop :=
  ∃ d u, IsDown p c d ∧ IsUp p c u ∧
    match c.cmp ((d + u) / 2) with
    | .gt => f = d
    | .lt => f = u
    | .eq => (IsFloat (p - 1) d → f = d) ∧ (¬IsFloat (p - 1) d → f = u)

/-- `f` rounds a positive value in the direction of `m`. -/
@[expose] public def PosRounds (m : RoundMode) (p : Nat) (c : Cut) (f : Rat) : Prop :=
  match m.dirPos with
  | none => IsNearest p c f
  | some false => IsDown p c f
  | some true => IsUp p c f

/--
`f` is the rounding of the value of `c` to precision `p` in the mode `m`: zero for zero, and for a
negative value the negative of the rounding of its magnitude in the flipped mode.
-/
@[expose] public def RoundsTo (m : RoundMode) (p : Nat) (c : Cut) (f : Rat) : Prop :=
  match c.cmp 0 with
  | .eq => f = 0
  | .lt => PosRounds m p c f
  | .gt => PosRounds m.flip p c.neg (-f)

end FloatSpec

end MPN
