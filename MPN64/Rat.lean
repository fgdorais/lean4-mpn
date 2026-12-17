/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Rational
public import MPN64.Int

/-!
# Rational numbers

`MPN.W64.Rat` is `MPN`'s `GRat` on arrays of 64-bit limbs: a rational number as an
`MPN.W64.Int` numerator and an `MPN.W64.Nat` denominator with no common factor, like GMP's
`mpq`, with every operation proved correct against `Rat`.
-/

open ScalarArray

namespace MPN.W64

/-- A rational number: `MPN`'s `GRat` on arrays of 64-bit limbs. -/
public protected abbrev Rat := GRat UInt64Array

namespace Rat

/-- The `MPN.W64.Rat` of a rational number. -/
public abbrev ofRat (q : _root_.Rat) : MPN.W64.Rat := GRat.ofRat q

/-- The `MPN.W64.Rat` of an integer. -/
public abbrev ofInt (i : _root_.Int) : MPN.W64.Rat := GRat.ofInt i

/-- The `MPN.W64.Rat` of a natural number. -/
public abbrev ofNat (n : _root_.Nat) : MPN.W64.Rat := GRat.ofNat n

end Rat

end MPN.W64
