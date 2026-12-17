/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Rational
public import MPN32.Int

/-!
# Rational numbers

`MPN.W32.Rat` is `MPN`'s `GRat` on arrays of 32-bit limbs: a rational number as an
`MPN.W32.Int` numerator and an `MPN.W32.Nat` denominator with no common factor, like GMP's
`mpq`, with every operation proved correct against `Rat`.
-/

open ScalarArray

namespace MPN.W32

/-- A rational number: `MPN`'s `GRat` on arrays of 32-bit limbs. -/
public protected abbrev Rat := GRat UInt32Array

namespace Rat

/-- The `MPN.W32.Rat` of a rational number. -/
public abbrev ofRat (q : _root_.Rat) : MPN.W32.Rat := GRat.ofRat q

/-- The `MPN.W32.Rat` of an integer. -/
public abbrev ofInt (i : _root_.Int) : MPN.W32.Rat := GRat.ofInt i

/-- The `MPN.W32.Rat` of a natural number. -/
public abbrev ofNat (n : _root_.Nat) : MPN.W32.Rat := GRat.ofNat n

end Rat

end MPN.W32
