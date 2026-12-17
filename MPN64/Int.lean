/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Integer
public import MPN64.Nat

/-!
# Integers

`MPN.W64.Int` is `MPN`'s `GInt` on arrays of 64-bit limbs: an integer as a sign and an
`MPN.W64.Nat` magnitude, like GMP's `mpz`, with every operation proved correct against `Int`.
-/

open ScalarArray

namespace MPN.W64

/-- An integer: `MPN`'s `GInt` on arrays of 64-bit limbs. -/
public protected abbrev Int := GInt UInt64Array

namespace Int

/-- The `MPN.W64.Int` of an integer. -/
public abbrev ofInt (i : _root_.Int) : MPN.W64.Int := GInt.ofInt i

/-- The `MPN.W64.Int` of a natural number. -/
public abbrev ofNat (n : _root_.Nat) : MPN.W64.Int := GInt.ofNat n

end Int

end MPN.W64
