/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Integer
public import MPN32.Nat

/-!
# Integers

`MPN.W32.Int` is `MPN`'s `GInt` on arrays of 32-bit limbs: an integer as a sign and an
`MPN.W32.Nat` magnitude, like GMP's `mpz`, with every operation proved correct against `Int`.
-/

open ScalarArray

namespace MPN.W32

/-- An integer: `MPN`'s `GInt` on arrays of 32-bit limbs. -/
public protected abbrev Int := GInt UInt32Array

namespace Int

/-- The `MPN.W32.Int` of an integer. -/
public abbrev ofInt (i : _root_.Int) : MPN.W32.Int := GInt.ofInt i

/-- The `MPN.W32.Int` of a natural number. -/
public abbrev ofNat (n : _root_.Nat) : MPN.W32.Int := GInt.ofNat n

end Int

end MPN.W32
