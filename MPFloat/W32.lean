/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPFloat.Convert
public import MPN32

/-!
# Floats on 32-bit limbs

`MPN.W32.Float` is `GFloat` over the natural numbers on 32-bit limbs, with their square root.
-/

namespace MPN.W32

open ScalarArray

/-- The square root of the significands of `GFloat` on 32-bit limbs. -/
public instance floatLimbs32 : FloatLimbs UInt32Array where
  sqrt := Nat.sqrt
  toNat_sqrt := Nat.toNat_sqrt

/-- Floats of any precision on 32-bit limbs. -/
public abbrev Float := GFloat UInt32Array

end MPN.W32
