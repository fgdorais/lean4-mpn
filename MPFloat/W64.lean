/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPFloat.Convert
public import MPN64

/-!
# Floats on 64-bit limbs

`MPN.W64.Float` is `GFloat` over the natural numbers on 64-bit limbs, with their square root.
-/

namespace MPN.W64

open ScalarArray

/-- The square root of the significands of `GFloat` on 64-bit limbs. -/
public instance floatLimbs64 : FloatLimbs UInt64Array where
  sqrt := Nat.sqrt
  toNat_sqrt := Nat.toNat_sqrt

/-- Floats of any precision on 64-bit limbs. -/
public abbrev Float := GFloat UInt64Array

end MPN.W64
