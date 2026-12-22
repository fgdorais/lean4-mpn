/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN32.Arch.UIntArray
public import MPN.Ntt.Table

/-!
# No transforms on 32-bit limbs

No primes, so that `Ntt.nttMul` declines every size and the products keep to the Toom methods and
the FFT. Primes below `2^30` would serve, three of them for products of a few thousand limbs.
-/

open ScalarArray

namespace MPN.W32

/-- No primes for the transforms on 32-bit limbs. -/
public instance nttOps32 : MPN.NttOps UInt32Array UInt32 where
  count := 0
  maxK := 0
  lgMin := 0
  lgProd := 0
  P _ := 1
  Pinv _ := 1
  R2 _ := 0
  W _ := 0
  Wi _ := 0
  GQ _ := 0
  GM _ _ := 0
  count_le := by decide
  p_pos _ := by decide
  maxK_le := by decide
  lgMin_le := by decide +kernel
  w_le := by decide +kernel
  facts _ h := absurd h (Nat.not_lt_zero _)
  prod_gt _ h₁ h₂ := absurd (Nat.le_trans h₁ h₂) (by decide)

end MPN.W32
