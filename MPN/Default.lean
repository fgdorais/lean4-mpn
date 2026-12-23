/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN64

/-!
# The default natural numbers

`MPN.Nat` is `MPN.W64.Nat`, the natural numbers on 64-bit limbs, with its functions `ofNat`,
`ofString?`, `sqrt`, `root`, `rootRem`, `rootExact` and `isPerfectPower`; the rest of its operations
are `MPN`'s `GNat` and its instances. `MPN.Int` and `MPN.Rat` are `MPN.W64.Int` and `MPN.W64.Rat`,
the integers and rational numbers over it (`MPN`'s `GInt` and `GRat`); `MPN.Int` also has `rootRem`,
`rootExact` and `isPerfectPower`. Those on 32-bit limbs are `MPN.W32.Nat`, `MPN.W32.Int` and
`MPN.W32.Rat`, from `MPN32`. This module is the library of the same name, apart from the shared root
`MPN`, which both widths import.
-/

namespace MPN

/-- The natural numbers on 64-bit limbs. -/
public abbrev Nat := W64.Nat

namespace Nat

export W64.Nat (ofNat ofString? sqrt toNat_sqrt rootRem root rootExact isPerfectPower rootRem_spec
  root_spec rootExact_spec isPerfectPower_iff)

end Nat

/-- The integers on 64-bit limbs. -/
public abbrev Int := W64.Int

namespace Int

export W64.Int (ofInt ofNat rootRem rootExact isPerfectPower rootRem_spec rootExact_spec
  isPerfectPower_iff)

end Int

/-- The rational numbers on 64-bit limbs. -/
public abbrev Rat := W64.Rat

namespace Rat

export W64.Rat (ofRat ofInt ofNat)

end Rat

end MPN
