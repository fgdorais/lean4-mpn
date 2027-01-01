/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPFloat.W64
public import MPN.Default

/-!
# The default floats

`MPN.Float` is `MPN.W64.Float`, the floats over the natural numbers on 64-bit limbs.
-/

namespace MPN

/-- Floats of any precision on 64-bit limbs. -/
public abbrev Float := W64.Float

end MPN
