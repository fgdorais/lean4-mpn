/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPFloat.Spec
public import MPFloat.Kernel
public import MPFloat.Basic
public import MPFloat.Mul
public import MPFloat.Add
public import MPFloat.Div
public import MPFloat.Convert
public import MPFloat.W64
public import MPFloat.W32
public import MPFloat.Default

/-!
# MPFloat

Correctly rounded binary floating-point numbers of any precision, in the style of MPFR, over the
natural numbers of lean4-mpn. Experimental: not covered by the stability promise of the README.

* `MPFloat.Spec`: what correct rounding means (`FloatSpec.RoundsTo`), over `Rat` and cuts.
* `MPFloat.Kernel`: the rounding of a magnitude given by its top bits and a sticky bit, proved.
* `MPFloat.Basic`: `GFloat A` and `round`, the rounding with a sign, proved.
* `MPFloat.Mul`, `MPFloat.Add`, `MPFloat.Div`: `mul`, `add`, `sub`, `fma`, `div` and `sqrt`, each
  proved to return the correct rounding of the exact result and its ternary value.
* `MPFloat.Convert`: `cmp`, and conversions from `GNat`, `GInt`, `GRat` (proved) and from and to
  Lean's `Float` (tested).
* `MPFloat.W64`, `MPFloat.W32`, `MPFloat.Default`: `MPN.W64.Float`, `MPN.W32.Float` and
  `MPN.Float`.
-/
