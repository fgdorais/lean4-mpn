/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN
public import MPN32.Arch
public import MPN32.FoldInPlace
public import MPN32.Arch.UInt
public import MPN32.Basic
public import MPN32.Add
public import MPN32.Arch.LinComb
public import MPN32.Sub
public import MPN32.Cmp
public import MPN32.Mul.Limb
public import MPN32.Mul.Basecase
public import MPN32.Mul.ToomOps
public import MPN32.Arch.UIntArray
public import MPN32.Config
public import MPN32.Settings
public import MPN32.Mul
public import MPN32.Arch.SqrBasecase
public import MPN32.Sqr
public import MPN32.Div.Limb
public import MPN32.Div.Basecase
public import MPN32.Arch.DivTwo
public import MPN32.Div
public import MPN32.Bits
public import MPN32.Decimal
public import MPN32.Nat
public import MPN32.Int
public import MPN32.Rat

/-!
# MPN32

Multi-precision arithmetic on `UInt32` limbs (namespace `MPN.W32`): `MPN.W32.Nat`, `MPN.W32.Int`
and `MPN.W32.Rat`, with the full set of algorithms. Legacy: kept building and tested for older
setups, but no longer tuned. `MPN64` is the choice on every platform.
-/
