/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN
public import MPN64.Arch
public import MPN64.Arch.UInt
public import MPN64.Config
public import MPN64.Arch.UIntArray
public import MPN64.Bits
public import MPN64.Div.Limb
public import MPN64.Div.Basecase
public import MPN64.Arch.MulBasecase
public import MPN64.Mul.Karatsuba
public import MPN64.Mul.Toom
public import MPN64.Arch.SqrBasecase
public import MPN64.Sqr.Karatsuba
public import MPN64.FFT.Mul
public import MPN64.Num
public import MPN64.Div.DC
public import MPN64.Div.Mu
public import MPN64.Sqrt
public import MPN64.Generic.Ops64
public import MPN64.Arch.LinComb
public import MPN64.Gcd
public import MPN64.GcdExt
public import MPN64.Decimal
public import MPN64.Nat
public import MPN64.Int
public import MPN64.Root
public import MPN64.Rat
public import MPN64.Jacobi

/-!
# MPN64

Multi-precision arithmetic on `UInt64` limbs (namespace `MPN.W64`): the 64-bit kernels, the
size thresholds (`MPN.W64.Config`) and the instances of `MPN`'s classes, which give the natural
numbers `MPN.W64.Nat`, the integers `MPN.W64.Int` and the rational numbers `MPN.W64.Rat`. Plain
Lean throughout: the high words of products and the division of two words by one are core's
`UInt64.mulHi` and `UInt64.divWide`. `MPN.Default` makes these the default `MPN.Nat`, `MPN.Int`
and `MPN.Rat`.
-/
