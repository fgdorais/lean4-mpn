/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Sum
public import MPN.NatMod
public import MPN.Poly
public import MPN.FFT.Roots
public import MPN.FFT.Algebra
public import MPN.LimbArray
public import MPN.Log2
public import MPN.IsNat
public import MPN.WordH
public import MPN.ConfigOptions
public import MPN.WordArray
public import MPN.FFT.Windows
public import MPN.FFT.Fermat
public import MPN.Div.Basecase
public import MPN.Div.Driver
public import MPN.Div.ByLimb
public import MPN.WordSqrt
public import MPN.WordSqrt4
public import MPN.Join
public import MPN.MulLimbW
public import MPN.Div.Schoolbook
public import MPN.LinComb
public import MPN.Natural
public import MPN.Integer
public import MPN.Reuse
public import MPN.Root
public import MPN.Rational
public import MPN.FFT.Product
public import MPN.FFT.Kernels
public import MPN.Dispatch
public import MPN.Dispatch.Div
public import MPN.Bridge
public import MPN.Prime
public import MPN.Comb
public import MPN.Jacobi
public import MPN.Redc
public import MPN.Toom.Ops
public import MPN.Toom.Mid
public import MPN.Toom.Kernels
public import MPN.SqrtSmall
public import MPN.SqrtIn
public import MPN.AddSubW
public import MPN.Toom.Karatsuba
public import MPN.Toom.Steps
public import MPN.Toom.Interp
public import MPN.Toom.Toom
public import MPN.Toom.Methods
public import MPN.Toom.Mul
public import MPN.WordGcd
public import MPN.NatGcd
public import MPN.LehmerStep
public import MPN.Generic.Ops
public import MPN.Generic.OpsArray
public import MPN.Generic.Barrett
public import MPN.Generic.DC
public import MPN.Generic.Sqrt
public import MPN.Generic.HGCD
public import MPN.Generic.Radix
public import MPN.DecChunks
public import MPN.DecWord
public import MPN.WordOps
public import MPN.Shift
public import MPN.Bitwise
public import MPN.Trim

/-!
# MPN

The part of the library that does not depend on the width of a limb: the classes of limb arrays
(`LimbArray`, `WordArray`, `NatOps`, …) and their generic kernels; the Karatsuba, Toom, FFT and
number-theoretic transform products; division, square roots, greatest common divisors, modular
powers and radix conversion over `NatOps`; and the numbers themselves, `GNat`, `GInt` and `GRat`,
with primality tests, roots and combinatorial functions. Every operation is proved correct
against `Nat`, `Int` or `Rat`.

`MPN64` (namespace `MPN.W64`) instantiates it on 64-bit limbs, and `MPN.Default` makes those the
default `MPN.Nat`, `MPN.Int` and `MPN.Rat`; `MPN32` (namespace `MPN.W32`) is the legacy 32-bit
version.
-/
