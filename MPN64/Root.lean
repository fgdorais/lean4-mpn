/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Root
public import MPN64.Int

/-!
# k-th roots

`MPN.W64.Nat.rootRem`, `rootExact` and `isPerfectPower`, and the same on `MPN.W64.Int`, are
`MPN`'s `GNat` and `GInt` functions of `MPN.Root` with this width's square root
(`MPN.W64.Nat.sqrt`) for `k = 2`.
-/

namespace MPN.W64

namespace Nat

/--
`(s, n - sᵏ)` for the integer `k`-th root `s` of `n`, the one with `sᵏ ≤ n < (s + 1)ᵏ`, like GMP's
`mpz_rootrem`; `(n, 0)` for `k ≤ 1`.
-/
public def rootRem (n : MPN.W64.Nat) (k : _root_.Nat) : MPN.W64.Nat × MPN.W64.Nat :=
  GNat.rootRemWith sqrt n k

/--
The integer `k`-th root of `n` and whether it is exact (`sᵏ = n`), like GMP's `mpz_root`: above
`3 k` limbs from one Newton step without the final check when it decides
(`GNat.rootExactWith`).
-/
public def rootExact (n : MPN.W64.Nat) (k : _root_.Nat) : MPN.W64.Nat × Bool :=
  GNat.rootExactWith sqrt n k

/-- The integer `k`-th root of `n`, the `s` with `sᵏ ≤ n < (s + 1)ᵏ` (`rootExact`). -/
public def root (n : MPN.W64.Nat) (k : _root_.Nat) : MPN.W64.Nat := (rootExact n k).1

/-- Whether `n = aᵇ` for some `a` and `b ≥ 2`, like GMP's `mpz_perfect_power_p`. -/
public def isPerfectPower (n : MPN.W64.Nat) : Bool := GNat.isPerfectPowerOfWith sqrt n

public theorem rootRem_spec (n : MPN.W64.Nat) {k : _root_.Nat} (hk : 0 < k) :
    (rootRem n k).1.toNat ^ k ≤ n.toNat ∧ n.toNat < ((rootRem n k).1.toNat + 1) ^ k ∧
      (rootRem n k).2.toNat = n.toNat - (rootRem n k).1.toNat ^ k :=
  GNat.rootRemWith_spec _ toNat_sqrt n hk

public theorem rootExact_spec (n : MPN.W64.Nat) {k : _root_.Nat} (hk : 0 < k) :
    (rootExact n k).1.toNat ^ k ≤ n.toNat ∧ n.toNat < ((rootExact n k).1.toNat + 1) ^ k ∧
      ((rootExact n k).2 = true ↔ (rootExact n k).1.toNat ^ k = n.toNat) :=
  GNat.rootExactWith_spec _ toNat_sqrt n hk

public theorem root_spec (n : MPN.W64.Nat) {k : _root_.Nat} (hk : 0 < k) :
    (root n k).toNat ^ k ≤ n.toNat ∧ n.toNat < ((root n k).toNat + 1) ^ k :=
  ⟨(rootExact_spec n hk).1, (rootExact_spec n hk).2.1⟩

public theorem isPerfectPower_iff (n : MPN.W64.Nat) :
    isPerfectPower n = true ↔ ∃ a b, 2 ≤ b ∧ a ^ b = n.toNat :=
  GNat.isPerfectPowerOfWith_spec _ toNat_sqrt n

end Nat

namespace Int

/--
The root of `|x|` and its remainder, both with the sign of `x`: for odd `k` or `x ≥ 0`,
`(s, x - sᵏ)` for the root `s` of `x` rounded toward zero, like GMP's `mpz_rootrem`.
-/
public def rootRem (x : MPN.W64.Int) (k : _root_.Nat) : MPN.W64.Int × MPN.W64.Int :=
  GInt.rootRemWith Nat.sqrt x k

public theorem rootRem_spec (x : MPN.W64.Int) {k : _root_.Nat} (hk : 0 < k)
    (hx : 0 ≤ x.toInt ∨ k % 2 = 1) :
    (rootRem x k).1.toInt.natAbs ^ k ≤ x.toInt.natAbs ∧
      x.toInt.natAbs < ((rootRem x k).1.toInt.natAbs + 1) ^ k ∧
      (0 ≤ (rootRem x k).1.toInt ↔ 0 ≤ x.toInt) ∧
      (rootRem x k).2.toInt = x.toInt - (rootRem x k).1.toInt ^ k :=
  GInt.rootRemWith_spec _ Nat.toNat_sqrt x hk hx

/--
The root of `|x|` with the sign of `x`, and whether it is exact: for odd `k` or `x ≥ 0`, the root
of `x` rounded toward zero and whether `sᵏ = x`, like GMP's `mpz_root`.
-/
public def rootExact (x : MPN.W64.Int) (k : _root_.Nat) : MPN.W64.Int × Bool :=
  GInt.rootExactWith Nat.sqrt x k

public theorem rootExact_spec (x : MPN.W64.Int) {k : _root_.Nat} (hk : 0 < k)
    (hx : 0 ≤ x.toInt ∨ k % 2 = 1) :
    (rootExact x k).1.toInt.natAbs ^ k ≤ x.toInt.natAbs ∧
      x.toInt.natAbs < ((rootExact x k).1.toInt.natAbs + 1) ^ k ∧
      (0 ≤ (rootExact x k).1.toInt ↔ 0 ≤ x.toInt) ∧
      ((rootExact x k).2 = true ↔ (rootExact x k).1.toInt ^ k = x.toInt) :=
  GInt.rootExactWith_spec _ Nat.toNat_sqrt x hk hx

/-- Whether `x = aᵇ` for an integer `a` and `b ≥ 2`, like GMP's `mpz_perfect_power_p`. -/
public def isPerfectPower (x : MPN.W64.Int) : Bool := GInt.isPerfectPowerWith Nat.sqrt x

public theorem isPerfectPower_iff (x : MPN.W64.Int) :
    isPerfectPower x = true ↔ ∃ (a : _root_.Int) (b : _root_.Nat), 2 ≤ b ∧ a ^ b = x.toInt :=
  GInt.isPerfectPowerWith_spec _ Nat.toNat_sqrt x

end Int

end MPN.W64
