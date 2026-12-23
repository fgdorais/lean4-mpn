/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Root
public import MPN64.Int

/-!
# k-th roots

`MPN.W64.Nat.rootRem` and `MPN.W64.Int.rootRem` are `MPN`'s `GNat.rootRemWith` and
`GInt.rootRemWith` with this width's square root (`MPN.W64.Nat.sqrt`) for `k = 2`.
-/

namespace MPN.W64

namespace Nat

/--
`(s, n - sᵏ)` for the integer `k`-th root `s` of `n`, the one with `sᵏ ≤ n < (s + 1)ᵏ`, like GMP's
`mpz_rootrem`; `(n, 0)` for `k ≤ 1`.
-/
public def rootRem (n : MPN.W64.Nat) (k : _root_.Nat) : MPN.W64.Nat × MPN.W64.Nat :=
  GNat.rootRemWith sqrt n k

/-- The integer `k`-th root of `n`, the `s` with `sᵏ ≤ n < (s + 1)ᵏ`; `n` for `k ≤ 1`. -/
public def root (n : MPN.W64.Nat) (k : _root_.Nat) : MPN.W64.Nat := (rootRem n k).1

public theorem rootRem_spec (n : MPN.W64.Nat) {k : _root_.Nat} (hk : 0 < k) :
    (rootRem n k).1.toNat ^ k ≤ n.toNat ∧ n.toNat < ((rootRem n k).1.toNat + 1) ^ k ∧
      (rootRem n k).2.toNat = n.toNat - (rootRem n k).1.toNat ^ k :=
  GNat.rootRemWith_spec _ toNat_sqrt n hk

public theorem root_spec (n : MPN.W64.Nat) {k : _root_.Nat} (hk : 0 < k) :
    (root n k).toNat ^ k ≤ n.toNat ∧ n.toNat < ((root n k).toNat + 1) ^ k :=
  ⟨(rootRem_spec n hk).1, (rootRem_spec n hk).2.1⟩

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

end Int

end MPN.W64
