/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais, Kim Morrison
-/
module

public import MPN.Ntt.Field

/-!
# The primes of the transforms

`NttOps A L` gives a limb width its primes for the number-theoretic transforms: up to four primes
`p < 2ʷ / 4` with `2^K ∣ p - 1`, a root of unity of order `2^K` modulo each and its inverse, all in
Montgomery form, and the constants of the Chinese remainder theorem by Garner's algorithm. The
facts that the transforms need are fields of the class, which an instance checks by evaluation; no
primality is needed, since the inverses are explicit. A width with no primes (`count = 0`) never
uses the transforms.
-/

namespace MPN

namespace Ntt

variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L]

/-- `x^(2^e)` modulo `p`, by `e` squarings. -/
@[expose] public def powSq (p x : Nat) : Nat → Nat
  | 0 => x % p
  | e + 1 => powSq p (x * x % p) e

variable (A) in
/-- `p_0 ⋯ p_(i-1)`. -/
@[expose] public def primeProd (P : Nat → L) : Nat → Nat
  | 0 => 1
  | i + 1 => primeProd P i * LA.val (P i)

variable (A) in
/-- The facts about prime `i` of a table that the transforms use. -/
public structure PrimeFacts (K lgMin : Nat) (P Pinv R2 W Wi GQ : Nat → L) (GM : Nat → Nat → L)
    (i : Nat) : Prop where
  prime : NttPrime A (P i) (Pinv i)
  r2 : LA.val (R2 i) = 2 ^ (2 * LA.w) % LA.val (P i)
  w_lt : LA.val (W i) < LA.val (P i)
  wi_lt : LA.val (Wi i) < LA.val (P i)
  w_order : (powSq (LA.val (P i)) (LA.val (W i)) (K - 1) +
    powSq (LA.val (P i)) (2 ^ LA.w) (K - 1)) % LA.val (P i) = 0
  w_inv : LA.val (W i) * LA.val (Wi i) % LA.val (P i) = 2 ^ (2 * LA.w) % LA.val (P i)
  dvd : (LA.val (P i) - 1) % 2 ^ K = 0
  q_lt : LA.val (GQ i) < LA.val (P i)
  q_inv : 0 < i → LA.val (GQ i) * primeProd A P i % LA.val (P i) = 2 ^ LA.w % LA.val (P i)
  m_lt : ∀ j, j < i → LA.val (GM i j) < LA.val (P i)
  m_eq : ∀ j, j < i → LA.val (GM i j) = primeProd A P j * 2 ^ LA.w % LA.val (P i)
  big : 2 ^ lgMin ≤ LA.val (P i)

end Ntt

open Ntt in
/--
The primes of the number-theoretic transforms on limbs `L`, with the facts that the transforms
use: `count ≤ 4` primes `p_i` (`P i`, with `Pinv i` the inverse of `p_i` modulo `2ʷ`, `R2 i` the
square of `2ʷ` modulo `p_i`), roots `W i` of order `2^maxK` and their inverses `Wi i` in Montgomery
form, and the Garner constants `GM i j` and `GQ i`. Every prime is at least `2^lgMin`, and the
product of the first `r ≥ 3` is above `2^(lgProd r - 1)`.
-/
public class NttOps (A : Type) (L : outParam Type) [LA : LimbArray A L] [R : WordArray A L] where
  /-- The number of primes, at most `4`; `0` for none. -/
  count : Nat
  /-- The roots have order `2^maxK`, at most `2^32`. -/
  maxK : Nat
  /-- The primes are at least `2^lgMin`. -/
  lgMin : Nat
  /-- The product of the first `r ≥ 3` primes is above `2^(lgProd r - 1)`. -/
  lgProd : Nat
  P : Nat → L
  Pinv : Nat → L
  R2 : Nat → L
  W : Nat → L
  Wi : Nat → L
  GQ : Nat → L
  GM : Nat → Nat → L
  count_le : count ≤ 4
  p_pos : ∀ i, 0 < LA.val (P i)
  maxK_le : maxK ≤ 32
  lgMin_le : lgMin + 4 ≤ LA.w
  /-- Limbs have at most `64` bits, so that bit positions of the operands fit a `USize`. -/
  w_le : LA.w ≤ 64
  facts : ∀ i, i < count → PrimeFacts A maxK lgMin P Pinv R2 W Wi GQ GM i
  prod_gt : ∀ r, 3 ≤ r → r ≤ count → 2 ^ (lgProd * r - 1) < primeProd A P r

public instance NttOps.neZero {A L : Type} [LA : LimbArray A L] [R : WordArray A L] [N : NttOps A L]
    (i : Nat) : NeZero (LA.val (N.P i)) :=
  ⟨by have := N.p_pos i; omega⟩

end MPN
