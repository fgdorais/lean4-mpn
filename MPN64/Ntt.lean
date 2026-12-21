/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais, Kim Morrison
-/
module

public import MPN64.Arch.UIntArray
public import MPN.Ntt.Table

/-!
# The primes of the transforms on 64-bit limbs

Four primes `p < 2^62` with `2^32 ∣ p - 1`, from Kim Morrison's draft of big numbers for Lean core
(kim-em/lean4, `bignum-refactor`), with their facts checked by evaluation.
-/

open ScalarArray

namespace MPN.W64

/-- One of four words by index. -/
@[inline, expose] public def sel4 (i : Nat) (a b c d : UInt64) : UInt64 :=
  match i with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-- The primes. -/
@[inline, expose] public def nttP (i : Nat) : UInt64 :=
  sel4 i 4611685941117976577 4611685692009873409 4611685606110527489 4611685318347718657

/-- Their inverses modulo `2^64`. -/
@[inline, expose] public def nttPinv (i : Nat) : UInt64 :=
  sel4 i 13835058132591575041 13835058381699678209 13835058467599024129 13835058755361832961

/-- `2^128` modulo the primes. -/
@[inline, expose] public def nttR2 (i : Nat) : UInt64 :=
  sel4 i 1600614052114192 120654358717815824 243181185737883664 1190404268312890832

/-- Roots of unity of order `2^32` (Montgomery forms). -/
@[inline, expose] public def nttW (i : Nat) : UInt64 :=
  sel4 i 2792303819690741421 2628389886092687593 1135714406626236147 622496634104913356

/-- Their inverses (Montgomery forms). -/
@[inline, expose] public def nttWi (i : Nat) : UInt64 :=
  sel4 i 1577290060753370366 1885212413829795336 4124570470714909244 3514557282475776642

/-- The Montgomery form, modulo `p_i`, of `p_0 ⋯ p_(j-1)`, for `j < i`: the Garner weights. -/
@[inline, expose] public def nttGarnerM (i j : Nat) : UInt64 :=
  match i, j with
  | 1, _ => 1305670057980
  | 2, 0 => 1649267441660
  | 2, _ => 49397518382803968
  | _, 0 => 2800318676988
  | _, 1 => 264739636641413840
  | _, _ => 1302448226945898488

/-- The Montgomery form, modulo `p_i`, of `(p_0 ⋯ p_(i-1))⁻¹`. -/
@[inline, expose] public def nttGarnerQ (i : Nat) : UInt64 :=
  sel4 i 0 1908283734698826364 1155877610249497595 1367717814470554323

set_option maxRecDepth 100000 in
/-- The primes of the transforms on 64-bit limbs. -/
public instance nttOps64 : MPN.NttOps UInt64Array UInt64 where
  count := 4
  maxK := 32
  lgMin := 60
  lgProd := 62
  P := nttP
  Pinv := nttPinv
  R2 := nttR2
  W := nttW
  Wi := nttWi
  GQ := nttGarnerQ
  GM := nttGarnerM
  count_le := by decide +kernel
  p_pos i := by unfold nttP sel4; split <;> decide +kernel
  maxK_le := by decide +kernel
  lgMin_le := by decide +kernel
  w_le := by decide +kernel
  facts i hi := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  prod_gt r h3 h4 := by
    rcases (by omega : r = 3 ∨ r = 4) with rfl | rfl <;> decide

end MPN.W64
