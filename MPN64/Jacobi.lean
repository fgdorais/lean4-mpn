/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Jacobi
public import MPN64.Nat

/-!
# The Jacobi symbol on 64-bit limbs

The instance `jacobi64` of `JacobiLimbs`: both linear combinations of a run of the Jacobi
symbol's steps (`MPN.Jacobi`) in one pass over the limbs (`main`'s `LinComb.mulSubMul2`, as for
Lehmer's step), then each shifted.
-/

open ScalarArray UInt64Array

namespace MPN.W64

namespace Limbs64

/-- `((a x - b y) / 2ᵉ, (c y - d x) / 2ᵉ)` by `LinComb.mulSubMul2`, when both are nonnegative. -/
public def mulSub2Shr (x y : GNat UInt64Array) (a b c d : UInt64) (e : Nat) :
    Option (GNat UInt64Array × GNat UInt64Array) :=
  match LinComb.mulSubMul2 x.limbs y.limbs a b c d with
  | (r₁, r₂, ok) => if ok then some (toGNat (shr r₁ e), toGNat (shr r₂ e)) else none

public theorem mulSub2Shr_spec (x y : GNat UInt64Array) (a b c d : UInt64) (e : Nat)
    (p : GNat UInt64Array × GNat UInt64Array) (h : mulSub2Shr x y a b c d e = some p)
    (ha : a.toNat < 2 ^ 62) (hb : b.toNat < 2 ^ 62) (hc : c.toNat < 2 ^ 62)
    (hd : d.toNat < 2 ^ 62) :
    p.1.toNat = (a.toNat * x.toNat - b.toNat * y.toNat) / 2 ^ e ∧
      p.2.toNat = (c.toNat * y.toNat - d.toNat * x.toNat) / 2 ^ e := by
  unfold mulSub2Shr at h
  generalize hM : LinComb.mulSubMul2 x.limbs y.limbs a b c d = M at h
  obtain ⟨r₁, r₂, ok⟩ := M
  dsimp only at h
  split at h
  · rename_i hok
    cases h
    have s := LinComb.mulSubMul2_spec x.limbs y.limbs a b c d ha hb hc hd (by rw [hM]; exact hok)
    rw [hM] at s
    have vx : x.limbs.toNat = x.toNat := GNat.val_limbs x
    have vy : y.limbs.toNat = y.toNat := GNat.val_limbs y
    obtain ⟨s₁, s₂⟩ := s
    change r₁.toNat + b.toNat * y.limbs.toNat = a.toNat * x.limbs.toNat at s₁
    change r₂.toNat + d.toNat * x.limbs.toNat = c.toNat * y.limbs.toNat at s₂
    rw [vx, vy] at s₁ s₂
    simp only [toNat_toGNat, toNat_shr]
    constructor
    · congr 1; lia
    · congr 1; lia
  · cases h

end Limbs64

/-- The Jacobi symbol's runs applied in one pass over the limbs (`Limbs64.mulSub2Shr`). -/
public instance jacobi64 : JacobiLimbs UInt64Array where
  mulSub2Shr := Limbs64.mulSub2Shr
  mulSub2Shr_spec x y a b c d e p h ha hb hc hd _ _ := Limbs64.mulSub2Shr_spec x y a b c d e p h ha hb hc hd

end MPN.W64
