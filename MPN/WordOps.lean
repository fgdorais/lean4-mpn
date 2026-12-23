/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.DecWord
public import MPN.FFT.Fermat

/-!
# Operations of an array and one limb

`subWordA`, `a - w` for a limb `w` at most the value of `a`, by `FFT.decrAt`, which copies `a`
once and stops as soon as the borrow is zero. With `mulAddA` (`MPN.DecWord`), `a m + v`, they
are what natural numbers need for an operand of one word, which would otherwise become an array
of one limb first.
-/

namespace MPN.WordArray

open LimbArray

variable {A L : Type} [LA : LimbArray A L] [R : WordArray A L]

/-- `a - w`, in the limbs of `a`, for `w` at most the value of `a`. -/
@[inline, expose] public def subWordA (a : A) (w : L) : A :=
  if h : fitsU (LA.size a) then
    (FFT.decrAt a 0 (LA.size a).toUSize (full_bound a (lt_of_fitsU h)) 0 w).1
  else ofNatW (R := R) (valAt a 0 (LA.size a) - LA.val w)

public theorem subWordA_spec (a : A) (w : L) (hw : LA.val w ≤ valAt a 0 (LA.size a)) :
    valAt (subWordA a w) 0 (LA.size (subWordA a w)) = valAt a 0 (LA.size a) - LA.val w := by
  unfold subWordA
  split
  · rename_i h
    have e : (LA.size a).toUSize.toNat = LA.size a := toNat_toUSize_of_lt (lt_of_fitsU h)
    obtain ⟨s₁, -, s₃⟩ := FFT.decrAt_spec a 0 (LA.size a).toUSize (full_bound a (lt_of_fitsU h))
      0 w
    simp only [USize.toNat_zero, Nat.zero_add, Nat.sub_zero, e] at s₃
    rw [s₁]
    have := valAt_lt (FFT.decrAt a 0 (LA.size a).toUSize (full_bound a (lt_of_fitsU h)) 0 w).1 0
      (LA.size a)
    generalize valAt (FFT.decrAt a 0 _ _ 0 w).1 0 (LA.size a) = V at *
    generalize LA.val (FFT.decrAt a 0 _ _ 0 w).2 = c at *
    generalize 2 ^ (LA.w * LA.size a) = B at *
    have : c = 0 := by
      rcases Nat.eq_zero_or_pos c with hc | hc
      · exact hc
      · have : B ≤ B * c := Nat.le_mul_of_pos_right _ hc
        lia
    subst this
    lia
  · exact valAt_ofNatW _

end MPN.WordArray
