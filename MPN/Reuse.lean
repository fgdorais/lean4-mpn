/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Integer

/-!
# Results over the memory of an old value

`addIn d x y` is `x + y`, and likewise for `-`, `*` and the operations with a word: logically `d`
is ignored, but the result is written over the limbs of `d` when the caller holds the only
reference to `d` and its array has room (`NatLimbs.addIn`, `WordArray.zerosIn`). The C API passes
the old value of the result variable as `d`, as GMP reuses the memory of its `mpz_t`, which saves
the allocation of an array per result on a few limbs.

Each is proved equal to its plain operation (`addIn_eq` and so on). The cases match every pair
of constructors explicitly: a wildcard after constructor patterns would rebuild its operands.
-/

namespace MPN

namespace GNat

variable {A : Type} [C : NatLimbs A]

/-- `ofLimbs`, inlined: built in the function that took `d` apart, a `large` result reuses the cell
of `d` too. -/
@[inline, expose] public def Internal.ofLimbsI (a : A) (h : C.trimmed a = true) : GNat A :=
  if hs : C.fits a = true then
    small (C.toWord a)
  else
    large a ⟨h, Nat.le_of_not_lt fun h' => hs ((C.fits_iff a h).2 h')⟩

public theorem Internal.ofLimbsI_eq (a : A) (h : C.trimmed a = true) : ofLimbsI a h = ofLimbs a h :=
  rfl

/-- `small v`, reusing the cell of `d` when it is a small one. -/
@[inline, expose] public def Internal.smallI (d : GNat A) (v : UInt64) : GNat A :=
  match d with
  | small _ => small v
  | large _ _ => small v

public theorem Internal.smallI_eq (d : GNat A) (v : UInt64) : smallI d v = small v := by
  cases d <;> rfl

open Internal

/-- `x + y`, in the memory of `d`. -/
@[expose, specialize] public def addIn (d x y : GNat A) : GNat A :=
  match x, y with
  | small a, small b =>
    let s := a + b
    if s < a then wideOf s 1 else smallI d s
  | large a _, small b =>
    match d with
    | small _ => ofLimbsI (C.mulAddW a 1 b) (C.trimmed_mulAddW _ _ _)
    | large r _ =>
      ofLimbsI (C.mulAddWIn r a 1 b) (by rw [C.mulAddWIn_eq]; exact C.trimmed_mulAddW _ _ _)
  | small a, large b _ =>
    match d with
    | small _ => ofLimbsI (C.mulAddW b 1 a) (C.trimmed_mulAddW _ _ _)
    | large r _ =>
      ofLimbsI (C.mulAddWIn r b 1 a) (by rw [C.mulAddWIn_eq]; exact C.trimmed_mulAddW _ _ _)
  | large a _, large b _ =>
    match d with
    | small _ => ofLimbsI (C.add a b) (C.trimmed_add _ _)
    | large r _ => ofLimbsI (C.addIn r a b) (by rw [C.addIn_eq]; exact C.trimmed_add _ _)

public theorem addIn_eq (d x y : GNat A) : addIn d x y = x + y := by
  cases d <;> cases x <;> cases y <;> simp only [addIn, smallI_eq, ofLimbsI_eq, C.addIn_eq, C.mulAddWIn_eq] <;> rfl

/-- `x - y`, truncated like `Nat`'s, in the memory of `d`. -/
@[expose, specialize] public def subIn (d x y : GNat A) : GNat A :=
  match x, y with
  | small a, small b => if b ≤ a then smallI d (a - b) else smallI d 0
  | small _, large _ _ => small 0
  | large a _, small b => ofLimbs (C.subW a b) (C.trimmed_subW _ _)
  | large a _, large b _ =>
    if C.lt a b then small 0
    else
      match d with
      | small _ => ofLimbsI (C.sub a b) (C.trimmed_sub _ _)
      | large r _ => ofLimbsI (C.subIn r a b) (by rw [C.subIn_eq]; exact C.trimmed_sub _ _)

public theorem subIn_eq (d x y : GNat A) : subIn d x y = x - y := by
  cases d <;> cases x <;> cases y <;> simp only [subIn, smallI_eq, ofLimbsI_eq, C.subIn_eq] <;> rfl

/--
`x - y` for `y ≤ x`, in the memory of `d`: `subIn` without its comparison, for callers that have
compared already (`GInt.Internal.addSignedIn`).
-/
@[expose, specialize] public def subGeIn (d x y : GNat A) : GNat A :=
  match x, y with
  | small a, small b => smallI d (a - b)
  | small _, large _ _ => smallI d 0
  | large a _, small b => ofLimbs (C.subW a b) (C.trimmed_subW _ _)
  | large a _, large b _ =>
    match d with
    | small _ => ofLimbsI (C.sub a b) (C.trimmed_sub _ _)
    | large r _ => ofLimbsI (C.subIn r a b) (by rw [C.subIn_eq]; exact C.trimmed_sub _ _)

public theorem subGeIn_eq (d x y : GNat A) (h : y.toNat ≤ x.toNat) : subGeIn d x y = x - y := by
  cases x with
  | small a =>
    cases y with
    | small b =>
      have : b ≤ a := UInt64.le_iff_toNat_le.2 h
      simp only [subGeIn, smallI_eq]
      show _ = sub _ _
      simp [sub, this]
    | large b hb =>
      have := a.toNat_lt
      simp only [toNat] at h
      lia
  | large a ha =>
    cases y with
    | small b => cases d <;> rfl
    | large b hb =>
      have : C.lt a b = false := by
        rw [Bool.eq_false_iff]; intro e; have := (C.lt_iff a b).1 e; simp only [toNat] at h; lia
      show _ = sub _ _
      cases d <;> simp [subGeIn, sub, this, ofLimbsI_eq, C.subIn_eq]

/-- `x * y`, in the memory of `d`. -/
@[expose, specialize] public def mulIn (d x y : GNat A) : GNat A :=
  match x, y with
  | small a, small b =>
    if a < 4294967296 ∧ b < 4294967296 then smallI d (a * b)
    else wideOf (mulWide a b).1 (mulWide a b).2
  | large a _, small b =>
    match d with
    | small _ => ofLimbsI (C.mulAddW a b 0) (C.trimmed_mulAddW _ _ _)
    | large r _ =>
      ofLimbsI (C.mulAddWIn r a b 0) (by rw [C.mulAddWIn_eq]; exact C.trimmed_mulAddW _ _ _)
  | small a, large b _ =>
    match d with
    | small _ => ofLimbsI (C.mulAddW b a 0) (C.trimmed_mulAddW _ _ _)
    | large r _ =>
      ofLimbsI (C.mulAddWIn r b a 0) (by rw [C.mulAddWIn_eq]; exact C.trimmed_mulAddW _ _ _)
  | large a _, large b _ =>
    match d with
    | small _ => ofLimbsI (C.mul a b) (C.trimmed_mul _ _)
    | large r _ => ofLimbsI (C.mulIn r a b) (by rw [C.mulIn_eq]; exact C.trimmed_mul _ _)

public theorem mulIn_eq (d x y : GNat A) : mulIn d x y = x * y := by
  cases d <;> cases x <;> cases y <;> simp only [mulIn, smallI_eq, ofLimbsI_eq, C.mulIn_eq, C.mulAddWIn_eq] <;> rfl

/-- `x + w`, in the memory of `d`. -/
@[expose, specialize] public def addWIn (d x : GNat A) (w : UInt64) : GNat A :=
  match x with
  | small a =>
    let s := a + w
    if s < a then wideOf s 1 else smallI d s
  | large a _ =>
    match d with
    | small _ => ofLimbsI (C.mulAddW a 1 w) (C.trimmed_mulAddW _ _ _)
    | large r _ =>
      ofLimbsI (C.mulAddWIn r a 1 w) (by rw [C.mulAddWIn_eq]; exact C.trimmed_mulAddW _ _ _)

public theorem addWIn_eq (d x : GNat A) (w : UInt64) : addWIn d x w = x.addW w := by
  cases d <;> cases x <;> simp only [addWIn, smallI_eq, ofLimbsI_eq, C.mulAddWIn_eq] <;> rfl

/-- `x - w` (`0` below), in the memory of `d`. -/
@[expose, specialize] public def subWIn (d x : GNat A) (w : UInt64) : GNat A :=
  match x with
  | small a => if w ≤ a then smallI d (a - w) else smallI d 0
  | large a h =>
    match d with
    | small _ => ofLimbsI (C.subW a w) (C.trimmed_subW _ _)
    | large r _ =>
      ofLimbsI (C.subWIn r a w) (by
        rw [C.subWIn_eq _ _ _ (by have := UInt64.toNat_lt w; have := h.2; lia)]
        exact C.trimmed_subW _ _)

public theorem subWIn_eq (d x : GNat A) (w : UInt64) : subWIn d x w = x.subW w := by
  cases x with
  | small a => cases d <;> simp only [subWIn, smallI_eq] <;> rfl
  | large a h =>
    cases d with
    | small _ => rfl
    | large r _ =>
      have hw : w.toNat ≤ C.val a := by have := UInt64.toNat_lt w; have := h.2; lia
      simp only [subWIn, ofLimbsI_eq, C.subWIn_eq _ _ _ hw]
      rfl

/-- `x * w`, in the memory of `d`. -/
@[expose, specialize] public def mulWIn (d x : GNat A) (w : UInt64) : GNat A :=
  match x with
  | small a =>
    if a < 4294967296 ∧ w < 4294967296 then smallI d (a * w)
    else wideOf (mulWide a w).1 (mulWide a w).2
  | large a _ =>
    match d with
    | small _ => ofLimbsI (C.mulAddW a w 0) (C.trimmed_mulAddW _ _ _)
    | large r _ =>
      ofLimbsI (C.mulAddWIn r a w 0) (by rw [C.mulAddWIn_eq]; exact C.trimmed_mulAddW _ _ _)

public theorem mulWIn_eq (d x : GNat A) (w : UInt64) : mulWIn d x w = x.mulW w := by
  cases d <;> cases x <;> simp only [mulWIn, smallI_eq, ofLimbsI_eq, C.mulAddWIn_eq] <;> rfl

end GNat

namespace GInt

variable {A : Type} [C : NatLimbs A]

open Internal

/-- `ofSign`, inlined: built in the function that took `d` apart, the result reuses its cell. -/
@[inline, expose] public def Internal.ofSignI (s : Bool) (n : GNat A) : GInt A :=
  if s then
    if h : GNat.isZero n then nonneg n else negative n (fun e => h ((GNat.isZero_iff n).2 e))
  else nonneg n

public theorem Internal.ofSignI_eq (s : Bool) (n : GNat A) : ofSignI s n = ofSign s n := rfl

/-- `addSigned`, in the memory of `d`. -/
@[inline, expose] public def Internal.addSignedIn (d : GNat A) (sa : Bool) (a : GNat A)
    (sb : Bool) (b : GNat A) : GInt A :=
  if sa == sb then ofSignI sa (GNat.addIn d a b)
  else if GNat.blt a b then ofSignI sb (GNat.subGeIn d b a)
  else ofSignI sa (GNat.subGeIn d a b)

public theorem Internal.addSignedIn_eq (d : GNat A) (sa : Bool) (a : GNat A) (sb : Bool)
    (b : GNat A) : addSignedIn d sa a sb b = addSigned sa a sb b := by
  have hlt := GNat.blt_iff a b
  by_cases h : GNat.blt a b = true
  · have := hlt.1 h
    simp only [addSignedIn, addSigned, ofSignI_eq, GNat.addIn_eq, h,
      GNat.subGeIn_eq d b a (Nat.le_of_lt this), ↓reduceIte]
  · have : b.toNat ≤ a.toNat := Nat.le_of_not_lt fun h' => h (hlt.2 h')
    simp only [addSignedIn, addSigned, ofSignI_eq, GNat.addIn_eq, h, GNat.subGeIn_eq d a b this,
      Bool.false_eq_true, ↓reduceIte]

/-- `x + y`, in the memory of `d`. -/
@[expose, specialize] public def addIn (d x y : GInt A) : GInt A :=
  match d with
  | nonneg n => addSignedIn n x.isNeg x.natAbs y.isNeg y.natAbs
  | negative n _ => addSignedIn n x.isNeg x.natAbs y.isNeg y.natAbs

public theorem addIn_eq (d x y : GInt A) : addIn d x y = x + y := by
  cases d <;> (rw [addIn, addSignedIn_eq]; rfl)

/-- `x - y`, in the memory of `d`. -/
@[expose, specialize] public def subIn (d x y : GInt A) : GInt A :=
  match d with
  | nonneg n => addSignedIn n x.isNeg x.natAbs (!y.isNeg) y.natAbs
  | negative n _ => addSignedIn n x.isNeg x.natAbs (!y.isNeg) y.natAbs

public theorem subIn_eq (d x y : GInt A) : subIn d x y = x - y := by
  cases d <;> (rw [subIn, addSignedIn_eq]; rfl)

/-- `x * y`, in the memory of `d`. -/
@[expose, specialize] public def mulIn (d x y : GInt A) : GInt A :=
  match d with
  | nonneg n => ofSignI (x.isNeg != y.isNeg) (GNat.mulIn n x.natAbs y.natAbs)
  | negative n _ => ofSignI (x.isNeg != y.isNeg) (GNat.mulIn n x.natAbs y.natAbs)

public theorem mulIn_eq (d x y : GInt A) : mulIn d x y = x * y := by
  cases d <;> (rw [mulIn, ofSignI_eq, GNat.mulIn_eq]; rfl)

/-- `nonneg (GNat.addWIn d.natAbs n w)`, reusing the cell of `d`. -/
@[inline, expose] public def Internal.addWInPos (d : GInt A) (n : GNat A) (w : UInt64) : GInt A :=
  match d with
  | nonneg m => nonneg (GNat.addWIn m n w)
  | negative m _ => nonneg (GNat.addWIn m n w)

/-- `ofSign true (GNat.addWIn d.natAbs n w)`, reusing the cell of `d`. -/
@[inline, expose] public def Internal.addWInNeg (d : GInt A) (n : GNat A) (w : UInt64) : GInt A :=
  match d with
  | nonneg m => ofSignI true (GNat.addWIn m n w)
  | negative m _ => ofSignI true (GNat.addWIn m n w)

/-- `x + w`, in the memory of `d`. -/
@[expose, specialize] public def addWIn (d x : GInt A) (w : UInt64) : GInt A :=
  match x with
  | nonneg n => addWInPos d n w
  | negative n _ =>
    match n with
    | .small a => if a ≤ w then nonneg (.small (w - a)) else ofSign true (.small (a - w))
    | .large a h =>
      match d with
      | nonneg m => ofSignI true (GNat.subWIn m (.large a h) w)
      | negative m _ => ofSignI true (GNat.subWIn m (.large a h) w)

public theorem addWIn_eq (d x : GInt A) (w : UInt64) : addWIn d x w = x.addW w := by
  cases x with
  | nonneg n => cases d <;> (simp only [addWIn, addWInPos, GNat.addWIn_eq]; rfl)
  | negative n h =>
    cases n with
    | small a => rfl
    | large a h' => cases d <;> (simp only [addWIn, ofSignI_eq, GNat.subWIn_eq]; rfl)

/-- `x - w`, in the memory of `d`. -/
@[expose, specialize] public def subWIn (d x : GInt A) (w : UInt64) : GInt A :=
  match x with
  | negative n _ => addWInNeg d n w
  | nonneg n =>
    match n with
    | .small a => if w ≤ a then nonneg (.small (a - w)) else ofSign true (.small (w - a))
    | .large a h =>
      match d with
      | nonneg m => nonneg (GNat.subWIn m (.large a h) w)
      | negative m _ => nonneg (GNat.subWIn m (.large a h) w)

public theorem subWIn_eq (d x : GInt A) (w : UInt64) : subWIn d x w = x.subW w := by
  cases x with
  | negative n h => cases d <;> (simp only [subWIn, addWInNeg, ofSignI_eq, GNat.addWIn_eq]; rfl)
  | nonneg n =>
    cases n with
    | small a => rfl
    | large a h => cases d <;> (simp only [subWIn, GNat.subWIn_eq]; rfl)

/-- `x * w`, in the memory of `d`. -/
@[expose, specialize] public def mulWIn (d x : GInt A) (w : UInt64) : GInt A :=
  match d with
  | nonneg m => ofSignI x.isNeg (GNat.mulWIn m x.natAbs w)
  | negative m _ => ofSignI x.isNeg (GNat.mulWIn m x.natAbs w)

public theorem mulWIn_eq (d x : GInt A) (w : UInt64) : mulWIn d x w = x.mulW w := by
  cases d <;> (rw [mulWIn, ofSignI_eq, GNat.mulWIn_eq]; rfl)

end GInt

end MPN
