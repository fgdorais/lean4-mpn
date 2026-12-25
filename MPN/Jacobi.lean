/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Prime
public import MPN.Integer
public import MPN.JacobiStep
import all MPN.Prime
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2

/-!
# The Jacobi and Kronecker symbols

`GInt.kronecker a b` is the Kronecker symbol `(a/b)`, GMP's `mpz_kronecker`, which is also its
`mpz_jacobi` and `mpz_legendre`: the Jacobi symbol for odd `b > 0`, the Legendre symbol for an odd
prime `b`. It is proved to compute `Prime.kronecker`, which states the symbol plainly on `Int`:
`(a/0) = 1` if `|a| = 1` and `0` otherwise, and for `b = ±2ᵛ n` with `n` odd,
`(a/b) = (a / -1)^[b < 0] (a/2)ᵛ (a/n)`, where `(a / -1) = -1` iff `a < 0`, `(a/2)` is `0` for even
`a`, `-1` for `a ≡ ±3 (mod 8)` and `1` for `a ≡ ±1 (mod 8)`, and `(a/n)` is the Jacobi symbol
`Prime.jacobi` by its textbook algorithm. That this algorithm computes the product of Legendre
symbols, which needs quadratic reciprocity, is not proved.

`GNat.jacobi` takes the steps of that algorithm, so that `Prime.jacobi` needs no property beyond
its definition: the first step by a division, then, while the modulus has more than one limb,
runs of steps found on the leading words and checked there (`JacobiStep.batch`, about 30 bits
per run, applied to both numbers by their cofactors), or one step by a division when a run finds
none, and on words (`GNat.jacobiW`) at the end. It takes time quadratic in the size, like
Lehmer's algorithm for the greatest common divisor: GMP's subquadratic algorithm follows another
path, whose agreement with this one would need quadratic reciprocity, which is not proved here.
-/

namespace MPN

namespace Prime

/-- The Kronecker symbol `(a/b)` (see the module documentation). -/
public def kronecker (a b : Int) : Int :=
  if b = 0 then (if a.natAbs = 1 then 1 else 0)
  else
    let v := twoAdic b.natAbs
    let n := b.natAbs / 2 ^ v
    let s₂ : Int :=
      if v = 0 then 1
      else if a % 2 = 0 then 0
      else if v % 2 = 1 ∧ (a % 8 = 3 ∨ a % 8 = 5) then -1
      else 1
    let s₁ : Int := if b < 0 ∧ a < 0 then -1 else 1
    s₁ * s₂ * jacobi (a % n).toNat n

end Prime

namespace GNat

variable {A : Type} [C : NatLimbs A]

/--
`Prime.jacobi a.toNat n.toNat`, negated when `neg`, on words (`jacobiW_eq`): the same algorithm,
with remainders by a subtraction when the quotient is `1` (`JacobiStep.modFast`) and the trailing
zeros one bit at a time (`JacobiStep.ctz`).
-/
public def jacobiW (neg : Bool) (a n : UInt64) : Int :=
  if n ≤ 1 then (if neg then -1 else 1)
  else
    let r := JacobiStep.modFast a n
    if r = 0 then 0
    else
      let t := (JacobiStep.ctz r).toUInt64
      let b := r >>> t
      let n8 := n % 8
      let neg := if t % 2 = 1 ∧ (n8 = 3 ∨ n8 = 5) then !neg else neg
      let neg := if b % 4 = 3 ∧ n % 4 = 3 then !neg else neg
      jacobiW neg (JacobiStep.modFast n b) b
termination_by n.toNat
decreasing_by
  have h₁ : r.toNat < n.toNat := by
    simp only [r, JacobiStep.modFast_eq]
    rw [UInt64.toNat_mod]
    exact Nat.mod_lt _ (by rw [UInt64.le_iff_toNat_le] at *; simp at *; lia)
  have h₂ : b.toNat ≤ r.toNat := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
  lia

public theorem jacobiW_eq (neg : Bool) (a n : UInt64) :
    jacobiW neg a n = (if neg then -1 else 1) * Prime.jacobi a.toNat n.toNat := by
  induction neg, a, n using jacobiW.induct with
  | case1 a n hn =>
    have hn' : n.toNat ≤ 1 := by rw [UInt64.le_iff_toNat_le] at hn; simpa using hn
    rw [jacobiW, ite_eq_left hn, Prime.jacobi, dite_eq_left hn']
    simp
  | case2 neg a n hn hneg =>
    have hn' : n.toNat ≤ 1 := by rw [UInt64.le_iff_toNat_le] at hn; simpa using hn
    rw [jacobiW, ite_eq_left hn, Prime.jacobi, dite_eq_left hn']
    simp
  | case3 neg a n hn r hr =>
    simp only [r, JacobiStep.modFast_eq] at hr
    have hn' : ¬ n.toNat ≤ 1 := by rw [UInt64.le_iff_toNat_le] at hn; simpa using hn
    have hr' : a.toNat % n.toNat = 0 := by rw [← UInt64.toNat_mod, hr]; rfl
    rw [jacobiW, ite_eq_right hn]; dsimp only
    rw [JacobiStep.modFast_eq, ite_eq_left hr, Prime.jacobi, dite_eq_right hn', dite_eq_left hr']
    simp
  | case4 neg a n hn r hr t b n8 neg₁ neg₂ ih =>
    simp only [r, t, b, n8, neg₁, neg₂, dite_eq_ite, JacobiStep.modFast_eq] at hr ih
    have hn' : ¬ n.toNat ≤ 1 := by rw [UInt64.le_iff_toNat_le] at hn; simpa using hn
    have hR : (a % n).toNat = a.toNat % n.toNat := UInt64.toNat_mod _ _
    have hr' : a.toNat % n.toNat ≠ 0 := by
      rw [← hR]; intro e; exact hr (UInt64.toNat_inj.1 (by rw [e]; rfl))
    obtain ⟨c₁, c₂, c₃⟩ := JacobiStep.ctz_spec hr
    have hc : (JacobiStep.ctz (a % n)).toUInt64.toNat = JacobiStep.ctz (a % n) := by
      simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by lia)
    have ht : (JacobiStep.ctz (a % n)).toUInt64.toNat = Prime.twoAdic (a.toNat % n.toNat) := by
      rw [hc, ← hR]
      exact (Prime.twoAdic_eq _ _ c₁ c₂).symm
    have ht64 : (JacobiStep.ctz (a % n)).toUInt64.toNat < 64 := by rw [hc]; exact c₃
    have hb : ((a % n) >>> (JacobiStep.ctz (a % n)).toUInt64).toNat =
        a.toNat % n.toNat / 2 ^ Prime.twoAdic (a.toNat % n.toNat) := by
      rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt ht64, ht, hR, Nat.shiftRight_eq_div_pow]
    have e₁ : (JacobiStep.ctz (a % n)).toUInt64 % 2 = 1 ↔ Prime.twoAdic (a.toNat % n.toNat) % 2 = 1 := by
      rw [← UInt64.toNat_inj, UInt64.toNat_mod, ht]; simp
    have e₃ : n % 8 = 3 ↔ n.toNat % 8 = 3 := by rw [← UInt64.toNat_inj, UInt64.toNat_mod]; simp
    have e₅ : n % 8 = 5 ↔ n.toNat % 8 = 5 := by rw [← UInt64.toNat_inj, UInt64.toNat_mod]; simp
    have e₄ : n % 4 = 3 ↔ n.toNat % 4 = 3 := by rw [← UInt64.toNat_inj, UInt64.toNat_mod]; simp
    have e₆ : (a % n) >>> (JacobiStep.ctz (a % n)).toUInt64 % 4 = 3 ↔
        a.toNat % n.toNat / 2 ^ Prime.twoAdic (a.toNat % n.toNat) % 4 = 3 := by
      rw [← UInt64.toNat_inj, UInt64.toNat_mod, hb]; simp
    rw [jacobiW, ite_eq_right hn]; dsimp only; rw [JacobiStep.modFast_eq, ite_eq_right hr,
      JacobiStep.modFast_eq, ih]
    conv => rhs; rw [Prime.jacobi, dite_eq_right hn', dite_eq_right hr']
    dsimp only
    simp only [UInt64.toNat_mod, hb, e₁, e₃, e₄, e₅, e₆]
    cases neg <;> (repeat' split) <;> simp_all <;> lia

theorem twoAdic_eq_ctz (x : GNat A) (hx : x.toNat ≠ 0) : Prime.twoAdic x.toNat = x.ctz :=
  Prime.twoAdic_eq _ _ (ctz_spec x hx).1 (ctz_spec x hx).2

theorem two_pow_le_toNat_large (a : A) (h) : 2 ^ 64 ≤ (large a h : GNat A).toNat := h.2

/--
`Prime.jacobi a.toNat n.toNat` (`jacobiDiv_eq`) by its textbook algorithm on `GNat`, one division
per step, while `n` has more than one limb, then on words: `jacobi` for even `n`.
-/
@[specialize] public def jacobiDiv (a n : GNat A) : Int :=
  match n with
  | small w =>
    match a % small w with
    | small r => jacobiW false r w
    | large _ _ => 1  -- only for `w = 0`
  | large l h =>
    let n := large l h
    let r := a % n
    if r.isZero then 0
    else
      let t := r.ctz
      let b := r.shiftRight t
      let n8 := (n.land (ofNat 7)).toNat
      let s : Int := if t % 2 = 1 ∧ (n8 = 3 ∨ n8 = 5) then -1 else 1
      let s := if (b.land (ofNat 3)).toNat = 3 ∧ n8 % 4 = 3 then -s else s
      s * jacobiDiv (n % b) b
termination_by n.toNat
decreasing_by
  have : r.toNat < n.toNat := by
    have := two_pow_le_toNat_large l h
    rw [toNat_hMod]; exact Nat.mod_lt _ (by lia)
  have : b.toNat ≤ r.toNat := by
    rw [toNat_shiftRight]; exact Nat.div_le_self _ _
  lia

theorem and7 (x : Nat) : x &&& 7 = x % 8 := Nat.and_two_pow_sub_one_eq_mod x 3
theorem and3 (x : Nat) : x &&& 3 = x % 4 := Nat.and_two_pow_sub_one_eq_mod x 2

public theorem jacobiDiv_eq (a n : GNat A) : jacobiDiv a n = Prime.jacobi a.toNat n.toNat := by
  induction a, n using jacobiDiv.induct with
  | case1 a w r hr =>
    rw [jacobiDiv]
    split
    · rename_i r' hr'
      rw [hr] at hr'; cases hr'
      have := congrArg toNat hr
      rw [toNat_hMod, toNat_small, toNat_small] at this
      rw [jacobiW_eq, toNat_small, ← this, Prime.jacobi_mod]
      simp
    · rename_i l h' hr'
      rw [hr] at hr'; cases hr'
  | case2 a w l h' hr =>
    rw [jacobiDiv]
    split
    · rename_i r' hr'
      rw [hr] at hr'; cases hr'
    · rename_i l' h'' hr'
      have := congrArg toNat hr
      have h2 := two_pow_le_toNat_large l h'
      rw [toNat_hMod, toNat_small] at this
      have hw : w.toNat = 0 := by
        have := w.toNat_lt
        rcases Nat.eq_zero_or_pos w.toNat with h | h
        · exact h
        · have := Nat.mod_lt a.toNat h; lia
      rw [toNat_small, hw, Prime.jacobi, dite_eq_left (by lia)]
  | case3 a l h n r hr =>
    have := two_pow_le_toNat_large l h
    rw [isZero_iff, toNat_hMod] at hr
    rw [jacobiDiv, Prime.jacobi, dite_eq_right (by lia)]
    simp only
    rw [ite_eq_left ((isZero_iff _).2 (by rw [toNat_hMod]; exact hr)), dite_eq_left hr]
  | case4 a l h n r hr t b ih =>
    simp only [n, r, t, b] at hr ih
    have hN := two_pow_le_toNat_large l h
    have hr0 : (a % large l h).toNat ≠ 0 := fun e => hr ((isZero_iff _).2 e)
    have htw : Prime.twoAdic (a.toNat % (large l h).toNat) = (a % large l h).ctz := by
      rw [← twoAdic_eq_ctz _ hr0, toNat_hMod]
    have hb : ((a % large l h).shiftRight (a % large l h).ctz).toNat =
        a.toNat % (large l h).toNat / 2 ^ (a % large l h).ctz := by
      rw [toNat_shiftRight, toNat_hMod]
    have hr0' : ¬ a.toNat % (large l h).toNat = 0 := by rw [← toNat_hMod]; exact hr0
    rw [jacobiDiv]
    dsimp only
    rw [ite_eq_right_iff.mpr (fun e => absurd e hr), ih]
    conv => rhs; rw [Prime.jacobi]
    rw [dite_eq_right (by lia), dite_eq_right hr0']
    dsimp only
    simp only [toNat_hMod, toNat_land, toNat_ofNat, and7, and3, htw, hb,
      Nat.mod_mod_of_dvd _ (show 4 ∣ 8 by decide)]


/-! ### Runs of steps on words -/

/-- The low word of `x`. -/
@[inline, expose] public def lowW (x : GNat A) : UInt64 :=
  match x.land (small 0xFFFFFFFFFFFFFFFF) with
  | small w => w
  | large _ _ => 0

public theorem toNat_lowW (x : GNat A) : (lowW x).toNat = x.toNat % 2 ^ 64 := by
  unfold lowW
  have e : (x.land (small 0xFFFFFFFFFFFFFFFF)).toNat = x.toNat % 2 ^ 64 := by
    rw [toNat_land, toNat_small]; exact Nat.and_two_pow_sub_one_eq_mod _ 64
  split
  · rename_i w hw; rw [hw, toNat_small] at e; exact e
  · rename_i a h hw
    have := two_pow_le_toNat_large a h
    rw [hw] at e
    have := Nat.mod_lt x.toNat (Nat.two_pow_pos 64)
    lia

/-- `⌊x / 2ˢ⌋` as a word, when it is one. -/
@[inline, expose] public def topW (x : GNat A) (s : Nat) : Option UInt64 :=
  match x.shiftRight s with
  | small w => some w
  | large _ _ => none

public theorem toNat_topW (x : GNat A) (s : Nat) (w : UInt64) (h : topW x s = some w) :
    w.toNat = x.toNat / 2 ^ s := by
  unfold topW at h
  split at h
  · rename_i v hv
    cases h
    rw [← toNat_shiftRight, hv, toNat_small]
  · cases h

end GNat

section

variable {A : Type} [C : NatLimbs A]

/--
The linear combinations that apply a run, divided by `2ᵉ`: `(a x - b y) / 2ᵉ` and
`(c y - d x) / 2ᵉ`, for words below `2⁶²` and nonnegative differences, or none. `mulSub2ShrG`, the
default, takes the operations of `GNat`; an instance can compute both in one pass.
-/
public class JacobiLimbs (A : Type) [NatLimbs A] where
  mulSub2Shr : GNat A → GNat A → UInt64 → UInt64 → UInt64 → UInt64 → Nat →
    Option (GNat A × GNat A)
  mulSub2Shr_spec : ∀ x y a b c d e p, mulSub2Shr x y a b c d e = some p →
    a.toNat < 2 ^ 62 → b.toNat < 2 ^ 62 → c.toNat < 2 ^ 62 → d.toNat < 2 ^ 62 →
    b.toNat * y.toNat ≤ a.toNat * x.toNat → d.toNat * x.toNat ≤ c.toNat * y.toNat →
    p.1.toNat = (a.toNat * x.toNat - b.toNat * y.toNat) / 2 ^ e ∧
      p.2.toNat = (c.toNat * y.toNat - d.toNat * x.toNat) / 2 ^ e

/-- `JacobiLimbs.mulSub2Shr` by the operations of `GNat`. -/
@[specialize] public def mulSub2ShrG (x y : GNat A) (a b c d : UInt64) (e : Nat) :
    Option (GNat A × GNat A) :=
  some ((x.mulW a - y.mulW b).shiftRight e, (y.mulW c - x.mulW d).shiftRight e)

public theorem mulSub2ShrG_spec (x y : GNat A) (a b c d : UInt64) (e : Nat) (p : GNat A × GNat A)
    (h : mulSub2ShrG x y a b c d e = some p) :
    p.1.toNat = (a.toNat * x.toNat - b.toNat * y.toNat) / 2 ^ e ∧
      p.2.toNat = (c.toNat * y.toNat - d.toNat * x.toNat) / 2 ^ e := by
  unfold mulSub2ShrG at h
  cases h
  simp [GNat.toNat_shiftRight, GNat.toNat_hSub, GNat.toNat_mulW, Nat.mul_comm]

/-- The default: `mulSub2ShrG`. -/
public instance (priority := low) jacobiLimbsG : JacobiLimbs A where
  mulSub2Shr := mulSub2ShrG
  mulSub2Shr_spec x y a b c d e p h _ _ _ _ _ _ := mulSub2ShrG_spec x y a b c d e p h

end

namespace GNat

variable {A : Type} [C : NatLimbs A]

/--
A run of the textbook steps from odd `0 < b < n` on the leading words (`JacobiStep.batch`):
the numbers reached, smaller first, and the sign of the steps, when the run has a step.
-/
@[specialize] public def batchNext [J : JacobiLimbs A] (b n : GNat A) :
    Option (GNat A × GNat A × Bool) :=
  let s := n.log2 - 56
  match topW n s, topW b s with
  | some nh, some bh =>
    if nh < 0x2000000000000000 ∧ 0 < bh then
      let r := JacobiStep.batch nh bh (lowW n) (lowW b)
      if r.k ≠ 0 then
        let E := 64 - r.w
        let p := if r.par then J.mulSub2Shr b n r.xd r.xa r.ya r.yd E
          else J.mulSub2Shr n b r.xa r.xd r.yd r.ya E
        match p with
        | some (cx, cy) => some (cy, cx, r.neg)
        | none => none
      else none
    else none
  | _, _ => none

/-- One textbook step from odd `0 < b < n` by a division, and none when `b` divides `n`. -/
@[specialize] public def textStep (b n : GNat A) : Option (GNat A × GNat A × Bool) :=
  let r := n % b
  if r.isZero then none
  else
    let t := r.ctz
    let bl := lowW b
    let nl := lowW n
    some (r.shiftRight t, b, (bl % 4 == 3 && nl % 4 == 3) ^^
      (t % 2 == 1 && (bl % 8 == 3 || bl % 8 == 5)))

/--
The next step from odd `0 < b < n`: a run on words (`batchNext`), or one step by a division
(`textStep`), and none when `b` divides `n`.
-/
@[specialize] public def nextStep [JacobiLimbs A] (b n : GNat A) : Option (GNat A × GNat A × Bool) :=
  match batchNext b n with
  | some p => if blt p.1 b then some p else textStep b n
  | none => textStep b n

/-- The textbook algorithm from odd `0 < b < n`, by `nextStep`, then on words (`jacobiW`). -/
@[specialize] public def jacobiOdd [JacobiLimbs A] (b n : GNat A) : Int :=
  match n with
  | small w =>
    match b with
    | small v => jacobiW false v w
    | large _ _ => 0
  | large l h =>
    if _h₀ : b.isZero then 0
    else
      match nextStep b (large l h) with
      | some p => if _h : blt p.1 b then Prime.sgn p.2.2 * jacobiOdd p.1 p.2.1 else 0
      | none => if b.isOne then 1 else 0
termination_by b.toNat
decreasing_by rw [blt_iff] at _h; exact _h

/--
The Jacobi symbol `(a/n)` for odd `n`, `Prime.jacobi a.toNat n.toNat` (`jacobi_eq`): on words when
`n` is one, otherwise the first step by a division and then `jacobiOdd`; `jacobiDiv` for even `n`.
-/
@[specialize] public def jacobi [JacobiLimbs A] (a n : GNat A) : Int :=
  match n with
  | small w =>
    match a % small w with
    | small r => jacobiW false r w
    | large _ _ => 1
  | large l h =>
    let n := large l h
    let nl := lowW n
    if nl % 2 == 0 then jacobiDiv a n
    else
      let r := a % n
      if r.isZero then 0
      else
        let t := r.ctz
        Prime.sgn (t % 2 == 1 && (nl % 8 == 3 || nl % 8 == 5)) * jacobiOdd (r.shiftRight t) n


theorem mod_lowW (x : GNat A) (m : Nat) (hm : m ∣ 2 ^ 64) : (lowW x).toNat % m = x.toNat % m := by
  rw [toNat_lowW, Nat.mod_mod_of_dvd _ hm]

theorem beq_lowW (x : GNat A) (m c : UInt64) (hm : m.toNat ∣ 2 ^ 64) :
    (lowW x % m == c) = (x.toNat % m.toNat == c.toNat) := by
  rw [JacobiStep.beq_mod, mod_lowW _ _ hm]

/-- What `batchNext` gives: odd `0 < c < d` with `(b/n) = ± (c/d)`. -/
theorem batchNext_spec [J : JacobiLimbs A] (b n : GNat A) (ob : b.toNat % 2 = 1) (on : n.toNat % 2 = 1)
    (hbn : b.toNat < n.toNat) (p : GNat A × GNat A × Bool) (h : batchNext b n = some p) :
    p.1.toNat % 2 = 1 ∧ p.2.1.toNat % 2 = 1 ∧ 0 < p.1.toNat ∧ p.1.toNat < p.2.1.toNat ∧
      p.2.1.toNat ≤ b.toNat ∧
      Prime.jacobi b.toNat n.toNat = Prime.sgn p.2.2 * Prime.jacobi p.1.toNat p.2.1.toNat := by
  unfold batchNext at h
  dsimp only at h
  split at h
  · rename_i nh bh hnh hbh
    have HN := toNat_topW _ _ _ hnh
    have HB := toNat_topW _ _ _ hbh
    split at h
    · rename_i hc
      obtain ⟨hc₁, hc₂⟩ := hc
      rw [UInt64.lt_iff_toNat_lt] at hc₁ hc₂
      split at h
      · rename_i hk
        obtain ⟨cx, cy, hrow, -, -, hxa, hxd, hya, hyd, ox, oy, cy0, cyx, hxB, hJ⟩ :=
          JacobiStep.batch_spec HN.symm HB.symm (toNat_lowW n).symm (toNat_lowW b).symm hc₁ hc₂ on ob hbn hk
        generalize JacobiStep.batch nh bh (lowW n) (lowW b) = r at *
        have ex : ∀ X : Nat, ∀ c : Nat, c * 2 ^ (64 - r.w) = X → X / 2 ^ (64 - r.w) = c :=
          fun X c e => by rw [← e, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
        have key : ∀ q : GNat A × GNat A, (if r.par then J.mulSub2Shr b n r.xd r.xa r.ya r.yd (64 - r.w)
            else J.mulSub2Shr n b r.xa r.xd r.yd r.ya (64 - r.w)) = some q →
            q.1.toNat = cx ∧ q.2.toNat = cy := by
          intro q hq
          cases hp : r.par
          · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hrow hq
            obtain ⟨e₁, e₂⟩ := J.mulSub2Shr_spec _ _ _ _ _ _ _ _ hq hxa hxd hyd hya (by lia) (by lia)
            rw [e₁, e₂]
            exact ⟨ex _ _ (by lia), ex _ _ (by lia)⟩
          · simp only [hp, ↓reduceIte] at hrow hq
            obtain ⟨e₁, e₂⟩ := J.mulSub2Shr_spec _ _ _ _ _ _ _ _ hq hxd hxa hya hyd (by lia) (by lia)
            rw [e₁, e₂]
            exact ⟨ex _ _ (by lia), ex _ _ (by lia)⟩
        split at h
        · rename_i q₁ q₂ hq
          cases h
          obtain ⟨k₁, k₂⟩ := key _ hq
          simp only at k₁ k₂ ⊢
          rw [k₁, k₂]
          exact ⟨oy, ox, cy0, cyx, hxB, hJ⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- What `nextStep` gives: as `batchNext`, and none only when `b` divides `n`. -/
theorem nextStep_spec [JacobiLimbs A] (b n : GNat A) (ob : b.toNat % 2 = 1) (on : n.toNat % 2 = 1)
    (hbn : b.toNat < n.toNat) :
    (∀ p, nextStep b n = some p → p.1.toNat % 2 = 1 ∧ p.2.1.toNat % 2 = 1 ∧ 0 < p.1.toNat ∧
      p.1.toNat < p.2.1.toNat ∧ p.2.1.toNat ≤ b.toNat ∧
      Prime.jacobi b.toNat n.toNat = Prime.sgn p.2.2 * Prime.jacobi p.1.toNat p.2.1.toNat) ∧
    (nextStep b n = none → n.toNat % b.toNat = 0) := by
  have text : ∀ p, textStep b n = some p →
      p.1.toNat % 2 = 1 ∧ p.2.1.toNat % 2 = 1 ∧ 0 < p.1.toNat ∧ p.1.toNat < p.2.1.toNat ∧
      p.2.1.toNat ≤ b.toNat ∧
      Prime.jacobi b.toNat n.toNat = Prime.sgn p.2.2 * Prime.jacobi p.1.toNat p.2.1.toNat := by
    intro p h
    unfold textStep at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hz
      cases h
      have hr : n.toNat % b.toNat ≠ 0 := by
        intro e; apply hz; rw [isZero_iff, toNat_hMod, e]
      have htw : (n % b).ctz = Prime.twoAdic (n.toNat % b.toNat) := by
        rw [← twoAdic_eq_ctz _ (by rw [toNat_hMod]; exact hr), toNat_hMod]
      have hsr : ((n % b).shiftRight (n % b).ctz).toNat =
          n.toNat % b.toNat / 2 ^ Prime.twoAdic (n.toNat % b.toNat) := by
        rw [toNat_shiftRight, toNat_hMod, htw]
      have oz := Prime.odd_div_twoAdic _ hr
      have := Nat.div_le_self (n.toNat % b.toNat) (2 ^ Prime.twoAdic (n.toNat % b.toNat))
      have := Nat.mod_lt n.toNat (show 0 < b.toNat by lia)
      simp only
      rw [hsr]
      refine ⟨oz, ob, by lia, by lia, Nat.le_refl _, ?_⟩
      rw [Prime.jacobi_step _ _ ob hbn hr, JacobiStep.sgn_xor, htw, Int.mul_assoc,
        beq_lowW _ _ _ (by decide), beq_lowW _ _ _ (by decide), beq_lowW _ _ _ (by decide),
        beq_lowW _ _ _ (by decide)]
      rfl
  constructor
  · intro p h
    unfold nextStep at h
    split at h
    · rename_i q hq
      split at h
      · cases h; exact batchNext_spec b n ob on hbn _ hq
      · exact text p h
    · exact text p h
  · intro h
    unfold nextStep at h
    have tn : textStep b n = none → n.toNat % b.toNat = 0 := by
      intro h; unfold textStep at h; dsimp only at h; split at h
      · rename_i hz; rw [isZero_iff, toNat_hMod] at hz; exact hz
      · cases h
    split at h
    · split at h
      · cases h
      · exact tn h
    · exact tn h

public theorem jacobiOdd_eq [JacobiLimbs A] (b n : GNat A) (ob : b.toNat % 2 = 1) (on : n.toNat % 2 = 1)
    (hbn : b.toNat < n.toNat) : jacobiOdd b n = Prime.jacobi b.toNat n.toNat := by
  induction hk : b.toNat using Nat.strongRecOn generalizing b n with
  | ind k ih =>
    subst hk
    cases n with
    | small w =>
      cases b with
      | small v => rw [jacobiOdd, jacobiW_eq]; simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul]; rfl
      | large l h =>
        have := two_pow_le_toNat_large l h
        have := w.toNat_lt
        simp only [toNat_small] at hbn
        lia
    | large l h =>
      have hb0 : ¬ b.isZero = true := by rw [isZero_iff]; lia
      rw [jacobiOdd, dite_eq_right hb0]
      obtain ⟨hs, hn⟩ := nextStep_spec b (large l h) ob on hbn
      split
      · rename_i p hp
        obtain ⟨o₁, o₂, p0, plt, pb, hJ⟩ := hs p hp
        split
        · rename_i hl
          rw [blt_iff] at hl
          rw [hJ, ih _ hl _ _ o₁ o₂ plt rfl]
        · rename_i hl
          exfalso; apply hl
          rw [blt_iff]; lia
      · rename_i hp
        have hd := hn hp
        rw [Prime.jacobi_odd_lt _ _ ob hbn, hd]
        by_cases h1 : b.toNat = 1
        · have : b.isOne = true := (isOne_iff _).2 h1
          simp only [this, ↓reduceIte]
          rw [h1]
          simp [Prime.jacobi, Prime.sgn]
        · have : b.isOne = false := by
            cases e : b.isOne
            · rfl
            · exact absurd ((isOne_iff _).1 e) h1
          simp only [this, Bool.false_eq_true, ↓reduceIte]
          have : ¬ b.toNat ≤ 1 := by lia
          simp [Prime.jacobi, this]

public theorem jacobi_eq [JacobiLimbs A] (a n : GNat A) : jacobi a n = Prime.jacobi a.toNat n.toNat := by
  cases n with
  | small w =>
    rw [jacobi]
    split
    · rename_i r hr
      have := congrArg toNat hr
      rw [toNat_hMod, toNat_small, toNat_small] at this
      rw [jacobiW_eq, toNat_small, ← this, Prime.jacobi_mod]
      simp
    · rename_i l h' hr
      have := congrArg toNat hr
      have h2 := two_pow_le_toNat_large l h'
      rw [toNat_hMod, toNat_small] at this
      have hw : w.toNat = 0 := by
        have := w.toNat_lt
        rcases Nat.eq_zero_or_pos w.toNat with h | h
        · exact h
        · have := Nat.mod_lt a.toNat h; lia
      rw [toNat_small, hw, Prime.jacobi, dite_eq_left (by lia)]
  | large l h =>
    have hN := two_pow_le_toNat_large l h
    rw [jacobi]
    dsimp only
    split
    · exact jacobiDiv_eq _ _
    · rename_i hodd
      have on : (large l h).toNat % 2 = 1 := by
        rw [beq_lowW _ _ _ (by decide)] at hodd
        simp only [UInt64.reduceToNat, beq_iff_eq] at hodd
        lia
      split
      · rename_i hz
        rw [isZero_iff, toNat_hMod] at hz
        rw [Prime.jacobi, dite_eq_right (by lia), dite_eq_left hz]
      · rename_i hz
        have hr : a.toNat % (large l h).toNat ≠ 0 := by
          intro e; apply hz; rw [isZero_iff, toNat_hMod, e]
        have htw : (a % large l h).ctz = Prime.twoAdic (a.toNat % (large l h).toNat) := by
          rw [← twoAdic_eq_ctz _ (by rw [toNat_hMod]; exact hr), toNat_hMod]
        have hsr : ((a % large l h).shiftRight (a % large l h).ctz).toNat =
            a.toNat % (large l h).toNat / 2 ^ Prime.twoAdic (a.toNat % (large l h).toNat) := by
          rw [toNat_shiftRight, toNat_hMod, htw]
        have oz := Prime.odd_div_twoAdic _ hr
        have := Nat.div_le_self (a.toNat % (large l h).toNat)
          (2 ^ Prime.twoAdic (a.toNat % (large l h).toNat))
        have := Nat.mod_lt a.toNat (show 0 < (large l h).toNat by lia)
        rw [jacobiOdd_eq _ _ (by rw [hsr]; exact oz) on (by rw [hsr]; lia), hsr,
          Prime.jacobi_first _ _ on hr, htw, beq_lowW _ _ _ (by decide),
          beq_lowW _ _ _ (by decide)]
        rfl

end GNat

namespace GInt

variable {A : Type} [C : NatLimbs A]

/--
The Kronecker symbol `(a/b)`, like GMP's `mpz_kronecker`, `mpz_jacobi` and `mpz_legendre`:
`Prime.kronecker a.toInt b.toInt` (`kronecker_eq`).
-/
@[specialize] public def kronecker [JacobiLimbs A] (a b : GInt A) : Int :=
  let bm := b.natAbs
  if bm.isZero then (if a.natAbs.isOne then 1 else 0)
  else
    let v := bm.ctz
    let n := bm.shiftRight v
    let a8 := (a.emod (ofNat 8)).natAbs.toNat
    let s₂ : Int :=
      if v = 0 then 1
      else if a8 % 2 = 0 then 0
      else if v % 2 = 1 ∧ (a8 = 3 ∨ a8 = 5) then -1
      else 1
    let s₁ : Int := if b.isNeg && a.isNeg then -1 else 1
    s₁ * s₂ * GNat.jacobi (a.emod (nonneg n)).natAbs n

public theorem kronecker_eq [JacobiLimbs A] (a b : GInt A) : kronecker a b = Prime.kronecker a.toInt b.toInt := by
  unfold kronecker Prime.kronecker
  by_cases hb : b.toInt = 0
  · have : b.natAbs.isZero = true := by rw [GNat.isZero_iff, toNat_natAbs, hb]; rfl
    rw [ite_eq_left this, ite_eq_left hb]
    by_cases ha : a.toInt.natAbs = 1
    · rw [ite_eq_left ((GNat.isOne_iff _).2 (by rw [toNat_natAbs, ha])), ite_eq_left ha]
    · rw [ite_eq_right (by rw [GNat.isOne_iff, toNat_natAbs]; exact ha), ite_eq_right ha]
  have hb' : ¬ b.natAbs.isZero = true := by rw [GNat.isZero_iff, toNat_natAbs]; lia
  rw [ite_eq_right hb', ite_eq_right hb]
  dsimp only
  have hv : b.natAbs.ctz = Prime.twoAdic b.toInt.natAbs := by
    rw [← toNat_natAbs, GNat.twoAdic_eq_ctz _ (by rw [toNat_natAbs]; lia)]
  have hn : (b.natAbs.shiftRight b.natAbs.ctz).toNat = b.toInt.natAbs / 2 ^ Prime.twoAdic b.toInt.natAbs := by
    rw [GNat.toNat_shiftRight, toNat_natAbs, hv]
  have ha8 : ((a.emod (ofNat 8)).natAbs.toNat : Int) = a.toInt % 8 := by
    rw [toNat_natAbs, toInt_emod, toInt_ofNat]
    exact Int.natAbs_of_nonneg (Int.emod_nonneg _ (by decide))
  have hpos : 0 < b.toInt.natAbs / 2 ^ Prime.twoAdic b.toInt.natAbs := by
    obtain ⟨c, hc⟩ := Prime.pow_twoAdic_dvd b.toInt.natAbs
    have := Nat.two_pow_pos (Prime.twoAdic b.toInt.natAbs)
    rw [Nat.div_eq_of_eq_mul_right this hc]
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, Nat.mul_zero] at hc; lia
    · exact h
  have hj : (a.emod (nonneg (b.natAbs.shiftRight b.natAbs.ctz))).natAbs =
      GNat.ofNat (a.toInt % ((b.toInt.natAbs / 2 ^ Prime.twoAdic b.toInt.natAbs : Nat) : Int)).toNat := by
    rw [← GNat.toNat_inj, GNat.toNat_ofNat, toNat_natAbs, toInt_emod, toInt_nonneg, hn]
    have := Int.emod_nonneg a.toInt (b := ((b.toInt.natAbs / 2 ^ Prime.twoAdic b.toInt.natAbs : Nat) : Int)) (by lia)
    lia
  rw [hj, GNat.jacobi_eq, GNat.toNat_ofNat, hn, hv]
  have hneg : (b.isNeg && a.isNeg) = true ↔ b.toInt < 0 ∧ a.toInt < 0 := by
    rw [Bool.and_eq_true, isNeg_iff, isNeg_iff]
  generalize (a.emod (ofNat 8)).natAbs.toNat = k at ha8 ⊢
  have e₂ : k % 2 = 0 ↔ a.toInt % 2 = 0 := by lia
  have e₃ : k = 3 ↔ a.toInt % 8 = 3 := by lia
  have e₅ : k = 5 ↔ a.toInt % 8 = 5 := by lia
  simp only [hneg, e₂, e₃, e₅]

end GInt

end MPN
