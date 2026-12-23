/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN64.Arch.UInt

/-!
# Euclid's algorithm with cofactors on pairs of words

`ext22` is Euclid's algorithm on two numbers below `2¹²⁸`, each a pair of words, with the matrix of
its steps, all in machine words: the end of the extended greatest common divisor of short numbers
(`Limbs64.gcdExtA`), and all of it for numbers of two limbs, like GMP's `mpn_gcdext_22`. A step
takes the exact quotient by a word when the divisor is one word, and otherwise the estimate
`⌊xₕ / (yₕ + 1)⌋` of `gcd2`, which is never too large, so that a step is always one of Euclid's,
possibly with a smaller quotient. The entries of the matrix never pass the numbers it started from,
which keeps them below `2¹²⁸`, so that arithmetic modulo `2¹²⁸` computes them exactly.
-/

namespace MPN.W64.Ext22


/-- The number `h 2⁶⁴ + l`. -/
@[expose] public def v (h l : UInt64) : Nat := h.toNat * 2 ^ 64 + l.toNat

public theorem v_zero : v 0 0 = 0 := rfl

public theorem v_lt (h l : UInt64) : v h l < 2 ^ 128 := by
  unfold v; have := h.toNat_lt; have := l.toNat_lt; lia

/-! ## Arithmetic modulo `2¹²⁸` -/

/-- The carry of `x + c` on words: `1` when it wraps. -/
@[inline, expose] public def carry (s c : UInt64) : UInt64 := if s < c then 1 else 0

/-- The high word of `a b + c` modulo `2¹²⁸`. -/
@[inline, expose] public def mulAddH (ah al bh bl ch cl : UInt64) : UInt64 :=
  UInt64.mulh al bl + ah * bl + al * bh + ch + carry (al * bl + cl) cl

/-- The low word of `a b + c`. -/
@[inline, expose] public def mulAddL (al bl cl : UInt64) : UInt64 := al * bl + cl

public theorem v_mulAdd (ah al bh bl ch cl : UInt64) :
    v (mulAddH ah al bh bl ch cl) (mulAddL al bl cl) = (v ah al * v bh bl + v ch cl) % 2 ^ 128 := by
  unfold v mulAddH mulAddL carry
  have e : (ah.toNat * 2 ^ 64 + al.toNat) * (bh.toNat * 2 ^ 64 + bl.toNat) =
      ah.toNat * bh.toNat * 2 ^ 128 + (ah.toNat * bl.toNat + al.toNat * bh.toNat) * 2 ^ 64 +
        al.toNat * bl.toNat := by grind
  rw [e]
  have hP := Nat.div_add_mod (al.toNat * bl.toNat) (2 ^ 64)
  have := ah.toNat_lt; have := al.toNat_lt; have := bh.toNat_lt; have := bl.toNat_lt
  have := ch.toNat_lt; have := cl.toNat_lt
  have hlo : (al * bl + cl).toNat = (al.toNat * bl.toNat % 2 ^ 64 + cl.toNat) % 2 ^ 64 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]
  have hc : (al * bl + cl < cl) ↔ 2 ^ 64 ≤ al.toNat * bl.toNat % 2 ^ 64 + cl.toNat := by
    rw [UInt64.lt_iff_toNat_lt, hlo]
    have := Nat.mod_lt (al.toNat * bl.toNat) (show 0 < 2 ^ 64 by decide)
    lia
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mulh]
  generalize al.toNat * bl.toNat = P at *
  generalize ah.toNat * bl.toNat = Q at *
  generalize al.toNat * bh.toNat = R at *
  generalize ah.toNat * bh.toNat = S at *
  split
  · rename_i h
    rw [hc] at h
    simp only [UInt64.toNat_one]
    lia
  · rename_i h
    rw [hc] at h
    simp only [UInt64.toNat_zero]
    lia

/-- A value below `2¹²⁸` is its own residue. -/
public theorem v_mulAdd_of_lt (ah al bh bl ch cl : UInt64)
    (h : v ah al * v bh bl + v ch cl < 2 ^ 128) :
    v (mulAddH ah al bh bl ch cl) (mulAddL al bl cl) = v ah al * v bh bl + v ch cl := by
  rw [v_mulAdd, Nat.mod_eq_of_lt h]

/-- The high word of `a - b`, for `b ≤ a`. -/
@[inline, expose] public def subH (ah al bh bl : UInt64) : UInt64 :=
  ah - bh - (if al < bl then 1 else 0)

public theorem v_sub (ah al bh bl : UInt64) (h : v bh bl ≤ v ah al) :
    v (subH ah al bh bl) (al - bl) = v ah al - v bh bl := by
  unfold v subH at *
  have := ah.toNat_lt; have := al.toNat_lt; have := bh.toNat_lt; have := bl.toNat_lt
  simp only [UInt64.toNat_sub]
  split
  · rename_i hl
    rw [UInt64.lt_iff_toNat_lt] at hl
    simp only [UInt64.toNat_one]
    lia
  · rename_i hl
    rw [UInt64.lt_iff_toNat_lt] at hl
    simp only [UInt64.toNat_zero]
    lia

/-- Whether `a < b`. -/
@[inline, expose] public def lt (ah al bh bl : UInt64) : Bool := ah < bh || (ah == bh && al < bl)

public theorem lt_iff (ah al bh bl : UInt64) : lt ah al bh bl = true ↔ v ah al < v bh bl := by
  unfold lt v
  have := al.toNat_lt; have := bl.toNat_lt
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
    UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj]
  constructor
  · rintro (h | ⟨h₁, h₂⟩) <;> lia
  · intro h
    rcases Nat.lt_or_ge ah.toNat bh.toNat with h' | h'
    · exact .inl h'
    · exact .inr ⟨by lia, by lia⟩

/-! ## A step -/

/-- The quotient `q` and remainder `r` of a step, with unboxed fields. -/
public structure QR where
  qh : UInt64
  ql : UInt64
  rh : UInt64
  rl : UInt64

/-- The estimate `⌊xₕ / (yₕ + 1)⌋` of the quotient, at least `1`. -/
@[inline, expose] public def qEst (xh yh : UInt64) : UInt64 :=
  let q₀ := xh / (yh + 1)
  if q₀ = 0 then 1 else q₀

/--
A quotient `q` of `x` by `y ≠ 0` and the remainder `x - q y`: `0` when `x < y`; the exact quotient
when `y` is a word; otherwise the estimate `⌊xₕ / (yₕ + 1)⌋`, at least `1`, which is never too
large.
-/
@[inline, expose] public def qr (xh xl yh yl : UInt64) : QR :=
  if lt xh xl yh yl then ⟨0, 0, xh, xl⟩
  else if yh = 0 then
    if xh = 0 then ⟨0, xl / yl, 0, xl % yl⟩
    else
      let q := UInt64.div2 (xh % yl) xl yl
      ⟨xh / yl, q, 0, xl - q * yl⟩
  else
    let q := qEst xh yh
    let ph := q * yh + UInt64.mulh q yl
    let pl := q * yl
    ⟨0, q, subH xh xl ph pl, xl - pl⟩

/-- `q₀ = ⌊xₕ / (yₕ + 1)⌋`, or `1`, times `y` is at most `x` for `yₕ ≠ 0`, `y ≤ x`. -/
private theorem q_mul_le (xh xl yh yl : UInt64) (hy : yh ≠ 0) (h : v yh yl ≤ v xh xl) :
    (qEst xh yh).toNat * v yh yl ≤ v xh xl ∧ 1 ≤ (qEst xh yh).toNat ∧
      (qEst xh yh).toNat * yh.toNat < 2 ^ 64 := by
  unfold qEst
  generalize hq : xh / (yh + 1) = q₀
  have hyh := yh.toNat_lt; have hxh := xh.toNat_lt; have hyl := yl.toNat_lt
  have hy' : 1 ≤ yh.toNat := Nat.pos_of_ne_zero fun e => hy (UInt64.toNat_inj.1 (by rw [e]; rfl))
  have hb1 : (yh + 1).toNat = yh.toNat + 1 ∨ yh.toNat + 1 = 2 ^ 64 := by
    rw [UInt64.toNat_add, UInt64.toNat_one]
    rcases Nat.lt_or_ge (yh.toNat + 1) (2 ^ 64) with e | e
    · exact .inl (Nat.mod_eq_of_lt e)
    · exact .inr (by lia)
  have hq₀ : q₀.toNat * (yh.toNat + 1) ≤ xh.toNat := by
    rw [← hq, UInt64.toNat_div]
    rcases hb1 with e | e
    · rw [e]; exact Nat.div_mul_le_self _ _
    · have : (yh + 1).toNat = 0 := by
        rw [UInt64.toNat_add, UInt64.toNat_one, e]
      rw [this, Nat.div_zero, Nat.zero_mul]; exact Nat.zero_le _
  have hle : yh.toNat ≤ xh.toNat := by unfold v at h; lia
  dsimp only
  split
  · simp only [UInt64.toNat_one, Nat.one_mul]; exact ⟨h, Nat.le_refl _, by lia⟩
  · rename_i h0
    have h0' : 1 ≤ q₀.toNat := Nat.pos_of_ne_zero fun e => h0 (UInt64.toNat_inj.1 (by rw [e]; rfl))
    refine ⟨?_, h0', ?_⟩
    · unfold v
      have : q₀.toNat * (yh.toNat * 2 ^ 64 + yl.toNat) ≤ q₀.toNat * ((yh.toNat + 1) * 2 ^ 64) :=
        Nat.mul_le_mul_left _ (by lia)
      have : q₀.toNat * ((yh.toNat + 1) * 2 ^ 64) ≤ xh.toNat * 2 ^ 64 := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hq₀
      lia
    · have : q₀.toNat * yh.toNat ≤ q₀.toNat * (yh.toNat + 1) := Nat.mul_le_mul_left _ (by lia)
      lia

/-- `x = q y + r`, with `q ≥ 1` when `y ≤ x`, and the remainder below `2¹²⁸`. -/
public theorem qr_spec (xh xl yh yl : UInt64) (hy : 0 < v yh yl) :
    let d := qr xh xl yh yl
    v xh xl = v d.qh d.ql * v yh yl + v d.rh d.rl ∧ (v yh yl ≤ v xh xl → 1 ≤ v d.qh d.ql) := by
  have := xh.toNat_lt; have := xl.toNat_lt; have := yh.toNat_lt; have := yl.toNat_lt
  unfold qr
  split
  · rename_i hlt
    rw [lt_iff] at hlt
    refine ⟨by simp [v], fun h => absurd h (by lia)⟩
  rename_i hlt
  rw [lt_iff] at hlt
  split
  · rename_i hyh
    subst hyh
    have hyl : 0 < yl.toNat := by unfold v at hy; simpa using hy
    split
    · rename_i hxh
      subst hxh
      simp only [v, UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add, UInt64.toNat_div,
        UInt64.toNat_mod] at hlt ⊢
      refine ⟨by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm, fun h => ?_⟩
      exact (Nat.le_div_iff_mul_le hyl).2 (by lia)
    · rename_i hxh
      have hm : (xh % yl).toNat < yl.toNat := by rw [UInt64.toNat_mod]; exact Nat.mod_lt _ hyl
      obtain ⟨er, e⟩ := UInt64.toNat_div2_rem (xh % yl) xl yl hm
      have hd := Nat.div_add_mod xh.toNat yl.toNat
      have hr : (xl - UInt64.div2 (xh % yl) xl yl * yl).toNat < yl.toNat := by
        rw [er]; exact Nat.mod_lt _ hyl
      simp only [v, UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add, UInt64.toNat_div,
        UInt64.toNat_mod] at hlt e hr ⊢
      have hxh' : 1 ≤ xh.toNat :=
        Nat.pos_of_ne_zero fun e => hxh (UInt64.toNat_inj.1 (by rw [e]; rfl))
      generalize (UInt64.div2 (xh % yl) xl yl).toNat = q at *
      generalize (xl - UInt64.div2 (xh % yl) xl yl * yl).toNat = r at *
      have main : xh.toNat * 2 ^ 64 + xl.toNat = (xh.toNat / yl.toNat * 2 ^ 64 + q) * yl.toNat + r := by
        conv => lhs; rw [← hd]
        grind
      refine ⟨main, fun _ => ?_⟩
      rcases Nat.eq_zero_or_pos (xh.toNat / yl.toNat * 2 ^ 64 + q) with h0 | h0
      · rw [h0] at main; lia
      · exact h0
  · rename_i hyh
    have hle : v yh yl ≤ v xh xl := Nat.le_of_not_lt hlt
    obtain ⟨hq, h1, hqy⟩ := q_mul_le xh xl yh yl hyh hle
    generalize qEst xh yh = q at hq h1 hqy ⊢
    have hp : v (q * yh + UInt64.mulh q yl) (q * yl) = q.toNat * v yh yl := by
      unfold v
      have hm := Nat.div_add_mod (q.toNat * yl.toNat) (2 ^ 64)
      rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mulh, UInt64.toNat_mul,
        Nat.mod_eq_of_lt hqy]
      have : q.toNat * yh.toNat + q.toNat * yl.toNat / 2 ^ 64 < 2 ^ 64 := by
        have : q.toNat * v yh yl < 2 ^ 128 := Nat.lt_of_le_of_lt hq (v_lt _ _)
        unfold v at this
        rcases Nat.lt_or_ge (q.toNat * yh.toNat + q.toNat * yl.toNat / 2 ^ 64) (2 ^ 64) with e | e
        · exact e
        · exfalso
          have := Nat.mul_le_mul_right (2 ^ 64) e
          rw [Nat.mul_add] at *
          lia
      rw [Nat.mod_eq_of_lt this]
      rw [Nat.mul_add] ; lia
    have hs := v_sub xh xl _ _ (by rw [hp]; exact hq)
    simp only [UInt64.toNat_zero, v, Nat.zero_mul, Nat.zero_add] at hs hp ⊢
    refine ⟨?_, fun _ => h1⟩
    rw [hs, hp]
    unfold v at hq
    lia

/-! ## Euclid's algorithm -/

/--
The result of `ext22`: the greatest common divisor `g` and the matrix `M = [[a, b], [c, d]]` that
takes `(g, 0)` to the numbers it started from, with the sign `neg` of its determinant, as unboxed
words.
-/
public structure R where
  gh : UInt64
  gl : UInt64
  ah : UInt64
  al : UInt64
  bh : UInt64
  bl : UInt64
  ch : UInt64
  cl : UInt64
  dh : UInt64
  dl : UInt64
  neg : Bool
  /-- Whether `y = 0` at the end. -/
  ok : Bool

/-- A pair of words that is not `(0, 0)` is positive. -/
public theorem v_pos {yh yl : UInt64} (h : ¬(yh = 0 ∧ yl = 0)) : 0 < v yh yl := by
  have h₁ : yh.toNat = 0 → yh = 0 := fun e => UInt64.toNat_inj.1 (by rw [e, UInt64.toNat_zero])
  have h₂ : yl.toNat = 0 → yl = 0 := fun e => UInt64.toNat_inj.1 (by rw [e, UInt64.toNat_zero])
  unfold v
  rcases Nat.eq_zero_or_pos yh.toNat with e | e
  · have : yl.toNat ≠ 0 := fun e' => h ⟨h₁ e, h₂ e'⟩
    lia
  · have := Nat.mul_le_mul_right (2 ^ 64) e; lia

/--
Euclid's algorithm on `x` and `y` from the matrix `M = [[a, b], [c, d]]` so far, that takes `(x, y)`
to the numbers it started from: each step `x = q y + r` (`qr`) makes it `M (q, 1; 1, 0)`. It
stops after `fuel` steps, with `ok = false`, which never happens from `1024`: a step with the
exact quotient gains a bit at least every two steps, and each estimate at least halves what is
left of the quotient.
-/
public def ext22 (fuel : Nat) (xh xl yh yl ah al bh bl ch cl dh dl : UInt64) (neg : Bool) : R :=
  match fuel with
  | 0 => ⟨xh, xl, ah, al, bh, bl, ch, cl, dh, dl, neg, false⟩
  | fuel + 1 =>
    if yh = 0 ∧ yl = 0 then ⟨xh, xl, ah, al, bh, bl, ch, cl, dh, dl, neg, true⟩
    else
      let d := qr xh xl yh yl
      ext22 fuel yh yl d.rh d.rl (mulAddH ah al d.qh d.ql bh bl) (mulAddL al d.ql bl) ah al
        (mulAddH ch cl d.qh d.ql dh dl) (mulAddL cl d.ql dl) ch cl (!neg)

/-- The entry `a q + b` of `M (q, 1; 1, 0)` is exact: it is at most `X = (a q + b) y + a r`. -/
private theorem v_entry (ah al qh ql bh bl : UInt64) (y r X : Nat) (hy : 0 < y) (hX : X < 2 ^ 128)
    (e : X = (v ah al * v qh ql + v bh bl) * y + v ah al * r) :
    v (mulAddH ah al qh ql bh bl) (mulAddL al ql bl) = v ah al * v qh ql + v bh bl := by
  apply v_mulAdd_of_lt
  have : (v ah al * v qh ql + v bh bl) * 1 ≤ (v ah al * v qh ql + v bh bl) * y :=
    Nat.mul_le_mul_left _ hy
  lia

private theorem lin_step {X a b x y q r : Nat} (hA : X = a * x + b * y) (e : x = q * y + r) :
    X = (a * q + b) * y + a * r := by
  subst hA e; grind

private theorem det_step (a b c d q : Nat) (neg : Bool)
    (hd : (a * d : Int) - b * c = if neg then -1 else 1) :
    (((a * q + b : Nat) * c : Nat) : Int) - ((a * (c * q + d) : Nat) : Int) =
      if (!neg) = true then -1 else 1 := by
  push_cast
  cases neg <;> simp at hd ⊢ <;> grind

/-- The invariant of `ext22`: `M = [[a, b], [c, d]]` takes `(x, y)` to `(X, Y)`, `det M = ±1`. -/
@[expose] public def Inv (X Y : Nat) (xh xl yh yl ah al bh bl ch cl dh dl : UInt64) (neg : Bool) :
    Prop :=
  X = v ah al * v xh xl + v bh bl * v yh yl ∧ Y = v ch cl * v xh xl + v dh dl * v yh yl ∧
    (v ah al * v dh dl : Int) - v bh bl * v ch cl = (if neg then -1 else 1)

/-- A step of `ext22` keeps `Inv`. -/
private theorem inv_step {X Y : Nat} (hX : X < 2 ^ 128) (hY : Y < 2 ^ 128)
    {xh xl yh yl ah al bh bl ch cl dh dl : UInt64} {neg : Bool}
    (h : Inv X Y xh xl yh yl ah al bh bl ch cl dh dl neg) (hy : 0 < v yh yl) (d : QR)
    (e : v xh xl = v d.qh d.ql * v yh yl + v d.rh d.rl) :
    Inv X Y yh yl d.rh d.rl (mulAddH ah al d.qh d.ql bh bl) (mulAddL al d.ql bl) ah al
      (mulAddH ch cl d.qh d.ql dh dl) (mulAddL cl d.ql dl) ch cl (!neg) := by
  obtain ⟨hA, hB, hd⟩ := h
  have e₁ := v_entry ah al d.qh d.ql bh bl (v yh yl) (v d.rh d.rl) X hy hX (lin_step hA e)
  have e₂ := v_entry ch cl d.qh d.ql dh dl (v yh yl) (v d.rh d.rl) Y hy hY (lin_step hB e)
  refine ⟨?_, ?_, ?_⟩
  · rw [e₁]; exact lin_step hA e
  · rw [e₂]; exact lin_step hB e
  · rw [e₁, e₂]
    have := det_step (v ah al) (v bh bl) (v ch cl) (v dh dl) (v d.qh d.ql) neg hd
    push_cast at this ⊢
    exact this

public theorem ext22_spec (X Y : Nat) (hX : X < 2 ^ 128) (hY : Y < 2 ^ 128) :
    ∀ (fuel : Nat) (xh xl yh yl ah al bh bl ch cl dh dl : UInt64) (neg : Bool),
    Inv X Y xh xl yh yl ah al bh bl ch cl dh dl neg →
    let r := ext22 fuel xh xl yh yl ah al bh bl ch cl dh dl neg
    r.ok = true → X = v r.ah r.al * v r.gh r.gl ∧ Y = v r.ch r.cl * v r.gh r.gl ∧
      (v r.ah r.al * v r.dh r.dl : Int) - v r.bh r.bl * v r.ch r.cl = (if r.neg then -1 else 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro xh xl yh yl ah al bh bl ch cl dh dl neg _
    dsimp only
    intro hok
    simp [ext22] at hok
  | succ fuel ih =>
    intro xh xl yh yl ah al bh bl ch cl dh dl neg h
    rw [ext22]
    split
    · rename_i h0
      dsimp only
      intro _
      obtain ⟨h₁, h₂⟩ := h0
      subst h₁ h₂
      obtain ⟨hA, hB, hd⟩ := h
      rw [v_zero, Nat.mul_zero, Nat.add_zero] at hA hB
      exact ⟨hA, hB, hd⟩
    · rename_i h0
      have hy : 0 < v yh yl := v_pos h0
      obtain ⟨e, -⟩ := qr_spec xh xl yh yl hy
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ (inv_step hX hY h hy _ e)

end MPN.W64.Ext22
