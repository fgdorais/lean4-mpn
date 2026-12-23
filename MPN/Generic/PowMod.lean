/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Generic.Ops

/-!
# Modular powers, at any base

`b ^ e mod m` by a fixed window over the bits of `e` (`powWith`): the powers `b⁰, …, b^(2ʷ - 1)`
modulo `m` in a table, then, from the top window of `e` down, `w` squarings and one product by an
entry of the table, each followed by a reduction. The width `w` grows with the exponent as in
GMP's `mpz_powm` (`windowBits`).

`powWith` takes the squaring and the product as arguments, with a specification in terms of
what each representation stands for. `powModO` reduces by `divRem`; `powMont` works in
Montgomery's form, `x 2^(w n) mod m`, with any reduction `Redc` that divides exactly by
`2^(w n)` (on limbs: `MPN.WordArray.redcA`, GMP's `mpn_redc_1`), and needs an odd `m`. Single
words have their own binary powering on `Nat` (`natPowMod`).
-/

namespace MPN

namespace NatOps

variable {α : Type}

/-! ## The window method

The window method on any representation of residues: `sq` and `mm` square and multiply, and
`one` is `1`. Its specification is in terms of a relation `P x v`, "`x` stands for `v`", which
`sq` and `mm` respect: with the remainder of a division, `x` stands for `v` when it is `v mod m`;
in Montgomery's form, when it is `v R mod m`.
-/

/-- `x ^ (2ᵏ)` by `k` squarings. -/
@[specialize]
public def sqrN (sq : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => sqrN sq k (sq x)

theorem sqrN_spec (sq : α → α) (P : α → Nat → Prop) (hsq : ∀ x u, P x u → P (sq x) (u * u)) :
    ∀ k x u, P x u → P (sqrN sq k x) (u ^ (2 ^ k)) := by
  intro k
  induction k with
  | zero => intro x u h; simpa [sqrN] using h
  | succ k ih =>
    intro x u h
    rw [sqrN, Nat.pow_succ, Nat.pow_mul, Nat.pow_two, ← Nat.mul_pow]
    exact ih _ _ (hsq x u h)

/-- The powers `b⁰, …, b^(k - 1)`. -/
@[specialize]
public def powTable (mm : α → α → α) (one b : α) : Nat → Array α
  | 0 => #[]
  | 1 => #[one]
  | k + 2 =>
    let T := powTable mm one b (k + 1)
    T.push (mm (T.getD k one) b)

theorem powTable_spec (mm : α → α → α) (P : α → Nat → Prop)
    (hmm : ∀ x y u v, P x u → P y v → P (mm x y) (u * v)) (one b : α) (v : Nat) (hone : P one 1)
    (hb : P b v) : ∀ k, (powTable mm one b k).size = k ∧
      ∀ i < k, P ((powTable mm one b k).getD i one) (v ^ i) := by
  intro k
  induction k with
  | zero => simp [powTable]
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨rfl, fun i hi => ?_⟩
      have : i = 0 := by lia
      subst this
      simpa [powTable] using hone
    | succ k =>
      obtain ⟨hs, hv⟩ := ih
      rw [powTable]
      dsimp only
      generalize powTable mm one b (k + 1) = T at hs hv
      refine ⟨by rw [Array.size_push, hs], fun i hi => ?_⟩
      rw [← Array.getElem_eq_getD (h := by rw [Array.size_push, hs]; lia), Array.getElem_push]
      split
      · rw [Array.getElem_eq_getD one]
        exact hv i (by lia)
      · have : i = k + 1 := by lia
        subst this
        rw [Nat.pow_succ]
        exact hmm _ _ _ _ (by rw [← Array.getElem_eq_getD (h := by lia),
          Array.getElem_eq_getD one]; exact hv k (by lia)) hb

/-- `e >>> (w j)` from the next window up and the window itself. -/
private theorem shr_window (e w j : Nat) :
    e >>> (w * j) = (e >>> (w * (j + 1))) * 2 ^ w + (e >>> (w * j)) % 2 ^ w := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.mul_succ, Nat.pow_add,
    ← Nat.div_div_eq_div_mul]
  exact (Nat.div_add_mod' _ _).symm

/-- The 16-bit pieces of `e`, from the bottom, after `acc`: one shift of `e` for each piece. -/
public def chunks16 (e : Nat) (acc : Array Nat) : Array Nat :=
  if e = 0 then acc else chunks16 (e >>> 16) (acc.push e.toUInt16.toNat)
termination_by e
decreasing_by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹_›) (by decide)

theorem chunks16_spec (E : Nat) : ∀ (e : Nat) (acc : Array Nat), e = E >>> (16 * acc.size) →
    (∀ i (h : i < acc.size), acc[i] = (E >>> (16 * i)) % 2 ^ 16) →
    ∀ i, (chunks16 e acc).getD i 0 = (E >>> (16 * i)) % 2 ^ 16 := by
  intro e
  induction e using Nat.strongRecOn with
  | _ e ih =>
    intro acc he hacc i
    rw [chunks16]
    split
    · rename_i h0
      rw [Array.getD_eq_getD_getElem?]
      by_cases hi : i < acc.size
      · rw [Array.getElem?_eq_getElem hi, Option.getD_some, hacc i hi]
      · rw [Array.getElem?_eq_none (by lia), Option.getD_none]
        have : E >>> (16 * i) = 0 := by
          rw [show 16 * i = 16 * acc.size + 16 * (i - acc.size) by lia, Nat.shiftRight_add,
            ← he, h0, Nat.zero_shiftRight]
        rw [this]
    · rename_i h
      have hlt : e >>> 16 < e := by
        rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
      refine ih _ hlt _ ?_ ?_ i
      · rw [Array.size_push, he, Nat.mul_succ, Nat.shiftRight_add]
      · intro k hk
        rw [Array.getElem_push]
        split
        · exact hacc k (by assumption)
        · have : k = acc.size := by rw [Array.size_push] at hk; lia
          subst this
          rw [UInt16.toNat_ofNat', he]

/-- The window of `w` bits at bit `p` of the number whose 16-bit pieces are `C`. -/
@[inline] public def digitAt (C : Array Nat) (mask p : Nat) : Nat :=
  ((C.getD (p / 16) 0 + C.getD (p / 16 + 1) 0 * 65536) >>> (p % 16)) % mask

theorem digitAt_spec (C : Array Nat) (e w p : Nat) (hw : w ≤ 16)
    (hC : ∀ i, C.getD i 0 = (e >>> (16 * i)) % 2 ^ 16) :
    digitAt C (2 ^ w) p = (e >>> p) % 2 ^ w := by
  unfold digitAt
  have hp : p = 16 * (p / 16) + p % 16 := (Nat.div_add_mod p 16).symm
  generalize p / 16 = q at hp ⊢
  generalize hr : p % 16 = r at hp ⊢
  have hr16 : r < 16 := by rw [← hr]; exact Nat.mod_lt _ (by decide)
  subst hp
  rw [hC, hC, show 16 * (q + 1) = 16 * q + 16 by lia, Nat.shiftRight_add, Nat.shiftRight_add]
  generalize e >>> (16 * q) = E
  have h32 : E % 2 ^ 16 + E >>> 16 % 2 ^ 16 * 65536 = E % 2 ^ 32 := by
    rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 32 = 2 ^ 16 * 2 ^ 16 by decide,
      Nat.mod_mul, Nat.mul_comm]
  rw [h32, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, ← Nat.mod_mul_right_div_self,
    ← Nat.mod_mul_right_div_self, ← Nat.pow_add,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by lia))]

/--
The windows `j - 1, …, 0` of `w` bits of `e` (16-bit pieces `C`, `mask = 2ʷ`), from `acc`: `w`
squarings, then the product by the entry of the window.
-/
@[specialize]
public def powLoop (sq : α → α) (mm : α → α → α) (one : α) (T : Array α) (w : Nat) (C : Array Nat)
    (mask : Nat) (acc : α) : Nat → α
  | 0 => acc
  | j + 1 =>
    let s := sqrN sq w acc
    powLoop sq mm one T w C mask (mm s (T.getD (digitAt C mask (w * j)) one)) j

theorem powLoop_spec (sq : α → α) (mm : α → α → α) (P : α → Nat → Prop)
    (hsq : ∀ x u, P x u → P (sq x) (u * u)) (hmm : ∀ x y u v, P x u → P y v → P (mm x y) (u * v))
    (one : α) (v w e : Nat) (hw : w ≤ 16) (C : Array Nat)
    (hC : ∀ i, C.getD i 0 = (e >>> (16 * i)) % 2 ^ 16) (T : Array α)
    (hT : ∀ i < 2 ^ w, P (T.getD i one) (v ^ i)) :
    ∀ j (acc : α), P acc (v ^ (e >>> (w * j))) →
      P (powLoop sq mm one T w C (2 ^ w) acc j) (v ^ e) := by
  intro j
  induction j with
  | zero => intro acc h; simpa [powLoop] using h
  | succ j ih =>
    intro acc h
    rw [powLoop]
    apply ih
    rw [digitAt_spec C e w _ hw hC]
    have hd : (e >>> (w * j)) % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
    have := hmm _ _ _ _ (sqrN_spec sq P hsq w acc _ h) (hT _ hd)
    rwa [← Nat.pow_mul, ← Nat.pow_add, ← shr_window] at this

/-- The width of the window for an exponent of `k` bits, as GMP's `mpz_powm`. -/
@[expose] public def windowBits (k : Nat) : Nat :=
  if k ≤ 7 then 1 else if k ≤ 25 then 2 else if k ≤ 81 then 3 else if k ≤ 241 then 4
  else if k ≤ 673 then 5 else if k ≤ 1793 then 6 else 7

/-- `bᵉ` by the window method, with a window of `windowBits` bits. -/
@[specialize]
public def powWith (sq : α → α) (mm : α → α → α) (one b : α) (e : Nat) : α :=
  let w := windowBits (e.log2 + 1)
  let mask := 2 ^ w
  let T := powTable mm one b mask
  powLoop sq mm one T w (chunks16 e #[]) mask one (e.log2 / w + 1)

theorem windowBits_pos (k : Nat) : 0 < windowBits k := by
  unfold windowBits; repeat (first | decide | split)

theorem windowBits_le (k : Nat) : windowBits k ≤ 16 := by
  unfold windowBits; repeat (first | decide | split)

theorem shr_top (e w : Nat) (hw : 0 < w) : e >>> (w * (e.log2 / w + 1)) = 0 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (Nat.lt_mul_div_succ _ hw))

/-- If `one` stands for `1` and `b` for `v`, then `powWith` stands for `vᵉ`. -/
public theorem powWith_spec (sq : α → α) (mm : α → α → α) (P : α → Nat → Prop)
    (hsq : ∀ x u, P x u → P (sq x) (u * u)) (hmm : ∀ x y u v, P x u → P y v → P (mm x y) (u * v))
    (one b : α) (v e : Nat) (hone : P one 1) (hb : P b v) : P (powWith sq mm one b e) (v ^ e) := by
  unfold powWith
  dsimp only
  have hw := windowBits_pos (e.log2 + 1)
  have hw' := windowBits_le (e.log2 + 1)
  generalize windowBits (e.log2 + 1) = w at hw hw'
  obtain ⟨-, hT⟩ := powTable_spec mm P hmm one b v hone hb (2 ^ w)
  have hC := chunks16_spec e e #[] (by simp) (fun i h => absurd h (by simp))
  exact powLoop_spec sq mm P hsq hmm one v w e hw' _ hC _ hT _ one
    (by rw [shr_top e w hw, Nat.pow_zero]; exact hone)

/-! ## Reductions by division -/

variable (o : NatOps α)

/-- `b ^ e mod m` for `m ≠ 0`: the window method, with the reductions of `divRem`. -/
@[specialize o]
public def powModO (b : α) (e : Nat) (m : α) : α :=
  let red := fun a => (o.divRem a m).2
  powWith (fun x => red (o.sqr x)) (fun x y => red (o.mul x y)) (red o.one) (red b) e

public theorem val_powModO (b : α) (e : Nat) (m : α) (hm : 0 < o.val m) :
    o.val (o.powModO b e m) = o.val b ^ e % o.val m := by
  have hred : ∀ a, o.val (o.divRem a m).2 = o.val a % o.val m :=
    fun a => (o.val_divRem a m (by lia)).2
  exact powWith_spec _ _ (fun x v => o.val x = v % o.val m)
    (fun x u h => by rw [hred, o.val_sqr, h, ← Nat.mul_mod])
    (fun x y u v hx hy => by rw [hred, o.val_mul, hx, hy, ← Nat.mul_mod])
    _ _ _ e (by rw [hred, o.val_one]) (by rw [hred])

/-! ## Montgomery's reduction -/

/--
A Montgomery reduction modulo `m` with `R = Bⁿ`: for `t < m R`, `redc t = (t + q m) / R` for some
`q`, exactly, and less than `2 m`.
-/
public structure Redc (o : NatOps α) (m : α) where
  /-- The reduction. -/
  redc : α → α
  /-- The limbs of `R`. -/
  n : Nat
  lt : o.val m < o.B ^ n
  spec : ∀ t, o.val t < o.val m * o.B ^ n →
    (∃ q, o.val (redc t) * o.B ^ n = o.val t + q * o.val m) ∧ o.val (redc t) < 2 * o.val m

/-- `r - m` when `m ≤ r`, otherwise `r`. -/
@[inline] public def montFix (m r : α) : α := if o.le m r then o.sub r m else r

theorem montFix_spec (m r : α) (h : o.val r < 2 * o.val m) :
    o.val (o.montFix m r) < o.val m ∧ o.val (o.montFix m r) % o.val m = o.val r % o.val m := by
  unfold montFix
  split
  · rename_i hle
    rw [o.le_iff] at hle
    rw [o.val_sub _ _ hle]
    refine ⟨by lia, ?_⟩
    conv => rhs; rw [show o.val r = o.val r - o.val m + o.val m by lia]
    rw [Nat.add_mod_right]
  · rename_i hle
    have : ¬ o.val m ≤ o.val r := fun h => hle ((o.le_iff _ _).2 h)
    exact ⟨by lia, rfl⟩

/-- `a ≡ c (mod M)` from `a R ≡ c R`, for an inverse `R'` of `R`. -/
theorem mod_cancel {a c R R' M : Nat} (hR : R * R' % M = 1 % M) (h : a * R % M = c * R % M) :
    a % M = c % M := by
  have e : ∀ x, x % M = x * R * R' % M := fun x => by
    rw [Nat.mul_assoc, Nat.mul_mod, hR, ← Nat.mul_mod, Nat.mul_one]
  rw [e a, e c, Nat.mul_mod, h, ← Nat.mul_mod]

/--
Montgomery's multiplication modulo `m` with `R = Bⁿ`: `mul x y` and `sqr x` are below `m` and
congruent to `x y / R` and `x² / R` modulo `m`, for `x, y < m`; `toM x` is `x R mod m`.
`Redc.toMont` builds one from a reduction; the word path (`MPN.WordArray.montA`) has its own.
-/
public structure MontMul (o : NatOps α) (m : α) where
  /-- The limbs of `R`. -/
  n : Nat
  /-- `x y / R` modulo `m`. -/
  mul : α → α → α
  /-- `x² / R` modulo `m`. -/
  sqr : α → α
  /-- `x R mod m`. -/
  toM : α → α
  mul_spec : ∀ x y, o.val x < o.val m → o.val y < o.val m →
    o.val (mul x y) < o.val m ∧
      o.val (mul x y) * o.B ^ n % o.val m = o.val x * o.val y % o.val m
  sqr_spec : ∀ x, o.val x < o.val m →
    o.val (sqr x) < o.val m ∧ o.val (sqr x) * o.B ^ n % o.val m = o.val x * o.val x % o.val m
  toM_spec : ∀ x, 0 < o.val m → o.val (toM x) < o.val m ∧ o.val (toM x) % o.val m = o.val x * o.B ^ n % o.val m
  /--
  `powWith sqr mul`: an instance can give its products here as known functions, so that the
  compiler specializes the loop of the powers on them (no closure calls).
  -/
  pow : α → α → Nat → α := fun one b e => powWith sqr mul one b e
  pow_eq : ∀ one b e, pow one b e = powWith sqr mul one b e := by intros; rfl

/-- One reduction and `montFix`: below `m`, and `r R ≡ t`. -/
theorem fix_redc {m : α} (rd : Redc o m) (t : α) (ht : o.val t < o.val m * o.B ^ rd.n) :
    o.val (o.montFix m (rd.redc t)) < o.val m ∧
      o.val (o.montFix m (rd.redc t)) * o.B ^ rd.n % o.val m = o.val t % o.val m := by
  obtain ⟨⟨q, hq⟩, h2⟩ := rd.spec t ht
  obtain ⟨f₁, f₂⟩ := o.montFix_spec m (rd.redc t) h2
  refine ⟨f₁, ?_⟩
  rw [Nat.mul_mod, f₂, ← Nat.mul_mod, hq, Nat.add_mul_mod_self_right]

theorem prod_lt {m : α} (rd : Redc o m) (a b : Nat) (ha : a < o.val m) (hb : b < o.val m) :
    a * b < o.val m * o.B ^ rd.n :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hb) (by lia))
    (Nat.mul_le_mul_left _ (Nat.le_of_lt rd.lt))

/-- Montgomery's multiplication by a reduction: the product, reduced, then `montFix`. -/
@[inline, expose] public def Redc.toMont {m : α} (rd : Redc o m) : MontMul o m where
  n := rd.n
  mul x y := o.montFix m (rd.redc (o.mul x y))
  sqr x := o.montFix m (rd.redc (o.sqr x))
  toM x := (o.divRem (o.shl rd.n x) m).2
  mul_spec x y hx hy := by
    have := o.fix_redc rd (o.mul x y) (by rw [o.val_mul]; exact o.prod_lt rd _ _ hx hy)
    rwa [o.val_mul] at this
  sqr_spec x hx := by
    have := o.fix_redc rd (o.sqr x) (by rw [o.val_sqr]; exact o.prod_lt rd _ _ hx hx)
    rwa [o.val_sqr] at this
  toM_spec x hm := by
    have := (o.val_divRem (o.shl rd.n x) m (by lia)).2
    rw [o.val_shl] at this
    rw [this]
    exact ⟨Nat.mod_lt _ hm, Nat.mod_mod _ _⟩

/--
`b ^ e mod m` by the window method in Montgomery's form: residues `x R mod m`, multiplied by
`mm.mul`, and a last multiplication by `1` back.
-/
@[specialize o]
public def powMont (b : α) (e : Nat) (m : α) (mm : MontMul o m) : α :=
  mm.mul (mm.pow (mm.toM o.one) (mm.toM b) e) o.one

public theorem val_powMont (b : α) (e : Nat) (m : α) (mm : MontMul o m) (hm : 1 < o.val m) :
    o.val (o.powMont b e m mm) = o.val b ^ e % o.val m := by
  generalize hM : o.val m = M at hm
  generalize hR : o.B ^ mm.n = R
  have hmul : ∀ x y, o.val x < M → o.val y < M →
      o.val (mm.mul x y) < M ∧ o.val (mm.mul x y) * R % M = o.val x * o.val y % M := by
    intro x y hx hy; have := mm.mul_spec x y (hM ▸ hx) (hM ▸ hy); rwa [hM, hR] at this
  have h1 : o.val o.one < M := by rw [o.val_one]; exact hm
  -- An inverse of `R` modulo `M`.
  have hinv : R * o.val (mm.mul o.one o.one) % M = 1 % M := by
    rw [Nat.mul_comm, (hmul _ _ h1 h1).2, o.val_one]
  let P : α → Nat → Prop := fun x v => o.val x < M ∧ o.val x % M = v * R % M
  have hP : ∀ x y u v, P x u → P y v → P (mm.mul x y) (u * v) := by
    intro x y u v hx hy
    obtain ⟨f₁, f₂⟩ := hmul x y hx.1 hy.1
    refine ⟨f₁, mod_cancel hinv ?_⟩
    rw [f₂, Nat.mul_mod, hx.2, hy.2, ← Nat.mul_mod]
    congr 1
    grind
  have hS : ∀ x u, P x u → P (mm.sqr x) (u * u) := by
    intro x u hx
    have := mm.sqr_spec x (hM ▸ hx.1)
    rw [hM, hR] at this
    refine ⟨this.1, mod_cancel hinv ?_⟩
    rw [this.2, Nat.mul_mod, hx.2, ← Nat.mul_mod]
    congr 1
    grind
  have hT : ∀ x, P (mm.toM x) (o.val x % M) := by
    intro x
    have := mm.toM_spec x (by lia)
    rw [hM, hR] at this
    exact ⟨this.1, by rw [this.2, Nat.mod_mul_mod]⟩
  have hacc := powWith_spec mm.sqr mm.mul P hS hP _ _ (o.val b % M) e
    (by have := hT o.one; rwa [o.val_one, Nat.mod_eq_of_lt hm] at this) (hT b)
  unfold powMont
  rw [mm.pow_eq]
  generalize powWith _ _ _ _ e = acc at hacc
  obtain ⟨f₁, f₂⟩ := hmul acc o.one hacc.1 h1
  rw [o.val_one, Nat.mul_one] at f₂
  rw [← Nat.mod_eq_of_lt f₁, Nat.pow_mod]
  exact mod_cancel hinv (by rw [f₂, hacc.2])

/-! ## On words -/

/-- `acc bᵉ mod m` by binary powering, on `Nat`. -/
@[expose] public def natPowModGo (m : Nat) (b e acc : Nat) : Nat :=
  if e = 0 then acc
  else natPowModGo m (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)
termination_by e

public theorem natPowModGo_spec (m : Nat) (e : Nat) :
    ∀ b acc, acc < m → natPowModGo m b e acc = acc * b ^ e % m := by
  induction e using Nat.strongRecOn with
  | _ e ih =>
  intro b acc hacc
  rw [natPowModGo]
  split
  · rename_i he
    rw [he, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hacc]
  · rename_i he
    have hm : 0 < m := by lia
    rw [ih (e / 2) (by lia) _ _ (by split <;> first | exact Nat.mod_lt _ hm | exact hacc),
      Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
    have he2 : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
    split
    · rename_i h
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      congr 1
      rw [he2, h, Nat.pow_succ, Nat.pow_mul, Nat.pow_two]
      grind
    · have h0 : e % 2 = 0 := by lia
      conv => rhs; rw [he2, h0, Nat.add_zero, Nat.pow_mul, Nat.pow_two]

/-- `bᵉ mod m` on `Nat`, by binary powering: for words. -/
@[expose] public def natPowMod (b e m : Nat) : Nat := natPowModGo m (b % m) e (1 % m)

public theorem natPowMod_spec (b e m : Nat) (hm : 0 < m) : natPowMod b e m = b ^ e % m := by
  rw [natPowMod, natPowModGo_spec _ _ _ _ (Nat.mod_lt _ hm), Nat.mul_mod, Nat.mod_mod,
    ← Nat.pow_mod, ← Nat.mul_mod, Nat.one_mul]

end NatOps

end MPN
