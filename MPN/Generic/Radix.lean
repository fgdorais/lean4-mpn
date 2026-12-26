/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Generic.Ops

/-!
# Decimal strings by divide and conquer, at any base

`NatOps.toDec` writes the decimal digits of a number in `O(M(n) log n)` operations with a
subquadratic division, after GMP's `mpn_get_str`: with the powers `p_j = 10^(2ʲ)`, it divides by
the largest `p_j ≤ x`, writes the quotient, and then the remainder with exactly `2ʲ` digits,
splitting it by `p_{j-1}` in the same way (`padDec`). Numbers of at most `T` limbs go to the
instance's own conversion, which only has to be correct (`base`), and are padded with zeros.
The specification is `Nat.toDigits 10`, the digits of `Nat.repr`.

The power `10^(2ʲ)` ends with `2ʲ` zero bits, nearly a third of its limbs at base `2ʷ`, so each
power is kept as `p' Bᶻ` with those `z` zero limbs off (`IsPowsZ`, `powsZ`): the squares that
compute the powers are smaller, and so is each division, of `x / Bᶻ` by `p'` (`divPowZ`). The
size of `x` tells how many powers it needs (`numPows`), so that no power is computed past the
last one that divides.
-/

namespace MPN

/-! ## Digits -/

/-- The `k` low decimal digits of `d`, with leading zeros. -/
@[expose] public def padDigits : Nat → Nat → List Char
  | 0, _ => []
  | k + 1, d => padDigits k (d / 10) ++ [Nat.digitChar (d % 10)]

/-- The digits of `10ᵏ n + d` are those of `n` followed by the `k` digits of `d`. -/
public theorem toDigits_pow_mul_add (k : Nat) {n d : Nat} (hn : 0 < n) (hd : d < 10 ^ k) :
    Nat.toDigits 10 (10 ^ k * n + d) = Nat.toDigits 10 n ++ padDigits k d := by
  induction k generalizing d with
  | zero =>
    rw [Nat.pow_zero] at hd
    rw [show d = 0 by lia, padDigits, Nat.pow_zero, Nat.one_mul, Nat.add_zero, List.append_nil]
  | succ k ih =>
    have hpos : 0 < 10 ^ k * n := Nat.mul_pos (Nat.pow_pos (by decide)) hn
    have e : 10 ^ (k + 1) * n + d = 10 * (10 ^ k * n + d / 10) + d % 10 := by
      rw [Nat.pow_succ, Nat.mul_comm (10 ^ k) 10, Nat.mul_assoc]; lia
    rw [e, ← Nat.toDigits_append_toDigits (by decide) (by lia) (Nat.mod_lt _ (by decide)),
      Nat.toDigits_of_lt_base (Nat.mod_lt _ (by decide)),
      ih (by rw [Nat.pow_succ] at hd; lia), padDigits, List.append_assoc]

/-- The `m₁ + m₂` digits of `q 10^m₂ + r` are the `m₁` digits of `q`, then the `m₂` of `r`. -/
public theorem padDigits_add (m₁ m₂ q r : Nat) (hr : r < 10 ^ m₂) :
    padDigits (m₁ + m₂) (q * 10 ^ m₂ + r) = padDigits m₁ q ++ padDigits m₂ r := by
  induction m₂ generalizing r q with
  | zero =>
    rw [Nat.pow_zero] at hr
    rw [show r = 0 by lia, Nat.add_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero, padDigits,
      List.append_nil]
  | succ m ih =>
    have e₁ : (q * 10 ^ (m + 1) + r) / 10 = q * 10 ^ m + r / 10 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]; lia
    have e₂ : (q * 10 ^ (m + 1) + r) % 10 = r % 10 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_right]
    rw [← Nat.add_assoc, padDigits, e₁, e₂, ih _ _ (by rw [Nat.pow_succ] at hr; lia), padDigits,
      List.append_assoc]

private theorem padDigits_zero (m : Nat) : padDigits m 0 = List.replicate m '0' := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h0 : Nat.digitChar 0 = '0' := by
      have h := Nat.toDigits_of_lt_base (b := 10) (n := 0) (by decide)
      rw [Nat.toDigits_zero] at h
      exact (List.singleton_inj.1 h).symm
    rw [padDigits, Nat.zero_div, ih, Nat.zero_mod, List.replicate_succ', h0]

/-- With enough room, the padded digits are the digits after the zeros. -/
public theorem padDigits_eq (m d : Nat) (hm : 1 ≤ m) (hd : d < 10 ^ m) :
    padDigits m d = List.replicate (m - (Nat.toDigits 10 d).length) '0' ++ Nat.toDigits 10 d := by
  induction m generalizing d with
  | zero => lia
  | succ m ih =>
    rw [padDigits]
    by_cases h10 : d < 10
    · rw [Nat.div_eq_of_lt h10, padDigits_zero, Nat.mod_eq_of_lt h10,
        Nat.toDigits_of_lt_base h10]
      simp
    · have hq : 0 < d / 10 := Nat.div_pos (by lia) (by decide)
      have hm' : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · rw [h] at hd; lia
        · exact h
      have hd' : d / 10 < 10 ^ m := by rw [Nat.pow_succ] at hd; lia
      have e : Nat.toDigits 10 d = Nat.toDigits 10 (d / 10) ++ [Nat.digitChar (d % 10)] := by
        conv => lhs; rw [← Nat.div_add_mod d 10]
        rw [← Nat.toDigits_append_toDigits (by decide) hq (Nat.mod_lt _ (by decide)),
          Nat.toDigits_of_lt_base (Nat.mod_lt _ (by decide))]
      rw [ih _ hm' hd', e, List.length_append, List.length_singleton, List.append_assoc]
      congr 2
      lia

/-- `n` zeros pushed onto `s`. -/
def pushZeros (s : String) : Nat → String
  | 0 => s
  | n + 1 => (pushZeros s n).push '0'

theorem toList_pushZeros (s : String) (n : Nat) :
    (pushZeros s n).toList = s.toList ++ List.replicate n '0' := by
  induction n with
  | zero => simp [pushZeros]
  | succ n ih => rw [pushZeros, String.toList_push, ih, List.replicate_succ', List.append_assoc]

/-- `s` padded with zeros in front to `m` characters. -/
public def padZerosStr (m : Nat) (s : String) : String := pushZeros "" (m - s.length) ++ s

public theorem toList_padZerosStr (m : Nat) (s : String) :
    (padZerosStr m s).toList = List.replicate (m - s.toList.length) '0' ++ s.toList := by
  rw [padZerosStr, String.toList_append, toList_pushZeros, String.length_toList]
  simp

namespace NatOps

variable {α : Type} (o : NatOps α)

/-! ## Powers of ten -/

/-- `n`, as a sum of ones. -/
def ofSmall : Nat → α
  | 0 => o.sub o.one o.one
  | n + 1 => o.add (ofSmall n) o.one

theorem val_ofSmall (n : Nat) : o.val (o.ofSmall n) = n := by
  induction n with
  | zero => rw [ofSmall, o.val_sub _ _ (Nat.le_refl _), Nat.sub_self]
  | succ n ih => rw [ofSmall, o.val_add, ih, o.val_one]

/--
`ps` are the powers `10^(2ʲ)` for `j` from `ps.length - 1` down to `0`, each as a number `p'`
and a count `z` of limbs with `p' Bᶻ = 10^(2ʲ)`.
-/
@[expose] public def IsPowsZ : List (α × Nat) → Prop
  | [] => True
  | (p, z) :: ps => o.val p * o.B ^ z = 10 ^ 2 ^ ps.length ∧ IsPowsZ ps

/-- `s` without its low `e` limbs when they are zero, with the count of limbs taken off. -/
public def stripLo (e : Nat) (s : α) : α × Nat :=
  if e = 0 then (s, 0)
  else if o.le (o.lo e s) (o.ofSmall 0) then (o.hi e s, e) else (s, 0)

theorem val_stripLo (e : Nat) (s : α) :
    o.val (o.stripLo e s).1 * o.B ^ (o.stripLo e s).2 = o.val s := by
  unfold stripLo
  split
  · simp
  split
  · rename_i _ h
    rw [o.le_iff, val_ofSmall, Nat.le_zero, o.val_lo] at h
    dsimp only
    rw [o.val_hi, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)]
  · simp

/--
The powers `10^(2ʲ)` for `j` from `k - 1` down to `0`, by squares, each without as many zero low
limbs as it has: `10^(2ʲ)` ends with `2ʲ` zero bits, so with `2ʲ / log₂ B` zero limbs at base
`B = 2ʷ`, which a check confirms.
-/
public def powsZ : Nat → List (α × Nat)
  | 0 => []
  | k + 1 =>
    match powsZ k with
    | [] => [(o.ofSmall 10, 0)]
    | (p, z) :: ps =>
      let s := o.stripLo (2 ^ k / Nat.log2 o.B - 2 * z) (o.sqr p)
      (s.1, 2 * z + s.2) :: (p, z) :: ps

public theorem isPowsZ_powsZ (k : Nat) : o.IsPowsZ (o.powsZ k) ∧ (o.powsZ k).length = k := by
  induction k with
  | zero => exact ⟨trivial, rfl⟩
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := ih
    simp only [powsZ]
    split
    · rename_i he
      rw [he] at h₂
      subst h₂
      exact ⟨⟨by rw [val_ofSmall]; rfl, trivial⟩, rfl⟩
    · rename_i p z ps he
      rw [he] at h₁ h₂
      refine ⟨⟨?_, h₁⟩, by simp [h₂]⟩
      rw [Nat.pow_add, Nat.mul_comm (o.B ^ (2 * z)), ← Nat.mul_assoc, o.val_stripLo, o.val_sqr,
        Nat.pow_mul', ← Nat.pow_two, ← Nat.mul_pow, h₁.1, ← Nat.pow_mul,
        List.length_cons, Nat.pow_succ]

/--
Whether `x < 10^(2N)` follows from the size of `x`: `B^s ≤ 2^(s w) ≤ 10^(2N)` when
`28 s w ≤ 186 N`, with `w` bits for a limb, since `2⁹³ ≤ 10²⁸`.
-/
@[expose] public def sizeBelow (x : α) (N : Nat) : Bool :=
  28 * (o.size x * (Nat.log2 (o.B - 1) + 1)) ≤ 186 * N

public theorem lt_of_sizeBelow (x : α) (N : Nat) (h : o.sizeBelow x N = true) :
    o.val x < 10 ^ (2 * N) := by
  unfold sizeBelow at h
  have h' : 28 * (o.size x * (Nat.log2 (o.B - 1) + 1)) ≤ 186 * N := by simpa using h
  generalize hw : Nat.log2 (o.B - 1) + 1 = w at h'
  have hB : o.B ≤ 2 ^ w := by
    have := Nat.lt_log2_self (n := o.B - 1)
    rw [hw] at this; lia
  have h2 : 2 ^ (o.size x * w) ≤ 10 ^ (2 * N) := by
    apply (Nat.pow_le_pow_iff_left (show 28 ≠ 0 by decide)).1
    calc (2 ^ (o.size x * w)) ^ 28 = 2 ^ (28 * (o.size x * w)) := by
          rw [← Nat.pow_mul, Nat.mul_comm]
      _ ≤ 2 ^ (93 * (2 * N)) := Nat.pow_le_pow_right (by decide) (by lia)
      _ = (2 ^ 93) ^ (2 * N) := by rw [Nat.pow_mul]
      _ ≤ (10 ^ 28) ^ (2 * N) := Nat.pow_le_pow_left (by decide) _
      _ = (10 ^ (2 * N)) ^ 28 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
  calc o.val x < o.B ^ o.size x := o.val_lt x
    _ ≤ (2 ^ w) ^ o.size x := Nat.pow_le_pow_left hB _
    _ = 2 ^ (o.size x * w) := by rw [← Nat.pow_mul, Nat.mul_comm]
    _ ≤ 10 ^ (2 * N) := h2

/-- The least `k ≥ j`, up to `j + fuel`, with `s ≤ 186 · 2ᵏ⁻¹`, `s` the left side of `sizeBelow`. -/
def numPowsAux (s j : Nat) : Nat → Nat
  | 0 => j
  | fuel + 1 => if s ≤ 186 * 2 ^ (j - 1) then j else numPowsAux s (j + 1) fuel

/--
The number `k` of powers `10^(2ʲ)`, `j < k`, that write `x`: the least with `x < 10^(2ᵏ)` that the
size of `x` shows (`sizeBelow`).
-/
public def numPows (x : α) : Nat :=
  numPowsAux (28 * (o.size x * (Nat.log2 (o.B - 1) + 1))) 1 64

/-! ## The conversion -/

/-- `(x / (p Bᶻ), x % (p Bᶻ))`: `x / Bᶻ` by `p`, and the remainder above the low `z` limbs of `x`. -/
public def divPowZ (p : α) (z : Nat) (x : α) : α × α :=
  if z = 0 then o.divRem x p
  else
    let qr := o.divRem (o.hi z x) p
    (qr.1, o.join z qr.2 x)

public theorem val_divPowZ (p : α) (z : Nat) (x : α) (hp : 0 < o.val p) :
    o.val (o.divPowZ p z x).1 = o.val x / (o.val p * o.B ^ z) ∧
      o.val (o.divPowZ p z x).2 = o.val x % (o.val p * o.B ^ z) := by
  unfold divPowZ
  split
  · rename_i hz
    rw [hz, Nat.pow_zero, Nat.mul_one]
    exact o.val_divRem x p (by lia)
  · dsimp only
    obtain ⟨hq, hr⟩ := o.val_divRem (o.hi z x) p (by lia)
    rw [o.val_hi] at hq hr
    refine ⟨?_, ?_⟩
    · rw [hq, Nat.div_div_eq_div_mul, Nat.mul_comm (o.B ^ z)]
    · rw [o.val_join, hr, Nat.mul_comm (o.val p), Nat.mod_mul, Nat.add_comm, Nat.mul_comm]

/-- Whether `p Bᶻ ≤ x`, from `p ≤ x / Bᶻ`. -/
public def lePowZ (p : α) (z : Nat) (x : α) : Bool :=
  if z = 0 then o.le p x else o.le p (o.hi z x)

public theorem lePowZ_iff (p : α) (z : Nat) (x : α) :
    o.lePowZ p z x = true ↔ o.val p * o.B ^ z ≤ o.val x := by
  unfold lePowZ
  split
  · rename_i hz; rw [hz, Nat.pow_zero, Nat.mul_one, o.le_iff]
  · rw [o.le_iff, o.val_hi, Nat.le_div_iff_mul_le (Nat.pow_pos (by have := o.one_lt_B; lia))]

variable (base : α → String) (T : Nat)

/--
The `2ᵏ` decimal digits of `x < 10^(2ᵏ)`, with leading zeros, for the powers `ps` below
`10^(2ᵏ)`: the digits of the quotient and of the remainder by the top power, recursively, and
`base` below `T` limbs.
-/
public def padDec : List (α × Nat) → α → String
  | [], x => padZerosStr 1 (base x)
  | (p, z) :: ps, x =>
    if o.size x ≤ T then padZerosStr (2 ^ (ps.length + 1)) (base x)
    else
      let qr := o.divPowZ p z x
      padDec ps qr.1 ++ padDec ps qr.2

/--
The decimal digits of `x`, for the powers `ps` with `x` below the square of the top one: the
first power `p ≤ x` gives the digits of `x / p`, then the `2ʲ` digits of `x % p`; `base` below
`T` limbs.
-/
public def topDec : List (α × Nat) → α → String
  | [], x => base x
  | (p, z) :: ps, x =>
    if o.size x ≤ T then base x
    else if o.lePowZ p z x then
      let qr := o.divPowZ p z x
      topDec ps qr.1 ++ padDec o base T ps qr.2
    else topDec ps x

/--
The decimal digits of `x`, like `Nat.repr`: by the powers `10^(2ʲ)` up to the first whose square
the size of `x` shows to be above `x`.
-/
public def toDec (x : α) : String :=
  let k := o.numPows x
  if decide (1 ≤ k) && o.sizeBelow x (2 ^ (k - 1)) then o.topDec base T (o.powsZ k) x else base x

variable (hbase : ∀ x, (base x).toList = Nat.toDigits 10 (o.val x))

include hbase in
public theorem padDec_spec : ∀ (ps : List (α × Nat)) (x : α), o.IsPowsZ ps →
    o.val x < 10 ^ 2 ^ ps.length →
    (o.padDec base T ps x).toList = padDigits (2 ^ ps.length) (o.val x) := by
  intro ps
  induction ps with
  | nil =>
    intro x _ hx
    rw [padDec, toList_padZerosStr, hbase, padDigits_eq _ _ (by simp) hx]
    try rfl
  | cons pz ps ih =>
    obtain ⟨p, z⟩ := pz
    intro x hps hx
    rw [List.length_cons] at hx ⊢
    rw [padDec]
    split
    · rw [toList_padZerosStr, hbase, padDigits_eq _ _ (Nat.one_le_two_pow (n := ps.length + 1)) hx]
      try rfl
    · dsimp only
      have hp : o.val p * o.B ^ z = 10 ^ 2 ^ ps.length := hps.1
      have hp0 : 0 < o.val p * o.B ^ z := by rw [hp]; exact Nat.pow_pos (by decide)
      obtain ⟨hq, hr⟩ := o.val_divPowZ p z x (Nat.pos_of_mul_pos_right hp0)
      generalize o.val p * o.B ^ z = P at hp hp0 hq hr
      subst hp
      have hxl : o.val x < 10 ^ 2 ^ ps.length * 10 ^ 2 ^ ps.length := by
        rw [← Nat.pow_add, ← Nat.two_mul, ← Nat.pow_succ']; exact hx
      have e := padDigits_add (2 ^ ps.length) (2 ^ ps.length) (o.val x / 10 ^ 2 ^ ps.length)
        (o.val x % 10 ^ 2 ^ ps.length) (Nat.mod_lt _ hp0)
      rw [Nat.div_add_mod'] at e
      rw [String.toList_append, ih _ hps.2 (by rw [hq]; exact Nat.div_lt_of_lt_mul hxl),
        ih _ hps.2 (by rw [hr]; exact Nat.mod_lt _ hp0), hq, hr, ← e, Nat.pow_succ, Nat.mul_two]

include hbase in
public theorem topDec_spec : ∀ (ps : List (α × Nat)) (x : α), o.IsPowsZ ps →
    o.val x < 10 ^ 2 ^ ps.length →
    (o.topDec base T ps x).toList = Nat.toDigits 10 (o.val x) := by
  intro ps
  induction ps with
  | nil => intro x _ _; rw [topDec, hbase]
  | cons pz ps ih =>
    obtain ⟨p, z⟩ := pz
    intro x hps hx
    rw [List.length_cons, Nat.pow_succ, Nat.mul_two, Nat.pow_add] at hx
    have hp : o.val p * o.B ^ z = 10 ^ 2 ^ ps.length := hps.1
    rw [topDec]
    split
    · rw [hbase]
    split
    · rename_i _ hle
      rw [o.lePowZ_iff, hp] at hle
      dsimp only
      have hp0 : 0 < o.val p * o.B ^ z := by rw [hp]; exact Nat.pow_pos (by decide)
      obtain ⟨hq, hr⟩ := o.val_divPowZ p z x (Nat.pos_of_mul_pos_right hp0)
      rw [hp] at hq hr hp0
      have hqp : o.val x / 10 ^ 2 ^ ps.length < 10 ^ 2 ^ ps.length := Nat.div_lt_of_lt_mul hx
      have hq0 : 0 < o.val x / 10 ^ 2 ^ ps.length := Nat.div_pos hle hp0
      have hrp : o.val x % 10 ^ 2 ^ ps.length < 10 ^ 2 ^ ps.length := Nat.mod_lt _ hp0
      have e := toDigits_pow_mul_add (2 ^ ps.length) hq0 hrp
      rw [Nat.mul_comm, Nat.div_add_mod'] at e
      rw [String.toList_append, ih _ hps.2 (by rw [hq]; exact hqp),
        o.padDec_spec base T hbase ps _ hps.2 (by rw [hr]; exact hrp), hq, hr, ← e]
    · rename_i _ hlt
      rw [o.lePowZ_iff, hp] at hlt
      exact ih _ hps.2 (by lia)

include hbase in
public theorem toDec_spec (x : α) : (o.toDec base T x).toList = Nat.toDigits 10 (o.val x) := by
  unfold toDec
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hk, h⟩ := h
    obtain ⟨hP, hlen⟩ := o.isPowsZ_powsZ (o.numPows x)
    apply o.topDec_spec base T hbase _ x hP
    have := o.lt_of_sizeBelow x _ h
    rw [hlen]; rwa [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hk] at this
  · rw [hbase]

/-! ## Reading digits

`fromDec` reads digits after GMP's `mpn_set_str`: the high digits times a power `10^(2ʲ)` plus
the low `2ʲ` digits, recursively, with the powers of `powsZ`: the products by `p'` are smaller
than by `10^(2ʲ)`.
-/

/-- The `len` characters of `l` from `start`. -/
@[expose] public def chars (l : List Char) (start len : Nat) : List Char :=
  (l.drop start).take len

variable (rbase : Nat → Nat → α) (D : Nat) (l : List Char)

/--
The value of the `len ≤ 2ᵏ` digits from `start`, for the powers `ps` below `10^(2ᵏ)`: the high
digits times the top power plus the low `2ᵏ⁻¹` digits, recursively, and `rbase` for `D` digits or
fewer. The product by `p' Bᶻ` is the product by `p'`, shifted by `z` limbs.
-/
public def decVal : List (α × Nat) → Nat → Nat → α
  | [], start, len => rbase start len
  | (p, z) :: ps, start, len =>
    if len ≤ D then rbase start len
    else if len ≤ 2 ^ ps.length then decVal ps start len
    else
      let m := o.mul (decVal ps start (len - 2 ^ ps.length)) p
      o.add (if z = 0 then m else o.shl z m)
        (decVal ps (start + (len - 2 ^ ps.length)) (2 ^ ps.length))

/-- The value of `n` decimal digits, `rbase` reading `len` of them from `start`. -/
public def fromDec (n : Nat) : α :=
  o.decVal rbase D (o.powsZ (Nat.log2 n + 1)) 0 n

variable (hrbase : ∀ start len, start + len ≤ l.length →
  o.val (rbase start len) = Nat.ofDigitChars 10 (chars l start len) 0)

private theorem chars_split (start hi lo : Nat) :
    chars l start (hi + lo) = chars l start hi ++ chars l (start + hi) lo := by
  unfold chars
  rw [List.take_add, List.drop_drop]

private theorem length_chars (start len : Nat) (h : start + len ≤ l.length) :
    (chars l start len).length = len := by
  unfold chars
  simp; lia

include hrbase in
public theorem decVal_spec : ∀ (ps : List (α × Nat)) (start len : Nat), o.IsPowsZ ps →
    start + len ≤ l.length → len ≤ 2 ^ ps.length →
    o.val (o.decVal rbase D ps start len) = Nat.ofDigitChars 10 (chars l start len) 0 := by
  intro ps
  induction ps with
  | nil => intro start len _ h _; rw [decVal, hrbase _ _ h]
  | cons pz ps ih =>
    obtain ⟨p, z⟩ := pz
    intro start len hps h hlen
    rw [decVal]
    split
    · exact hrbase _ _ h
    split
    · exact ih _ _ hps.2 h (by assumption)
    · rename_i _ hlo
      rw [List.length_cons, Nat.pow_succ, Nat.mul_two] at hlen
      have e := chars_split l start (len - 2 ^ ps.length) (2 ^ ps.length)
      rw [Nat.sub_add_cancel (by lia)] at e
      have hm : ∀ m : α, o.val m = Nat.ofDigitChars 10 (chars l start (len - 2 ^ ps.length)) 0 *
          o.val p → o.val (if z = 0 then m else o.shl z m) =
            Nat.ofDigitChars 10 (chars l start (len - 2 ^ ps.length)) 0 * 10 ^ 2 ^ ps.length := by
        intro m hm
        rw [← hps.1, ← Nat.mul_assoc, ← hm]
        split
        · rename_i hz; rw [hz, Nat.pow_zero, Nat.mul_one]
        · rw [o.val_shl]
      dsimp only
      rw [o.val_add, hm _ (by rw [o.val_mul, ih _ _ hps.2 (by lia) (by lia)]),
        ih _ _ hps.2 (by lia) (Nat.le_refl _), e, Nat.ofDigitChars_append,
        Nat.ofDigitChars_eq_ofDigitChars_zero (l := chars l (start + (len - 2 ^ ps.length)) _)
          (init := Nat.ofDigitChars 10 (chars l start (len - 2 ^ ps.length)) 0),
        length_chars l _ _ (by lia), Nat.mul_comm]

include hrbase in
public theorem fromDec_spec :
    o.val (o.fromDec rbase D l.length) = Nat.ofDigitChars 10 l 0 := by
  have hc : chars l 0 l.length = l := by
    simp [chars, List.take_of_length_le]
  obtain ⟨h₁, h₂⟩ := o.isPowsZ_powsZ (Nat.log2 l.length + 1)
  rw [fromDec, o.decVal_spec rbase D l hrbase _ _ _ h₁ (by lia)
    (by rw [h₂]; exact Nat.le_of_lt (Nat.lt_log2_self)), hc]

end NatOps

end MPN
