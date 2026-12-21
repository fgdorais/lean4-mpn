/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.LimbArray
public import MPN.Generic.Radix
public import MPN.IsNat
import Std.Data.String.ToNat
import all Init.Data.Repr

/-!
# Decimal strings by chunks

Like GMP's `mpn_get_str` and `mpn_set_str` below their thresholds, both directions work in chunks
of `k` decimal digits, the largest power of ten below the base of the limbs (`DecOps`):

* `toDecimal a` divides by `10ᵏ` until nothing is left, which gives the chunks from the least
  significant one up, then writes the top chunk as it is and each other one with exactly `k`
  digits. It equals `Nat.repr` of the value.
* `step`, folded over the characters, reads `k` digits at a time into a chunk and then multiplies
  the limbs so far by `10ᵏ` and adds the chunk; `finish` does the same with `10ʲ` for a last chunk
  of `j` digits. It skips `_` and equals `Nat.ofDigitChars` of the digits, the value that
  `String.toNat?` gives.

Both take quadratic time; on long numbers `toDecimalWith` and `ofDecimalWith` switch to divide and
conquer (`NatOps.toDec`, `NatOps.fromDec`), with the chunks as base cases. The state of reading is
a structure of the instance's, whose fields are unboxed: a structure over the limbs would box the
chunk at every character.
-/

namespace MPN

namespace DecChunks

variable {A L : Type} [LA : LimbArray A L]

/-- The value of an array. -/
@[expose] public def vA (a : A) : Nat := LimbArray.valAt a 0 (LA.size a)

end DecChunks

open DecChunks in
/--
The parts of decimal strings by chunks that depend on the limbs: `k` digits to a chunk, with
`10ᵏ` a limb (`base`); a zero test, one division by `10ᵏ` and one `a m + v`, on arrays; the
chunk being read, as a limb; and the state of reading, a structure of the instance's.
-/
public class DecOps (A : Type) (L : outParam Type) [LA : LimbArray A L] where
  /-- The digits of a chunk. -/
  k : Nat
  one_le_k : 1 ≤ k
  k_lt : k < 256
  /-- `k`, as a word for counting digits. -/
  kU : UInt32
  toNat_kU : kU.toNat = k
  /-- `10ᵏ`. -/
  base : L
  val_base : LA.val base = 10 ^ k
  /-- `10ʲ`, for `j ≤ k`. -/
  pow10 : Nat → L
  val_pow10 : ∀ j, j ≤ k → LA.val (pow10 j) = 10 ^ j
  /-- `0`, as an array. -/
  empty : A
  vA_empty : vA empty = 0
  /-- Whether an array is zero. -/
  isZero : A → Bool
  isZero_iff : ∀ a, isZero a = true ↔ vA a = 0
  /-- The quotient and the remainder of `a` by `10ᵏ`. -/
  divRem : A → A × L
  divRem_spec : ∀ a, vA (divRem a).1 = vA a / 10 ^ k ∧ LA.val (divRem a).2 = vA a % 10 ^ k
  /-- `a m + v`, for `v < m`. -/
  mulAdd : A → L → L → A
  vA_mulAdd : ∀ a m v, LA.val v < LA.val m → vA (mulAdd a m v) = vA a * LA.val m + LA.val v
  /-- `n` zero limbs, the room that `mulAddIn` fills. -/
  alloc : Nat → A
  size_alloc : ∀ n, LA.size (alloc n) = n
  val_get_alloc : ∀ n i, LA.val (LA.get (alloc n) i) = 0
  /--
  `a m + v` for limbs `a` that are zero from `u` on, and the limb from which the result is zero,
  in place when there is room.
  -/
  mulAddIn : A → Nat → L → L → A × Nat
  mulAddIn_spec : ∀ a u m v, u ≤ LA.size a → (∀ i, u ≤ i → LA.val (LA.get a i) = 0) →
    (mulAddIn a u m v).2 ≤ LA.size (mulAddIn a u m v).1 ∧
      (∀ i, (mulAddIn a u m v).2 ≤ i → LA.val (LA.get (mulAddIn a u m v).1 i) = 0) ∧
      vA (mulAddIn a u m v).1 = vA a * LA.val m + LA.val v
  /-- `2 k`, as a word for counting digits. -/
  kU2 : UInt32
  toNat_kU2 : kU2.toNat = 2 * k
  /--
  `(a 10ᵏ + hi) 10ᵏ + lo` for limbs `a` that are zero from `u` on, and the limb from which the
  result is zero, in place when there is room: two chunks at once.
  -/
  mulAddIn2 : A → Nat → L → L → A × Nat
  mulAddIn2_spec : ∀ a u hi lo, u ≤ LA.size a → (∀ i, u ≤ i → LA.val (LA.get a i) = 0) →
    LA.val hi < 10 ^ k → LA.val lo < 10 ^ k →
    (mulAddIn2 a u hi lo).2 ≤ LA.size (mulAddIn2 a u hi lo).1 ∧
      (∀ i, (mulAddIn2 a u hi lo).2 ≤ i → LA.val (LA.get (mulAddIn2 a u hi lo).1 i) = 0) ∧
      vA (mulAddIn2 a u hi lo).1 = (vA a * 10 ^ k + LA.val hi) * 10 ^ k + LA.val lo
  /-- The limbs without their zero top limbs. -/
  trim : A → A
  vA_trim : ∀ a, vA (trim a) = vA a
  /-- A chunk as a word, for writing its digits. -/
  chunkWord : L → UInt64
  toNat_chunkWord : ∀ x, (chunkWord x).toNat = LA.val x
  /-- The chunk `0`. -/
  chunk0 : L
  val_chunk0 : LA.val chunk0 = 0
  /-- `10 c + d`, for `c < 10ᵏ⁻¹` and a digit `d`. -/
  push : L → UInt32 → L
  val_push : ∀ c d, LA.val c < 10 ^ (k - 1) → d.toNat ≤ 9 →
    LA.val (push c d) = LA.val c * 10 + d.toNat
  /-- The state of reading: the limbs of the chunks so far, the current chunk and its digits. -/
  St : Type
  mkSt : A → L → UInt32 → St
  acc : St → A
  chunk : St → L
  count : St → UInt32
  acc_mkSt : ∀ a c n, acc (mkSt a c n) = a
  chunk_mkSt : ∀ a c n, chunk (mkSt a c n) = c
  count_mkSt : ∀ a c n, count (mkSt a c n) = n

namespace DecChunks

variable {A L : Type} [LA : LimbArray A L] [O : DecOps A L]

/-! ## Digits -/

/-- Pushes the `k` low decimal digits of `d`, with leading zeros, onto `s`. -/
@[expose] public def pushDigits (s : String) : Nat → Nat → String
  | 0, _ => s
  | k + 1, d => (pushDigits s k (d / 10)).push (Nat.digitChar (d % 10))

public theorem toList_pushDigits (s : String) (k d : Nat) :
    (pushDigits s k d).toList = s.toList ++ padDigits k d := by
  induction k generalizing d with
  | zero => simp [pushDigits, padDigits]
  | succ k ih => rw [pushDigits, String.toList_push, ih, padDigits, List.append_assoc]

/-- The character of a decimal digit `d < 10`, built directly: `'0' + d`. -/
@[inline, expose] public def digitW (d : UInt64) (h : d < 10) : Char :=
  ⟨48 + d.toUInt32, by
    have h' : d.toNat < 10 := UInt64.lt_iff_toNat_lt.1 h
    left
    rw [UInt32.toNat_add, UInt64.toNat_toUInt32]
    simp only [UInt32.reduceToNat]
    rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
    lia⟩

/-- `pushDigits` on a word: its digits by word arithmetic, each the character `48 + d`. -/
@[expose] public def pushDigitsW (s : String) : Nat → UInt64 → String
  | 0, _ => s
  | k + 1, d => (pushDigitsW s k (d / 10)).push (digitW (d % 10) (UInt64.mod_lt _ (by decide)))

private theorem digitChar_eq : ∀ x, x < 10 → Char.ofNat (48 + x) = Nat.digitChar x := by
  intro x hx
  match x, hx with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => simp [Nat.digitChar]

private theorem digitW_eq (d : UInt64) (h : d < 10) : digitW d h = Nat.digitChar d.toNat := by
  have h' : d.toNat < 10 := UInt64.lt_iff_toNat_lt.1 h
  rw [← digitChar_eq _ h', ← Char.ofNat_toNat (digitW d h)]
  congr 1
  show (48 + d.toUInt32).toNat = 48 + d.toNat
  rw [UInt32.toNat_add, UInt64.toNat_toUInt32]
  simp only [UInt32.reduceToNat]
  rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]

public theorem pushDigitsW_eq (s : String) (k : Nat) (d : UInt64) :
    pushDigitsW s k d = pushDigits s k d.toNat := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [pushDigitsW, pushDigits, ih, digitW_eq, UInt64.toNat_div, UInt64.toNat_mod]
    simp only [UInt64.reduceToNat]

/-! ## Limbs to decimal -/

variable (A) in
/-- The value of chunks of `k` digits, most significant first, after `v`. -/
@[expose] public def ofChunks (l : List Nat) (v : Nat) : Nat :=
  l.foldl (fun v d => 10 ^ O.k * v + d) v

private theorem ofChunks_eq (l : List Nat) (v : Nat) :
    ofChunks A l v = 10 ^ (O.k * l.length) * v + ofChunks A l 0 := by
  induction l generalizing v with
  | nil => simp [ofChunks]
  | cons x xs ih =>
    have e (w : Nat) : ofChunks A (x :: xs) w = ofChunks A xs (10 ^ O.k * w + x) := rfl
    rw [e, e, ih, ih (10 ^ O.k * 0 + x), List.length_cons, Nat.mul_succ, Nat.pow_add,
      Nat.mul_zero, Nat.zero_add, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/--
Puts the chunks of `k` digits of `a`, most significant first, in front of `acc`, by dividing by
`10ᵏ` until nothing is left.
-/
@[expose, specialize] public def chunksLoop (a : A) (acc : List Nat) : List Nat :=
  if _hz : O.isZero a = true then acc
  else
    let p := O.divRem a
    chunksLoop p.1 (LA.val p.2 :: acc)
termination_by vA a
decreasing_by
  rw [(O.divRem_spec a).1]
  rw [O.isZero_iff] at _hz
  exact Nat.div_lt_self (by lia) (Nat.one_lt_pow (by have := O.one_le_k; lia) (by decide))

private theorem chunksLoop_spec (a : A) (acc : List Nat) (hacc : ∀ d ∈ acc, d < 10 ^ O.k) :
    (∀ d ∈ chunksLoop a acc, d < 10 ^ O.k) ∧
      ofChunks A (chunksLoop a acc) 0 = 10 ^ (O.k * acc.length) * vA a + ofChunks A acc 0 ∧
      (0 < vA a → ∃ c cs, chunksLoop a acc = c :: cs ∧ 0 < c) := by
  have hb : 0 < 10 ^ O.k := Nat.pow_pos (by decide)
  induction a, acc using chunksLoop.induct (O := O) with
  | case1 a acc hz =>
    rw [chunksLoop, dite_eq_left_of_eq_true (eq_true hz)]
    rw [O.isZero_iff] at hz
    rw [hz]
    exact ⟨hacc, by simp, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | case2 a acc hz p ih =>
    rw [chunksLoop, dite_eq_right hz]
    have ⟨hq, hr⟩ := O.divRem_spec a
    have hpos : 0 < vA a := by
      rw [O.isZero_iff] at hz; lia
    have hmod : vA a % 10 ^ O.k < 10 ^ O.k := Nat.mod_lt _ hb
    obtain ⟨ih₁, ih₂, ih₃⟩ := ih (fun d hd => by
      rcases List.mem_cons.1 hd with rfl | hd
      · simp only [p]; rw [hr]; exact hmod
      · exact hacc d hd)
    simp only [p] at ih₁ ih₂ ih₃ ⊢
    refine ⟨ih₁, ?_, fun _ => ?_⟩
    · have hc : ofChunks A (vA a % 10 ^ O.k :: acc) 0 =
          10 ^ (O.k * acc.length) * (vA a % 10 ^ O.k) + ofChunks A acc 0 := by
        rw [show ofChunks A (vA a % 10 ^ O.k :: acc) 0 = ofChunks A acc (vA a % 10 ^ O.k) by
          simp [ofChunks], ofChunks_eq]
      rw [ih₂, hq, List.length_cons, hr, hc, Nat.mul_succ, Nat.pow_add]
      have := Nat.div_add_mod (vA a) (10 ^ O.k)
      generalize vA a / 10 ^ O.k = q at *
      generalize vA a % 10 ^ O.k = r at *
      generalize 10 ^ (O.k * acc.length) = P
      rw [← this, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    · by_cases hq0 : vA a / 10 ^ O.k = 0
      · have hs : O.isZero (O.divRem a).1 = true := by
          rw [O.isZero_iff, hq, hq0]
        rw [chunksLoop, dite_eq_left_of_eq_true (eq_true hs)]
        exact ⟨_, _, rfl, by rw [hr]; have := Nat.div_add_mod (vA a) (10 ^ O.k); lia⟩
      · exact ih₃ (by rw [hq]; lia)

/-- `chunksLoop` with the chunks as words (`chunkWord`), which stay unboxed. -/
@[expose, specialize] public def chunksLoopW (a : A) (acc : List UInt64) : List UInt64 :=
  if _hz : O.isZero a = true then acc
  else
    let p := O.divRem a
    chunksLoopW p.1 (O.chunkWord p.2 :: acc)
termination_by vA a
decreasing_by
  rw [(O.divRem_spec a).1]
  rw [O.isZero_iff] at _hz
  exact Nat.div_lt_self (by lia) (Nat.one_lt_pow (by have := O.one_le_k; lia) (by decide))

private theorem chunksLoopW_eq (a : A) (acc : List UInt64) :
    (chunksLoopW a acc).map UInt64.toNat = chunksLoop a (acc.map UInt64.toNat) := by
  induction a, acc using chunksLoopW.induct (O := O) with
  | case1 a acc hz =>
    rw [chunksLoopW, dite_eq_left_of_eq_true (eq_true hz), chunksLoop,
      dite_eq_left_of_eq_true (eq_true hz)]
  | case2 a acc hz p ih =>
    rw [chunksLoopW, dite_eq_right hz, chunksLoop, dite_eq_right hz]
    simp only [p] at ih ⊢
    rw [ih, List.map_cons, O.toNat_chunkWord]

variable (A) in
/-- Writes the top chunk `c` as it is and each other chunk with `k` digits. -/
@[expose] public def renderChunks : List Nat → String
  | [] => "0"
  | c :: cs => cs.foldl (fun s d => pushDigits s O.k d) (Nat.repr c)

private theorem toList_foldl_pushDigits (cs : List Nat) (s : String) (v : Nat) (hv : 0 < v)
    (hs : s.toList = Nat.toDigits 10 v) (hcs : ∀ d ∈ cs, d < 10 ^ O.k) :
    (cs.foldl (fun s d => pushDigits s O.k d) s).toList = Nat.toDigits 10 (ofChunks A cs v) := by
  induction cs generalizing s v with
  | nil => simpa [ofChunks] using hs
  | cons d ds ih =>
    rw [List.foldl_cons, show ofChunks A (d :: ds) v = ofChunks A ds (10 ^ O.k * v + d) from rfl]
    apply ih _ _ (by have := Nat.mul_pos (Nat.pow_pos (n := O.k) (by decide : 0 < 10)) hv; lia)
    · rw [toList_pushDigits, hs, toDigits_pow_mul_add O.k hv (hcs d (by simp))]
    · exact fun d' hd' => hcs d' (by simp [hd'])

variable (A) in
/-- `renderChunks` on words, by `pushDigitsW`. -/
@[expose] public def renderChunksW : List UInt64 → String
  | [] => "0"
  | c :: cs => cs.foldl (fun s d => pushDigitsW s O.k d) (Nat.repr c.toNat)

private theorem renderChunksW_eq (l : List UInt64) :
    renderChunksW A l = renderChunks A (l.map UInt64.toNat) := by
  cases l with
  | nil => rfl
  | cons c cs =>
    rw [renderChunksW, List.map_cons, renderChunks, List.foldl_map]
    congr 1
    funext s d
    exact pushDigitsW_eq s O.k d

/--
The decimal digits of `a`, like `Nat.repr`, by chunks of `k` digits in a list: the fallback of
`toDecimal`.
-/
@[expose, specialize] public def toDecimalL (a : A) : String := renderChunksW A (chunksLoopW a [])

private theorem toDecimalL_eq_nat (a : A) :
    toDecimalL a = renderChunks A (chunksLoop a []) := by
  rw [toDecimalL, renderChunksW_eq, chunksLoopW_eq]
  rfl

public theorem toDecimalL_eq (a : A) : toDecimalL a = Nat.repr (vA a) := by
  rw [← String.toList_inj, Nat.toList_repr, toDecimalL_eq_nat]
  by_cases hz : O.isZero a = true
  · rw [chunksLoop, dite_eq_left_of_eq_true (eq_true hz)]
    rw [O.isZero_iff] at hz
    rw [hz, renderChunks, Nat.toDigits_zero]
    rfl
  · obtain ⟨hlt, hv, hpos⟩ := chunksLoop_spec a [] (by simp)
    obtain ⟨c, cs, he, hc⟩ := hpos (by rw [O.isZero_iff] at hz; lia)
    rw [he] at hlt hv
    simp only [List.length_nil, Nat.mul_zero, Nat.pow_zero, Nat.one_mul,
      show ofChunks A [] 0 = 0 from rfl, Nat.add_zero] at hv
    rw [he, renderChunks, ← hv, show ofChunks A (c :: cs) 0 = ofChunks A cs c by simp [ofChunks]]
    exact toList_foldl_pushDigits cs _ c hc Nat.toList_repr
      (fun d hd => hlt d (List.mem_cons_of_mem _ hd))

/-! ## Decimal to limbs -/

variable (A) in
/-- The state before any digit. -/
@[expose, specialize] public def init : O.St := O.mkSt O.empty O.chunk0 0

/--
Reads one character: a digit goes into the current chunk, which moves into the limbs when it has
`k` digits, and `_` is skipped. The digits are counted in a word.
-/
@[expose, specialize] public def step (st : O.St) (c : Char) : O.St :=
  if c = '_' then
    st
  else
    let v := O.push (O.chunk st) (c.val - 48)
    if O.count st + 1 = O.kU then O.mkSt (O.mulAdd (O.acc st) O.base v) O.chunk0 0
    else O.mkSt (O.acc st) v (O.count st + 1)

/-- The number read: the limbs times `10ʲ` for the `j` digits of the last chunk, plus it. -/
@[expose, specialize] public def finish (st : O.St) : A :=
  if O.count st = 0 then O.acc st
  else O.mulAdd (O.acc st) (O.pow10 (O.count st).toNat) (O.chunk st)

/-- After reading `p`, the state holds the value of the digits of `p`. -/
private def Inv (st : O.St) (p : List Char) : Prop :=
  (O.count st).toNat < O.k ∧ LA.val (O.chunk st) < 10 ^ (O.count st).toNat ∧
    vA (O.acc st) * 10 ^ (O.count st).toNat + LA.val (O.chunk st) =
      Nat.ofDigitChars 10 (p.filter (· != '_')) 0

private theorem digit_toNat {c : Char} (h : c.isDigit = true) :
    (c.val - 48).toNat = c.toNat - 48 ∧ c.toNat - 48 ≤ 9 := by
  have := Char.isDigit_iff_toNat.1 h
  simp only [Char.reduceToNat] at this
  have hv : c.val.toNat = c.toNat := rfl
  have hle : (48 : UInt32) ≤ c.val := by rw [UInt32.le_iff_toNat_le, hv]; exact this.1
  rw [UInt32.toNat_sub_of_le _ _ hle, hv]
  exact ⟨rfl, by lia⟩

omit [LimbArray A L] in
private theorem toNat_succ (n : UInt32) (h : n.toNat < 256) : (n + 1).toNat = n.toNat + 1 := by
  rw [UInt32.toNat_add]
  simp only [UInt32.reduceToNat]
  exact Nat.mod_eq_of_lt (by lia)

private theorem inv_step (st : O.St) (p : List Char) (c : Char)
    (hc : c.isDigit = true ∨ c = '_') (h : Inv st p) : Inv (step st c) (p ++ [c]) := by
  obtain ⟨hk, hch, hv⟩ := h
  have hk' := toNat_succ (O.count st) (by have := O.k_lt; lia)
  by_cases hu : c = '_'
  · subst hu
    rw [step, ite_eq_left rfl, Inv, List.filter_append]
    simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      List.filter_nil, List.append_nil]
    exact ⟨hk, hch, hv⟩
  · have hd := hc.resolve_right hu
    obtain ⟨hd₁, hd₂⟩ := digit_toNat hd
    have hf : Nat.ofDigitChars 10 ((p ++ [c]).filter (· != '_')) 0 =
        10 * Nat.ofDigitChars 10 (p.filter (· != '_')) 0 + (c.toNat - 48) := by
      have hne : (c != '_') = true := by simpa using hu
      rw [List.filter_append, Nat.ofDigitChars_append]
      simp [List.filter, hne, Nat.ofDigitChars_cons]
    have hpow : 10 ^ (O.count st).toNat ≤ 10 ^ (O.k - 1) :=
      Nat.pow_le_pow_right (by decide) (by lia)
    have hv' : LA.val (O.push (O.chunk st) (c.val - 48)) =
        LA.val (O.chunk st) * 10 + (c.toNat - 48) := by
      rw [O.val_push _ _ (by lia) (by rw [hd₁]; exact hd₂), hd₁]
    have hlt : LA.val (O.chunk st) * 10 + (c.toNat - 48) < 10 ^ ((O.count st).toNat + 1) := by
      rw [Nat.pow_succ]; lia
    have hval : vA (O.acc st) * 10 ^ ((O.count st).toNat + 1) +
        (LA.val (O.chunk st) * 10 + (c.toNat - 48)) =
          Nat.ofDigitChars 10 ((p ++ [c]).filter (· != '_')) 0 := by
      rw [hf, ← hv, Nat.pow_succ]
      generalize vA (O.acc st) = A
      generalize 10 ^ (O.count st).toNat = P
      rw [Nat.mul_add, Nat.add_assoc, Nat.mul_comm 10 (A * P), Nat.mul_assoc A P 10,
        Nat.mul_comm 10 (LA.val (O.chunk st))]
    have hiff : O.count st + 1 = O.kU ↔ (O.count st).toNat + 1 = O.k := by
      rw [← UInt32.toNat_inj, hk', O.toNat_kU]
    by_cases h8 : O.count st + 1 = O.kU
    · have h8' := hiff.1 h8
      rw [step, ite_eq_right hu]
      simp only [h8, ↓reduceIte]
      refine ⟨by rw [O.count_mkSt]; have := O.one_le_k; simp; lia, by
        rw [O.chunk_mkSt, O.count_mkSt, O.val_chunk0]; decide, ?_⟩
      rw [O.acc_mkSt, O.chunk_mkSt, O.count_mkSt, O.vA_mulAdd _ _ _ (by
        rw [O.val_base, hv', ← h8']; exact hlt), O.val_base, ← hval, hv', h8', O.val_chunk0]
      simp
    · have h8' : ¬(O.count st).toNat + 1 = O.k := fun e => h8 (hiff.2 e)
      rw [step, ite_eq_right hu]
      simp only [h8, ↓reduceIte]
      refine ⟨by rw [O.count_mkSt, hk']; lia,
        by rw [O.chunk_mkSt, O.count_mkSt, hk', hv']; exact hlt, ?_⟩
      rw [O.acc_mkSt, O.chunk_mkSt, O.count_mkSt, hk', hv', hval]

private theorem inv_foldl (l p : List Char) (st : O.St)
    (hl : ∀ c ∈ l, c.isDigit = true ∨ c = '_') (h : Inv st p) :
    Inv (l.foldl step st) (p ++ l) := by
  induction l generalizing st p with
  | nil => simpa using h
  | cons c cs ih =>
    rw [List.foldl_cons, show p ++ c :: cs = (p ++ [c]) ++ cs by simp]
    exact ih _ _ (fun c hc => hl c (by simp [hc])) (inv_step st p c (hl c (by simp)) h)

private theorem vA_finish (st : O.St) (p : List Char) (h : Inv st p) :
    vA (finish st) = Nat.ofDigitChars 10 (p.filter (· != '_')) 0 := by
  obtain ⟨hk, hch, hv⟩ := h
  by_cases h0 : O.count st = 0
  · rw [h0] at hch hv
    rw [finish, ite_eq_left h0, ← hv]
    simp only [UInt32.toNat_zero, Nat.pow_zero] at hch
    simp [show LA.val (O.chunk st) = 0 by lia]
  · rw [finish, ite_eq_right h0, O.vA_mulAdd _ _ _ (by rw [O.val_pow10 _ (by lia)]; exact hch),
      O.val_pow10 _ (by lia), hv]

variable (A) in
private theorem inv_init : Inv (O.mkSt O.empty O.chunk0 0) ([] : List Char) :=
  ⟨by rw [O.count_mkSt]; exact O.one_le_k, by
    rw [O.chunk_mkSt, O.count_mkSt, O.val_chunk0]; decide, by
    rw [O.acc_mkSt, O.chunk_mkSt, O.count_mkSt, O.vA_empty, O.val_chunk0]; simp⟩

/--
The number with the decimal digits of `l`, skipping `_`, like `Nat.ofDigitChars` of the digits;
`l.foldl` and `String.foldl` read it without building lists.
-/
public theorem vA_finish_foldl (l : List Char) (hl : ∀ c ∈ l, c.isDigit = true ∨ c = '_') :
    vA (finish (l.foldl step (init A))) = Nat.ofDigitChars 10 (l.filter (· != '_')) 0 := by
  have h := inv_foldl l [] (init A) hl ⟨by rw [init, O.count_mkSt]; exact O.one_le_k, by
    rw [init, O.chunk_mkSt, O.count_mkSt, O.val_chunk0]; decide, by
    rw [init, O.acc_mkSt, O.chunk_mkSt, O.count_mkSt, O.vA_empty, O.val_chunk0]; simp⟩
  rw [List.nil_append] at h
  exact vA_finish _ _ h

/-! ## Decimal to limbs, by bytes

A string that `String.isNat` accepts is made of digits and `_`, characters of one byte each in
UTF-8, so that its bytes are its characters: `readBI` reads them with `String.getUTF8Byte`, with the
limbs so far, the chunk and its digits in the arguments of the loop instead of a state.
-/

/-- An ASCII character is one byte of UTF-8, its value. -/
private theorem utf8Encode_ascii (l : List Char) (h : ∀ c ∈ l, c.val ≤ 127) :
    l.utf8Encode = (l.map fun c => c.val.toUInt8).toByteArray := by
  have e : l.flatMap String.utf8EncodeChar = l.map fun c => c.val.toUInt8 := by
    induction l with
    | nil => rfl
    | cons c cs ih =>
      rw [List.flatMap_cons, List.map_cons,
        String.utf8EncodeChar_eq_singleton (Char.utf8Size_eq_one_iff.2 (h c (by simp))),
        ih (fun d hd => h d (by simp [hd])), List.singleton_append]
  rw [List.utf8Encode, e]
  exact (congrArg (fun l => ByteArray.mk (Array.mk l)) List.toList_data_toByteArray).symm

/-- The bytes of a string of ASCII characters are its characters. -/
private theorem bytes_ascii (s : String) (h : ∀ c ∈ s.toList, c.val ≤ 127) :
    s.utf8ByteSize = s.toList.length ∧
      ∀ i (hi : i < s.toList.length) hb,
        s.getUTF8Byte ⟨i⟩ hb = (s.toList[i]'hi).val.toUInt8 := by
  have hb : s.toByteArray = (s.toList.map fun c => c.val.toUInt8).toByteArray := by
    rw [← String.utf8Encode_toList, utf8Encode_ascii _ h]
  refine ⟨?_, fun i hi _ => ?_⟩
  · show s.toByteArray.size = _
    rw [hb, List.size_toByteArray, List.length_map]
  · rw [String.getUTF8Byte_eq_getElem]
    simp only [hb, List.getElem_toByteArray, List.getElem_map]

/-- The byte of an ASCII character, as a word, is its value. -/
private theorem toUInt32_byte (c : Char) (h : c.val ≤ 127) : c.val.toUInt8.toUInt32 = c.val := by
  apply UInt32.toNat_inj.1
  rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8,
    Nat.mod_eq_of_lt (by have := UInt32.le_iff_toNat_le.1 h; simp at this; lia)]

/-- The byte of an ASCII character is `95` exactly for `_`. -/
private theorem byte_eq_95 (c : Char) (h : c.val ≤ 127) : c.val.toUInt8 = 95 ↔ c = '_' := by
  constructor
  · intro hb
    apply Char.ext
    rw [← toUInt32_byte c h, hb]
    rfl
  · rintro rfl; rfl

omit [DecOps A L] in
private theorem isDigit_ascii {c : Char} (h : c.isDigit = true ∨ c = '_') : c.val ≤ 127 := by
  rcases h with h' | rfl
  · simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h'
    exact UInt32.le_iff_toNat_le.2 (by have := UInt32.le_iff_toNat_le.1 h'.2; simp at this ⊢; lia)
  · decide

/--
Reads the bytes of `s` from `i` below `stop` into the limbs so far, in place in `acc`, which is
zero from limb `u` on, the chunks two at a time: a full chunk of `k` digits is held in `hc` until
the next is full too, and then `mulAddIn2` multiplies the `u` low limbs of `acc` by `10²ᵏ` and adds
both, by one pass over the limbs instead of two. `acc` needs a limb for every `k` digits and two
more. At the end, the held chunk and the digits of the current one go in by `mulAddIn`.
-/
@[expose, specialize] public def readBI (s : String) (stop i : Nat) (acc : A) (u : Nat) (hc c : L)
    (n : UInt32) : A :=
  if h : i < stop ∧ i < s.utf8ByteSize then
    let b := s.getUTF8Byte ⟨i⟩ h.2
    if b = 95 then readBI s stop (i + 1) acc u hc c n
    else
      let v := O.push c (b.toUInt32 - 48)
      if n + 1 = O.kU2 then
        let r := O.mulAddIn2 acc u hc v
        readBI s stop (i + 1) r.1 r.2 O.chunk0 O.chunk0 0
      else if n + 1 = O.kU then readBI s stop (i + 1) acc u v O.chunk0 (n + 1)
      else readBI s stop (i + 1) acc u hc v (n + 1)
  else
    O.trim (if n = 0 then acc
      else if n < O.kU then (O.mulAddIn acc u (O.pow10 n.toNat) c).1
      else
        let r := O.mulAddIn acc u O.base hc
        if n = O.kU then r.1 else (O.mulAddIn r.1 r.2 (O.pow10 (n.toNat - O.k)) c).1)
termination_by stop - i

private theorem drop_take_cons (l : List Char) (stop i : Nat) (hi : i < l.length) (hs : i < stop) :
    (l.drop i).take (stop - i) = l[i] :: (l.drop (i + 1)).take (stop - (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi, show stop - i = stop - (i + 1) + 1 by lia, List.take_succ_cons]

private theorem vA_alloc (n : Nat) : vA (O.alloc n) = vA (O.empty (A := A)) := by
  rw [O.vA_empty, vA, LimbArray.valAt_eq_zero _ (fun _ _ _ => O.val_get_alloc _ _)]

/--
After reading `p`, the limbs, a held chunk of `k` digits once there are `k` digits or more since the
last product, and the current chunk hold the value of the digits of `p`.
-/
private def InvB (acc : A) (hc c : L) (n : UInt32) (p : List Char) : Prop :=
  n.toNat < 2 * O.k ∧
    (n.toNat < O.k → LA.val c < 10 ^ n.toNat ∧
      vA acc * 10 ^ n.toNat + LA.val c = Nat.ofDigitChars 10 (p.filter (· != '_')) 0) ∧
    (O.k ≤ n.toNat → LA.val hc < 10 ^ O.k ∧ LA.val c < 10 ^ (n.toNat - O.k) ∧
      vA acc * 10 ^ n.toNat + LA.val hc * 10 ^ (n.toNat - O.k) + LA.val c =
        Nat.ofDigitChars 10 (p.filter (· != '_')) 0)

private theorem invB_alloc (m : Nat) : InvB (O.alloc m) O.chunk0 O.chunk0 0 ([] : List Char) := by
  refine ⟨by have := O.one_le_k; simp; lia, fun _ => ?_, fun h => absurd h (by
    have := O.one_le_k; simp; lia)⟩
  rw [O.val_chunk0, vA_alloc, O.vA_empty]
  simp

omit [LimbArray A L] in
private theorem ofDigitChars_snoc (p : List Char) (c : Char) (hu : c ≠ '_') :
    Nat.ofDigitChars 10 ((p ++ [c]).filter (· != '_')) 0 =
      10 * Nat.ofDigitChars 10 (p.filter (· != '_')) 0 + (c.toNat - 48) := by
  have hne : (c != '_') = true := by simpa using hu
  rw [List.filter_append, Nat.ofDigitChars_append]
  simp [List.filter, hne, Nat.ofDigitChars_cons]

omit [LimbArray A L] in
private theorem ofDigitChars_snoc_u (p : List Char) :
    Nat.ofDigitChars 10 ((p ++ ['_']).filter (· != '_')) 0 =
      Nat.ofDigitChars 10 (p.filter (· != '_')) 0 := by
  rw [List.filter_append]
  simp

private theorem readBI_spec (s : String) (h : ∀ c ∈ s.toList, c.isDigit = true ∨ c = '_')
    (stop i : Nat) (acc : A) (u : Nat) (hc c : L) (n : UInt32) (p : List Char)
    (hI : InvB acc hc c n p) (hu : u ≤ LA.size acc)
    (hz : ∀ j, u ≤ j → LA.val (LA.get acc j) = 0) :
    vA (readBI s stop i acc u hc c n) =
      Nat.ofDigitChars 10 ((p ++ (s.toList.drop i).take (stop - i)).filter (· != '_')) 0 := by
  have ha : ∀ c ∈ s.toList, c.val ≤ 127 := fun c hc => isDigit_ascii (h c hc)
  obtain ⟨hsz, hbyte⟩ := bytes_ascii s ha
  have hk1 := O.one_le_k
  have hk2 := O.k_lt
  have hkU : O.kU.toNat = O.k := O.toNat_kU
  have hkU2 : O.kU2.toNat = 2 * O.k := O.toNat_kU2
  induction i, acc, u, hc, c, n using readBI.induct (O := O) s stop generalizing p with
  | case1 i acc u hc c n hi b hb ih =>
    rw [readBI, dite_eq_left hi]
    simp only [b] at hb ih ⊢
    rw [ite_eq_left hb]
    have hi' : i < s.toList.length := hsz ▸ hi.2
    rw [hbyte i hi' hi.2] at hb
    have hu' : s.toList[i] = '_' := (byte_eq_95 _ (ha _ (List.getElem_mem hi'))).1 hb
    have hI' : InvB acc hc c n (p ++ [s.toList[i]]) := by
      rw [hu']; unfold InvB; rw [ofDigitChars_snoc_u]; exact hI
    rw [ih (p ++ [s.toList[i]]) hI' hu hz, drop_take_cons _ _ _ hi' hi.1, List.append_assoc,
      List.singleton_append]
  | case2 i acc u hc c n hi b hb v hk r ih =>
    rw [readBI, dite_eq_left hi]
    have hi' : i < s.toList.length := hsz ▸ hi.2
    have hcv := hbyte i hi' hi.2
    have hv := ha _ (List.getElem_mem hi')
    simp only [b, v, r] at hb hk ih ⊢
    rw [ite_eq_right hb, ite_eq_left hk]
    rw [hcv] at hb ih ⊢
    have hu' : s.toList[i] ≠ '_' := fun e => hb ((byte_eq_95 _ hv).2 e)
    rw [toUInt32_byte _ hv] at ih ⊢
    obtain ⟨hd₁, hd₂⟩ := digit_toNat ((h _ (List.getElem_mem hi')).resolve_right hu')
    have hf := ofDigitChars_snoc p _ hu'
    obtain ⟨hm, hlo, hhi⟩ := hI
    have hn1 : (n + 1).toNat = n.toNat + 1 := by
      rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat]; exact Nat.mod_eq_of_lt (by lia)
    have hpush : ∀ j, j ≤ O.k - 1 → LA.val c < 10 ^ j →
        LA.val (O.push c (s.toList[i].val - 48)) = LA.val c * 10 + (s.toList[i].toNat - 48) ∧
        LA.val (O.push c (s.toList[i].val - 48)) < 10 ^ (j + 1) := by
      intro j hj hcj
      have : 10 ^ j ≤ 10 ^ (O.k - 1) := Nat.pow_le_pow_right (by decide) hj
      rw [O.val_push _ _ (by lia) (by rw [hd₁]; exact hd₂), hd₁, Nat.pow_succ]
      exact ⟨rfl, by lia⟩
    -- two chunks go into the limbs
    have hm2 : n.toNat + 1 = 2 * O.k := by rw [← hn1, ← hkU2, hk]
    obtain ⟨hhc, hcl, hval⟩ := hhi (by lia)
    have hmk : n.toNat - O.k = O.k - 1 := by lia
    rw [hmk] at hcl hval
    obtain ⟨hp₁, hp₂⟩ := hpush (O.k - 1) (Nat.le_refl _) hcl
    rw [Nat.sub_add_cancel hk1] at hp₂
    obtain ⟨m₁, m₂, m₃⟩ := O.mulAddIn2_spec acc u hc (O.push c (s.toList[i].val - 48)) hu hz hhc hp₂
    have hI' : InvB (O.mulAddIn2 acc u hc (O.push c (s.toList[i].val - 48))).1 O.chunk0 O.chunk0 0
        (p ++ [s.toList[i]]) := by
      refine ⟨by simp; lia, fun _ => ⟨by rw [O.val_chunk0]; simp, ?_⟩, fun h' => absurd h' (by
        simp; lia)⟩
      rw [m₃, O.val_chunk0, hp₁, hf, ← hval]
      have e₁ : 10 ^ n.toNat * 10 = 10 ^ O.k * 10 ^ O.k := by
        rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; lia
      have e₂ : 10 ^ (O.k - 1) * 10 = 10 ^ O.k := by
        rw [← Nat.pow_succ]; congr 1; lia
      simp only [UInt32.toNat_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
      generalize 10 ^ n.toNat = P at e₁ ⊢
      generalize 10 ^ (O.k - 1) = Q at e₂ ⊢
      generalize 10 ^ O.k = K at e₁ e₂ ⊢
      subst e₂
      grind
    rw [ih (p ++ [s.toList[i]]) hI' m₁ m₂, drop_take_cons _ _ _ hi' hi.1, List.append_assoc,
      List.singleton_append]
  | case3 i acc u hc c n hi b hb v hk₂ hk ih =>
    rw [readBI, dite_eq_left hi]
    have hi' : i < s.toList.length := hsz ▸ hi.2
    have hcv := hbyte i hi' hi.2
    have hv := ha _ (List.getElem_mem hi')
    simp only [b, v] at hb hk₂ hk ih ⊢
    rw [ite_eq_right hb, ite_eq_right hk₂, ite_eq_left hk]
    rw [hcv] at hb ih ⊢
    have hu' : s.toList[i] ≠ '_' := fun e => hb ((byte_eq_95 _ hv).2 e)
    rw [toUInt32_byte _ hv] at ih ⊢
    obtain ⟨hd₁, hd₂⟩ := digit_toNat ((h _ (List.getElem_mem hi')).resolve_right hu')
    have hf := ofDigitChars_snoc p _ hu'
    obtain ⟨hm, hlo, hhi⟩ := hI
    have hn1 : (n + 1).toNat = n.toNat + 1 := by
      rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat]; exact Nat.mod_eq_of_lt (by lia)
    have hpush : ∀ j, j ≤ O.k - 1 → LA.val c < 10 ^ j →
        LA.val (O.push c (s.toList[i].val - 48)) = LA.val c * 10 + (s.toList[i].toNat - 48) ∧
        LA.val (O.push c (s.toList[i].val - 48)) < 10 ^ (j + 1) := by
      intro j hj hcj
      have : 10 ^ j ≤ 10 ^ (O.k - 1) := Nat.pow_le_pow_right (by decide) hj
      rw [O.val_push _ _ (by lia) (by rw [hd₁]; exact hd₂), hd₁, Nat.pow_succ]
      exact ⟨rfl, by lia⟩
    -- the chunk is full: it is held
    have hm1 : n.toNat + 1 = O.k := by rw [← hn1, ← hkU, hk]
    obtain ⟨hcl, hval⟩ := hlo (by lia)
    obtain ⟨hp₁, hp₂⟩ := hpush n.toNat (by lia) hcl
    rw [hm1] at hp₂
    have hI' : InvB acc (O.push c (s.toList[i].val - 48)) O.chunk0 (n + 1) (p ++ [s.toList[i]]) := by
      refine ⟨by rw [hn1]; lia, fun h' => absurd h' (by lia), fun _ => ⟨hp₂, ?_, ?_⟩⟩
      · rw [O.val_chunk0, hn1, hm1, Nat.sub_self]; decide
      · rw [O.val_chunk0, hn1, hm1, Nat.sub_self, hp₁, hf, ← hval, ← hm1, Nat.pow_succ]
        simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
        grind
    rw [ih (p ++ [s.toList[i]]) hI' hu hz, drop_take_cons _ _ _ hi' hi.1, List.append_assoc,
      List.singleton_append]
  | case4 i acc u hc c n hi b hb v hk₂ hk ih =>
    rw [readBI, dite_eq_left hi]
    have hi' : i < s.toList.length := hsz ▸ hi.2
    have hcv := hbyte i hi' hi.2
    have hv := ha _ (List.getElem_mem hi')
    simp only [b, v] at hb hk₂ hk ih ⊢
    rw [ite_eq_right hb, ite_eq_right hk₂, ite_eq_right hk]
    rw [hcv] at hb ih ⊢
    have hu' : s.toList[i] ≠ '_' := fun e => hb ((byte_eq_95 _ hv).2 e)
    rw [toUInt32_byte _ hv] at ih ⊢
    obtain ⟨hd₁, hd₂⟩ := digit_toNat ((h _ (List.getElem_mem hi')).resolve_right hu')
    have hf := ofDigitChars_snoc p _ hu'
    obtain ⟨hm, hlo, hhi⟩ := hI
    have hn1 : (n + 1).toNat = n.toNat + 1 := by
      rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat]; exact Nat.mod_eq_of_lt (by lia)
    have hpush : ∀ j, j ≤ O.k - 1 → LA.val c < 10 ^ j →
        LA.val (O.push c (s.toList[i].val - 48)) = LA.val c * 10 + (s.toList[i].toNat - 48) ∧
        LA.val (O.push c (s.toList[i].val - 48)) < 10 ^ (j + 1) := by
      intro j hj hcj
      have : 10 ^ j ≤ 10 ^ (O.k - 1) := Nat.pow_le_pow_right (by decide) hj
      rw [O.val_push _ _ (by lia) (by rw [hd₁]; exact hd₂), hd₁, Nat.pow_succ]
      exact ⟨rfl, by lia⟩
    -- the digit goes into the chunk
    have hm2 : n.toNat + 1 ≠ 2 * O.k := fun e => hk₂ (by
      rw [← UInt32.toNat_inj, hn1, hkU2]; exact e)
    have hm1 : n.toNat + 1 ≠ O.k := fun e => hk (by rw [← UInt32.toNat_inj, hn1, hkU]; exact e)
    have hI' : InvB acc hc (O.push c (s.toList[i].val - 48)) (n + 1) (p ++ [s.toList[i]]) := by
      refine ⟨by rw [hn1]; lia, ?_, ?_⟩
      · intro h'
        rw [hn1] at h' ⊢
        obtain ⟨hcl, hval⟩ := hlo (by lia)
        obtain ⟨hp₁, hp₂⟩ := hpush n.toNat (by lia) hcl
        refine ⟨hp₂, ?_⟩
        rw [hp₁, hf, ← hval, Nat.pow_succ]
        grind
      · intro h'
        rw [hn1] at h' ⊢
        obtain ⟨hhc, hcl, hval⟩ := hhi (by lia)
        obtain ⟨hp₁, hp₂⟩ := hpush (n.toNat - O.k) (by lia) hcl
        have e : n.toNat + 1 - O.k = n.toNat - O.k + 1 := by lia
        rw [e]
        refine ⟨hhc, hp₂, ?_⟩
        rw [hp₁, hf, ← hval, Nat.pow_succ, Nat.pow_succ]
        grind
    rw [ih (p ++ [s.toList[i]]) hI' hu hz, drop_take_cons _ _ _ hi' hi.1, List.append_assoc,
      List.singleton_append]
  | case5 i acc u hc c n hi =>
    rw [readBI, dite_eq_right hi]
    have : (s.toList.drop i).take (stop - i) = [] := by
      rcases Nat.lt_or_ge i stop with h₁ | h₁
      · have : s.toList.length ≤ i := by rw [← hsz]; lia
        rw [List.drop_eq_nil_of_le this, List.take_nil]
      · rw [Nat.sub_eq_zero_of_le h₁, List.take_zero]
    rw [this, List.append_nil, O.vA_trim]
    obtain ⟨hm, hlo, hhi⟩ := hI
    have hnk : n < O.kU ↔ n.toNat < O.k := by rw [UInt32.lt_iff_toNat_lt, hkU]
    have hnk' : n = O.kU ↔ n.toNat = O.k := by rw [← UInt32.toNat_inj, hkU]
    split
    · rename_i h0
      obtain ⟨hcl, hval⟩ := hlo (by rw [h0]; simp; lia)
      rw [h0] at hcl hval
      simp only [UInt32.toNat_zero, Nat.pow_zero] at hcl hval
      rw [← hval]; lia
    split
    · rename_i _ hlt
      have hlt' := hnk.1 hlt
      obtain ⟨hcl, hval⟩ := hlo hlt'
      rw [(O.mulAddIn_spec acc u _ c hu hz).2.2, O.val_pow10 _ (by lia), hval]
    · rename_i _ hge
      have hge' : O.k ≤ n.toNat := by have := mt hnk.2 hge; lia
      obtain ⟨hhc, hcl, hval⟩ := hhi hge'
      obtain ⟨r₁, r₂, r₃⟩ := O.mulAddIn_spec acc u O.base hc hu hz
      rw [O.val_base] at r₃
      dsimp only
      split
      · rename_i he
        rw [hnk'.1 he, Nat.sub_self, Nat.pow_zero] at hcl hval
        rw [r₃, ← hval]
        lia
      · rw [(O.mulAddIn_spec _ _ _ c r₁ r₂).2.2, O.val_pow10 _ (by lia), r₃, ← hval]
        have e : 10 ^ n.toNat = 10 ^ O.k * 10 ^ (n.toNat - O.k) := by
          rw [← Nat.pow_add]; congr 1; lia
        rw [e]
        grind

/-- Whether `s` has a byte `95`, an `_`, from byte `i` on. -/
@[expose] public def hasUnderscore (s : String) (i : Nat) : Bool :=
  if h : i < s.utf8ByteSize then
    if s.getUTF8Byte ⟨i⟩ h = 95 then true else hasUnderscore s (i + 1)
  else false
termination_by s.utf8ByteSize - i

omit [DecOps A L] in
private theorem not_mem_of_hasUnderscore (s : String) (h : ∀ c ∈ s.toList, c.val ≤ 127) (i : Nat)
    (hf : hasUnderscore s i = false) : '_' ∉ s.toList.drop i := by
  obtain ⟨hsz, hbyte⟩ := bytes_ascii s h
  induction i using hasUnderscore.induct s with
  | case1 i hi hb =>
    rw [hasUnderscore, dite_eq_left hi, ite_eq_left hb] at hf
    exact absurd hf (by decide)
  | case2 i hi hb ih =>
    rw [hasUnderscore, dite_eq_left hi, ite_eq_right hb] at hf
    have hi' : i < s.toList.length := hsz ▸ hi
    rw [List.drop_eq_getElem_cons hi', List.mem_cons, not_or]
    refine ⟨fun e => hb ?_, ih hf⟩
    rw [hbyte i hi' hi]
    exact (byte_eq_95 _ (h _ (List.getElem_mem hi'))).2 e.symm
  | case3 i hi =>
    have : s.toList.length ≤ i := by rw [← hsz]; lia
    rw [List.drop_eq_nil_of_le this]
    simp

/--
The characters of `s` but `_`: `s` itself when it has none, which is the usual case, and otherwise
by one fold over the string.
-/
@[expose] public def digitString (s : String) : String :=
  if hasUnderscore s 0 then s.foldl (fun t c => if c = '_' then t else t.push c) "" else s

omit [DecOps A L] in
private theorem toList_digitString (s : String) (h : ∀ c ∈ s.toList, c.val ≤ 127) :
    (digitString s).toList = s.toList.filter (· != '_') := by
  unfold digitString
  split
  · rw [String.foldl_eq_foldl_toList]
    suffices h : ∀ (l : List Char) (t : String),
        (l.foldl (fun t c => if c = '_' then t else t.push c) t).toList =
          t.toList ++ l.filter (· != '_') by
      rw [h]; simp
    intro l
    induction l with
    | nil => intro t; simp
    | cons c cs ih =>
      intro t
      rw [List.foldl_cons, ih, List.filter_cons]
      by_cases hc : c = '_'
      · simp [hc]
      · simp [hc, String.toList_push]
  · rename_i hf
    have hn := not_mem_of_hasUnderscore s h 0 (by simpa using hf)
    rw [List.drop_zero] at hn
    symm
    apply List.filter_eq_self.2
    intro c hc
    simp only [bne_iff_ne, ne_eq]
    rintro rfl
    exact hn hc

/-! ## Limbs to decimal, into bytes

`toDecimal` writes the chunks into one byte array from its end, the digits of each by word
arithmetic, and makes the string of the bytes that it wrote without checking them: all bytes of
the array are ASCII. This follows the decimal buffers of Kim Morrison's draft of big numbers for
Lean core (`kim-em/lean4`, branch `bignum-refactor`).
-/

/-- Bytes that are all ASCII, so that any of their slices is valid UTF-8. -/
public structure DigitBuf where
  bytes : ByteArray
  ascii : ∀ i (h : i < bytes.size), bytes[i].toNat < 128

/-- The byte of a character, its value modulo `256`. -/
@[expose] public def charByte (c : Char) : UInt8 := c.val.toUInt8

/-- The digit byte `48 + d % 10`. -/
@[inline, expose] public def digitByte (d : UInt64) : UInt8 := (d % 10 + 48).toUInt8

private theorem charByte_digitChar : ∀ m, m < 10 → (charByte (Nat.digitChar m)).toNat = 48 + m := by
  intro m hm
  match m, hm with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => decide

private theorem digitByte_eq (d : UInt64) :
    digitByte d = charByte (Nat.digitChar (d.toNat % 10)) := by
  apply UInt8.toNat_inj.1
  rw [charByte_digitChar _ (Nat.mod_lt _ (by decide))]
  have : d.toNat % 10 < 10 := Nat.mod_lt _ (by decide)
  simp only [digitByte, UInt64.toNat_toUInt8, UInt64.toNat_add, UInt64.toNat_mod,
    UInt64.reduceToNat]
  lia

private theorem getElem_uset_bytes (b : ByteArray) (i : USize) (v : UInt8) (h) (j : Nat)
    (hj : j < (b.uset i v h).size) :
    (b.uset i v h)[j] = if i.toNat = j then v else b[j]'(by
      rcases b with ⟨arr⟩; simpa [ByteArray.uset, ByteArray.size] using hj) := by
  rcases b with ⟨arr⟩
  simp only [ByteArray.uset, Array.uset, ByteArray.getElem_eq_getElem_data, Array.getElem_set]

private theorem size_uset_bytes (b : ByteArray) (i : USize) (v : UInt8) (h) :
    (b.uset i v h).size = b.size := by
  rcases b with ⟨arr⟩; simp [ByteArray.uset, Array.uset, ByteArray.size]

private theorem toList_uset_bytes (b : ByteArray) (i : USize) (v : UInt8) (h) :
    (b.uset i v h).data.toList = b.data.toList.set i.toNat v := by
  rcases b with ⟨arr⟩; simp [ByteArray.uset, Array.uset]

/-- Writes the digit byte of `d % 10` at `i`. -/
@[inline, expose] public def DigitBuf.write (s : DigitBuf) (i : USize) (h : i.toNat < s.bytes.size)
    (d : UInt64) : DigitBuf where
  bytes := s.bytes.uset i (digitByte d) h
  ascii := by
    intro j hj
    rw [getElem_uset_bytes]
    split
    · have : d.toNat % 10 < 10 := Nat.mod_lt _ (by decide)
      simp only [digitByte, UInt64.toNat_toUInt8, UInt64.toNat_add, UInt64.toNat_mod,
        UInt64.reduceToNat]
      lia
    · exact s.ascii _ _

@[simp] private theorem size_write (s : DigitBuf) (i h d) :
    (s.write i h d).bytes.size = s.bytes.size := size_uset_bytes ..

/-- `b` doubled until it has at least `L` bytes, by appending it to itself: a copy each time. -/
@[expose] public def doubleTo (b : ByteArray) (L : Nat) : ByteArray :=
  if L ≤ b.size ∨ b.size = 0 then b else doubleTo (b ++ b) L
termination_by L - b.size
decreasing_by rw [ByteArray.size_append]; lia

private theorem doubleTo_spec (b : ByteArray) (L : Nat) (hb : 0 < b.size)
    (h48 : ∀ i (h : i < b.size), b[i] = 48) :
    L ≤ (doubleTo b L).size ∧ ∀ i (h : i < (doubleTo b L).size), (doubleTo b L)[i] = 48 := by
  induction b using doubleTo.induct (L := L) with
  | case1 b h =>
    rw [doubleTo, ite_eq_left h]
    exact ⟨by rcases h with h | h <;> lia, h48⟩
  | case2 b h ih =>
    rw [doubleTo, ite_eq_right h]
    apply ih (by rw [ByteArray.size_append]; lia)
    intro i hi
    by_cases hl : i < b.size
    · rw [ByteArray.getElem_append_left hl, h48]
    · rw [ByteArray.getElem_append_right (by lia), h48]

/-- At least `L` bytes `'0'`, by `doubleTo` from one. -/
@[expose] public def DigitBuf.zeros (L : Nat) : DigitBuf where
  bytes := doubleTo ⟨#[48]⟩ L
  ascii := by
    intro i h
    rw [(doubleTo_spec ⟨#[48]⟩ L (by decide) (fun i h => by
      have : i = 0 := by simp [ByteArray.size] at h; lia
      subst this; rfl)).2 i h]
    decide

/-- A byte array of ASCII bytes is valid UTF-8. -/
public theorem isValidUTF8_of_ascii (b : ByteArray) (h : ∀ i (hi : i < b.size), b[i].toNat < 128) :
    b.IsValidUTF8 := by
  have hl : ∀ x ∈ b.data.toList, x.toNat < 128 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < b.size := by rw [← ByteArray.size_data]; simpa using hi
    have := h i hi'
    rw [ByteArray.getElem_eq_getElem_data] at this
    simpa using this
  have hc : ∀ c ∈ b.data.toList.map Char.ofUInt8, c.val ≤ 127 := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    have := hl x hx
    apply UInt32.le_iff_toNat_le.2
    simp [Char.ofUInt8]; lia
  refine .intro (b.data.toList.map Char.ofUInt8) ?_
  rw [utf8Encode_ascii _ hc, List.map_map]
  apply ByteArray.ext
  simp only [List.data_toByteArray]
  apply Array.ext'
  symm
  refine (List.map_congr_left (g := id) fun x hx => ?_).trans (List.map_id _)
  have := hl x hx
  simp only [Function.comp, Char.ofUInt8, id]
  apply UInt8.toNat_inj.1
  simp

/-- The string of the bytes from `st` on. -/
@[inline, expose] public def DigitBuf.toString (s : DigitBuf) (st : Nat) : String :=
  String.ofByteArray (s.bytes.extract st s.bytes.size) (isValidUTF8_of_ascii _ (by
    intro i hi
    rw [ByteArray.getElem_extract]
    exact s.ascii _ _))

private theorem toString_eq (s : DigitBuf) (st : Nat) (l : List Char) (hl : ∀ c ∈ l, c.val ≤ 127)
    (h : s.bytes.data.toList.drop st = l.map charByte) : s.toString st = String.ofList l := by
  apply String.toByteArray_inj.1
  rw [String.toByteArray_ofList, utf8Encode_ascii _ hl]
  show s.bytes.extract st s.bytes.size = _
  apply ByteArray.ext
  simp only [ByteArray.data_extract, List.data_toByteArray]
  apply Array.ext'
  have hlen := congrArg List.length h
  simp only [List.length_drop, Array.length_toList, ByteArray.size_data, List.length_map] at hlen
  rw [Array.toList_extract, List.extract_eq_take_drop, h, List.toList_toArray,
    List.take_of_length_le (by simp; lia)]
  rfl

/-- The `j` low digits of `d` written into `s`, the last one at `pos - 1`. -/
@[expose] public def writeDigits (s : DigitBuf) (pos : USize) (hpos : pos.toNat ≤ s.bytes.size) :
    (j : Nat) → j ≤ pos.toNat → UInt64 → DigitBuf
  | 0, _, _ => s
  | j + 1, hj, d =>
    have h1 : (pos - 1).toNat = pos.toNat - 1 := by
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by simp; lia))]; simp
    writeDigits (s.write (pos - 1) (by lia) d) (pos - 1) (by rw [size_write]; lia) j (by lia)
      (d / 10)

@[simp] private theorem size_writeDigits (s pos hpos j hj d) :
    (writeDigits s pos hpos j hj d).bytes.size = s.bytes.size := by
  induction j generalizing s pos d with
  | zero => rfl
  | succ j ih => rw [writeDigits, ih, size_write]

private theorem writeDigits_spec (s : DigitBuf) (pos : USize) (hpos) (j : Nat) (hj) (d : UInt64) :
    (writeDigits s pos hpos j hj d).bytes.data.toList =
      s.bytes.data.toList.take (pos.toNat - j) ++ (padDigits j d.toNat).map charByte ++
        s.bytes.data.toList.drop pos.toNat := by
  induction j generalizing s pos d with
  | zero =>
    simp only [writeDigits, Nat.sub_zero, padDigits, List.map_nil, List.append_nil]
    exact (List.take_append_drop _ _).symm
  | succ j ih =>
    have h1 : (pos - 1).toNat = pos.toNat - 1 := by
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by simp; lia))]; simp
    rw [writeDigits, ih]
    show (s.bytes.uset _ _ _).data.toList.take _ ++ _ ++ (s.bytes.uset _ _ _).data.toList.drop _ = _
    rw [toList_uset_bytes, h1]
    have hlen : s.bytes.data.toList.length = s.bytes.size := by simp
    generalize s.bytes.data.toList = L at hlen ⊢
    have hset : L.set (pos.toNat - 1) (digitByte d) =
        L.take (pos.toNat - 1) ++ digitByte d :: L.drop pos.toNat := by
      rw [List.set_eq_take_append_cons_drop, ite_eq_left (by lia),
        show pos.toNat - 1 + 1 = pos.toNat by lia]
    rw [hset, List.take_append_of_le_length (by simp; lia), List.take_take,
      List.drop_left' (by simp; lia), padDigits, List.map_append, digitByte_eq]
    simp only [Nat.min_def, show pos.toNat - 1 - j = pos.toNat - (j + 1) by lia,
      show pos.toNat - (j + 1) ≤ pos.toNat - 1 by lia, ↓reduceIte, UInt64.toNat_div,
      UInt64.reduceToNat, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]

/-- The number of decimal digits of `d`, at least one. -/
@[expose] public def numDigits (d : UInt64) : Nat := if d < 10 then 1 else numDigits (d / 10) + 1
termination_by d.toNat
decreasing_by
  rw [UInt64.toNat_div]
  have := UInt64.le_iff_toNat_le.1 (UInt64.not_lt.1 ‹_›)
  simp at this ⊢; lia

private theorem numDigits_eq (d : UInt64) : numDigits d = (Nat.toDigits 10 d.toNat).length := by
  induction d using numDigits.induct with
  | case1 d h =>
    rw [numDigits, ite_eq_left h, Nat.toDigits_of_lt_base
      (by have := UInt64.lt_iff_toNat_lt.1 h; simpa using this)]; rfl
  | case2 d h ih =>
    have e : (d / 10).toNat = d.toNat / 10 := by simp [UInt64.toNat_div]
    have hle : 10 ≤ d.toNat := by
      have := UInt64.le_iff_toNat_le.1 (UInt64.not_lt.1 h); simpa using this
    rw [numDigits, ite_eq_right h, ih, e, Nat.toDigits_of_base_le (by decide) hle, List.length_append,
      List.length_singleton]

omit [DecOps A L] in
private theorem ascii_digits (l : List Char) (h : ∀ c ∈ l, c.isDigit = true) :
    ∀ c ∈ l, c.val ≤ 127 :=
  fun c hc => isDigit_ascii (.inl (h c hc))

private theorem isDigit_padDigits (m d : Nat) : ∀ c ∈ padDigits m d, c.isDigit = true := by
  induction m generalizing d with
  | zero => simp [padDigits]
  | succ m ih =>
    intro c hc
    rw [padDigits, List.mem_append] at hc
    rcases hc with hc | hc
    · exact ih _ c hc
    · rw [List.mem_singleton] at hc
      subst hc
      rw [Nat.isDigit_digitChar, decide_eq_true_eq]; exact Nat.mod_lt _ (by decide)

private theorem kU_toUSize : (O.kU.toUSize).toNat = O.k := by
  rw [UInt32.toNat_toUSize, O.toNat_kU]

/--
The digits of `a`, with those of the number that the bytes of `s` from `pos` on stand for after
them: the chunks of `a` from the least significant one, each written with `k` digits ending at
`pos`, and the top chunk with its own digits. A chunk that does not fit, which `toDecimal`'s room
rules out, makes it write the digits of what is left by `toDecimalL`.
-/
@[expose, specialize] public def toDecLoop (a : A) (s : DigitBuf) (pos : USize)
    (hpos : pos.toNat ≤ s.bytes.size) : String :=
  let p := O.divRem a
  let r := O.chunkWord p.2
  if O.isZero p.1 = true then
    let j := numDigits r
    if h : j ≤ pos.toNat then (writeDigits s pos hpos j h r).toString (pos.toNat - j)
    else toDecimalL a ++ s.toString pos.toNat
  else if h : O.k ≤ pos.toNat then
    toDecLoop p.1 (writeDigits s pos hpos O.k h r) (pos - O.kU.toUSize)
      (by
        rw [size_writeDigits, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by
          rw [kU_toUSize]; exact h)), kU_toUSize]; lia)
  else toDecimalL a ++ s.toString pos.toNat
termination_by vA a
decreasing_by
  have hq := (O.divRem_spec a).1
  have hz : vA (O.divRem a).1 ≠ 0 := fun e => ‹¬DecOps.isZero _ = true› ((O.isZero_iff _).2 e)
  rw [hq] at hz ⊢
  exact Nat.div_lt_self (Nat.pos_of_ne_zero fun e => hz (by rw [e, Nat.zero_div]))
    (Nat.one_lt_pow (by have := O.one_le_k; lia) (by decide))

private theorem toDecLoop_spec (a : A) (s : DigitBuf) (pos : USize) (hpos) (R : Nat)
    (ha : 0 < vA a) (hR : R < 10 ^ (s.bytes.size - pos.toNat))
    (hs : s.bytes.data.toList.drop pos.toNat =
      (padDigits (s.bytes.size - pos.toNat) R).map charByte) :
    toDecLoop a s pos hpos = Nat.repr (10 ^ (s.bytes.size - pos.toNat) * vA a + R) := by
  have hb : 0 < 10 ^ O.k := Nat.pow_pos (by decide)
  induction a, s, pos, hpos using toDecLoop.induct (O := O) generalizing R with
  | case1 a s pos hpos p r hz j h =>
    rw [toDecLoop]
    simp only [p, r, j] at hz h ⊢
    rw [ite_eq_left hz, dite_eq_left h]
    obtain ⟨hq, hr⟩ := O.divRem_spec a
    rw [O.isZero_iff, hq] at hz
    have hra : (O.chunkWord (O.divRem a).2).toNat = vA a := by
      rw [O.toNat_chunkWord, hr, Nat.mod_eq_of_lt]
      exact (Nat.div_eq_zero_iff_lt hb).1 hz
    rw [toString_eq _ _ (Nat.toDigits 10 (10 ^ (s.bytes.size - pos.toNat) * vA a + R))
      (ascii_digits _ fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)]
    · rw [Nat.repr_eq_ofList_toDigits]
    · have hlen : s.bytes.data.toList.length = s.bytes.size := by simp
      rw [writeDigits_spec, List.append_assoc, List.drop_left' (by simp; lia), hs,
        toDigits_pow_mul_add _ ha hR, ← List.map_append]
      congr 1
      rw [hra, numDigits_eq, hra, padDigits_eq _ _ Nat.length_toDigits_pos
        ((Nat.length_toDigits_le_iff (by decide) Nat.length_toDigits_pos).1 (Nat.le_refl _)),
        Nat.sub_self, List.replicate_zero, List.nil_append]
  | case2 a s pos hpos p r hz j h =>
    rw [toDecLoop]
    simp only [p, r, j] at hz h ⊢
    rw [ite_eq_left hz, dite_eq_right h]
    apply String.toList_inj.1
    rw [String.toList_append, toDecimalL_eq, Nat.toList_repr, toString_eq _ _ _
      (ascii_digits _ (isDigit_padDigits _ _)) hs, String.toList_ofList, Nat.toList_repr,
      toDigits_pow_mul_add _ ha hR]
  | case3 a s pos hpos p r hz h ih =>
    rw [toDecLoop]
    simp only [p, r] at hz h ih ⊢
    rw [ite_eq_right hz, dite_eq_left h]
    obtain ⟨hq, hr⟩ := O.divRem_spec a
    have hqpos : 0 < vA (O.divRem a).1 := by
      have : vA (O.divRem a).1 ≠ 0 := fun e => hz ((O.isZero_iff _).2 e)
      lia
    have hsub : (pos - O.kU.toUSize).toNat = pos.toNat - O.k := by
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by rw [kU_toUSize]; exact h)),
        kU_toUSize]
    have hm : s.bytes.size - (pos.toNat - O.k) = O.k + (s.bytes.size - pos.toNat) := by lia
    have hrk : (O.chunkWord (O.divRem a).2).toNat < 10 ^ O.k := by
      rw [O.toNat_chunkWord, hr]; exact Nat.mod_lt _ hb
    rw [ih ((O.chunkWord (O.divRem a).2).toNat * 10 ^ (s.bytes.size - pos.toNat) + R) hqpos]
    · rw [size_writeDigits, hsub, hm, Nat.pow_add, hq, O.toNat_chunkWord, hr]
      congr 1
      have := Nat.div_add_mod (vA a) (10 ^ O.k)
      generalize vA a / 10 ^ O.k = q at *
      generalize vA a % 10 ^ O.k = c at *
      generalize 10 ^ O.k = K at *
      generalize 10 ^ (s.bytes.size - pos.toNat) = P at *
      rw [← this, Nat.mul_comm K P, Nat.mul_assoc, Nat.mul_comm c P, Nat.mul_add, Nat.add_assoc]
    · rw [size_writeDigits, hsub, hm, Nat.pow_add]
      calc _ < (_ + 1) * 10 ^ (s.bytes.size - pos.toNat) :=
            by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hR _
        _ ≤ 10 ^ O.k * 10 ^ (s.bytes.size - pos.toNat) := Nat.mul_le_mul_right _ hrk
    · have hlen : s.bytes.data.toList.length = s.bytes.size := by simp
      rw [size_writeDigits, hsub, writeDigits_spec, List.append_assoc,
        List.drop_left' (by simp; lia), hs, hm, padDigits_add _ _ _ _ hR, List.map_append]
  | case4 a s pos hpos p hz h =>
    rw [toDecLoop]
    simp only [p] at hz h ⊢
    rw [ite_eq_right hz, dite_eq_right h]
    apply String.toList_inj.1
    rw [String.toList_append, toDecimalL_eq, Nat.toList_repr, toString_eq _ _ _
      (ascii_digits _ (isDigit_padDigits _ _)) hs, String.toList_ofList, Nat.toList_repr,
      toDigits_pow_mul_add _ ha hR]

/--
The decimal digits of `a`, like `Nat.repr`, by chunks of `k` digits (`toDecLoop`), written into
room for `n w / ⌊k log₂ 10⌋ + 1` chunks of `a`'s `n` limbs of `w` bits.
-/
@[expose, specialize] public def toDecimal (a : A) : String :=
  if O.isZero a = true then "0"
  else
    let s := DigitBuf.zeros (O.k * (LA.size a * LA.w / (O.k * 3321928 / 1000000) + 1))
    if h : s.bytes.size < USize.size then
      toDecLoop a s s.bytes.size.toUSize (by
        rw [USize.toNat_ofNat_of_lt' h]; exact Nat.le_refl _)
    else toDecimalL a

public theorem toDecimal_eq (a : A) : toDecimal a = Nat.repr (vA a) := by
  by_cases hz : O.isZero a = true
  · rw [toDecimal, ite_eq_left hz]
    rw [O.isZero_iff] at hz
    rw [hz]
    apply String.toList_inj.1
    rw [Nat.toList_repr, Nat.toDigits_zero]
    rfl
  · rw [toDecimal, ite_eq_right hz]
    simp only []
    split
    · rename_i h
      have ha : 0 < vA a := by
        have : vA a ≠ 0 := fun e => hz ((O.isZero_iff _).2 e); lia
      rw [toDecLoop_spec a _ _ _ 0 ha
        (by rw [USize.toNat_ofNat_of_lt' h, Nat.sub_self]; exact Nat.pow_pos (by decide))
        (by rw [USize.toNat_ofNat_of_lt' h, Nat.sub_self, padDigits, List.map_nil]
            apply List.drop_of_length_le
            rw [Array.length_toList, ByteArray.size_data]
            exact Nat.le_refl _)]
      rw [USize.toNat_ofNat_of_lt' h, Nat.sub_self, Nat.pow_zero, Nat.one_mul, Nat.add_zero]
    · exact toDecimalL_eq a

/-! ## Divide and conquer

Long numbers go through the base-generic divide and conquer of `MPN.Generic.Radix`
(`NatOps.toDec`, `NatOps.fromDec`) on a representation `α` of numbers that converts to the arrays
(`toA`) and back (`ofA`), with the chunks as its base cases.
-/

section DC

variable {α : Type} (o : NatOps α) (toA : α → A) (ofA : A → α)

/-- The decimal digits of `x` by chunks (`toDecimal`), the base case of `NatOps.toDec`. -/
@[expose, specialize] public def decBase (x : α) : String := toDecimal (toA x)

/--
The decimal digits of `a`: by chunks below `strDC` limbs (`toDecimal`), and by divide and conquer
from `strDC` limbs (`NatOps.toDec`), down to `T` limbs.
-/
@[expose, specialize] public def toDecimalWith (strDC T : Nat) (a : A) : String :=
  if strDC ≤ LA.size a then o.toDec (decBase toA) T (ofA a) else toDecimal a

public theorem toDecimalWith_eq (hto : ∀ x, vA (toA x) = o.val x)
    (hof : ∀ a, o.val (ofA a) = vA a) (strDC T : Nat) (a : A) :
    toDecimalWith o toA ofA strDC T a = Nat.repr (vA a) := by
  unfold toDecimalWith
  split
  · rw [← String.toList_inj, o.toDec_spec (decBase toA) T
      (fun x => by rw [decBase, toDecimal_eq, Nat.toList_repr, hto]), Nat.toList_repr, hof]
  · exact toDecimal_eq a

/-- The value of the bytes of `s` from `start` below `start + len`, the base case of `fromDec`. -/
@[expose, specialize] public def parseBase (s : String) (start len : Nat) : α :=
  ofA (readBI s (start + len) start (O.alloc (len / O.k + 2)) 0 O.chunk0 O.chunk0 0)

private theorem parseBase_spec (hof : ∀ a, o.val (ofA a) = vA a) (s : String)
    (hd : ∀ c ∈ s.toList, c.isDigit = true) (start len : Nat) :
    o.val (parseBase ofA s start len) =
      Nat.ofDigitChars 10 (NatOps.chars s.toList start len) 0 := by
  have hc : ∀ c ∈ NatOps.chars s.toList start len, c.isDigit = true := fun c hc =>
    hd c (List.mem_of_mem_drop (List.mem_of_mem_take hc))
  rw [parseBase, hof, readBI_spec s (fun c h => .inl (hd c h)) _ _ _ _ _ _ _ [] (invB_alloc _)
    (Nat.zero_le _) (fun _ _ => O.val_get_alloc _ _), Nat.add_sub_cancel_left, List.nil_append,
    ← NatOps.chars]
  congr 1
  apply List.filter_eq_self.2
  intro c h
  have := hc c h
  simp only [bne_iff_ne, ne_eq]
  rintro rfl
  exact absurd this (by decide)

/--
The limbs of a string of decimal digits that `String.isNat` accepts: from `k parseDC` digits by
divide and conquer (`NatOps.fromDec`, on the bytes of the digits, by chunks below `T` digits),
and below by chunks.
-/
@[expose, specialize] public def ofDecimalWith (parseDC T : Nat) (clean : Bool) (s : String) : A :=
  if O.k * parseDC ≤ s.utf8ByteSize then
    let t := if clean then s else digitString s
    toA (o.fromDec (parseBase ofA t) T t.utf8ByteSize)
  else readBI s s.utf8ByteSize 0 (O.alloc (s.utf8ByteSize / O.k + 2)) 0 O.chunk0 O.chunk0 0

public theorem ofDecimalWith_spec (hto : ∀ x, vA (toA x) = o.val x)
    (hof : ∀ a, o.val (ofA a) = vA a) (parseDC T : Nat) (clean : Bool) (s : String)
    (h : s.isNat = true) (hc : clean = true → '_' ∉ s.toList) :
    s.toNat? = some (vA (ofDecimalWith o toA ofA parseDC T clean s)) := by
  rw [String.toNat?_eq_some_ofDigitChars h, Option.some.injEq]
  have hd := (String.isNat_iff.1 h).2.1
  have ha : ∀ c ∈ s.toList, c.val ≤ 127 := fun c hc => isDigit_ascii (hd c hc)
  unfold ofDecimalWith
  split
  · dsimp only
    have ht : (if clean then s else digitString s).toList = s.toList.filter (· != '_') := by
      split
      · rename_i hcl
        have hn := hc hcl
        symm
        apply List.filter_eq_self.2
        intro c hc'
        simp only [bne_iff_ne, ne_eq]
        rintro rfl
        exact hn hc'
      · exact toList_digitString s ha
    generalize (if clean then s else digitString s) = t at ht ⊢
    have hdt : ∀ c ∈ t.toList, c.isDigit = true := by
      intro c hc
      rw [ht] at hc
      simp only [List.mem_filter, bne_iff_ne, ne_eq] at hc
      rcases hd c hc.1 with h' | h'
      · exact h'
      · exact absurd h' hc.2
    have hsz : t.utf8ByteSize = t.toList.length :=
      (bytes_ascii _ (fun c hc => isDigit_ascii (.inl (hdt c hc)))).1
    rw [hto, hsz, o.fromDec_spec (parseBase ofA t) T _
      (fun st ln _ => parseBase_spec o ofA hof _ hdt st ln), ht]
  · rw [readBI_spec s hd _ _ _ _ _ _ _ [] (invB_alloc _) (Nat.zero_le _)
      (fun _ _ => O.val_get_alloc _ _), Nat.sub_zero, List.drop_zero, List.nil_append,
      List.take_of_length_le (by rw [(bytes_ascii s ha).1]; exact Nat.le_refl _)]

end DC

end DecChunks

end MPN
