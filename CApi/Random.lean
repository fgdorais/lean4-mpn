/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Default
public import Random.Engine.MersenneTwister.MT19937

/-!
# Random numbers for the C API

The generators behind GMP's `gmp_randstate_t` (`CApi/c/lmpn.c`) and the functions that draw
integers from them: `mpz_urandomb`, `mpz_urandomm` and `mpz_rrandomb`. Each takes a generator,
owned so that it is updated in place, and gives back the updated one with its result.

* The Mersenne Twister MT19937 (`MT19937` of lean4-random, on `UInt32` words), for `gmp_randinit_default` and
  `gmp_randinit_mt`, kept as the reference implementation keeps it: a block of 624 words twisted
  all at once (`MT19937.twistBlock`) and read off two words to a limb. A seed below `2³²` starts it as the reference implementation's
  `init_genrand` does, so `gmp_randseed_ui(s, n)` gives the same 32-bit words as C++'s
  `std::mt19937(n)`; a larger seed starts it as the reference `init_by_array` does, from the
  seed's 32-bit words, least significant first.
* The linear congruential generators `X ↦ (a X + c) mod 2ᵐ` of `gmp_randinit_lc_2exp`, of which
  only the high half of each `X` is used, the low bits of `X` being less random.

The bits of a draw are the generator's words, the first one lowest. GMP's own generators are
seeded and read differently, so the numbers differ from GMP's for the same seed; GMP does not
promise its own sequences across versions either.
-/

set_option compiler.exportBorrowAnnotation true

namespace MPN.CApi.Random

open MPN W64
open Random.MersenneTwister

/-- The state of an MT19937 generator. -/
public abbrev MT := MT19937

/-- A generator of `gmp_randstate_t`. -/
public inductive Gen where
  /--
  The Mersenne Twister MT19937, in the form of the reference implementation
  (`MT19937.toBlock`): the block `data` of 624 words, already twisted, and the position `pos` of
  the next output in it, `624` when the block is due to be twisted. Twisting whole blocks at
  once is much faster than one word at a time.
  -/
  | mt (data : ScalarArray.UInt32Array) (size_data : data.size = 624) (pos : USize)
    (pos_le : pos.toNat ≤ 624)
  /--
  `X ↦ (a X + c) mod 2ᵐ`, giving the high `⌈m / 2⌉` bits of each new `X`; `m ≥ 1`.
  -/
  | lc (a c : MPN.Nat) (m : _root_.Nat) (x : MPN.Nat)

/-- Arithmetic on small `USize` values, which can't overflow. -/
local macro "usize_arith" : tactic =>
  `(tactic| (
    try simp only [USize.lt_iff_toNat_lt, USize.le_iff_toNat_le, USize.toNat_add,
      USize.toNat_sub, USize.toNat_ofNat] at *
    rcases System.Platform.numBits_eq with hb | hb <;> simp [hb] at * <;> lia))

/-- The generator of an MT19937 state. -/
public def Gen.ofMT (s : MT) : Gen :=
  let (v, p) := s.toBlock
  if hp : p ≤ 624 then
    .mt (.mk v.toArray) (by simp) p.toUSize (by
      simp only [Nat.toUSize_eq, USize.toNat_ofNat']
      rcases System.Platform.numBits_eq with hb | hb <;> simp [hb] <;> lia)
  else .mt (.mk v.toArray) (by simp) 624 (by usize_arith)

public instance : Inhabited Gen := ⟨.ofMT (MT19937.init 5489)⟩

/-! ## Seeding -/

/-- The reference `init_by_array` of MT19937, from the words `key` (not empty). -/
def initByArray (key : Array UInt32) : MT :=
  let n := 624
  let mt0 := (MT19937.init 19650218).toVector.toArray
  let mix (mt : Array UInt32) (i : _root_.Nat) (mult : UInt32) : UInt32 :=
    let p := mt[i - 1]!
    mt[i]! ^^^ (p ^^^ (p >>> 30)) * mult
  -- The first loop: `max n key.size` steps, `i` from 1 wrapping to 1, `j` cycling over `key`.
  let (mt, i) := Id.run do
    let mut mt := mt0
    let mut i := 1
    let mut j := 0
    for _ in [0:max n key.size] do
      mt := mt.set! i (mix mt i 1664525 + key[j]! + j.toUInt32)
      i := i + 1
      j := j + 1
      if i ≥ n then
        mt := mt.set! 0 mt[n - 1]!
        i := 1
      if j ≥ key.size then j := 0
    return (mt, i)
  let mt := Id.run do
    let mut mt := mt
    let mut i := i
    for _ in [0:n - 1] do
      mt := mt.set! i (mix mt i 1566083941 - i.toUInt32)
      i := i + 1
      if i ≥ n then
        mt := mt.set! 0 mt[n - 1]!
        i := 1
    return mt.set! 0 0x80000000
  if h : mt.size = 624 then MT19937.ofVector ⟨mt, h⟩ 0 else MT19937.init 5489

/-- The 32-bit words of `x`, least significant first, one at least. -/
def words32 (x : MPN.Nat) : Array UInt32 := Id.run do
  let l := x.limbs
  let mut w : Array UInt32 := #[]
  for i in [0:l.size] do
    let v := l[i]!
    w := w.push v.toUInt32 |>.push (v >>> 32).toUInt32
  while w.size > 1 && w.back! == 0 do w := w.pop
  return w

/-- MT19937 from a seed. -/
public def seedMT (seed : MPN.Nat) : MT :=
  let w := words32 seed
  if w.size ≤ 1 then MT19937.init w[0]! else initByArray w

/-- The generator `g`, started again from `|seed|`. -/
@[export lmpn_r_seed] public def seed (g : Gen) (seed : @& MPN.Int) : Gen :=
  match g with
  | .mt .. => .ofMT (seedMT seed.natAbs)
  | .lc a c m _ => .lc a c m (seed.natAbs.lowBits m)

/-! ## Generators -/

/-- MT19937 seeded with 5489, the reference implementation's default. -/
@[export lmpn_r_mt] public def mtDefault (_ : Unit) : Gen := .ofMT (MT19937.init 5489)

/-- `X ↦ (a X + c) mod 2ᵐ` for `a = |a|`, from `X = 0`; `m = 0` is taken as `m = 1`. -/
@[export lmpn_r_lc] public def lc (a : @& MPN.Int) (c : UInt64) (m : UInt64) : Gen :=
  let m := max m.toNat 1
  .lc (a.natAbs.lowBits m) (MPN.Nat.ofNat c.toNat |>.lowBits m) m 0

/--
A linear congruential generator giving `size` bits at least per step, like
`gmp_randinit_lc_2exp_size`, for `size ≤ 64`: modulo `2⁶⁴` with Knuth's MMIX multiplier up to
32 bits, modulo `2¹²⁸` with L'Ecuyer's multiplier (also PCG's) above. `none` above 64 bits.
-/
@[export lmpn_r_lc_size] public def lcSize (size : UInt64) : Option Gen :=
  if size ≤ 32 then
    some (.lc (.ofNat 6364136223846793005) (.ofNat 1442695040888963407) 64 0)
  else if size ≤ 64 then
    some (.lc (.ofNat (2549297995355413924 * 2 ^ 64 + 4865540595714422341))
      (.ofNat 1442695040888963407) 128 0)
  else none

/-! ## Drawing bits -/

/-- Puts the low `k ≤ 64` bits of `w` (the rest zero) at bit `pos` of `out`. -/
@[inline] def put (out : ScalarArray.UInt64Array) (pos : _root_.Nat) (w : UInt64) :
    ScalarArray.UInt64Array :=
  let i := pos / 64
  let s := (pos % 64).toUInt64
  let out := out.set! i (out.get! i ||| (w <<< s))
  if s = 0 then out else out.set! (i + 1) (out.get! (i + 1) ||| (w >>> (64 - s)))

/-- The low `k` bits of `w`. -/
@[inline] def low (w : UInt64) (k : _root_.Nat) : UInt64 :=
  if k ≥ 64 then w else w &&& ((1 <<< k.toUInt64) - 1)

/--
Fills bits `pos` to `n` of `out` from the linear congruential generator `X ↦ (a X + c) mod 2ᵐ`,
by whole steps of it (the bits past `n` go to the slack limb of `out` or nowhere); `fuel` bounds
the number of steps.
-/
def fillLC (out : ScalarArray.UInt64Array) (pos n : _root_.Nat) (a c : MPN.Nat) (m : _root_.Nat)
    (x : MPN.Nat) : (fuel : _root_.Nat) → ScalarArray.UInt64Array × MPN.Nat
  | 0 => (out, x)
  | fuel + 1 =>
    if pos ≥ n then (out, x) else
      let x := (a * x + c).lowBits m
      let h := (m + 1) / 2
      let v := (x >>> (m - h)).limbs
      let out := Id.run do
        let mut out := out
        for j in [0:(h + 63) / 64] do
          if pos + 64 * j < n then
            out := put out (pos + 64 * j) (low (v.getD j 0) (h - 64 * j))
        return out
      fillLC out (pos + h) n a c m x fuel

/-! ### The Mersenne Twister by limbs -/

/--
The next output of MT19937 (block `d`, position `p`) with the new block and position: the
tempered word at `p`, twisting the block first if `p = 624`.
-/
@[inline] def mtWord (d : ScalarArray.UInt32Array) (h : d.size = 624) (p : USize)
    (hp : p.toNat ≤ 624) :
    UInt32 × { d : ScalarArray.UInt32Array // d.size = 624 } × { p : USize // p.toNat ≤ 624 } :=
  if hp' : p < 624 then
    (MT19937.temper (d.uget p (by usize_arith)), ⟨d, h⟩, ⟨p + 1, by usize_arith⟩)
  else
    let ⟨d, h⟩ := MT19937.twistBlock d h
    (MT19937.temper (d.uget 0 (by usize_arith)), ⟨d, h⟩, ⟨1, by usize_arith⟩)

/--
Pushes `c` limbs onto `out`, each made of the tempered words `j` and `j + 1` of `d`, the first
one low, for `j` from `j` on by 2; `j + 2 c ≤ 624`.
-/
def mtEmit (d : ScalarArray.UInt32Array) (h : d.size = 624) (out : ScalarArray.UInt64Array)
    (j c : USize) : ScalarArray.UInt64Array :=
  if hj : 0 < c ∧ j < 623 then
    have hj : j.toNat < 623 := by usize_arith
    let x := MT19937.temper (d.uget j (by usize_arith))
    let y := MT19937.temper (d.uget (j + 1) (by usize_arith))
    mtEmit d h (out.push (x.toUInt64 ||| y.toUInt64 <<< 32)) (j + 2) (c - 1)
  else out
termination_by 624 - j.toNat
decreasing_by simp_wf; usize_arith

/--
Pushes `k` limbs onto `out`, each from two outputs of MT19937 (block `d`, position `p`), the
first one low, and then the low half of one more limb from one output if `half`. The limbs within
a block are read off in one loop.
-/
def mtLimbs (d : ScalarArray.UInt32Array) (h : d.size = 624) (p : USize) (hp : p.toNat ≤ 624)
    (out : ScalarArray.UInt64Array) (half : Bool) (k : _root_.Nat) :
    ScalarArray.UInt64Array × Gen :=
  if hk : k = 0 then
    if half then
      let (x, ⟨d, h⟩, ⟨p, hp⟩) := mtWord d h p hp
      (out.push x.toUInt64, .mt d h p hp)
    else (out, .mt d h p hp)
  else
    let (⟨d, h⟩, ⟨p, hp⟩) : { d : ScalarArray.UInt32Array // d.size = 624 } ×
        { p : USize // p.toNat ≤ 624 } :=
      if p = 624 then (MT19937.twistBlock d h, ⟨0, by usize_arith⟩) else (⟨d, h⟩, ⟨p, hp⟩)
    if hp' : p < 623 then
      -- `m ≥ 1` limbs from words `p` to `p + 2 m - 1` of this block.
      let m := min k ((624 - p.toNat) / 2)
      have hm : 0 < m := by
        simp only [USize.lt_iff_toNat_lt] at hp'
        simp at hp'; lia
      let out := mtEmit d h out p m.toUSize
      mtLimbs d h (p + (2 * m).toUSize) (by
        simp only [USize.lt_iff_toNat_lt] at hp'
        rcases System.Platform.numBits_eq with hb | hb <;>
          simp [hb, USize.toNat_add, Nat.toUSize_eq] at hp' ⊢ <;> lia) out half (k - m)
    else
      let (x, ⟨d, h⟩, ⟨p, hp⟩) := mtWord d h p hp
      let (y, ⟨d, h⟩, ⟨p, hp⟩) := mtWord d h p hp
      mtLimbs d h p hp (out.push (x.toUInt64 ||| y.toUInt64 <<< 32)) half (k - 1)
termination_by k
decreasing_by all_goals lia

/-- `n` bits from `g`, as limbs, least significant first, with one zero limb at the end. -/
@[inline] def fill (g : Gen) (n : _root_.Nat) : ScalarArray.UInt64Array × Gen :=
  match g with
  | .mt d h p hp =>
    -- `⌈n / 32⌉` outputs, two to a limb.
    let n' := n.toUInt64
    let words := (n' + 31) >>> 5
    let (out, g) := mtLimbs d h p hp
      (ScalarArray.UInt64Array.emptyWithCapacity ((n' + 127) >>> 6).toNat)
      (words &&& 1 = 1) (words >>> 1).toNat
    -- The bits of the last limb past `n` cleared.
    let r := n' &&& 63
    let i := out.usize - 1
    let out := if h : r ≠ 0 ∧ i.toNat < out.size then
        out.uset i (out.uget i h.2 &&& ((1 <<< r) - 1)) (by simpa using h.2)
      else out
    (out.push 0, g)
  | .lc a c m x =>
    let size := (n + 63) / 64
    let (out, x) := fillLC (ScalarArray.UInt64Array.replicate (size + 1) 0) 0 n a c m x
      (n / max ((m + 1) / 2) 1 + 1)
    let out := out.set! size 0
    let out := if n % 64 = 0 then out else out.set! (size - 1) (low (out.get! (size - 1)) (n % 64))
    (out, .lc a c m x)

/-- A natural number below `2ⁿ` from `g`, like `mpz_urandomb`. -/
@[inline] public def bitsNat (g : Gen) (n : _root_.Nat) : MPN.Nat × Gen :=
  let (out, g) := fill g n
  (GNat.ofLimbs (Limbs64.norm out) (Limbs64.isTrim_norm out), g)

@[export lmpn_r_urandomb] public def urandomb (g : Gen) (n : UInt64) : MPN.Int × Gen :=
  let (x, g) := bitsNat g n.toNat
  (.nonneg x, g)

/-- A natural number below `m > 0` from `g` by rejection, falling back to `mod m` after 64 tries. -/
def belowLoop (g : Gen) (m : MPN.Nat) (b : _root_.Nat) : (tries : _root_.Nat) → MPN.Nat × Gen
  | 0 => let (x, g) := bitsNat g b; (x % m, g)
  | tries + 1 =>
    let (x, g) := bitsNat g b
    if GNat.blt x m then (x, g) else belowLoop g m b tries

/-- Whether the limbs of `l` below `i` are all zero. -/
def zeroBelow (l : ScalarArray.UInt64Array) : (i : _root_.Nat) → Bool
  | 0 => true
  | i + 1 => l.get! i == 0 && zeroBelow l i

/-- Whether `m > 0` is a power of two. -/
def isPow2 (m : MPN.Nat) : Bool :=
  let l := m.limbs
  let t := l.get! (l.size - 1)
  t &&& (t - 1) == 0 && zeroBelow l (l.size - 1)

/-- A natural number below `|m|` from `g`, uniformly, like `mpz_urandomm`; `0` for `m = 0`. -/
@[export lmpn_r_urandomm] public def urandomm (g : Gen) (m : @& MPN.Int) : MPN.Int × Gen :=
  let m := m.natAbs
  if m.isZero then (0, g) else
    -- The bit length of `m - 1`.
    let b := if isPow2 m then m.log2 else m.log2 + 1
    let (x, g) := belowLoop g m b 64
    (.nonneg x, g)

/-- Sets the limbs `i` to `j - 1` of `out` to all ones. -/
def onesLoop (out : ScalarArray.UInt64Array) (i j : USize) : ScalarArray.UInt64Array :=
  if hi : i < j then
    have : (i + 1).toNat = i.toNat + 1 := by
      have := USize.toNat_lt_size j
      simp only [USize.lt_iff_toNat_lt] at hi
      rw [USize.toNat_add_of_lt (by simp; lia)]; simp
    let out := if h : i.toNat < out.size then out.uset i (-1) h else out
    onesLoop out (i + 1) j
  else out
termination_by j.toNat - i.toNat
decreasing_by simp only [USize.lt_iff_toNat_lt] at hi; lia

/-- Sets bits `lo` to `hi` of `out`, whose bits there are zero. -/
def setOnes (out : ScalarArray.UInt64Array) (lo hi : _root_.Nat) : ScalarArray.UInt64Array :=
  if hi ≤ lo then out else
    let i := lo / 64
    let j := (hi - 1) / 64
    let a := (lo % 64).toUInt64
    if i = j then out.set! i (out.get! i ||| low (-1) (hi - lo) <<< a) else
      let out := out.set! i (out.get! i ||| (-1 : UInt64) <<< a)
      let out := onesLoop out (i + 1).toUSize j.toUSize
      out.set! j (out.get! j ||| low (-1) (hi - 64 * j))

/-- `r < 64` bits from `g` as a word, as `bitsNat g r` gives them. -/
def bitsWord (g : Gen) (r : _root_.Nat) : UInt64 × Gen :=
  match g with
  | .mt d h p hp =>
    if r = 0 then (0, .mt d h p hp) else
      let (x, ⟨d, h⟩, ⟨p, hp⟩) := mtWord d h p hp
      if r ≤ 32 then (low x.toUInt64 r, .mt d h p hp) else
        let (y, ⟨d, h⟩, ⟨p, hp⟩) := mtWord d h p hp
        (low (x.toUInt64 ||| y.toUInt64 <<< 32) r, .mt d h p hp)
  | g => let (x, g) := bitsNat g r; (x.toNat.toUInt64, g)

/-- Alternating runs of ones and zeros from bit `p` down, run lengths in `[1, 2ʳ]`, `r < 64`. -/
def runsLoop (out : ScalarArray.UInt64Array) (p r : _root_.Nat) (ones : Bool) (g : Gen) :
    ScalarArray.UInt64Array × Gen :=
  if _hp : p = 0 then (out, g) else
    let (l, g) := bitsWord g r
    let len := min (l.toNat + 1) p
    let out := if ones then setOnes out (p - len) p else out
    runsLoop out (p - len) r (!ones) g
termination_by p
decreasing_by
  have : 0 < min (l.toNat + 1) p := Nat.lt_min.2 ⟨Nat.succ_pos _, Nat.pos_of_ne_zero _hp⟩
  omega

/--
A number of exactly `n` bits, in `[2ⁿ⁻¹, 2ⁿ)`, with long runs of ones and zeros, like
`mpz_rrandomb`; `0` for `n = 0`. The runs alternate from a run of ones at the top, each of a
length up to `2^⌊log₂ n⌋` drawn from `g`.
-/
@[export lmpn_r_rrandomb] public def rrandomb (g : Gen) (n : UInt64) : MPN.Int × Gen :=
  let n := n.toNat
  let (out, g) := runsLoop (ScalarArray.UInt64Array.replicate ((n + 63) / 64) 0) n n.log2 true g
  (.nonneg (GNat.ofLimbs (Limbs64.norm out) (Limbs64.isTrim_norm out)), g)

end MPN.CApi.Random
