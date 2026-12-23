/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.Default
public import Batteries.Data.Random.MersenneTwister
import all Batteries.Data.Random.MersenneTwister

/-!
# Random numbers for the C API

The generators behind GMP's `gmp_randstate_t` (`CApi/c/lmpn.c`) and the functions that draw
integers from them: `mpz_urandomb`, `mpz_urandomm` and `mpz_rrandomb`. Each takes a generator,
owned so that it is updated in place, and gives back the updated one with its result.

* The Mersenne Twister MT19937 (Batteries' `mt19937`), for `gmp_randinit_default` and
  `gmp_randinit_mt`. A seed below `2³²` starts it as the reference implementation's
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
open Batteries.Random.MersenneTwister

/-- The state of an MT19937 generator. -/
public abbrev MT := State mt19937

/-- A generator of `gmp_randstate_t`. -/
public inductive Gen where
  /-- The Mersenne Twister MT19937. -/
  | mt (s : MT)
  /--
  `X ↦ (a X + c) mod 2ᵐ`, giving the high `⌈m / 2⌉` bits of each new `X`; `m ≥ 1`.
  -/
  | lc (a c : MPN.Nat) (m : _root_.Nat) (x : MPN.Nat)

public instance : Inhabited Gen := ⟨.mt (mt19937.init 5489)⟩

/-! ## Seeding -/

/-- The reference `init_by_array` of MT19937, from the words `key` (not empty). -/
def initByArray (key : Array UInt32) : MT :=
  let n := 624
  let mt0 := (mt19937.init 19650218).data.toArray
  let mix (mt : Array (BitVec 32)) (i : _root_.Nat) (mult : BitVec 32) : BitVec 32 :=
    let p := mt[i - 1]!
    mt[i]! ^^^ (p ^^^ (p >>> 30)) * mult
  -- The first loop: `max n key.size` steps, `i` from 1 wrapping to 1, `j` cycling over `key`.
  let (mt, i) := Id.run do
    let mut mt := mt0
    let mut i := 1
    let mut j := 0
    for _ in [0:max n key.size] do
      mt := mt.set! i (mix mt i 1664525 + BitVec.ofNat 32 key[j]!.toNat + BitVec.ofNat 32 j)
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
      mt := mt.set! i (mix mt i 1566083941 - BitVec.ofNat 32 i)
      i := i + 1
      if i ≥ n then
        mt := mt.set! 0 mt[n - 1]!
        i := 1
    return mt.set! 0 0x80000000
  if h : mt.size = 624 then ⟨⟨mt, h⟩, 0, by decide⟩ else mt19937.init 5489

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
  if w.size ≤ 1 then mt19937.init (BitVec.ofNat 32 (w[0]!.toNat)) else initByArray w

/-- The generator `g`, started again from `|seed|`. -/
@[export lmpn_r_seed] public def seed (g : Gen) (seed : @& MPN.Int) : Gen :=
  match g with
  | .mt _ => .mt (seedMT seed.natAbs)
  | .lc a c m _ => .lc a c m (seed.natAbs.lowBits m)

/-! ## Generators -/

/-- MT19937 seeded with 5489, the reference implementation's default. -/
@[export lmpn_r_mt] public def mtDefault (_ : Unit) : Gen := .mt (mt19937.init 5489)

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
Fills bits `pos` to `n` of `out` from the generator, by whole steps of it (the bits past `n` go
to the slack limb of `out` or nowhere); `fuel` bounds the number of steps.
-/
def fillLoop (out : ScalarArray.UInt64Array) (pos n : _root_.Nat) (g : Gen) :
    (fuel : _root_.Nat) → ScalarArray.UInt64Array × Gen
  | 0 => (out, g)
  | fuel + 1 =>
    if pos ≥ n then (out, g) else
    match g with
    | .mt s =>
      let (w, s) := s.next
      fillLoop (put out pos w.toNat.toUInt64) (pos + 32) n (.mt s) fuel
    | .lc a c m x =>
      let x := (a * x + c).lowBits m
      let h := (m + 1) / 2
      let v := (x >>> (m - h)).limbs
      let out := Id.run do
        let mut out := out
        for j in [0:(h + 63) / 64] do
          if pos + 64 * j < n then
            out := put out (pos + 64 * j) (low (v.getD j 0) (h - 64 * j))
        return out
      fillLoop out (pos + h) n (.lc a c m x) fuel

/-- The step size of `g` in bits. -/
def stepBits : Gen → _root_.Nat
  | .mt _ => 32
  | .lc _ _ m _ => (m + 1) / 2

/-- `n` bits from `g`, as limbs, least significant first, with one zero limb at the end. -/
def fill (g : Gen) (n : _root_.Nat) : ScalarArray.UInt64Array × Gen :=
  let size := (n + 63) / 64
  let out := ScalarArray.UInt64Array.replicate (size + 1) 0
  let (out, g) := fillLoop out 0 n g (n / max (stepBits g) 1 + 1)
  let out := out.set! size 0
  let out := if n % 64 = 0 then out else out.set! (size - 1) (low (out.get! (size - 1)) (n % 64))
  (out, g)

/-- A natural number below `2ⁿ` from `g`, like `mpz_urandomb`. -/
public def bitsNat (g : Gen) (n : _root_.Nat) : MPN.Nat × Gen :=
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

/-- A natural number below `|m|` from `g`, uniformly, like `mpz_urandomm`; `0` for `m = 0`. -/
@[export lmpn_r_urandomm] public def urandomm (g : Gen) (m : @& MPN.Int) : MPN.Int × Gen :=
  let m := m.natAbs
  if m.isZero then (0, g) else
    let b := if m.isOne then 0 else (m.subW 1).log2 + 1
    let (x, g) := belowLoop g m b 64
    (.nonneg x, g)

/-- Sets bits `lo` to `hi` of `out`. -/
def setOnes (out : ScalarArray.UInt64Array) (lo hi : _root_.Nat) : ScalarArray.UInt64Array :=
    Id.run do
  let mut out := out
  for i in [lo / 64:(hi + 63) / 64] do
    let a := max lo (64 * i) - 64 * i
    let b := min hi (64 * i + 64) - 64 * i
    let ones : UInt64 := low (-1) (b - a) <<< a.toUInt64
    out := out.set! i (out.get! i ||| ones)
  return out

/-- Alternating runs of ones and zeros from bit `p` down, run lengths in `[1, 2ʳ]`. -/
def runsLoop (out : ScalarArray.UInt64Array) (p r : _root_.Nat) (ones : Bool) (g : Gen) :
    ScalarArray.UInt64Array × Gen :=
  if _hp : p = 0 then (out, g) else
    let (l, g) := bitsNat g r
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
