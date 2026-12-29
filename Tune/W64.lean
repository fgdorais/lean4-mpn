/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import MPN64
import Tune.Harness
import Tune.Shared

/-!
# Threshold tuning

`lake exe tune` measures where each algorithm starts to beat the ones below it on this machine,
like GMP's `tuneup`, and prints the `Config` it finds together with the options that compile it
into the library: for a project that requires it, and on the command line. Pinning it to one
core, for example with `taskset -c 2`, gives steadier results; `--verbose` prints the timings.

Each threshold is found by running the same dispatcher with two configurations: one where the
method starts at the size being measured, and one where it never starts. The products below that
size use the methods below it either way, so the two differ by one step of the method, as in
GMP's `tuneup`. The thresholds are tuned in order, each with the ones found before it.

`lake exe tune64 curve [threshold…]` prints instead the cost of a grid of values of each threshold
over the sizes it affects (see "Cost curves" below), for `scripts/tune_curves.py`.
-/

open ScalarArray MPN MPN.W64

namespace Tune

/-- A constant-time check of a result. -/
def checkArr (a : UInt64Array) : UInt64 := checkA a

/-- Pseudorandom operands of `m` and `n` limbs. -/
def operands (m n : Nat) : UInt64Array × UInt64Array := (sample m 1, sample n 2)

/-! ## Division, gcd and decimal strings -/

/--
A normalized division of `2 n` by `n` limbs: `V` with its top bit set, and `U < V βⁿ` with the top
bit of its top limb clear.
-/
def divOperands (n : Nat) : UInt64Array × UInt64Array :=
  let v : UInt64Array := sample n 2
  let u : UInt64Array := sample (2 * n) 1
  (u.set! (2 * n - 1) (u[2 * n - 1]! &&& 0x7FFFFFFFFFFFFFFF),
    v.set! (n - 1) (v[n - 1]! ||| 0x8000000000000000))

/--
Tunes `div32Recip`: where schoolbook division of `2 n` by `n` limbs with GMP's 3-by-2 steps with a
precomputed reciprocal beats the steps by the hardware divider, or `1000000`, never, if it does
not win up to 512 limbs.
-/
def tuneDiv32Recip (log : Bool) : IO Nat := medianOf 3 do
  let div (t : USize) (a b : UInt64Array) : UInt64Array :=
    (divRemWith t a.toUSlice b.toUSlice).1
  match ← crossoverOn (div 4294967295) (fun n => div n.toUSize) checkArr divOperands
      [4, 6, 8, 12, 16, 24, 32, 40, 48, 56, 64, 80, 96, 128, 192, 256, 384, 512] 3 log with
  | some n =>
    if log then IO.println s!"  found {n}"
    return n
  | none =>
    if log then IO.println "  the hardware divider always won"
    return 1000000

/--
Tunes `div1Recip`: where division by a normalized limb with Möller and Granlund's steps with a
precomputed reciprocal beats the hardware divider, or `1000000`, never, if it does not win up to
512 limbs.
-/
def tuneDiv1Recip (log : Bool) : IO Nat := medianOf 3 do
  let div1 (t : USize) (a _ : UInt64Array) : UInt64Array × UInt64 :=
    divRem1With t 4294967295 (UInt64Array.replicate a.size 0).toUSlice a.toUSlice
      0xF123456789ABCDEF
  match ← crossoverOn (div1 4294967295) (fun n => div1 n.toUSize)
      (fun p => p.2 + p.1.size.toUInt64)
      (fun n => operands n n) [2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512]
      3 log with
  | some n =>
    if log then IO.println s!"  found {n}"
    return n
  | none =>
    if log then IO.println "  the hardware divider always won"
    return 1000000

/-- `n` pseudorandom limbs as a number. -/
def sampleNat (n seed : Nat) : MPN.W64.Nat :=
  MPN.W64.Nat.ofLimbs (Limbs64.norm (sample (A := UInt64Array) n seed)) (Limbs64.isTrim_norm _)

/--
Tunes `sqrtRootBase`: the largest root, in limbs, that Zimmermann's recursion finishes in place
(`SqrtIn.sqrtRemIn`) in the square root without its remainder, from where one level of the
recursion on numbers on roots of `n` limbs, in place below, beats the recursion in place on the
whole root. It leaves `sqrtBase` alone: that one also sets how far `sqrtRem` runs in place, which
only its cost curve and a build of the library measure.
-/
def tuneSqrtRootBase (log : Bool) : IO Nat := medianOf 3 do
  match ← crossoverOn (fun x (_ : MPN.W64.Nat) => MPN.W64.Nat.sqrtWith 1 never x)
      (fun n x _ => MPN.W64.Nat.sqrtWith 1 (n - 1) x) (fun r => checkArr r.limbs)
      (fun n => (sampleNat (2 * n) 1, sampleNat (2 * n) 1))
      [64, 128, 192, 256, 384, 512, 768, 1024, 1280, 1536, 2048, 3072] 3 log with
  | some n =>
    if log then IO.println s!"  found {n}"
    return n - 1
  | none =>
    IO.eprintln "warning: one level of Zimmermann's recursion never won up to 3072 limbs; using 3072"
    return 3072

/--
Tunes `sqrtZimmermann`: the size of the root, in limbs, from which Zimmermann's recursion, down to
roots of `T` limbs, beats Newton's iteration.
-/
def tuneSqrtZimmermann (T : Nat) (log : Bool) : IO Nat := medianOf 3 do
  match ← crossoverOn (fun x (_ : MPN.W64.Nat) => MPN.W64.Nat.sqrtWith never T x)
      (fun _ x _ => MPN.W64.Nat.sqrtWith 1 T x) (fun r => checkArr r.limbs)
      (fun n => (sampleNat (2 * n) 1, sampleNat (2 * n) 1))
      [1, 2, 3, 4, 6, 8, 12, 16, 20, 24, 32, 40, 48, 64, 80, 96, 128, 192, 256] 3 log with
  | some n =>
    if log then IO.println s!"  found {n}"
    return n
  | none =>
    IO.eprintln "warning: Zimmermann's recursion never won up to 256 limbs; using 256"
    return 256

/--
Tunes `div1Unnorm`: where division by an unnormalized limb with the steps with the reciprocal,
after a shift, beats the hardware divider, or `1000000`, never, if it does not win up to 512 limbs.
-/
def tuneDiv1Unnorm (log : Bool) : IO Nat := medianOf 3 do
  let div1 (tu : USize) (a _ : UInt64Array) : UInt64Array × UInt64 :=
    divRem1With 4294967295 tu (UInt64Array.replicate a.size 0).toUSlice a.toUSlice
      0x0123456789ABCDEF
  match ← crossoverOn (div1 4294967295) (fun n => div1 n.toUSize)
      (fun p => p.2 + p.1.size.toUInt64) (fun n => operands n n)
      [2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512] 3 log with
  | some n =>
    if log then IO.println s!"  found {n}"
    return n
  | none =>
    if log then IO.println "  the hardware divider always won"
    return 1000000

def tuneGcdHalf (log : Bool) : IO Nat :=
  tune "half-gcd" (gcdWith never) gcdWith checkArr (fun n => operands n n) (range 256 4096 128)
    (confirm := 2) (log := log)

def tuneStrDC (log : Bool) : IO Nat :=
  tune "writing by divide and conquer" (fun a _ => toDecimalWith never a)
    (fun n a _ => toDecimalWith n a) (·.utf8ByteSize.toUInt64) (fun n => operands n n)
    (range 8 200 4) (log := log)

/-- Tunes `parseDC` on strings of `19 n` digits. -/
def tuneParseDC (log : Bool) : IO Nat :=
  let digits (n : Nat) : String :=
    String.ofList ((List.range (19 * n)).map fun i => Char.ofNat (48 + (i * 7 + i / 3) % 10))
  tune "reading by divide and conquer" (fun s (_ : String) => ofDecimalWith never s)
    (fun n s _ => ofDecimalWith n s) (fun r => checkArr (r.getD (.replicate 1 0)))
    (fun n => (digits n, digits n)) (range 64 2048 64) (log := log)

/--
The times of reading `19 n` digits by the base case alone and by divide and conquer with leaves of
`T` digits, for tuning `parseBaseSize` and `parseDC` together: `tune64 parse`.
-/
def parseTable : IO Unit := do
  let digits (n : Nat) : String :=
    String.ofList ((List.range (19 * n)).map fun i => Char.ofNat (48 + (i * 7 + i / 3) % 10))
  let leaves := [1200, 2400, 4800, 7200, 9600, 14400, 19200, 28800]
  IO.println s!"limbs base {" ".intercalate (leaves.map toString)} (µs)"
  for n in [1024, 1536, 2048, 2560, 3072, 4096, 6144, 8192] do
    let s := digits n
    let check := fun (r : Option UInt64Array) => checkArr (r.getD (.replicate 1 0))
    let base ← timeOp (fun s (_ : String) => ofDecimalWithT never parseBaseSize s) check s s
    let mut row := s!"{n} {base.toFloat / 1000}"
    for T in leaves do
      let t ← timeOp (fun s (_ : String) => ofDecimalWithT 1 T s) check s s
      row := row ++ s!" {t.toFloat / 1000}"
    IO.println row

/--
The times of writing the digits of `n` limbs by the base case alone and by divide and conquer
with leaves of `T` limbs, for tuning `decBaseSize` and `strDC` together: `tune64 strTable`.
-/
def strTable : IO Unit := do
  let leaves := [8, 12, 16, 24, 32, 48, 64]
  IO.println s!"limbs base {" ".intercalate (leaves.map toString)} (µs)"
  for n in [32, 40, 48, 56, 64, 80, 96, 128, 256, 1024, 4096] do
    let (a, _) := operands n n
    let base ← timeOp (fun a (_ : UInt64Array) => toDecimalWith never a)
      (·.utf8ByteSize.toUInt64) a a
    let mut row := s!"{n} {base.toFloat / 1000}"
    for T in leaves do
      let t ← timeOp (fun a (_ : UInt64Array) =>
        DecChunks.toDecimalWith ops64 id id 1 T a) (·.utf8ByteSize.toUInt64) a a
      row := row ++ s!" {t.toFloat / 1000}"
    IO.println row

/-! ## Cost curves

`tune64 curve` times the whole operation, through the library's dispatchers, for a grid of values
of each threshold, the others at the library's values, at sizes around the grid: a curve of the
cost of each value. Where the crossovers above compare one step of a method, a curve shows what a
value costs over the sizes it affects, so curves from several machines can be combined into the
value whose worst slowdown over the machines is least (`scripts/tune_curves.py`), for thresholds
that suit every platform without its own. Each line is `curve <threshold> <size> <value> <ns>`.
-/

/-- A threshold's curve: the time of the operation with value `v` at size `n`, in nanoseconds. -/
structure Curve where
  name : String
  /-- The library's value, the center of the grid. -/
  dflt : Nat
  /-- The least value, below which the threshold is invalid or meaningless. -/
  least : Nat := 1
  time : Nat → Nat → IO Nat

/-- `v` rounded to a multiple of 8 from 64 on, at least `m`. -/
def roundV (m v : Nat) : Nat := max m (if v < 64 then v else (v + 4) / 8 * 8)

/-- The values of a curve: from a sixth to twice the library's value, which is one of them. -/
def Curve.values (c : Curve) : List Nat :=
  (([1, 2, 4, 5, 7, 9, 12].map fun k => roundV c.least (c.dflt * k / 6)).insert c.dflt
    |>.mergeSort).eraseDups

/-- Ten sizes in geometric progression from the least value to one and a half times the largest. -/
def Curve.sizes (c : Curve) : List Nat :=
  let vs := c.values
  let lo := max 2 (vs.foldl min vs.head!)
  let hi := 3 * vs.foldl max 0 / 2
  ((List.range 10).map fun i =>
    roundV 2 (Float.toUInt64 (lo.toFloat * (hi.toFloat / lo.toFloat) ^ (i.toFloat / 9))).toNat
    ).eraseDups

/-- The time of `f a b` for the curves: the median of seven trials of at least 4 ms. -/
def timeC {α β : Type} (f : α → α → β) (check : β → UInt64) (a b : α) : IO Nat :=
  timeOp f check a b (trials := 7) (minNs := 4_000_000)

/-- The product of `a` and `b` by the library's dispatcher with `cfg`. -/
def mulC (cfg : Dispatch.MulConfig) (a b : UInt64Array) : UInt64Array :=
  Dispatch.mul cfg (UInt64Array.replicate (a.size + b.size) 0) 0 a 0 a.size b 0 b.size

/-- The square of `a` by the library's dispatcher with `cfg`. -/
def sqrC (cfg : Dispatch.MulConfig) (a _ : UInt64Array) : UInt64Array :=
  Dispatch.sqr cfg (UInt64Array.replicate (2 * a.size) 0) 0 a 0 a.size

/-- The library's thresholds of products with the one named `k` set to `v`, if it is one. -/
def setMul (c : Dispatch.MulConfig) (k : String) (v : Nat) : Option Dispatch.MulConfig :=
  match k with
  | "mulKaratsuba" => some { c with mulKaratsuba := max 4 v, four_le_mulKaratsuba := by lia }
  | "mulToom3" => some { c with mulToom3 := max 12 v, twelve_le_mulToom3 := by lia }
  | "mulToom32" => some { c with mulToom32 := max 12 v, twelve_le_mulToom32 := by lia }
  | "mulToom42" => some { c with mulToom42 := max 12 v, twelve_le_mulToom42 := by lia }
  | "mulToom4" => some { c with mulToom4 := max 32 v, thirtytwo_le_mulToom4 := by lia }
  | "mulToom43" => some { c with mulToom43 := max 32 v, thirtytwo_le_mulToom43 := by lia }
  | "mulToom6" => some { c with mulToom6 := max 32 v, thirtytwo_le_mulToom6 := by lia }
  | "mulToom8" => some { c with mulToom8 := max 64 v, sixtyfour_le_mulToom8 := by lia }
  | "mulFFT" => some { c with mulFFT := v }
  | "mulFFTUnbal" => some { c with mulFFTUnbal := v }
  | "mulFFTMin" => some { c with mulFFTMin := v }
  | "mulUnbalanced" => some { c with mulUnbalanced := max 1 v, one_le_mulUnbalanced := by lia }
  | "mulChunkMax" => some { c with mulChunkMax := v }
  | "mulNTT" => some { c with mulNTT := v }
  | "sqrKaratsuba" => some { c with sqrKaratsuba := max 4 v, four_le_sqrKaratsuba := by lia }
  | "sqrToom3" => some { c with sqrToom3 := max 12 v, twelve_le_sqrToom3 := by lia }
  | "sqrToom4" => some { c with sqrToom4 := max 32 v, thirtytwo_le_sqrToom4 := by lia }
  | "sqrToom6" => some { c with sqrToom6 := max 32 v, thirtytwo_le_sqrToom6 := by lia }
  | "sqrToom8" => some { c with sqrToom8 := max 64 v, sixtyfour_le_sqrToom8 := by lia }
  | "sqrFFT" => some { c with sqrFFT := v }
  | "sqrNTT" => some { c with sqrNTT := v }
  | _ => none

/--
A curve of a threshold of products or squares, on operands of `shape n` limbs at size `n`: by the
dispatcher with the library's thresholds but the one named `k`, set to each value.
-/
def mulCurve (k : String) (dflt least : Nat) (shape : Nat → Nat × Nat) (sqr := false) : Curve :=
  { name := k, dflt, least, time := fun v n => do
      let some cfg := setMul config.toMulConfig k v
        | throw (IO.userError s!"unknown threshold {k}")
      let (m, n) := shape n
      let (a, b) := operands m n
      if sqr then timeC (sqrC cfg) checkArr a a else timeC (mulC cfg) checkArr a b }

/-- A curve of a threshold of division at `2 n / n`, with the remainder or the quotient alone. -/
def divCurve (k : String) (dflt least : Nat)
    (set : Dispatch.DivConfig → Nat → Dispatch.DivConfig) (quotient := false) : Curve :=
  { name := k, dflt, least, time := fun v n => do
      let cfg := set config.toDivConfig v
      let (u, d) := divOperands n
      if quotient then
        timeC (fun u d => Dispatch.divQN ops64B cfg divBase64 u d d.size d.size) checkArr u d
      else
        timeC (fun u d => (Dispatch.divN ops64B cfg divBase64 u d d.size d.size).2) checkArr u d }

/-- The curves of the thresholds that suit a platform, in the order of `Config`. -/
def curves : List Curve :=
  let c := config
  let sq (n : Nat) := (n, n)
  [mulCurve "mulKaratsuba" c.mulKaratsuba 4 sq,
   mulCurve "mulToom3" c.mulToom3 12 sq,
   mulCurve "mulToom32" c.mulToom32 12 (fun n => (7 * n / 4, n)),
   mulCurve "mulToom42" c.mulToom42 12 (fun n => (7 * n / 2, n)),
   mulCurve "mulToom4" c.mulToom4 32 sq,
   mulCurve "mulToom43" c.mulToom43 32 (fun n => (8 * n / 5, n)),
   mulCurve "mulToom6" c.mulToom6 32 sq,
   mulCurve "mulToom8" c.mulToom8 64 sq,
   mulCurve "sqrKaratsuba" c.sqrKaratsuba 4 sq (sqr := true),
   mulCurve "sqrToom3" c.sqrToom3 12 sq (sqr := true),
   mulCurve "sqrToom4" c.sqrToom4 32 sq (sqr := true),
   mulCurve "sqrToom6" c.sqrToom6 32 sq (sqr := true),
   mulCurve "sqrToom8" c.sqrToom8 64 sq (sqr := true),
   mulCurve "mulFFT" c.mulFFT 64 sq,
   mulCurve "mulFFTUnbal" c.mulFFTUnbal 64 (fun n => (n, n / 2)),
   mulCurve "mulFFTMin" c.mulFFTMin 1 (fun n => (4 * c.mulFFT, n)),
   mulCurve "mulUnbalanced" c.mulUnbalanced 1 (fun n => (4 * n, n)),
   mulCurve "mulChunkMax" c.mulChunkMax 1 (fun n => (8 * n, n)),
   mulCurve "sqrFFT" c.sqrFFT 64 sq (sqr := true),
   mulCurve "mulNTT" c.mulNTT 1 sq,
   mulCurve "sqrNTT" c.sqrNTT 1 sq (sqr := true),
   divCurve "divDC" c.divDC 4 fun d v => { d with divDC := v },
   divCurve "divMu" c.divMu 4 fun d v => { d with divMu := v },
   divCurve "divQMu" c.divQMu 4 (fun d v => { d with divQMu := v }) (quotient := true),
   { name := "gcdHalf", dflt := c.gcdHalf, least := 64, time := fun v n => do
       let (a, b) := operands n n
       timeC (gcdWith v) checkArr a b },
   { name := "strDC", dflt := c.strDC, least := 33, time := fun v n => do
       let (a, _) := operands n n
       timeC (fun a (_ : UInt64Array) => toDecimalWith v a) (·.utf8ByteSize.toUInt64) a a },
   { name := "parseDC", dflt := c.parseDC, least := 64, time := fun v n => do
       let s := String.ofList
         ((List.range (19 * n)).map fun i => Char.ofNat (48 + (i * 7 + i / 3) % 10))
       let check := fun (r : Option UInt64Array) => checkArr (r.getD (.replicate 1 0))
       timeC (fun s (_ : String) => ofDecimalWith v s) check s s },
   { name := "sqrtRootBase", dflt := c.sqrtRootBase, least := 2, time := fun v n => do
       let x := sampleNat (2 * n) 1
       timeC (fun x (_ : MPN.W64.Nat) => MPN.W64.Nat.sqrtWith c.sqrtZimmermann v x)
         (fun r => checkArr r.limbs) x x }]

/-- Prints the curves of the thresholds named in `names`, or of all of them. -/
def printCurves (names : List String) : IO Unit := do
  for c in curves do
    if names.isEmpty || names.contains c.name then
      IO.println s!"# curve {c.name} default {c.dflt} values {c.values} sizes {c.sizes}"
      for n in c.sizes do
        for v in c.values do
          IO.println s!"curve {c.name} {n} {v} {← c.time v n}"
          (← IO.getStdout).flush

end Tune

open Tune in
public def main (args : List String) : IO UInt32 := do
  let log := args.contains "--verbose"
  if args.head? == some "curve" then
    printCurves args.tail
    return 0
  if args.contains "strTable" then
    strTable
    return 0
  if args.contains "parseTable" then
    parseTable
    return 0
  if args.contains "parseDC" then
    IO.println s!"parseDC: {← tuneParseDC log}"
    return 0
  if args.contains "div" then
    let dv ← tuneDiv (A := UInt64Array) ops64B divBase64 id checkArr log
    IO.println s!"divDC: {dv.divDC}, divMu: {dv.divMu}, divQMu: {dv.divQMu}"
    return 0
  if args.contains "gcdHalf" then
    IO.println s!"gcdHalf: {← tuneGcdHalf log}"
    return 0
  if args.contains "strDC" then
    IO.println s!"strDC: {← tuneStrDC log}"
    return 0
  if args.contains "ntt" then
    let d : Config := {}
    let m ← tuneNtt (A := UInt64Array) d.toMulConfig log
    IO.println s!"mulNTT: {m.mulNTT}, sqrNTT: {m.sqrNTT}"
    return 0
  if args.contains "sqrtRootBase" then
    IO.println s!"sqrtRootBase: {← tuneSqrtRootBase log}"
    return 0
  IO.println "Tuning the lean4-mpn thresholds; this takes several minutes."
  let d : Config := {}
  let m ← tuneMul (A := UInt64Array) d.toMulConfig log
  let m ← tuneSqr (A := UInt64Array) m log
  let m ← tuneNtt (A := UInt64Array) m log
  let dv ← tuneDiv (A := UInt64Array) ops64B divBase64 id checkArr log
  IO.println "div1Recip: division by a limb with a reciprocal against the hardware divider"
  let div1Recip ← tuneDiv1Recip log
  IO.println "div1Unnorm: the same after a shift, for an unnormalized limb"
  let div1Unnorm ← tuneDiv1Unnorm log
  IO.println "div32Recip: schoolbook steps with a reciprocal against the hardware divider"
  let div32Recip ← tuneDiv32Recip log
  IO.println "sqrtRootBase: one level of Zimmermann's recursion against the recursion in place"
  let sqrtRootBase ← tuneSqrtRootBase log
  IO.println "sqrtZimmermann: Zimmermann's recursion against Newton's iteration"
  let sqrtZimmermann ← tuneSqrtZimmermann sqrtRootBase log
  IO.println "gcdHalf: half-gcd against Lehmer's algorithm"
  let gcdHalf ← tuneGcdHalf log
  IO.println "strDC: writing decimal digits by divide and conquer against the base case"
  let strDC ← tuneStrDC log
  IO.println "parseDC: reading decimal digits by divide and conquer against the base case"
  let parseDC ← tuneParseDC log
  let cfg : Config := { d with
    toMulConfig := m, toDivConfig := dv, div1Recip, div1Unnorm, div32Recip, sqrtRootBase,
    sqrtZimmermann, gcdHalf, strDC, parseDC }
  IO.println ""
  IO.println s!"Found:   {repr cfg}"
  IO.println s!"Default: {repr d}"
  IO.println ""
  let opts := [("mulKaratsuba", cfg.mulKaratsuba), ("mulToom3", cfg.mulToom3),
    ("mulToom32", cfg.mulToom32), ("mulToom42", cfg.mulToom42), ("mulToom43", cfg.mulToom43),
    ("mulToom4", cfg.mulToom4), ("mulToom6", cfg.mulToom6), ("mulToom8", cfg.mulToom8),
    ("mulFFT", cfg.mulFFT), ("mulFFTUnbal", cfg.mulFFTUnbal), ("mulFFTMin", cfg.mulFFTMin),
    ("mulUnbalanced", cfg.mulUnbalanced), ("mulChunkMax", cfg.mulChunkMax),
    ("sqrKaratsuba", cfg.sqrKaratsuba), ("sqrToom3", cfg.sqrToom3), ("sqrToom4", cfg.sqrToom4),
    ("sqrToom6", cfg.sqrToom6), ("sqrToom8", cfg.sqrToom8), ("sqrFFT", cfg.sqrFFT),
    ("mulNTT", cfg.mulNTT), ("sqrNTT", cfg.sqrNTT), ("mulModNTT", cfg.mulModNTT),
    ("divDC", cfg.divDC), ("divMu", cfg.divMu), ("divQMu", cfg.divQMu),
    ("div1Recip", cfg.div1Recip), ("div1Unnorm", cfg.div1Unnorm), ("div32Recip", cfg.div32Recip),
    ("gcdHalf", cfg.gcdHalf), ("strDC", cfg.strDC), ("parseDC", cfg.parseDC),
    ("sqrtZimmermann", cfg.sqrtZimmermann), ("sqrtBase", cfg.sqrtBase),
    ("sqrtRemRenorm", cfg.sqrtRemRenorm), ("sqrtRootBase", cfg.sqrtRootBase)]
  IO.println "To compile these into the library, add to its `require` in lakefile.toml:"
  IO.println s!"  options = \{ {", ".intercalate (opts.map fun (k, v) => s!"w64_{k} = \"{v}\"")} }"
  IO.println "or build this package with:"
  IO.println s!"  lake build -R {" ".intercalate (opts.map fun (k, v) => s!"-K w64_{k}={v}")}"
  return 0
