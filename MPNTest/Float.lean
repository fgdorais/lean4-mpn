/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MPFloat

/-! Tests of `MPFloat`: against the hardware's `Float` at 53 bits, and against rounding computed
on `Rat` at small precisions in every mode. -/

namespace MPNTest.Float

open MPN.GFloat MPN.FloatSpec

/-- A linear congruential generator. -/
def next (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- `n` pseudo-random doubles with exponents in `[-e, e]`, of both signs. -/
def doubles (n e seed : Nat) : Array _root_.Float := Id.run do
  let mut s := seed
  let mut out := #[]
  for _ in [0:n] do
    s := next s
    let mant := s % 2 ^ 52
    s := next s
    let ex := 1023 - e + s % (2 * e + 1)
    s := next s
    let sgn := s % 2
    out := out.push (_root_.Float.ofBits (sgn * 2 ^ 63 + ex * 2 ^ 52 + mant).toUInt64)
  return out

def same (a b : _root_.Float) : Bool := a.toBits == b.toBits || (a.isNaN && b.isNaN)

def F (x : _root_.Float) : MPN.Float := ofFloat x

/-- Each binary operation agrees with `Float` at 53 bits, rounding to nearest. -/
def checkBinary (op : MPN.Float → MPN.Float → MPN.Float × Ordering)
    (hw : _root_.Float → _root_.Float → _root_.Float) (xs ys : Array _root_.Float) : Bool :=
  (xs.zip ys).all fun (x, y) => same (toFloat (op (F x) (F y)).1) (hw x y)

def xs := doubles 3000 200 1
def ys := doubles 3000 200 2
-- Close exponents, so that sums cancel.
def us := doubles 3000 2 3
def vs := doubles 3000 2 4

#guard xs.all fun x => same (toFloat (F x)) x
#guard checkBinary (add 53 .nearest) (· + ·) xs ys
#guard checkBinary (add 53 .nearest) (· + ·) us vs
#guard checkBinary (sub 53 .nearest) (· - ·) us vs
#guard checkBinary (mul 53 .nearest) (· * ·) xs ys
#guard checkBinary (div 53 .nearest) (· / ·) xs ys
#guard xs.all fun x => same (toFloat (sqrt 53 .nearest (F x)).1) x.sqrt
-- Subnormal results and overflow.
#guard checkBinary (mul 53 .nearest) (· * ·) (doubles 2000 600 5) (doubles 2000 600 6)
#guard checkBinary (div 53 .nearest) (· / ·) (doubles 2000 600 7) (doubles 2000 600 8)
-- Special values.
#guard let sp := #[0.0, -0.0, 1.0, -1.0, 1.0 / 0.0, -1.0 / 0.0, 0.0 / 0.0]
  sp.all fun x => sp.all fun y =>
    same (toFloat (add 53 .nearest (F x) (F y)).1) (x + y) &&
    same (toFloat (sub 53 .nearest (F x) (F y)).1) (x - y) &&
    same (toFloat (mul 53 .nearest (F x) (F y)).1) (x * y) &&
    same (toFloat (div 53 .nearest (F x) (F y)).1) (x / y)
#guard (toFloat (sub 53 .down (F 1.0) (F 1.0)).1).toBits == (-0.0 : _root_.Float).toBits
#guard (toFloat (sqrt 53 .nearest (F (-0.0))).1).toBits == (-0.0 : _root_.Float).toBits

/-! ### Against rounding on `Rat` -/

/-- The rounding of `v` to `p` bits in the mode `m`, on `Rat`, by search of the binade. -/
def refRound (m : RoundMode) (p : Nat) (v : Rat) : Rat := Id.run do
  if v == 0 then return 0
  let neg := v < 0
  let a := if neg then -v else v
  -- `2^(p-1) ≤ a / 2^k < 2^p`.
  let mut k : Int := 0
  while a / pow2 k ≥ (2 : Rat) ^ p do k := k + 1
  while a / pow2 k < (2 : Rat) ^ (p - 1) do k := k - 1
  let s := a / pow2 k
  let t := s.floor
  let fr := s - t
  let mode := if neg then m.flip else m
  let up : Bool := match mode with
    | .nearest => fr > 1 / 2 || (fr == 1 / 2 && t % 2 == 1)
    | .zero | .down => false
    | .up | .away => fr > 0
  let r := ((if up then t + 1 else t : Int) : Rat) * pow2 k
  return if neg then -r else r

def modes : List RoundMode := [.nearest, .zero, .up, .down, .away]

/-- Small floats `±m 2ᵉ` for `m < 2⁶` and `e` in `[-4, 4]`. -/
def smalls (n seed : Nat) : Array MPN.Float := Id.run do
  let mut s := seed
  let mut out := #[]
  for _ in [0:n] do
    s := next s
    let m := s % 64
    s := next s
    let e : Int := (s % 9 : Nat) - 4
    s := next s
    out := out.push (if m == 0 then zero (s % 2 == 1) else num (s % 2 == 1) (MPN.GNat.ofNat m) e)
  return out

def checkRef (op : RoundMode → Nat → MPN.Float → MPN.Float → MPN.Float × Ordering)
    (exact : Rat → Rat → Rat) (xs ys : Array MPN.Float) : Bool :=
  modes.all fun m => (List.range 8).all fun p => let p := p + 1
    (xs.zip ys).all fun (x, y) =>
      let v := exact x.toRat y.toRat
      let r := op m p x y
      r.1.toRat == refRound m p v && r.2 == cmpRat r.1.toRat v

def as := smalls 300 11
def bs := smalls 300 12

#guard checkRef (fun m p => add p m) (· + ·) as bs
#guard checkRef (fun m p => sub p m) (· - ·) as bs
#guard checkRef (fun m p => mul p m) (· * ·) as bs
#guard checkRef (fun m p x y => fma p m x y x) (fun a b => a * b + a) as bs
#guard modes.all fun m => (List.range 8).all fun p => let p := p + 1
  (as.zip bs).all fun (x, y) => y.toRat == 0 ||
    (div p m x y).1.toRat == refRound m p (x.toRat / y.toRat)
#guard (as.zip bs).all fun (x, y) => cmp x y == some (cmpRat x.toRat y.toRat)

end MPNTest.Float
