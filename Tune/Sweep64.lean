module

import MPN64
import Tune.Harness
import Tune.Shared

/-! Scratch: times `Dispatch.mul`/`sqr` with thresholds overridden on the command line.
`sweep64 mul|sqr [key=val …] size…`, e.g. `sweep64 mul mulToom4=640 mulFFT=4096 4096`. -/

open ScalarArray MPN MPN.W64

namespace Sweep

def setKey (c : Dispatch.MulConfig) (k : String) (v : Nat) : Dispatch.MulConfig :=
  match k with
  | "mulKaratsuba" => { c with mulKaratsuba := max 4 v, four_le_mulKaratsuba := by lia }
  | "mulToom3" => { c with mulToom3 := max 12 v, twelve_le_mulToom3 := by lia }
  | "mulToom32" => { c with mulToom32 := max 12 v, twelve_le_mulToom32 := by lia }
  | "mulToom42" => { c with mulToom42 := max 12 v, twelve_le_mulToom42 := by lia }
  | "mulToom4" => { c with mulToom4 := max 32 v, thirtytwo_le_mulToom4 := by lia }
  | "mulToom43" => { c with mulToom43 := max 32 v, thirtytwo_le_mulToom43 := by lia }
  | "mulToom6" => { c with mulToom6 := max 32 v, thirtytwo_le_mulToom6 := by lia }
  | "mulToom8" => { c with mulToom8 := max 64 v, sixtyfour_le_mulToom8 := by lia }
  | "sqrKaratsuba" => { c with sqrKaratsuba := max 4 v, four_le_sqrKaratsuba := by lia }
  | "sqrToom3" => { c with sqrToom3 := max 12 v, twelve_le_sqrToom3 := by lia }
  | "sqrToom4" => { c with sqrToom4 := max 32 v, thirtytwo_le_sqrToom4 := by lia }
  | "sqrToom6" => { c with sqrToom6 := max 32 v, thirtytwo_le_sqrToom6 := by lia }
  | "sqrToom8" => { c with sqrToom8 := max 64 v, sixtyfour_le_sqrToom8 := by lia }
  | "mulFFT" => { c with mulFFT := v }
  | "sqrFFT" => { c with sqrFFT := v }
  | "fftKFactor" => { c with fftKFactor := v }
  | _ => c

def mulW (cfg : Dispatch.MulConfig) (a b : UInt64Array) : UInt64Array :=
  Dispatch.mul cfg (WordArray.zeros (a.size + b.size)) 0 a 0 a.size b 0 b.size

def sqrW (cfg : Dispatch.MulConfig) (a _ : UInt64Array) : UInt64Array :=
  Dispatch.sqr cfg (WordArray.zeros (2 * a.size)) 0 a 0 a.size

end Sweep

open Sweep in
public def main (args : List String) : IO UInt32 := do
  let op := args.headD "mul"
  let mut cfg : Dispatch.MulConfig := (({} : Config).toMulConfig)
  let mut sizes : List Nat := []
  for a in args.drop 1 do
    match a.splitOn "=" with
    | [k, v] => cfg := setKey cfg k v.toNat!
    | _ => sizes := sizes ++ [a.toNat!]
  for n in sizes do
    let a : UInt64Array := Tune.sample n 1
    let b : UInt64Array := Tune.sample n 2
    let t ← if op == "sqr" then Tune.timeOp (sqrW cfg) Tune.checkA a b
      else Tune.timeOp (mulW cfg) Tune.checkA a b
    IO.println s!"{op} {args.drop 1 |>.filter (·.contains '=')} {n} {t.toFloat / 1000} us"
  return 0
