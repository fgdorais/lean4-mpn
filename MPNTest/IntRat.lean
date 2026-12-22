/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MPN.Default
import MPN32

/-!
`MPN.Int` and `MPN.Rat` on both widths against `Int` and `Rat`, on values around `0`, the word
boundaries `2³²` and `2⁶⁴`, and numbers of several limbs, of both signs.
-/

namespace MPNTest.IntRat

/-- Integers of both signs: small, near `2³²`, `2⁶⁴` and `2¹²⁸`, and of several limbs. -/
def ints : List Int :=
  let mags : List Nat := [0, 1, 2, 3, 7, 10, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 32 + 1, 2 ^ 63, 2 ^ 64 - 1,
    2 ^ 64, 2 ^ 64 + 1, 3 ^ 50, 2 ^ 128 - 1, 2 ^ 128, 10 ^ 40 + 7, 5 ^ 100, 2 ^ 300 + 3 ^ 90]
  mags.flatMap fun (n : Nat) => if n = 0 then [(0 : Int)] else [(n : Int), -(n : Int)]

def shifts : List Nat := [0, 1, 5, 31, 32, 63, 64, 65, 100, 200]

section
variable {I : Type} [Add I] [Sub I] [Mul I] [Div I] [Mod I] [Neg I] [Pow I Nat]
  [HShiftLeft I Nat I] [HShiftRight I Nat I]

/-- The operations on `I` agree with `Int`'s on every pair of `ints`. -/
def checkInt (ofInt : Int → I) (toInt : I → Int) (tdiv tmod fdiv fmod : I → I → I)
    (blt : I → I → Bool) (repr : I → String) : Bool :=
  ints.all fun a => ints.all fun b =>
    let x := ofInt a
    let y := ofInt b
    toInt (x + y) == a + b && toInt (x - y) == a - b && toInt (x * y) == a * b &&
    toInt (x / y) == a / b && toInt (x % y) == a % b &&
    toInt (tdiv x y) == a.tdiv b && toInt (tmod x y) == a.tmod b &&
    toInt (fdiv x y) == a.fdiv b && toInt (fmod x y) == a.fmod b &&
    blt x y == decide (a < b) && toInt (-x) == -a && repr x == toString a &&
    shifts.all fun n => toInt (x <<< n) == a <<< n && toInt (x >>> n) == a >>> n &&
      (n > 20 || toInt (x ^ n) == a ^ n)

end

#guard checkInt (I := MPN.Int) MPN.Int.ofInt (·.toInt) (·.tdiv ·) (·.tmod ·) (·.fdiv ·)
  (·.fmod ·) (·.blt ·) toString
#guard checkInt (I := MPN.W32.Int) MPN.W32.Int.ofInt (·.toInt) MPN.GInt.tdiv MPN.GInt.tmod
  MPN.GInt.fdiv MPN.GInt.fmod MPN.GInt.blt toString

-- `cdiv` rounds up and `cmod` is its remainder, as in GMP's `mpz_cdiv_q` and `mpz_cdiv_r`.
#guard ints.all fun a => ints.all fun b =>
  let q := (MPN.GInt.cdiv (MPN.Int.ofInt a) (MPN.Int.ofInt b)).toInt
  let r := (MPN.GInt.cmod (MPN.Int.ofInt a) (MPN.Int.ofInt b)).toInt
  b * q + r == a && (b == 0 && q == 0 ||
    b != 0 && r.natAbs < b.natAbs && (r == 0 || (r < 0) == (b > 0)))

#guard ints.all fun a => ints.all fun b =>
  (MPN.GInt.gcd (MPN.Int.ofInt a) (MPN.Int.ofInt b)).toNat == a.gcd b &&
    (MPN.GInt.lcm (MPN.Int.ofInt a) (MPN.Int.ofInt b)).toNat == a.lcm b

/-- Rational numbers from quotients of `ints`, with a nonzero denominator. -/
def rats : List Rat :=
  let small : List Int := [0, 1, -1, 2, -3, 7, 2 ^ 64 + 1, -(2 ^ 64), 3 ^ 50, -(5 ^ 40), 2 ^ 130]
  let dens : List Int := [1, 2, 6, 2 ^ 64, 3 ^ 41, 2 ^ 100 - 1]
  small.flatMap fun (a : Int) => dens.map fun (b : Int) => ((a : Rat) / (b : Rat) : Rat)

section
variable {Q : Type} [Add Q] [Sub Q] [Mul Q] [Div Q] [Neg Q] [Inv Q] [Pow Q Nat] [Pow Q Int]
  [ToString Q]

/-- The operations on `Q` agree with `Rat`'s on every pair of `rats`. -/
def checkRat (ofRat : Rat → Q) (toRat : Q → Rat) (blt : Q → Q → Bool) (floor ceil : Q → Int) :
    Bool :=
  rats.all fun a => rats.all fun b =>
    let x := ofRat a
    let y := ofRat b
    toRat (x + y) == a + b && toRat (x - y) == a - b && toRat (x * y) == a * b &&
    toRat (x / y) == a / b && toRat x⁻¹ == a⁻¹ && toRat (-x) == -a &&
    blt x y == decide (a < b) && floor x == a.floor && ceil x == a.ceil &&
    toString x == toString a && toRat (x ^ (3 : Nat)) == a ^ (3 : Nat) &&
    toRat (x ^ (-2 : Int)) == a ^ (-2 : Int)

end

#guard checkRat (Q := MPN.Rat) MPN.Rat.ofRat (·.toRat) MPN.GRat.blt (·.floor.toInt)
  (·.ceil.toInt)
#guard checkRat (Q := MPN.W32.Rat) MPN.W32.Rat.ofRat (·.toRat) MPN.GRat.blt (·.floor.toInt)
  (·.ceil.toInt)

end MPNTest.IntRat
