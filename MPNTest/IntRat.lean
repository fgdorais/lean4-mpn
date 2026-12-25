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

/-- Bit `i` of `a`, in two's complement, from `Int`'s `>>>`. -/
def bitRef (a : Int) (i : Nat) : Bool := (a >>> i) % 2 == 1

/-- `&`, `|`, `^`, `~` and bits on `I`, bit by bit against `bitRef`, up to bit 320. -/
def checkBits {I : Type} [AndOp I] [OrOp I] [XorOp I] [Complement I] (ofInt : Int → I)
    (toInt : I → Int) (testBit : I → Nat → Bool) : Bool :=
  ints.all fun a => ints.all fun b =>
    let x := ofInt a
    let y := ofInt b
    toInt (~~~x) == -a - 1 &&
    (List.range 321).all fun i =>
      bitRef (toInt (x &&& y)) i == (bitRef a i && bitRef b i) &&
      bitRef (toInt (x ||| y)) i == (bitRef a i || bitRef b i) &&
      bitRef (toInt (x ^^^ y)) i == (bitRef a i ^^ bitRef b i) &&
      testBit x i == bitRef a i

#guard checkBits MPN.Int.ofInt (·.toInt) MPN.GInt.testBit
#guard checkBits MPN.W32.Int.ofInt (·.toInt) MPN.GInt.testBit

/-- The first bit `r ≥ s` of `a` equal to `v`, searching up to bit 400, by `bitRef`. -/
def scanRef (a : Int) (s : Nat) (v : Bool) : Option Nat :=
  (List.range 400).find? fun r => s ≤ r && bitRef a r == v

/-- `scan0` and `scan1` against `scanRef`, from bits `shifts`; no number of `ints` has a bit
past 350 that differs from its sign. -/
def checkScan {I : Type} (ofInt : Int → I) (scan0 scan1 : I → Nat → Option Nat) : Bool :=
  ints.all fun a => (shifts ++ [301, 350]).all fun s =>
    scan0 (ofInt a) s == scanRef a s false && scan1 (ofInt a) s == scanRef a s true

#guard checkScan MPN.Int.ofInt MPN.GInt.scan0 MPN.GInt.scan1
#guard checkScan MPN.W32.Int.ofInt MPN.GInt.scan0 MPN.GInt.scan1

-- The Kronecker symbol against its reference on `Int`, on `ints` and small numbers.
#guard let xs := ints ++ ((List.range 41).map fun (i : Nat) => (i : Int) - 20)
  xs.all fun a => xs.all fun b =>
    MPN.GInt.kronecker (MPN.Int.ofInt a) (MPN.Int.ofInt b) == MPN.Prime.kronecker a b &&
      MPN.GInt.kronecker (MPN.W32.Int.ofInt a) (MPN.W32.Int.ofInt b) == MPN.Prime.kronecker a b

-- The Kronecker symbol on numbers of many limbs, which takes runs of steps on words
-- (`GNat.batchNext`), against its reference on `Int`.
#guard let big : List Int := [3 ^ 400 + 2, 7 ^ 300 * 5 ^ 20 + 2 * 11 ^ 7 + 1, 13 ^ 150, 11 ^ 150 + 17 ^ 10,
    2 ^ 1000 - 1, 2 ^ 1279 - 1, 10 ^ 300 + 7, 3 ^ 1000 * 17 + 1, -(5 ^ 500) - 4, 2 ^ 700 * 3 ^ 9,
    (2 ^ 521 - 1) * (2 ^ 607 - 1), 2 ^ 521 - 1, 6 ^ 333 + 1, 99 ^ 99, 101 ^ 120 * 103 ^ 3]
  big.all fun a => big.all fun b =>
    MPN.GInt.kronecker (MPN.Int.ofInt a) (MPN.Int.ofInt b) == MPN.Prime.kronecker a b &&
      MPN.GInt.kronecker (MPN.W32.Int.ofInt a) (MPN.W32.Int.ofInt b) == MPN.Prime.kronecker a b

-- Values of GMP 6.3's `mpz_kronecker`.
#guard [(2, 7), (3, 7), (5, 21), (-1, 9), (2, 15), (6, 0), (1, 0), (-1, 0), (0, -1), (3, -8),
    (-3, -8), (5, 12), (7, 6)].map (fun ((a, b) : Int × Int) => MPN.Prime.kronecker a b) =
  [1, -1, 1, 1, 1, 0, 1, 1, 1, -1, 1, -1, 1]

/--
`gcdExt` on `I` gives `g = gcd(a, b)` and `s a + t b = g`, with `s` normalized like GMP's
`mpz_gcdext`: `2 |s| g ≤ |b|` unless `b = 0`, where `s = sgn a`.
-/
def checkGcdExt {I : Type} (ofInt : Int → I) (toInt : I → Int) (gcdExt : I → I → Nat × I × I)
    (a b : Int) : Bool :=
  let r := gcdExt (ofInt a) (ofInt b)
  let s := toInt r.2.1
  let t := toInt r.2.2
  r.1 == a.gcd b && s * a + t * b == (r.1 : Int) &&
    (if b == 0 then a == 0 || s == a.sign else 2 * s.natAbs * r.1 ≤ b.natAbs)

/-- Pairs of several hundred limbs, above the half-gcd threshold: consecutive Fibonacci numbers,
the slowest case of Euclid's algorithm, and numbers with a large common factor. -/
def bigPairs : List (Int × Int) :=
  let fib : Nat → Nat × Nat := fun n => n.fold (fun _ _ p => (p.2, p.1 + p.2)) (0, 1)
  let f := fib 30000
  let c : Int := 3 ^ 4000 + 1
  [(f.1, f.2), (-(f.2 : Int), f.1), (c * (7 ^ 5000 + 2), -c * (5 ^ 6000 + 3)),
    ((2 : Int) ^ 25000 - 1, 3 ^ 15000), (c * 12345, c)]

#guard ints.all fun a => ints.all fun b =>
  checkGcdExt MPN.Int.ofInt (·.toInt) (fun x y => let r := MPN.GInt.gcdExt x y; (r.1.toNat, r.2))
    a b
#guard ints.all fun a => ints.all fun b =>
  checkGcdExt MPN.W32.Int.ofInt (·.toInt)
    (fun x y => let r := MPN.GInt.gcdExt x y; (r.1.toNat, r.2)) a b
#guard bigPairs.all fun (a, b) =>
  checkGcdExt MPN.Int.ofInt (·.toInt) (fun x y => let r := MPN.GInt.gcdExt x y; (r.1.toNat, r.2))
    a b &&
  checkGcdExt MPN.W32.Int.ofInt (·.toInt)
    (fun x y => let r := MPN.GInt.gcdExt x y; (r.1.toNat, r.2)) a b

/-- `aᵉ mod m` by binary powering on `Int`, the reference for `powMod`. -/
def refPowMod (a : Int) (e : Nat) (m : Int) : Int := Id.run do
  let mut r : Int := 1 % m
  let mut b := a % m
  let mut e := e
  while e > 0 do
    if e % 2 = 1 then r := r * b % m
    b := b * b % m
    e := e / 2
  return r

/-- Exponents: small, around the word size, and of several limbs. -/
def exps : List Nat := [0, 1, 2, 3, 7, 64, 65, 2 ^ 70 + 12345, 3 ^ 200]

/-- Moduli of one to several thousand bits, odd and even, with top limbs large and small. -/
def bigMods : List Nat :=
  [3 ^ 1300, 2 ^ 2000, 2 ^ 2047 + 2 ^ 1000 + 1, 2 ^ 64 * (2 ^ 1024 - 1), 7 ^ 2000 + 2]

/-- Odd moduli of 2 to 64 limbs of 64 bits: the two-limb words and the residues in place. -/
def smallMods : List Nat :=
  [2 ^ 64 + 1, 3 ^ 80, 2 ^ 128 - 159, 2 ^ 127 + 2 ^ 64 + 1, 2 ^ 192 - 237, 5 ^ 150, 7 ^ 300,
    2 ^ 1000 + 1, 3 ^ 1200, 2 ^ 4031 + 1, 2 ^ 4095 + 3]

def checkPowMod {I N : Type} (ofInt : Int → I) (ofNat : Nat → N) (toNat : N → Nat)
    (powMod : I → Nat → N → N) (a : Int) (e : Nat) (m : Nat) : Bool :=
  m == 0 || (toNat (powMod (ofInt a) e (ofNat m)) : Int) == refPowMod a e m

#guard ints.all fun a => ints.all fun m => exps.all fun e =>
  checkPowMod MPN.Int.ofInt MPN.Nat.ofNat (·.toNat) MPN.GInt.powMod a e m.natAbs &&
  checkPowMod MPN.W32.Int.ofInt MPN.W32.Nat.ofNat (·.toNat) MPN.GInt.powMod a e m.natAbs
#guard smallMods.all fun m => [0, 1, 2, -3, 2 ^ 200 + 7, -(3 ^ 300)].all fun a =>
  [0, 1, 2, 5, 65537, 2 ^ 130 - 5, 3 ^ 100].all fun e =>
  checkPowMod MPN.Int.ofInt MPN.Nat.ofNat (·.toNat) MPN.GInt.powMod a e m &&
  checkPowMod MPN.W32.Int.ofInt MPN.W32.Nat.ofNat (·.toNat) MPN.GInt.powMod a e m
#guard bigMods.all fun m => [3, -(2 ^ 3000 + 5), 7 ^ 900].all fun a =>
  [2 ^ 2048 - 159, 65537, 3 ^ 1500].all fun e =>
  checkPowMod MPN.Int.ofInt MPN.Nat.ofNat (·.toNat) MPN.GInt.powMod a e m &&
  checkPowMod MPN.W32.Int.ofInt MPN.W32.Nat.ofNat (·.toNat) MPN.GInt.powMod a e m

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
