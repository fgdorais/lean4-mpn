# Lean 4 / MPN

Verified multi-precision arithmetic for Lean 4, in the style of GMP's `mpn` functions. Every
operation is proved correct against `Nat`.

## Performance

On 64-bit limbs (`MPN64`), the time of each operation divided by the time of GMP's own `mpn`
function on the same limbs (`mpn_mul`, `mpn_sqr`, `mpn_tdiv_qr`, `mpn_sqrtrem`, `mpn_gcd`,
`mpn_get_str`, `mpn_set_str`), its hand-written assembly writing into a buffer it keeps, on an
Apple M2 and on an AMD Ryzen 5 5600X (M2 / Ryzen):

| operation | 64 limbs (4 Kbit) | 256 (16 Kbit) | 1024 (64 Kbit) | 4096 (256 Kbit) | 16384 (1 Mbit) |
|---|---:|---:|---:|---:|---:|
| product `a * b` | 2.4× / 2.0× | 2.4× / 2.2× | 1.6× / 1.9× | 1.3× / 1.4× | 1.4× / 1.6× |
| square `a * a` | 2.0× / 1.8× | 2.1× / 2.1× | 1.7× / 2.1× | 1.3× / 1.4× | 1.5× / 1.7× |
| division (`2n` by `n` limbs) | 1.7× / 1.3× | 1.9× / 1.6× | 2.4× / 1.9× | 1.6× / 1.9× | 1.2× / 1.2× |
| square root | 2.9× / 3.4× | 1.9× / 1.7× | 2.1× / 1.8× | 2.4× / 2.2× | 2.0× / 2.1× |
| gcd | 1.5× / 1.9× | 1.6× / 1.6× | 1.8× / 1.6× | 2.4× / 2.1× | 2.2× / 2.0× |
| to a decimal string | 3.2× / 4.0× | 2.5× / 2.5× | 2.4× / 2.1× | 2.5× / 2.2× | 2.5× / 2.3× |
| from a decimal string | 2.9× / 2.2× | 2.3× / 2.0× | 2.8× / 2.8× | 2.7× / 2.7× | 2.0× / 2.0× |

Lean's `Nat` no longer uses GMP since lean4#16240: its arithmetic is written in Lean, on 32-bit
digits, with Karatsuba products. Against it, the time of `Nat`'s operation divided by the
library's (M2 / Ryzen; below 1×, `Nat` is faster):

| operation | 64 limbs | 256 | 1024 | 4096 | 16384 |
|---|---:|---:|---:|---:|---:|
| product `a * b` | 1.0× / 1.1× | 1.1× / 1.3× | 2.2× / 1.9× | 4.8× / 3.6× | 8.2× / 5.9× |
| square `a * a` | 1.5× / 1.8× | 1.7× / 2.0× | 2.8× / 2.6× | 6.6× / 5.0× | 11× / 8.4× |
| division (quotient), against `/` | 1.6× / 1.8× | 2.1× / 2.3× | 2.6× / 3.1× | 5.7× / 4.7× | 14× / 11× |
| square root, against `Nat.sqrt` | 11× / 9.2× | 35× / 36× | 56× / 69× | 59× / 67× | 112× / 101× |
| gcd, against `Nat.gcd` | 23× / 22× | 29× / 27× | 37× / 36× | 61× / 54× | 147× / 125× |
| to a decimal string, against `Nat.repr` | 2.6× / 1.5× | 2.9× / 2.0× | 3.0× / 2.6× | 3.0× / 3.0× | 3.4× / 3.5× |
| from a decimal string, against `String.toNat?` | 3.6× / 3.7× | 3.0× / 2.8× | 2.1× / 1.8× | 2.1× / 2.0× | 3.6× / 3.1× |

The fastest of three runs of `bench64 auto autosqr div sqrt gcd str parse`, Lean `v4.38.0-rc2`
(whose `Nat` has lean4#16240) and GMP 6.3.0 linked with the lakefile's `gmp` option, at `0dd5a0c`:
on an Apple M2 under macOS 27.2 with Homebrew's GMP, and on an AMD Ryzen 5 5600X (Zen 3) under
Pop!\_OS 24.04 (Linux 7.2) with Ubuntu's, pinned to one core with `taskset`, on 2026-12-25. The
division and square root rows are from `bench64 div sqrt` at `9f812b4`, on 2026-12-28, after
Barrett's division took the cyclic transforms (PR #81). The sizes are those of each operand (of
the divisor for division).
[MPN64/BENCH.md](MPN64/BENCH.md) has every operation and size, and how to run the benches;
[MPN32/BENCH.md](MPN32/BENCH.md) keeps the 32-bit tables of 2026-11, when `Nat` was GMP's.

## What is proved, and what is trusted

Every public operation is proved to compute what the same operation on `Nat` does, and every
declaration of the three libraries depends on Lean's standard axioms alone (`propext`,
`Classical.choice`, `Quot.sound`): no `sorry`, no `native_decide`. `lake test` checks the axioms
of all of them (`MPNTest/Axioms.lean`). The proofs are about the Lean definitions; the compiled
code also trusts:

- Lean's compiler and runtime;
- lean4-scalar-arrays, whose arrays' primitives are implemented in C and whose fast loops replace
  their Lean models by `implemented_by`.

The C API (`CApi/`, see below) adds C glue that is not proved: the shims between GMP's functions
and the proved operations, formatted input and output, and the random numbers.

None of the three libraries adds to that list: they have no C of their own. On 64-bit limbs, the
high word of a product and the division of two words by one are core's `UInt64.mulHi` and
`UInt64.divWide`, part of Lean's runtime, and carries and borrows are comparisons of words (see
the portability rule below).

## Layout

One package, three libraries:

| library | directory | namespace | contents |
|---|---|---|---|
| `MPN` | `MPN/` | `MPN` | the part that does not depend on the width of a limb: the classes of limb arrays (`LimbArray`, `WordArray`, …), their generic kernels, the Karatsuba, Toom and FFT products, the generic division, square root, gcd and radix conversion (`NatOps`), and `GNat`, `GInt` and `GRat` |
| `MPN32` | `MPN32/` | `MPN.W32` | legacy: a GMP-free `Nat` on `UInt32` limbs, `MPN.W32.Nat`, with the full set of algorithms, kept for older setups and no longer tuned; see [MPN32/README.md](MPN32/README.md) |
| `MPN64` | `MPN64/` | `MPN.W64` | `UInt64` limbs, `MPN.W64.Nat`, with the high words of products from core's `UInt64.mulHi` and `UInt64.divWide`, within a few times GMP's speed; see [MPN64/README.md](MPN64/README.md) |

**Portability rule.** All three libraries build wherever Lean does, with nothing but Lean and its
runtime: no `@[extern]`, `extern c inline` or `implemented_by` of their own, and in their one
dependency, lean4-scalar-arrays, only the runtime's functions of `lean.h` in standard C. `MPN32`
and the shared `MPN` also import nothing of `MPN64`. CI checks it twice: by inspection
(`scripts/check_portable.py`), and by building the whole package and running all its tests on
Linux arm64, macOS arm64 and Windows.

**Generic first.** Whatever does not need the width of a limb goes in `MPN`, over the classes
(`LimbArray`, `WordArray`, `NatOps`, …) rather than on `UInt64`. `MPN64` keeps only what needs
64-bit limbs: its `Arch/` kernels, its instances of the classes and the glue between them. So
limbs of another width need new instances and kernels, not a new copy of the algorithms.

**Which width.** `MPN64` (`MPN.Nat`, from `MPN.Default`) is the choice on every platform: it is
plain Lean like the rest and faster than `MPN32`. `MPN32` stays for legacy setups
only; it is kept building and tested, but gets no further tuning.

`MPN.Default` (the library of the same name) makes `MPN.Nat` the natural numbers on 64-bit limbs. Both
widths build in one environment, and the tests (`lake test`) check both. The branches `main32` and
`main64`, which held the two widths before, are kept as the tags `archive/main32` and
`archive/main64`.

## Using it

The package needs Lean and lean4-scalar-arrays, and lean4-random for its Mersenne Twister,
which only the C API's random numbers (`CApi/`) import. It is a half-cell of the
[Batteries Cell Network](https://github.com/leanprover-community/batteries-cell-template): it
follows the toolchains of [Batteries](https://github.com/leanprover-community/batteries) and can
be safely imported together with Batteries and the cells, but it doesn't require Batteries. The
`main` branch follows the toolchain of Batteries `main`, and requires the `main` branches of
lean4-scalar-arrays and lean4-random; the `nightly-testing` branch follows the Lean nightly on
which Batteries builds, and requires their `nightly-testing` branches. Each release names its
toolchain in `lean-toolchain`. Releases are tagged `vX.Y.Z`. Add one to your `lakefile.toml`, or
`main` for the latest changes:

```toml
[[require]]
name = "lean4-mpn"
git = "https://github.com/fgdorais/lean4-mpn"
rev = "v1.2.0"
```

then `import MPN.Default` for `MPN.Nat`, `MPN.Int` and `MPN.Rat` (or `import MPN64`; `import MPN32` only for legacy setups). The
thresholds of each width are options of its library, with the prefix `w32_` or `w64_`, for
example `options = { march = "native", w64_mulKaratsuba = "48" }`; `lakefile.lean` lists them.
On 64-bit limbs the build picks one of two settings of the thresholds, `arm` or `x86`, from the
target of the Lean toolchain; `platform = "x86"` or `"arm"` picks one instead (see
[MPN64/README.md](MPN64/README.md#settings-for-arm-and-x86)).

`#eval` and `#guard` run the libraries in any file that imports them. Their only C is
lean4-scalar-arrays', which is built with `precompileModules`, so Lake loads it for the
interpreter: this works in the editor, with `lake build` and with `lake lean`, but not with a bare
`lake env lean`.

```
lake build                     # the libraries and the tests
lake test
lake build -K gmp=<libgmp.a> bench64 tune64   # the executables, which `lake build` does not build;
                               # the benches link GMP for their `mpn` column (see lakefile.lean)
.lake/build/bin/bench64        # see MPN64/BENCH.md; bench32 and MPN32/BENCH.md for 32-bit limbs
.lake/build/bin/tune64         # the thresholds for this machine
```

## Integers and rational numbers

`MPN.Int` and `MPN.Rat` (`MPN.W64.Int`, `MPN.W64.Rat`, and `MPN.W32.Int`, `MPN.W32.Rat` on 32-bit
limbs) are the integers and rational numbers over `MPN.Nat`, like GMP's `mpz` and `mpq`, each
operation proved correct against `Int` and `Rat` through `toInt` and `toRat`, which are bijections:

- `GInt` (`MPN.Integer`) is a sign and an `MPN.Nat` magnitude, nonzero when negative. It has
  `+`, `-`, `*`, `^`, the three divisions of `Int` (`/` and `%` as `Int.ediv` and `Int.emod`,
  `tdiv` and `tmod`, `fdiv` and `fmod`), GMP's rounding up (`cdiv` and `cmod`), comparison,
  shifts, `gcd`, `lcm`, the extended greatest common divisor `gcdExt` (GMP's `mpz_gcdext`, with
  its normalization of the cofactors: half-gcd and Lehmer's steps, tracking one cofactor),
  modular powers `powMod` (GMP's `mpz_powm` for `e ≥ 0`: a window over the bits of the exponent,
  in Montgomery's form for odd moduli,
  binary powering on words), and `toString`. Helpers that only serve the proofs and algorithms are
  in `GInt.Internal` and `GRat.Internal`.
- `GRat` (`MPN.Rational`) is a numerator and a positive denominator with no common factor, like
  `Rat`. It has `+`, `-`, `*`, `/`, `⁻¹`, `^` by natural numbers and integers, comparison,
  `floor`, `ceil`, `abs` and `toString`, by `Rat`'s algorithms, which are GMP's: the greatest
  common divisors are of the factors before multiplying, not of the products.

`GNat.probabPrime` (`MPN.Prime`) is GMP's `mpz_probab_prime_p`: trial division, then the
Baillie–PSW test (a strong probable prime test to base 2 and a strong Lucas test with Selfridge's
parameters), with GMP's answers `2`, `1` and `0`; `nextPrime` and `prevPrime` are `mpz_nextprime`
and `mpz_prevprime`. The fast versions are proved to compute the textbook tests, stated on `Nat` and
`Int` in `MPN.Prime`, and the answer `2` below `10⁶` is proved to mean prime. That a composite
verdict of the Miller–Rabin or Lucas test means a composite number is not proved.
`GInt.kronecker` (`MPN.Jacobi`) is the Kronecker symbol, GMP's `mpz_kronecker` (also its
`mpz_jacobi` and `mpz_legendre`), proved to compute the textbook algorithm stated on `Int`, and
`GInt.scan0` and `scan1` (`MPN.Integer`) are GMP's `mpz_scan0` and `mpz_scan1`, proved bit by bit.

`GNat.rootRem` and `GInt.rootRem` (`MPN.Root`; `MPN.Nat.rootRem` and `MPN.Int.rootRem` use the
square root of 64-bit limbs for `k = 2`) are GMP's `mpz_rootrem`: the `k`-th root and its
remainder by Newton's iteration at growing precision, Zimmermann's algorithm as in GMP's
`mpn_rootrem`, from a `Float` estimate for roots of up to 50 bits, proved to give the `s` with
`sᵏ ≤ n < (s + 1)ᵏ`. `rootExact` is GMP's `mpz_root`, the root and whether it is exact: like GMP,
it skips the final check of `sᵏ` above about `3k` limbs, from one more Newton step with 64 extra
bits, proved to be off by at most one. `isPerfectPower` is GMP's `mpz_perfect_power_p`: whether
`n = aᵇ` for some `b ≥ 2`, proved, by `p`-th roots for primes `p` that the exponents of the small
primes in `n` allow, found mod `2ᵐ` (2-adic roots, unique for odd `p` and odd `n`).

`MPN.Comb` has the combinatorial functions of GMP: `GNat.factorial`, `mfac` (multifactorials),
`primorial`, `choose` (and `GInt.choose`, for negative tops too), `fib`, `fibPair` and `lucas`,
proved equal to their plain definitions on `Nat` in `MPN.Comb`, by product trees (the primorial's
primes from a sieve of Eratosthenes on odd numbers, and large binomial coefficients as the product
of their prime powers, by Legendre's formula, proved) and by doubling the index; and `GInt.remove`, GMP's
`mpz_remove`, which divides a factor out as often as it can, proved.

## Floating-point numbers (experimental)

The library `MPFloat` has correctly rounded binary floating-point numbers of any precision, in the
style of MPFR: `MPN.Float` (`MPN.W64.Float`, and `MPN.W32.Float` on 32-bit limbs) is `GFloat`
over `MPN.Nat`, a NaN, a signed infinity, a signed zero, or `±m·2ᵉ` with an `MPN.Nat`
significand and an unbounded `Int` exponent. Each operation takes the precision `p` in bits and a
rounding mode (to nearest with ties to even, toward zero, up, down, away from zero), and returns
the rounded result with its ternary value, the `Ordering` of the result against the exact one.
`add`, `sub`, `mul`, `fma`, `div` and `sqrt`, and the conversions `ofGNat`, `ofGInt` and `ofGRat`,
are proved to return the correct rounding of the exact result (`FloatSpec.RoundsTo`, stated over
`Rat`) and its ternary value; `cmp` is proved too. `ofFloat` and `toFloat` convert from and to
Lean's `Float`, and are tested against the hardware (`MPNTest/Float.lean`), like the operations
at 53 bits. No code of MPFR was used. This library is not covered by the promise under
[Stability](#stability) yet.

## From C

[CApi/README.md](CApi/README.md): `liblmpn.a` (built by `scripts/build_capi.sh`) gives C and C++
programs GMP's `mpz` and `mpq` interfaces over `MPN.Int` and `MPN.Rat`. Code written for GMP
compiles unchanged against its `gmp.h` and links against it instead of `-lgmp`, and its
header-only `gmpxx.h` gives GMP's C++ classes `mpz_class`, `mpq_class` and `gmp_randclass`;
`scripts/test_capi.sh` checks both against GMP.

## Stability

Releases are git tags `vX.Y.Z`, with release notes on GitHub. Starting with version 1.0.0,
breaking changes to the API are made only in a new major version. The following are not covered
by this promise:

- the kernels, classes and proofs behind the numbers (`MPN.Toom`, `MPN.FFT`, `MPN.Generic`,
  `MPN.Dispatch`, the `Arch/` modules, …), which are there to be shared, not used directly;
- the fields of `MPN.W32.Config` and `MPN.W64.Config`, and so the threshold options, and their
  default values;
- which lemmas are `@[simp]` or `@[grind]`;
- the library `MPFloat`, which is experimental;
- the C API (`CApi/`, `liblmpn.a`, its headers and `LMPN_VERSION`), which follows GMP's
  interface, and GMP may change that interface at any time;
- what changes in Lean, lean4-scalar-arrays or lean4-random force; the release notes say when
  this happens.

## The shared modules

| module | contents |
|---|---|
| `MPN.Sum` | finite sums `sumRange f n`, for column sums of products and the inverse FFT |
| `MPN.NatMod` | congruences modulo the Fermat numbers of the FFT |
| `MPN.Poly` | coefficient lists and their values `polyVal x cs`: sums, products, even and odd parts |
| `MPN.LimbArray` | `LimbArray A L`: arrays of limbs of `w` bits, and `valAt`, the value of a range of limbs, with its lemmas, for limbs of any width |
| `MPN.FFT.Roots` | the inversion of the FFT's transform modulo a Fermat number, on natural numbers |
| `MPN.FFT.Algebra` | the algebra of the transforms modulo `2ᴺ + 1` for any `N`: bit reversal, the butterflies, and the coefficients they give (`fft_coef`, and `fft_coef_cyc` for products modulo `x^K - 1`) |
| `MPN.FFT.Windows` | the forward and inverse transforms with their proofs, in place on windows of `n + 1` limbs of one array, over the class `WinOps` of residue operations modulo `2^(w n) + 1` on a `LimbArray`, for limbs of any width `w` |
| `MPN.FFT.Product` | Schönhage–Strassen products, products modulo `2^(w N) - 1` and squares on one flat array, with their proofs, over `WinOps` and the class `FFTOps` of the other in-place operations, the pointwise products an argument |
| `MPN.Toom.Ops` | `ToomOps A L`: the in-place passes of the Karatsuba and Toom methods on a `LimbArray`, the products below their thresholds and Karatsuba's middle term, with their specifications; `Toom.Config`, the thresholds |
| `MPN.Toom.Karatsuba` | Karatsuba's products and squares over `ToomOps`, with their proofs, for limbs of any width |
| `MPN.Toom.Steps` | the passes of `ToomOps` as equations on values, and the recombination of a product from its coefficients |
| `MPN.Toom.Interp` | the interpolations of degree 3, 4, 5, 6, 10 and 14 at natural points, in place on windows of one array, with their proofs, generated by `scripts/toom_interp.py` |
| `MPN.Toom.Toom` | the pieces of an operand, their values at the points and the products of the values, in windows of one array each |
| `MPN.Toom.Methods` | Toom-3, Toom-3 by 2, Toom-4 by 2, Toom-4, Toom-4 by 3, Toom-6, Toom-8 and the squares of Toom-3, Toom-4, Toom-6 and Toom-8, with their proofs, generated by `scripts/toom_methods.py` |
| `MPN.Toom.Mul` | `mulToom` and `sqrToom`: the choice of method by size and shape, recursively, down to Karatsuba |
| `MPN.WordGcd` | Euclid's algorithm on words, and the runs of Lehmer's steps on leading words |
| `MPN.Generic.Ops` | `NatOps α`: the operations of a representation of numbers at a base, with their specifications |
| `MPN.Generic.Barrett` | division by a reciprocal from Newton's iteration over `NatOps`, every estimate checked |
| `MPN.Generic.DC` | divide-and-conquer division (Burnikel and Ziegler) over `NatOps`, with the instance's base case |
| `MPN.Natural` | `GNat A`: a natural number as a word below `2⁶⁴` and as trimmed limbs above, with its arithmetic over the instance's `NatLimbs`, proved against `Nat` |
| `MPN.Integer` | `GInt A`: an integer as a sign and a `GNat A` magnitude, like GMP's `mpz`, with its arithmetic, bitwise operations, `gcdExt` and `powMod`, proved against `Int` |
| `MPN.Rational` | `GRat A`: a reduced fraction, like GMP's `mpq` and Lean's `Rat`, with its arithmetic, proved against `Rat` |
| `MPN.Prime` | GMP's primality tests (`probabPrime`, `nextPrime`, `prevPrime`) and the textbook tests they are proved to compute, stated on `Nat` and `Int` |
| `MPN.Jacobi` | the Jacobi and Kronecker symbols (`GInt.kronecker`), proved to compute the textbook algorithm on `Int` |
| `MPN.Generic.GcdExt` | the extended greatest common divisor over `NatOps`: half-gcd, Lehmer's steps and Euclid's algorithm, each with its matrix |
| `MPN.Generic.PowMod` | modular powers over `NatOps` by a window over the bits of the exponent, for residues and for Montgomery's form |
| `MPN.Redc` | Montgomery's reduction on limbs, with its proof |
| `MPN.Ntt.Product` | products by number-theoretic transforms modulo three or four word-sized primes (`NttOps`), recombined by the Chinese remainder theorem; the transforms are in `MPN.Ntt` |
| `MPN.Ntt.Cyc` | products modulo `2^(bits 2^k) - 1` by the cyclic convolution of the same transforms (`nttMulCyc`), at about half the cost of the full product, with their proof |
| `MPN.Comb` | factorials, multifactorials, primorials, binomial coefficients, Fibonacci and Lucas numbers, and the removal of a factor, with their proofs |
| `MPN.Root` | `k`-th roots on `GNat` and `GInt` by Newton's iteration at growing precision, and perfect powers, with their proofs |
| `MPN.Generic.Sqrt` | Zimmermann's Karatsuba square root over `NatOps`, with the instance's base case, and facts about `Nat.sqrt` |
| `MPN.SqrtSmall` | the square root with its remainder of one to four limbs on words only, over `WordArray`, with its proof |
| `MPN.SqrtIn` | Zimmermann's Karatsuba square root with its remainder in place, over `WordArray` and `ToomOps`: three arrays, the schoolbook division in place, with its proof |
| `MPN.Generic.HGCD` | half-gcd over `NatOps` (Schönhage, Möller), with the instance's base case |
| `MPN.Generic.Radix` | decimal strings by divide and conquer over `NatOps` |
| `MPN.Trim` | trimming (`trimTo k`, `isTrimmedTo k`), the limbs of a `Nat` by halves (`ofNatW`, `ofNatLen`), and comparison of windows and arrays (`ltWin`, `ltA`) on any `WordArray`, with `valAt` as their specification |
| `MPN.Dispatch` | the products and squares of both widths, written into a window: the choice between the FFT, the Toom methods and unbalanced pieces by the thresholds of a `MulConfig`; the FFT's pointwise products and squares by the FFT itself from those thresholds, two levels deep (`mulPD`, `sqrPD`), and by the Toom methods below; the wrapped product modulo `β^N - 1` of Barrett's division (`mulModW`), by the cyclic transforms from `mulModNTT` limbs and by the FFT below |
| `MPN.Bridge` | `Bridge A α`, a width's `NatOps α` with the conversions from and to `GNat A`, and over it Zimmermann's square root (`sqrtZ`), half-gcd and Lehmer's step on `GNat` |
| `MPN.Dispatch.Div` | the choice of a division of normalized operands over `NatOps` (divide and conquer, Barrett's division, the quotient alone) by the thresholds of a `DivConfig`, and of a square root over `GNat` (`SqrtConfig`) |

An algorithm written and proved over `NatOps` serves both libraries with only a new instance.
What each width keeps of its own is in its `Arch/` directory, its hand-tuned kernels (Comba's
products, the rows of the schoolbook product and square, division by two limbs, the carries and
high words of limbs), and in the glue between those kernels and the shared code.

## Benches and tuners

`Bench.Harness` and `Tune.Harness` (the library `Harness`) are the parts of the benches and tuners
that both widths share: the timing, the rows, the command line, the rows of `MPN.W32.Nat` and
`MPN.W64.Nat` against `Nat` (`bigRow`), and the crossover search. `Tune.Shared` tunes the
thresholds of the shared dispatchers once for any width (`tuneMul`, `tuneSqr`, `tuneDiv`). The
tuners measure size crossovers; the choices of algorithm follow GMP's on modern platforms.

What is left to do is in [TODO.md](TODO.md).

## Documentation

The documentation of the latest release is at
[www.dorais.org/lean4-mpn/doc](https://www.dorais.org/lean4-mpn/doc/), and each release has its
documentation attached on GitHub. `lake build MPN:docs MPN32:docs MPN64:docs MPN.Default:docs` in
the `docs` directory generates it locally.

-----

* The `Lean 4 / MPN` library is copyright © 2026 François G. Dorais. The library is released under
  the [Apache 2.0 license](https://www.apache.org/licenses/LICENSE-2.0). See the file LICENSE for
  additional details.
