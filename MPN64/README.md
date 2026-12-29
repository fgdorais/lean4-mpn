# MPN64: 64-bit limbs

Verified multi-precision arithmetic for Lean 4 on `UInt64` limbs, in the style of GMP's `mpn`
functions, stored in the unboxed arrays of
[lean4-scalar-arrays](https://github.com/fgdorais/lean4-scalar-arrays). Every operation is proved
correct against `Nat`. This is the library `MPN64` (namespace `MPN.W64`); `MPN32` is the GMP-free
`Nat` on `UInt32` limbs with the full set of algorithms, and `MPN` is the part the two share
(finite sums, polynomials, the kernels over `WordArray` and the base-generic algorithms of
`MPN.Generic`), which both import. The module names below are in `MPN64/`.

The high word of a 64-bit product and the division of two words by one are core's `UInt64.mulHi`
and `UInt64.divWide`, which Lean's runtime implements with `__uint128_t` where the C compiler has
it and portably otherwise; carries and borrows are comparisons of the wrapped words, such as
`x + y < x`, which C compilers turn into the carry flag. So the library is plain Lean, with no C of
its own, and the interpreter runs it.

## Operations

| module | functions | like GMP's |
|---|---|---|
| `MPN64.Arch.UInt` | `addh`, `subh`, `mulh` on `UInt32` and `UInt64`: the high words | |
| `MPN64.Config` | `Config`: the size thresholds of the algorithms; `config`, the library's, from its build options | GMP's `gmp-mparam.h` |
| `MPN.AddSubW` (shared) | `addW`, `subW`, `addN`, `subN`: the additions and subtractions, with the Toom kernels | `mpn_add`, `mpn_sub` |
| `MPN64.Arch.MulBasecase` | `mul1`, `addMul1`, `addMul2Loop` (two rows in one pass, its carries unboxed by lean4-scalar-arrays' `foldlInPlaceRangeWith2AccThen`), `mulBasecase` | `mpn_mul_1`, `mpn_addmul_1`, `mpn_addmul_2`, `mpn_mul_basecase` |
| `MPN64.Mul.Karatsuba` | `mulKaratsuba`, from `mulKaratsuba = 56` limbs, by `MPN`'s `MPN.Toom.mulKaratsuba` on `MPN`'s instance `toomOpsW` of the in-place passes, from `toomBase64` (`MPN64.Mul.ToomOps`): the products below the thresholds; Karatsuba's middle term is `MPN`'s `MPN.Toom.Mid` (`midW`) | `mpn_kara_mul_n` |
| `MPN64.Bits` | `lshift`, `rshift` (by `0 < s < 64`), `log2` | `mpn_lshift`, `mpn_rshift`, `mpn_sizeinbase` |
| `MPN64.Div.Limb` | `divRem1`: division by a limb, with `UInt64.div2` (128 by 64 bits) | `mpn_divrem_1` |
| `MPN64.Div.Basecase` | `divRem`: schoolbook division (Algorithm D) by `main`'s `MPN.Div.Basecase`, normalized by shifts | `mpn_tdiv_qr`, `mpn_sbpi1_div_qr` |
| `MPN64.Num` | whole arrays as numbers: `add`, `sub`, `mul`, `sqr`, `shl`, `shr`, `low`, `lt`, `divMod`, each returning a new array | |
| `MPN64.Div.DC` | `Num.divMod`: divide-and-conquer division (`MPN`'s `NatOps.divNorm`, Burnikel and Ziegler) from `divDC = 208` limbs, and Barrett's division with Newton's reciprocal of the top half of the divisor and wrapped remainders (`MPN`'s `NatOps.divMuT`, the products modulo `β^N - 1` by the cyclic number-theoretic transforms, `MPN`'s `Ntt.nttMulCyc`, from `mulModNTT = 640` limbs) from `divMu = 2560`; `Num.div`, the quotient alone, by Barrett's division without the last remainder (`NatOps.divQMuT`) from `divQMu = 2560` | `mpn_dcpi1_div_qr`, `mpn_mu_div_qr`, `mpn_mu_div_q` |
| `MPN.Generic.*` | shared with `MPN32` in `MPN`: `NatOps` (whole-number operations at any base), half-gcd (`HGCD`), decimal strings by divide and conquer (`Radix`); `Ops64` is the 64-bit instance on `MPN64.Num` | `mpn_hgcd`, `mpn_get_str`, `mpn_set_str` |
| `MPN64.Arch.LinComb`, `MPN64.Gcd` | `mulSubMul` (`a x - b y` in one pass), `mulAddMul` (`a x + b y`); `Num.gcd`: Euclid's algorithm on pairs of words (`gcd2`) up to two limbs, Lehmer's algorithm, and half-gcd (`MPN`'s `Bridge.hgcd`) with Lehmer's steps at its base | `mpn_gcd_22`, `mpn_hgcd_mul_matrix1_vector`, `mpn_hgcd_matrix_mul_1`, `mpn_gcd` |
| `MPN64.Decimal` | `Num.toDecimal`, `Num.ofDecimal?`: chunks of 19 digits, divide and conquer on long numbers | `mpn_get_str`, `mpn_set_str` |
| `MPN64.Sqrt` | `sqrt2`: the root of a double word by Newton's iteration on words | |
| `MPN64.Nat` (`sqrtRem`) | the square root with its remainder: on words up to 4 limbs, in place up to `2 sqrtBase` limbs (`MPN.SqrtIn`, Zimmermann's Karatsuba square root on three arrays), and above by the same recursion on numbers (`MPN.Bridge.sqrtZ`) with the in-place root as its base, from `sqrtBase = 512` limbs; `MPN64.Nat.sqrt`, the root alone, by the same recursion on numbers down to roots of `sqrtRootBase = 88` limbs | `mpn_sqrtrem` |
| `MPN64.Mul.Toom` | by `MPN`'s `MPN.Toom.mulToom` and `MPN.Toom.sqrToom` on `toomOpsW`; `mulToom`: Toom-8 from `mulToom8 = 1792` limbs, Toom-6 from `mulToom6 = 768`, Toom-4 from `mulToom4 = 512` and Toom-4 by 3 from `mulToom43 = 592` limbs, Toom-3 from `mulToom3 = 368`, Toom-3 by 2 from `mulToom32 = 192` and Toom-4 by 2 from `mulToom42 = 104` limbs, by the shape; `sqrToom`: the Toom-8 square from 2816 limbs, the Toom-6 square from 1039, the Toom-4 square from 714, the Toom-3 square from 544 | `mpn_toom8h_mul`, `mpn_toom6h_mul`, `mpn_toom44_mul`, `mpn_toom43_mul`, `mpn_toom33_mul`, `mpn_toom32_mul`, `mpn_toom42_mul`, `mpn_toom8_sqr`, `mpn_toom6_sqr`, `mpn_toom4_sqr`, `mpn_toom3_sqr` |
| `MPN.FFT.Fermat` | in place on windows of one array, modulo `2^(64 n) + 1`: `normAt`, `addModAt`, `subModAt`, `mulPow2At` | `mpn_fft_add_modF`, `mpn_fft_sub_modF`, `mpn_fft_mul_2exp_modF` |
| `MPN.FFT.Windows` (shared) | `WinOps.fwd`, `WinOps.inv`: the transforms of length `2ᵏ`, in place, on `MPN`'s instance `winOpsW` | `mpn_fft_fft`, `mpn_fft_fftinv` |
| `MPN64.FFT.Mul` | `fftMul`, `fftSqr`: Schönhage–Strassen with `2ᵏ` pieces, the pointwise products and squares by the FFT itself from `mulFFT` and `sqrFFT` limbs, two levels deep, and by the Toom methods below (`MPN`'s `Dispatch.mulPD`, `Dispatch.sqrPD`); `MPN.W64.mul` and `MPN.W64.sqr`, by `MPN`'s `Dispatch.mul` and `Dispatch.sqr`, which split unbalanced products into pieces (`mulChunked`) and choose the FFT from `mulFFT = 6144` limbs in the larger operand and `sqrFFT = 5120` limbs, and `mulToom` or `sqrToom` below | `mpn_mul_fft`, `mpn_mul`, `mpn_sqr` |
| `MPN64.Arch.SqrBasecase` | `sqrBasecase` | `mpn_sqr_basecase` |
| `MPN64.Sqr.Karatsuba` | `sqrKaratsuba`, from `sqrKaratsuba = 88` limbs, by `MPN`'s `MPN.Toom.sqrKaratsuba` | `mpn_kara_sqr_n` |

`MPN64.Arch.UIntArray` holds the general tooling: the instance `limbArray64` of `MPN`'s `LimbArray`,
whose `valAt` is the value of a range of limbs; `USlice`, a region of an array with `USize`
bounds; `foldUInPlace`, the in-place loop; and `foldUInPlace2`, the in-place loop that reads other
windows of the array it writes. `MPN.Sum`, `MPN.NatMod`, `MPN.Poly`, `MPN.FFT.Roots` and
`MPN.FFT.Algebra` (from `MPN`) are mathematics on `Nat`: finite sums, congruences, polynomials,
the inversion of the transform, and the butterflies and coefficients of the transforms modulo
`2ᴺ + 1`. `MPN.FFT.Windows` (also from `MPN`) holds the transforms and their proofs for any limb
width, over the class `WinOps` of residue operations.

## Conventions

- **Operands and results are `USlice`s.** A function writes its result into the limbs of the slice
  `r` and returns the new array, with the carry or borrow out where there is one. It writes as
  many limbs as its slices allow, or, for the products and squares, none when `r` is too short.
- **Every function has three theorems:** the array keeps its size, the limbs outside the ones it
  writes are unchanged, and the value of the limbs it writes, through `valAt`. The first two need
  no hypotheses.
- **The fast loops are proved equal to the simple ones.** Each loop is written as a plain
  recursion with `uget` and `uset`, which is what the theorems are about, and compiles, through a
  `@[csimp]` lemma or a continuation, to `foldUInPlaceThen` or `foldUInPlace2Then`, which `@[csimp]`
  lemmas in turn replace with lean4-scalar-arrays' in-place folds (`foldlInPlaceRangeThen`,
  `foldlInPlace2Then`). Those make the array exclusive once and then store without checks. The
  library has no `implemented_by` and no C of its own.

## Building

```sh
lake build        # the library
lake test         # the tests, which check every operation against Nat, compiled
lake build -K gmp=<path to libgmp.a> bench64  # then .lake/build/bin/bench64, see BENCH.md
lake exe tune64     # the thresholds for this machine, see below
```

The toolchain is Lean `v4.38.0-rc2`. [BENCH.md](BENCH.md) has the timings against `Nat`, how to
run them, and a history of the changes that affected speed.

## Tuning

Multiplication, squaring, division, the greatest common divisor and decimal strings switch
algorithms at size thresholds collected in `MPN64.Config`; the functions that dispatch take a
`Config`, and the library's `MPN.W64.config` comes from its build options. The size crossovers were
measured on Zen 3 and, for the setting `arm` (below), on an Apple M2; the choices of algorithm
follow GMP's. `lake exe tune64` measures them on yours in a few minutes and prints the options that
set them. A project that depends on
this library passes them with its `require`, together with `march`, which compiles the library's C
code for a given processor:

```toml
[[require]]
name = "lean4-mpn"
git = "https://github.com/fgdorais/lean4-mpn"
rev = "main"
options = { march = "native", w64_mulKaratsuba = "48", w64_divDC = "384" }
```

The keys are the fields of `MPN64.Config`: `mulKaratsuba`, `mulToom3`, `mulToom32`, `mulToom42`,
`mulToom43`, `mulToom4`, `mulToom6`, `mulToom8`, `mulFFT`, `mulFFTUnbal`, `mulFFTMin`,
`mulUnbalanced`, `mulChunkMax`, `sqrKaratsuba`, `sqrToom3`, `sqrToom4`, `sqrToom6`, `sqrToom8`,
`sqrFFT`, `mulNTT`, `sqrNTT`, `mulModNTT`, `divDC`, `divMu`, `divQMu`, `div1Recip`, `div1Unnorm`,
`div32Recip`, `div2Rows`, `divQTop`, `sqrtZimmermann`, `sqrtBase`, `sqrtRemRenorm`, `sqrtRootBase`, `gcdHalf`,
`strDC` and `parseDC`; an invalid value stops the build. Lake keeps the
configuration it elaborated, so after changing the options, build once with `lake build -R`. In this package itself, the same
options go on the command line: `lake build -R -K w64_mulKaratsuba=48`.

### Settings for arm and x86

Two sets of thresholds come with the library, chosen when it is built: `x86`, the defaults of
`MPN64.Config`, and `arm`, which differs from them where Apple silicon measured otherwise. The
`lakefile.lean` takes `arm` when the Lean toolchain that runs Lake targets arm64 (its
`System.Platform.target` starts with `arm64-` or `aarch64-`: macOS, Linux and Windows on arm) and
`x86` otherwise. The option `platform` chooses one instead, and a threshold given by its own option
wins over both:

```toml
options = { platform = "x86" }                      # the defaults, also on arm
options = { platform = "arm", w64_mulNTT = "448" }  # arm, but the transforms from 448 limbs
```

or `lake build -R -K platform=arm` in this package. The thresholds of `arm`
(`platformThresholds64` in `lakefile.lean`, with their measurements):

| threshold | `x86` | `arm` | on an Apple M2, `arm` against `x86` |
|---|---:|---:|---|
| `divMu`, `divQMu` (Barrett's division) | 2560 | 2048 | `div` −10% at 2048 limbs, −19% at 2304 |
| `mulNTT` (products by the transforms) | 640 | 384 | `auto` −22% to −26% at 448–576 limbs |
| `sqrNTT` (squares by the transforms) | 896 | 640 | `autosqr` −14% to −28% at 640–832 limbs |

The `x86` values were measured on Zen 3 and checked on Zen 4 and Ice Lake; on Zen 3 the `arm`
division is 14% slower at 2048 limbs. The `arm` values were measured on an M2 and checked on an M1
and a Neoverse-V3 (within about 1% of their best). The choice depends on the toolchain, not on the
processor: an x86 toolchain under Rosetta builds `x86`, and a build for another machine takes the
building machine's setting unless `platform` is given. Lake keeps the setting in the configuration
it elaborated, and elaborates it again when the toolchain's target changes. The thresholds are
compile-time constants, which the proofs of their bounds need, so the choice cannot wait for run
time.

Every change of a threshold is measured on both settings (an Apple M2 for `arm`, Zen 3 for `x86`):
when the best values differ, `arm` gets its own entry in `platformThresholds64`, and when they agree
(as `sqrtRootBase` does) the default serves both.

The Tune workflow of the repository (run by hand) runs `tune64` on GitHub's x86 and arm runners for
Linux, macOS and Windows, or on one of them, and puts a table of every runner's thresholds against
the defaults in the run's summary (`scripts/tune_md.py`), or with `mode = curves` the cost curves
below. Shared runners are noisy: a rough check, not a measurement to set a default from.

### Cost curves

`tune64` finds where one step of each method starts to beat the methods below it, like GMP's
`tuneup`. That crossover can be far from the value that is best for the whole operation, since a
threshold also changes every larger size through the recursion. `lake exe tune64 curve
[threshold…]` measures that instead: for each threshold, the time of the whole operation through
the library's dispatcher for eight values, from a sixth of the library's value to twice it, at ten
sizes from the least value to one and a half times the largest, the other thresholds at the
library's values. It prints one line `curve <threshold> <size> <value> <ns>` a point, about two
minutes for all of them.

`scripts/tune_curves.py [--md] FILE…` combines the curves of several machines, each named by the
first line `Runner: …` of its file (the fastest time of each point is kept over the runs in it).
The cost of a value on a machine is the geometric mean, over the sizes, of its time over the best
value's at each size. The script proposes for each threshold the value with the least worst cost
over the machines, then the least mean, but keeps the library's value unless the proposal's worst
cost is lower by more than 2% (`--margin`), which is about the noise of these slowdowns. Run it on
the machines that share a setting, and check a change with a bench of both builds: the curves time
one operation per threshold, and another operation can depend on it (`sqrtBase` also sets how far
`sqrtRem` works in place, which is why the root alone has its own threshold, `sqrtRootBase`, whose
curve times it). The Tune workflow does this on the
runners with `mode = curves` (`runs` per runner, 3 by default) and puts the table in the run's
summary.

`MPN64.Config` imports `Lean` at compile time for its thresholds, so write the main file of a
program as a `module` with a `public def main`: a main file that is not a module initializes
everything its imports use at compile time too, and links all of Lean.
