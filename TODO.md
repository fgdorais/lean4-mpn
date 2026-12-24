# TODO

Both libraries are verified end to end: every public operation is proved correct against `Nat`,
with no `sorry` and only the standard axioms. What is left is speed, sharing, tuning, more
operations, and tooling. The timings and the history of the changes that affected them are in
[MPN32/BENCH.md](MPN32/BENCH.md) and [MPN64/BENCH.md](MPN64/BENCH.md); what was done before the
two widths moved into one package is in the history of `MPN32/TODO.md`. 32-bit limbs (`MPN32`)
are legacy since `MPN64` became plain Lean: the items below about them are notes, not plans.

## Performance

The target on 64-bit limbs (since 2026-11-09): within 4× of GMP's kernels, the `mpn` column of the
bench, from 256 limbs (16,384 bits), and within 4× of `Nat` below. Below 256 limbs the gaps to `mpn`
are fixed costs, mostly the allocation of results and, in the square root's recursion, of every
step, which call for different work than the algorithms and kernels of large numbers; all operations
are within 4× of `Nat` there. Against `mpn` from 256 to 16384 limbs, products are 2.2–2.8× and
squares 2.2–3.2× since the Toom passes on one array (`4782391`, 2026-11-13; worst at 4096, where
Toom-8 hands over to the FFT); from 256 limbs (`0987e74`, `599df9a`) division is 1.5–3.0×, `gcd`
1.5–2.4× and the square root 2.3–3.0×; subtraction is 3.3–3.4× since `2b3324c`. On an Apple M2
(`de05df3`, 2026-12-06) products are 2.2–3.0× `mpn_mul` from 256 to 3072 limbs and 2.7–3.4× from
6144 to 65536, squares 2.0–3.1× `mpn_sqr`, both thinnest where Toom-8 hands over to the FFT:
3.5–3.7× for products at 4096 and 5120 limbs and 3.6–3.9× for squares at 4096, where no threshold or
`fftKFactor` gains beyond ±5%; the Toom methods alone, which `MPN.mul` does not use there, pass 4×
from about 12288 limbs. The items over the target come first.

- [ ] **Reading decimal strings** on an Apple M2 is 2.1–3.4× `mpn_set_str` from 64 to 8192 limbs
  (2026-12-06: chunks two at a time, `scanB`, leaves of 9600 digits, `parseDC = 1344`), worst
  from 2048 limbs, where two thirds of the divide and conquer is its products. What is left: the
  products and the squares of the powers, and 32-bit, whose thresholds are untuned. On x86 the
  base case's loop compiles to a separate low product (`imul` and `mul`).

Below 256 limbs, under the target's 4× of `Nat` but far from `mpn`:

- [ ] **The square root** below about 256 limbs is Zimmermann's recursion with Newton's iteration at
  its base (`MPN.Generic.Sqrt`), on words for three or four limbs (`MPN.SqrtSmall`). The square root
  in place that was here from 2026-12-14 (`SqrtW`) followed GMP's LGPL `mpn_dc_sqrtrem` closely and
  was removed on 2026-12-24; on the cloud machine the square root is now 2–3× slower than it was
  from 6 to 64 limbs, 1.4× at 256 and even from 1024. An in-place version written from
  Zimmermann's paper alone, by someone who has not read GMP's code, would win it back.
- [ ] **Decimal strings** below 256 limbs are 2.2–3.9× `mpn_set_str` to read on an Apple M2
  (2026-12-06, 3.9× at 16 limbs) and 2.5–4.1× `mpn_get_str` to write (`81dfc27`). `bofstr`, through
  `GNat.ofString?`, is still 6.2× at 16 limbs and 4.3× at 64.
- [ ] **Division on 64-bit limbs**: since `c4bc02b` (Barrett's division by the top half of the
  divisor) `Num.div` runs at 2.3–3.0× `mpn_tdiv_qr` from 1024 limbs (2.9–3.6× `Nat`), worst near
  4096 where the divide-and-conquer division hands over. GMP's division is about 2.1 of its own
  products.
- [ ] **Quotient-only division with an approximate quotient** (GMP's `mpn_div_q` with
  `divappr`): `/` computes, through the low halves of Burnikel–Ziegler's products and Algorithm
  D's last steps, a remainder it throws away. A quotient off by at most one and then checked needs
  high-half products (`mulhi` variants of the base case, Karatsuba and Toom-3) and a proof of the
  error bound: a big project. On 32-bit limbs at 1024 limbs, Comba is about 50% of the time and
  `subMul1` 25%, so faster products help it most. Ruled out on 32-bit limbs: a carry chain under
  three operations in `subMul1` (LLVM reassociates it). Schoolbook division takes two quotient
  limbs per pass since `4143568`, on both widths.
- [ ] **The cost of small divisions**: both widths normalize by shifts in `main`'s
  `Schoolbook.workS`, without copying a normalized divisor (`adfb500`), `/` copies out the quotient
  alone and `%` keeps the remainder in the array of the division (`db395d1`), and `%` by a word
  writes no quotient (`6d99d39`). On 64-bit limbs `MPN.Nat`'s `/` is 1.3–1.7× `Nat` from 2 to 8
  limbs and `%` 1.1–1.6×; what is left of the fixed cost is the array of the division, the shifted
  divisor and the result, and on 64-bit limbs the slice structures of `Num.divModBase`.
- [ ] **Toom passes left unfused** (the one-array work ended 2026-11-11, history in the BENCH
  files): every method keeps its values and products in windows of one array, the first stage of
  degrees 4 to 6 is one pass (`ToomOps.sub3Lin`), the values of three pieces at three points one
  pass (`ToomOps.evals3`), and each run of three chained passes one pass (`ToomOps.sub3Chain`).
  What is left, each worth a few percent at most:
  - the values of Toom-6 and Toom-8, one pass per piece and point (`evalsW`'s generic loop): 5% of
    `mulToom` at 3584 limbs on 64-bit limbs before `eb1c37c`, and several points per pass would
    need one carry each;
  - chains of other shapes: of two windows, ending in the result (the top window minus `m c_D` in
    the conversion from Newton's basis), or around a shift or an exact division (`inplace` loops
    take up to eight loop variables since lean4-scalar-arrays v2.0.0, so four is no longer the
    limit);
  - Toom-4's second stage, which has no chain of three (Toom-3's is three passes,
    `ToomOps.toom3Stage`, and its first and second passes could be one, with seven loop
    variables: 0.1 µs of 45 µs at 384 limbs on x86);
  - the recombination of Toom-3's products (a zeroing and three additions, 1.7% of Toom-3 at 384
    limbs on x86);
  - one-pass values for two points or two pieces (Toom-3 by 2, Toom-4 by 2): `evals3` with the
    third point lost 0.6%, so it needs its own step and a fold of two windows, for under 1%.
- [ ] **A shorter dependency chain in division by a limb**, for CPUs with slow division (GMP's
  `mpn_div_qr_1n_pi1`, which keeps a partly reduced two-limb remainder and takes the quotient off
  the chain): the loop is bound by the latency of one step, about 14–15 cycles on Zen 3, and a
  precomputed reciprocal alone does not shorten it (3% slower on Zen 3, whose divider is fast).
- [ ] **What is left of the M2 regression of lean4-scalar-arrays#73**, after its fix in its
  v1.6.0 (lean4-scalar-arrays#100, here since `c0b4cf3`): main is within ±3% of `53e387d` on the M2
  except 32-bit `mul` and `bmul`, 7–8% slower at 16 limbs only (likely code layout), and 64-bit
  `and`, `or` and `xor`, 5–13% slower at 2 to 6 limbs.
- [ ] **Small sizes accepted for sharing**: `MPN.W32.ofNat` is 2–10% slower from the shared
  writer of a `Nat` (`WordArray.ofNatW`), against the old two limbs per word of 32-bit limbs. 32-bit `add` is 6–10% slower at 4 to 32 limbs on the shared `addW` (`478b578`), about
  3 ns: two folds and their setup, where the old loop copied `a` with a `memcpy` and added `b` in
  place with one fold.

## Algorithms

- [ ] **The FFT, next**: a butterfly is two passes, `a ± b` in one (`WinOps.addSubMod`, since
  `971e47d`) and the product by `2ᵉ` in the other, with the shift by `e mod w` bits in the passes
  of the rotation by `⌊e / w⌋` limbs (`rotShlAt`, which replaced a rotation and a shift in place).
  One pass for the whole butterfly would write the shifted difference into the scratch window and
  swap the two, like GMP's pointers, so it needs a table of the windows' offsets in the
  transforms, and a fold with three carries (the sum, the difference, the shift). By callgrind on
  64-bit limbs at 16384 limbs (2026-11-25), the products by `2ᵉ` are about 10% of the
  instructions of an FFT product (`rotShlAt` 7%, `rotAt` 4%), part of which a fused pass would
  still do, which bounds the gain. `fftK` on an Apple M2 (2026-11-25, `fft7` to `fft12`): the
  default is within 1% of the best `2ᵏ` pieces from 8192 to 65536 limbs, and 11% slower at 4096
  (`k = 9` against `8`), below `mulFFT`; Zen 3 not measured again. The pointwise products and
  squares go through the FFT itself from `mulFFT` and `sqrFFT` limbs, two levels deep
  (`Dispatch.mulPD`, `Dispatch.sqrPD`), as full products reduced afterwards; with `fftK`'s
  `K ≈ √(c T)` their residues have about `0.6 √T` limbs and reach the thresholds only from about
  10⁸ limbs, so the recursion waits for a smaller `K` at large sizes, and then for GMP's negacyclic
  product modulo `2ᴺ + 1` (half the transform) to be worth its algebra.
- [ ] **Toom-8½, Toom-6 by 5 and the like**: the generators (`scripts/toom_interp.py`,
  `scripts/toom_methods.py`) handle any degree, and `newton_schedule` keeps the multipliers below
  the degree. Unbalanced Toom-6 and Toom-8 shapes (beyond six fifths, eight sevenths) still go to
  Toom-4 by 3; on 1:2 shapes Toom-4 by 2 and Toom-3 by 2 tie (±1%) from 1024 to 3072 limbs on
  64-bit limbs, so Toom-6 by 3 looks doubtful. The Toom-8 square loses on 32-bit limbs (its
  default is never there).

## Sharing

- [ ] **What each width keeps**: its `Arch/` kernels, its `Nat` instance (`natLimbs32`,
  `natLimbs64`) and gcd instance, and its decimal chunks. The division by several limbs,
  normalization and dispatch included, is shared since `985e2ce` (`MPN.Div.Driver`); each width
  keeps its divisions by one limb (and two on 32-bit limbs) and the glue to them. `NatOps` on
  arrays is shared since `a84e2ff` (`WordArray.opsA`), on both widths since `4e5e269`.

## Tuning

- [ ] **Defaults for more machines**: the size crossovers of both widths were measured on one
  Zen 3; the choices of algorithm follow GMP's on modern platforms (`div1Recip`, `div1Unnorm`,
  `div32Recip`, `sqrtZimmermann`, `sqrtBase`). Earlier runs on an Apple M2 and GitHub's EPYC 7763
  and Xeon 6973P-C agreed on the unbalanced Toom methods but not on Karatsuba, division by blocks
  and squaring, which would need defaults per architecture (`mpn_config%` choosing by the build
  target); the history is in `MPN32/BENCH.md`. Tuning across machines comes last, once the
  algorithms are in.
- [ ] **The tuners measure one step of a method at a time**, which can disagree with the whole
  dispatcher: on 32-bit limbs `tune32` (2026-11-01) put `mulToom6` at 1024 below `mulToom4` at
  1152, and its whole set was within ±2% of the defaults end to end, so the defaults stayed. Check
  a tuned set end to end (`lake build -R -K …`, then the bench with `--no-nat`) before adopting it.

## Proof engineering

- [ ] **The slice coercion `a ↦ a.toSlice 0 a.size`** on 32-bit limbs: `simp` and `split` rewrite
  inside it before `toNat_toSlice` can fire, so proofs rewrite with `toNat_toSlice` first or prove
  one equation per branch. A simp lemma for `toNat (a.toSlice 0 n)` with `a.size ≤ n` would remove
  most of these.
- [ ] **Report to Lean**:
  - a private `implemented_by` target attached with a separate `attribute` command is not visible
    to other modules (worked around in lean4-scalar-arrays#14 by making the impls public);
  - the equation lemmas of a recursive definition whose body has an `if` on large `UInt64` literals
    make the kernel recurse too deeply (worked around by moving the step out of the recursion);
  - the kernel overflows its recursion depth checking `rfl` between a definition and its
    unfolding when an argument contains `x * 4294967296` with `x : UInt64` and the body compares it
    with a literal, where `<<< 32` is fine;
  - the compiler replaces a literal `true` with a `decide` known to be `true` in that branch, such
    as the condition of an enclosing `if h : … then`, which put a loop-invariant comparison in a
    carry chain;
  - a join point whose branches return a word boxes it, an allocation per step in a loop
    (`ltWin`'s limb on 32-bit limbs, the pairs of `div32Step`).

## C API

- [ ] **`gmp_scanf` and its family** (possible, not planned): C glue only, with nothing to prove.
  It would have to follow the whole of `scanf`'s format syntax, including how many characters a
  directive consumes, what it pushes back, and what a partial match returns, either in our own
  parser or by splitting each format between it and the system's `scanf`. Worth doing only if a
  program needs it; `mpz_inp_str` covers the simple cases.
- [ ] **Positional arguments in `gmp_printf`** (`%2$d`; possible, not planned): C glue only.
  `CApi/c/printf.c` returns -1 on them now. They need a first pass over the format to learn every
  argument's type, then a `va_list` read in order, and each directive sent to `snprintf` without
  its position. Worth doing only if a program needs it.
