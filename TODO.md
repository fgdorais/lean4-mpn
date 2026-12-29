# TODO

Both libraries are verified end to end: every public operation is proved correct against `Nat`,
with no `sorry` and only the standard axioms. What is left is speed, sharing, tuning, more
operations, and tooling. The timings and the history of the changes that affected them are in
[MPN32/BENCH.md](MPN32/BENCH.md) and [MPN64/BENCH.md](MPN64/BENCH.md); what was done before the
two widths moved into one package is in the history of `MPN32/TODO.md`. 32-bit limbs (`MPN32`)
are legacy since `MPN64` became plain Lean: the items below about them are notes, not plans.

## Performance

The target on 64-bit limbs (since 2026-11-09): within 4× of GMP's kernels, the `mpn` column of the
bench, from 256 limbs (16,384 bits), and within 4× of `Nat` below. Where things stand, on a Ryzen 5
5600X with a static GMP 6.3 (`0dd5a0c`, 2026-12-25; `div` and `sqrt` at `9f812b4`, 2026-12-28;
fastest of 3), MPN time over `mpn` time:

| op | 64 | 256 | 1024 | 4096 | 16384 |
|---|---:|---:|---:|---:|---:|
| `auto` | 1.98× | 2.21× | 1.89× | 1.42× | 1.56× |
| `autosqr` | 1.75× | 2.07× | 2.10× | 1.36× | 1.66× |
| `div` | 1.29× | 1.56× | 1.86× | 1.89× | 1.24× |
| `sqrt` | 3.36× | 1.70× | 1.75× | 2.17× | 2.11× |
| `gcd` | 1.87× | 1.62× | 1.57× | 2.12× | 2.03× |
| `str` | 3.96× | 2.45× | 2.12× | 2.16× | 2.31× |
| `parse` | 2.18× | 2.01× | 2.84× | 2.67× | 2.02× |

Everything is under the target from 256 limbs; products and squares go through the
number-theoretic transforms from `mulNTT = 640` and `sqrNTT = 896` limbs (PR #26). The square root
below 1024 limbs is faster since (PR #74). The small-number figures come from benches of the C API
against GMP, not in the repository (cloud callgrind, 2026-12-23; Ryzen, 2026-12-25). The items come
in order of the size of the gap and how many operations they reach. Anything taken from GMP
must come from published papers or its manual, not its source (LGPL).

### Large numbers

- [ ] **Writing decimal strings**: `str` was 2.9–3.4× `mpn_get_str` from 256 limbs and 4.1× at 64
  (Ryzen, `5a784a4`). Since PR #78 the divisions are by the powers without their zero low limbs and
  no power is squared past the last that divides: 2.1–2.5× `mpn_get_str` from 256 limbs on the
  Ryzen and the M2 (`0dd5a0c`, above), but still 4.0× (Ryzen) and 3.2× (M2) at 64 limbs, where
  the two machines disagree on `strDC`: on the M2 the divide and conquer is 5% faster than the
  base case at 64 limbs, on the Ryzen the base case is 12% faster and the divide and conquer wins
  from 80 (`tune64 strTable`, 2026-12-25); `strDC` stays 64. Reusing a reciprocal per power (Barrett steps) lost below 16384 limbs. What is left: the
  divisions are still most of the time (about two thirds at 1024 limbs, the base case a quarter),
  and the leaves (`decBaseSize`) and `strDC` were tuned before this change. Kim Morrison's draft
  for core (2026-12-21) was 1.5–1.8× faster at every size before PR #25 took its digit buffer.
  `NatOps.toDec` divides by `10^(2ʲ)` at every level, so its cost is that of the divisions, about
  2–3 products each. A scaled remainder
  tree (Bernstein, "Scaled remainder trees", 2004; see also Brent–Zimmermann, *Modern Computer
  Arithmetic*, §1.7 on base conversion) computes once an approximation of `x / 10^(2ʲ)` at the top
  and then each level by one short product, with no division; the error analysis decides how many
  guard limbs each level needs and is the proof. `strDC` is 64 and the leaves `decBaseSize` 32
  since 2026-12-25, as measured on an Apple M2 (`tune64 strDC`, `tune64 strTable`), in line with
  x86, where the base case beat the divide and conquer up to about 64 limbs after PR #25. On Zen 3
  `tune64` finds `strDC` 72 and leaves of 24 and 32 within 0.2%, so both stay.
- [ ] **Barrett's thresholds since the cyclic transforms**: the wrapped products `mulMod` (modulo
  `B^N − 1`) of Barrett's division (`divMuW`, `divQMuW`) and its Newton reciprocal (`recipG`) go
  through the cyclic transforms (`Ntt.nttMulCyc`, from Kim's draft) from `mulModNTT = 640` limbs
  since 2026-12-28, and `divMu`, `divQMu` moved 6144, 4096 → 3072 from cloud x86 searches (3072
  for both, three times; the old build finds 6144–7168 and 5120 there). `div` is 1.15–1.4× and
  `divmod` 1.15–1.45× faster from 3072 limbs on the cloud machine. Zen 3 finds 3072 too (`div`
  now 1.2–2.0× `mpn_tdiv_qr` from 2048 limbs) and the M2 2048 (2026-12-28). A bench of both
  builds from 1792 to 3072 limbs then moved both to 2560: from 2048, Zen 3 is 14–15% slower at
  2048 limbs and 3% at 2304, but 13–15% faster at 2560 and 2816; the M2 is 6–32% faster from
  2048 to 2816 (32% at 2560), so 2560 keeps the gains both share. The square root, `gcd` and `parse` hardly move:
  their divisions are below `divMu`. `divDC` measures 288 on the M2 and 352–368 on Zen 3
  (2026-12-25), but it stays at 208: the quotient alone by blocks wins from about 208 limbs on Zen
  3 and the quotient with the remainder from about 350 (at 288, `divmod` 10–19% faster at 208 to
  272 limbs, `div` 3–12% slower). A separate threshold for the quotient alone, as `divQMu` is for
  Barrett's, would serve both.
- [ ] **`gcd` from 4096 limbs** (2.0–2.1×): the half-gcd's matrix products are full products, and
  `gcdHalf` predated the transforms. Applying the matrix to the remainders
  could then use wrapped products, since the size of the result is known in advance, which needs the
  item above. Retuned with the transforms (2026-12-25): 1280 on an Apple M2 and 1152–1280 on Zen 3,
  half-gcd from 1024 to 1536 limbs within 1–2% from 1536 to 8192; `gcdHalf` 1536 → 1280.
- [ ] **The square root from 1024 limbs** (1.9–2.3×): Zimmermann's recursion costs about one
  division of half the size per level, so it follows division and the item on wrapped products. The
  root-only top level (`sqrtTopAux`, PR #25) is in.
- [ ] **Reading decimal strings** (`parse`, 2.0–2.8× `mpn_set_str` from 256 limbs, worst at 1024):
  about two thirds of the divide and conquer is the products of the powers and the squares that make
  them. `parseDC = 1344` and the leaves of 9600 digits were tuned on an Apple M2 before the
  transforms existed; `tune64 parseDC` finds 1280 again with them on the M2 and 1024 on Zen 3
  (2026-12-25), so `parseDC` 1344 → 1152 between them (on Zen 3 `parse` −13% to −20% at 1152 to
  1280 limbs). Kim's draft splits at `len / 2` (balanced) rather than
  at the powers of two, which keeps the products balanced; worth measuring. Below 256 limbs `parse`
  is 2.2–3.9× on the M2 and `GNat.ofString?` adds its own cost (6.2× at 16 limbs, 4.3× at 64,
  2026-12-06). 32-bit is untuned.
- [ ] **The transforms themselves**: the product is computed into a fresh array and copied into the
  destination (`nttMulW` ends in `W.copyIn`), a copy and an allocation per product; the cost is flat
  between jumps of the transform length (3·2ᵏ), so dispatching to Toom just below a jump and to the
  transforms just above may gain near `mulNTT`; on the M2 the transforms win from 448 and 640 limbs
  (tune64, 2026-12-21) against the defaults 640 and 896, kept as a middle between machines.
- [ ] **Toom-6, Toom-8 and the FFT no longer run for most 64-bit products**: with `mulNTT = 640`
  below `mulToom6 = 768`, and `sqrNTT = 896` below `sqrToom6 = 1039`, the transforms take every
  product and square on 64-bit limbs before Toom-6 or Toom-8 would, and since PR #81 the cyclic
  transforms take the wrapped products (`mulMod`) from `mulModNTT = 640` limbs. The FFT still runs
  for unbalanced products whose smaller side has 352 to 639 limbs and whose larger side has
  `mulFFTUnbal` or `mulFFT` limbs, for wrapped products below 640 limbs (which Barrett's division,
  from `divMu = 2560`, does not ask for), beyond the transforms' largest length, and on 32-bit
  limbs, which have no transforms. So the items under Algorithms on Toom-6 and Toom-8's passes and
  on the FFT concern 32-bit limbs and those unbalanced products. Toom-3 and Toom-4 still matter
  from 368 to 640 limbs.
- [ ] **Division on 64-bit limbs**: since `c4bc02b` (Barrett's division by the top half of the
  divisor) and PR #81 (its wrapped products by the cyclic transforms, `divQMu` 3072, now 2560), `Num.div`
  runs at 1.9× `mpn_tdiv_qr` from 1024 to 4096 limbs, 1.6× at 8192 and 1.2× at 16384 on Zen 3
  (2026-12-28), worst around 2048 to 4096, just below where Barrett's division takes over. GMP's division is about 2.1 of its own
  products. Quotient-only division with an approximate quotient (GMP's documented `divappr`
  approach): `/` computes, through the low halves of Burnikel–Ziegler's products and Algorithm D's
  last steps, a remainder it throws away. A quotient off by at most one and then checked needs
  high-half products (`mulhi` variants of the base case, Karatsuba and Toom-3) and a proof of the
  error bound: a big project.

### Small numbers (C API against GMP, 1 to 16 limbs)

Instruction counts are callgrind's on the cloud machine (2026-12-23, `sb.c`), GMP with its generic
x86-64 kernels; the Ryzen's times (2026-12-25) average 5× GMP at 1 to 16 limbs.

- [ ] **The layers of a small operation**: reusing the result variable's memory (2026-12-28,
  `MPN/Reuse.lean`: arrays and cells of the old value, spares when the variable is an operand),
  then whole-array `addFull`/`subFull` (three size checks in place of `addOK`'s seven, no `fits`
  guards in `Limbs64.add`, `sub` and `lt`) and `subWordIn` for `x ± w` when the sign flips, took
  `add` and `sub` from 9–10× GMP's instructions to about 5× at 2 to 8 limbs (999 → 549 at
  2 limbs), `add_ui`/`sub_ui` from 9× to 6× (627 → 435), `mul_ui` from 6× to 4×, `mul` at 2 to
  4 limbs by 26–31%. What is left in `add` at 2 limbs (about 550 against GMP's 100): the sign
  and comparison glue in `GInt.addIn` (about 90) and `subGeIn` (45), `trimA` (40), `zerosIn64`
  (50), the loops (60) and the C shim (25). Also measured but not chosen (2026-12-23): merge
  `GInt` and `GNat` through `@[inline]` (about 14% at 1 limb and 6–9% at 2 to 8); flatten them
  (about 18%, a large proof refactor). Not reused yet: results that overflow one limb
  (`wideOf`), and every other operation.
- [ ] **Shifts of small numbers**: `mpz_mul_2exp` is 8–13× GMP's instructions at 1 to 8 limbs (about
  900 even at one limb) and the limb-level `bshl` got 14% slower at 3 to 256 limbs between
  2026-12-21 and 2026-12-23 on the Ryzen (12 limbs: 56 → 66 ns). A word path like `addW` and `mulW`
  (PR #45), and a bisection of the `bshl` slowdown.
- [ ] **Small divisions**: quotients of 2 to 8 limbs are 4–8× GMP's instructions. What is left is
  Algorithm D's step itself, about 290 instructions per quotient limb (`Nat` guards in `divStepIn`,
  `qEstR`), then the setup (`shlTop`, `shlFit`, the result's objects). Equal-length quotients
  (PR #72) keep a fixed cost of about 2,800 instructions (a 3-limb schoolbook and its
  allocations) against GMP's 200.
- [ ] **Extended gcd of 3 and 4 limbs** (3–4× GMP's instructions after PR #46): a fixed-width 4-word
  kernel without arrays; the Lehmer runs are about 7,000 instructions, the 2-word Euclid 4,000 and
  the arrays 15,000. `gcd` of 3 to 8 limbs is 2.5× GMP's instructions.
- [ ] **Modular powers from 5 limbs**: 2 to 4 limbs have straight-line Montgomery rows (PR #44);
  from 5 limbs `montMulW` runs about 4.8× GMP's instructions (8 limbs), about 11.3 instructions per
  limb product. Rows of two limbs at a time exist (`redcRows2`); the multiplication half could take
  the same shape. `lucasV` still calls closures.
- [ ] **Small square roots** (PR #74): 5–6× `mpn_sqrtrem` at 6 to 16 limbs on the cloud machine,
  mostly fixed cost: three arrays, the copies of the half-remainder into scratch, the tuples of each
  level. Not yet measured on the Ryzen or the M2.
- [ ] **Products of 8 to 16 limbs**: Kim's draft was 1.6–1.9× faster on the M2 (2026-12-21), and the
  base case is 4.2× `mpn_mul` at 256 limbs there; Karatsuba's leaves 2.1–3.0×.
- [ ] **The Jacobi symbol** (PR #73): 2 limbs about 10× GMP (the leading and low words come from
  `GNat` shifts, which allocate; read them from the limbs), 4× at 256 limbs and 7× at 4096. A
  subquadratic Jacobi symbol (half-gcd style, Brent–Zimmermann 2010) needs quadratic reciprocity and
  multiplicativity proved for `Prime.jacobi`.
- [ ] **`mpz_perfect_power_p` without a small factor** (10–20× GMP): each prime up to `log₂ n / 6`
  takes a 2-adic root. Reject most of them by comparing the top bits of the 2-adic root with a short
  real root.
- [ ] **Binomials and primorials** (PR #71, 2.5× GMP at `n = 10⁶`, 3–5× at 10⁴ to 10⁵): two thirds
  of the time is the product tree; an evenly split array tree was slower. Products of numbers of
  very different sizes would gain from the transforms on unbalanced shapes (now only when both sides
  have `mulNTT` limbs).
- [ ] **Random numbers of 64 to 1024 bits** (PR #70): 11× GMP at 64 bits, 2.5× at 1024, the fixed
  cost of a C API call; a block-form API in lean4-random would also help its own `next`.

### Earlier items, still open

- [ ] **A shorter dependency chain in division by a limb**, for CPUs with slow division (GMP's
  `mpn_div_qr_1n_pi1` keeps a partly reduced two-limb remainder; a port must come from a published
  description of it): the loop is bound by the latency of one step, about 14–15 cycles on Zen 3, and
  a precomputed reciprocal alone does not shorten it (3% slower on Zen 3, whose divider is fast).
- [ ] **Code layout on the Apple M2**: 64-bit `and`, `or` and `xor` 5–13% slower at 2 to 6 limbs
  since lean4-scalar-arrays#73 and 32-bit `mul` and `bmul` 7–8% at 16 limbs; such cases can be
  bisected as the `parse` slowdown of PR #45 was (fixed in PR #47).
- [ ] **Small sizes accepted for sharing**: `MPN.W32.ofNat` is 2–10% slower from the shared writer
  of a `Nat` (`WordArray.ofNatW`), and 32-bit `add` 6–10% at 4 to 32 limbs on the shared `addW`
  (`478b578`), about 3 ns.
- [ ] **Measurements to take**: the Ryzen and the M2 after PRs #70 to #74 (only cloud numbers so
  far), and the M2 against GMP since the transforms.

## Algorithms

- [ ] **Toom passes left unfused** (Toom-6 and Toom-8 only on 32-bit limbs, see above): every method
  keeps its values and products in windows of one array, the first stage of degrees 4 to 6 is one
  pass (`ToomOps.sub3Lin`), the values of three pieces at three points one pass (`ToomOps.evals3`),
  and each run of three chained passes one pass (`ToomOps.sub3Chain`). What is left, each worth a
  few percent at most:
  - Toom-3's second stage, three passes (`ToomOps.toom3Stage`), whose first and second passes could
    be one with seven loop variables (0.1 µs of 45 µs at 384 limbs on x86), and the recombination of
    its products (a zeroing and three additions, 1.7% of Toom-3 at 384 limbs on x86);
  - Toom-4's second stage, which has no chain of three;
  - chains of other shapes: of two windows, ending in the result, or around a shift or an exact
    division (`inplace` loops take up to eight loop variables since lean4-scalar-arrays v2.0.0);
  - the values of Toom-6 and Toom-8, one pass per piece and point (`evalsW`'s generic loop);
  - one-pass values for two points or two pieces (Toom-3 by 2, Toom-4 by 2), under 1%.
- [ ] **The FFT** (on 64-bit limbs only for some unbalanced products, see above): a butterfly is two
  passes, `a ± b` (`WinOps.addSubMod`) and the product by `2ᵉ` (`rotShlAt`). One pass would write
  the shifted difference into the scratch window and swap the two, which needs a table of the
  windows' offsets and a fold with three carries; the products by `2ᵉ` are about 10% of an FFT
  product's instructions (callgrind, 16384 limbs, 2026-11-25), which bounds the gain. The pointwise
  products recurse two levels (`Dispatch.mulPD`, `Dispatch.sqrPD`) and reach the thresholds only
  from about 10⁸ limbs.
- [ ] **Toom-8½, Toom-6 by 5 and the like**: the generators (`scripts/toom_interp.py`,
  `scripts/toom_methods.py`) handle any degree. With the transforms from 640 limbs, only unbalanced
  shapes whose smaller side is under 640 limbs could use them; on 1:2 shapes Toom-4 by 2 and Toom-3
  by 2 tie (±1%) from 1024 to 3072 limbs, so this looks doubtful.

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
