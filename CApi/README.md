# A GMP-style C API

`liblmpn.a` gives C and C++ programs GMP's `mpz` and `mpq` interfaces over `MPN.Int` and
`MPN.Rat`, the integers and rational numbers of this library. Code written for GMP compiles unchanged against its header and links against it instead
of `-lgmp`:

```sh
scripts/build_capi.sh                  # .lake/build/capi/{include,lib}
# Linux
cc -O2 -I.lake/build/capi/include prog.c .lake/build/capi/lib/liblmpn.a -lpthread -ldl -lm -Wl,--gc-sections
# macOS
cc -O2 -I.lake/build/capi/include prog.c .lake/build/capi/lib/liblmpn.a -lpthread -lm -lc++ -Wl,-dead_strip
```

The archive holds everything: the shim (`c/lmpn.c`), the Lean side (`Mpz.lean`, the library
`CApi`), `MPN`, `MPN64`, lean4-scalar-arrays, the Mersenne Twister of lean4-random, and Lean's
runtime with the parts of `Init` and `Std` it needs, but not Lean's compiler library, which a few compile-time parts of the Lean code
(option elaborators and notation) refer to. Dropping unused code (`-Wl,--gc-sections` on Linux,
`-Wl,-dead_strip` on macOS) removes those references: it is required on macOS and brings a program
down to about 3–5 MB. The library
starts Lean's runtime by itself before `main` (define `LMPN_NO_AUTO_INIT` when compiling `lmpn.c`
to call `lmpn_initialize()` yourself).

## C++ classes

`gmpxx.h`, installed next to `gmp.h`, gives GMP's C++ classes `mpz_class`, `mpq_class` and
`gmp_randclass` as GMP's manual describes them, over the C functions: constructors from built-in
numbers, strings and `mpz_t`/`mpq_t`; the arithmetic, bitwise, shift and comparison operators
with each other and with built-in numbers (an `mpz_class` with an `mpq_class` gives an
`mpq_class`); compound assignment, `++` and `--`; `get_str`, `set_str`, `get_si`, `get_ui`,
`get_d`, the `fits` tests, `get_mpz_t`, `get_mpq_t`, `get_num` and `get_den` (references to the
numerator and denominator themselves), `canonicalize`; the functions `abs`, `sgn`, `cmp`, `sqrt`,
`gcd`, `lcm`, `swap`, `factorial`, `primorial` and `fibonacci` (also as static members of
`mpz_class`); the stream operators `<<` and `>>` for the classes and for `mpz_t` and `mpq_t`,
which follow the stream's flags (base, `showbase`, `showpos`, `uppercase`, width, fill and
adjustment) as GMP's do; the literals `_mpz` and `_mpq`; `std::numeric_limits`; and
`gmp_randclass`'s constructors, `seed`, `get_z_bits` and `get_z_range`. It is header-only (no
`libgmpxx`) and needs C++11. It is tested with g++ and clang++ on Linux (libstdc++), not yet
on macOS:

```sh
c++ -std=c++11 -O2 -I.lake/build/capi/include prog.cpp .lake/build/capi/lib/liblmpn.a -lpthread -ldl -lm -Wl,--gc-sections
```

It is written from GMP's manual, not from GMP's header, and differs from GMP's classes in these
ways:

- No `mpf_class`, as there is no `mpf_t` (see below).
- The operators return values, not GMP's expression templates: `auto e = a + b` is an
  `mpz_class`, and code that names GMP's internal types (`__gmp_expr`) does not compile. Each
  operation makes its own result, where GMP avoids some temporaries.
- `operator<<` and `operator>>` for `mpz_t` and `mpq_t` come with `gmpxx.h`; with GMP,
  `gmp.h` declares them.
- A few additions: operands of type `long long` and `unsigned long long`, `std::hash` for both
  classes, and `factorial`, `primorial` and `fibonacci` of built-in numbers as free functions.
- Where GMP traps, as when dividing by zero, the C functions' results apply (below). GMP's own
  classes also trap on `LONG_MIN / a` and `LONG_MIN % a` when `a` is -1; these give the right
  answer here.

## What it is, and is not

Source-compatible, not ABI-compatible. An `mpz_t` holds a reference to an immutable Lean object,
not GMP's limbs, so a program built against GMP must be recompiled, and code that reads
`_mp_d`, `_mp_size` or `_mp_alloc`, or calls `mpn_*`, is not supported (`mpz_getlimbn`,
`mpz_size`, `mpz_import` and `mpz_export` cover most of what such code does).

Supported: initialization and assignment (with `mpz_inits`, `mpz_swap`, `_d`, `_str`), conversion
(`get_ui`, `get_si`, `get_d`, `get_d_2exp`, `get_str` in bases 2 to 62 and -2 to -36, the `fits`
tests),
arithmetic with the `_ui` and `_si` forms, `addmul`, `submul` and `mul_2exp`; every division of GMP
(`tdiv`, `fdiv`, `cdiv` with `_q`, `_r`, `_qr`, `_ui`, `_2exp`; `mod`, `divexact`, `divisible`,
`congruent`, `congruent_2exp_p`), and GMP's old names for them (`mpz_div`, `mpz_divmod`,
`mpz_mdiv`, `mpz_mmod`, `mpz_div_2exp`, `mpz_mod_2exp` and the rest); `pow_ui`, `ui_pow_ui`,
`powm`, `powm_ui`; `sqrt`, `sqrtrem`, `root`, `rootrem`, `perfect_square_p`, `perfect_power_p`;
`gcd`, `gcd_ui`, `gcdext`, `lcm`, `invert`, `remove`; factorials (`fac_ui`, `2fac_ui`,
`mfac_uiui`), `primorial_ui`, binomial coefficients (`bin_ui`, `bin_uiui`), Fibonacci and Lucas
numbers (`fib_ui`, `fib2_ui`, `lucnum_ui`, `lucnum2_ui`); the Jacobi,
Legendre and Kronecker symbols (`jacobi`, `legendre`, `kronecker`, `kronecker_si`, `kronecker_ui`,
`si_kronecker`, `ui_kronecker`); the comparisons, with doubles too (`cmp_d`, `cmpabs_d`); the
two's-complement logic and bit functions (`and`, `ior`, `xor` or `eor`, `com`, `popcount`, `hamdist`, `scan0`, `scan1`, `setbit`, `clrbit`, `combit`,
`tstbit`); `out_str`, `inp_str`, `out_raw`, `inp_raw` (GMP's portable binary format), `import`,
`export`, `size`, `getlimbn`, `sizeinbase` and `dump`; `realloc`, `array_init`, and the
constants `gmp_version` (`"6.3.0"`, the version of GMP's interface that lmpn follows; lmpn's own is
`LMPN_VERSION`), `mp_bits_per_limb`, `gmp_errno` (never set), `__GNU_MP_VERSION` and its minor and
patch level, `GMP_LIMB_BITS`, `GMP_NUMB_BITS`, `GMP_NAIL_BITS`, `GMP_NUMB_MASK`, `GMP_NAIL_MASK` and
`GMP_NUMB_MAX`. For rational numbers: `mpq_init`, `inits`, `clear`,
`clears`, `set`, `set_z`, `set_ui`, `set_si`, `set_str`, `set_d`, `swap`, `canonicalize`, `get_d`,
`get_str`, `out_str`, `inp_str`, `mpz_set_q`, `numref`, `denref`, `get_num`, `get_den`, `set_num`,
`set_den`, `add`, `sub`, `mul`, `div`, `mul_2exp`, `div_2exp`, `neg`, `abs`, `inv`, `cmp`, `cmp_z`,
`cmp_ui`, `cmp_si`, `sgn` and `equal`. Formatted output: `gmp_printf`, `gmp_fprintf`, `gmp_sprintf`,
`gmp_snprintf`, `gmp_asprintf` and their `v` forms, with GMP's types `Z` (`mpz_t`), `Q` (`mpq_t`),
`M` (`mp_limb_t`) and `N` (limbs and their count) for the conversions `d`, `i`, `u`, `o`, `x`, `X`
and `n`, and every directive of C's `printf`, which go to the C library one at a time. Random
numbers: `gmp_randinit_default`, `randinit_mt`, `randinit_lc_2exp`, `randinit_lc_2exp_size`,
`randinit_set`, `randinit`, `randclear`, `randseed`, `randseed_ui`, `gmp_urandomb_ui`,
`gmp_urandomm_ui`, `mpz_urandomb`, `mpz_urandomm`, `mpz_rrandomb`, `mpz_random` and `mpz_random2`.
The full list is `c/lmpn.h`.

## Random numbers

A `gmp_randstate_t` holds a Lean generator (`Random.lean`): the Mersenne Twister MT19937 of
lean4-random (on `UInt32` words) for `gmp_randinit_default` and `gmp_randinit_mt`, or a linear congruential generator
`X ↦ (aX + c) mod 2ᵐ` for `gmp_randinit_lc_2exp`, of which each step gives the high half of `X`.
The numbers are not GMP's for the same seed. GMP seeds MT19937 in its own way and fills limbs in
its own order, documented only in its source, and its manual does not promise the same sequence
across versions either. lmpn follows the reference MT19937 instead: a seed below 2³² starts it as
`init_genrand` does, so `gmp_randseed_ui(s, n)` gives the 32-bit words of C++'s
`std::mt19937(n)` (an unseeded state is seeded with 5489, as there), and a larger seed starts it as
`init_by_array` does, from the seed's 32-bit words, least significant first. The words fill a
number from its low bits up, two to a limb.

- `gmp_randinit_lc_2exp_size` takes sizes up to 64 bits (GMP's go to 128): modulo 2⁶⁴ with Knuth's
  MMIX multiplier up to 32 bits, modulo 2¹²⁸ with L'Ecuyer's multiplier (also PCG's) above.
- `mpz_rrandomb` gives a number of exactly `n` bits with alternating runs of ones and zeros, from
  a run of ones at the top, each up to `2^⌊log₂ n⌋` bits long.
- `mpz_urandomm` with a zero bound gives 0, where GMP traps.
- The Mersenne Twister is kept as the reference implementation keeps it, a block of 624 words
  twisted all at once and read off by limbs. On the cloud machine `mpz_urandomb` of 10⁶ bits
  takes as long as GMP's (45 µs), of 4096 bits 1.4× GMP's time (0.26 µs to 0.18) and of 1024
  bits 2.5× (0.12 µs to 0.05); below that the fixed cost of a call dominates (64 bits: 66 ns to
  6). `mpz_urandomm` takes 1.2–1.6× GMP's time from 4096 bits up, and `mpz_rrandomb` 1.6–3.5×
  at every size.

An `mpq_t` is a numerator and a denominator, each an `mpz_t`, as in GMP, so `mpq_numref` and
`mpq_denref` work as there; it also keeps the `MPN.Rat` they make, so operations on reduced
operands start from it. When the numerator or the denominator changed through `mpz` functions,
an operation reduces them first: where GMP requires `mpq_canonicalize`, lmpn gives the reduced
result anyway.

Not yet: nails.

Possible but not planned, as C glue only with nothing to prove:

- The `gmp_scanf` family (`gmp_scanf`, `gmp_vscanf`, `gmp_fscanf`, `gmp_vfscanf`, `gmp_sscanf`,
  `gmp_vsscanf`), which would have to follow the whole of `scanf`'s format syntax. Meanwhile, use
  `mpz_inp_str`, or read a string and call `mpz_set_str`.
- Positional arguments (`%2$d`) in `gmp_printf` and its family, which now return -1 on them.
  They need a first pass over the format to learn every argument's type before reading any.

`mpz_powm_sec` is left out on purpose: lmpn cannot promise that any operation runs in constant
time.

Also left out on purpose:

- `gmp_obstack_printf` and `gmp_obstack_vprintf`: obstacks are a glibc feature that macOS does not
  have. Use `gmp_asprintf`.
- `mpz_millerrabin`: it is internal to GMP; `mpz_probab_prime_p` is the public function.

Direct limb access (`mpz_limbs_read`, `mpz_limbs_write`, `mpz_limbs_modify`, `mpz_limbs_finish`,
`mpz_roinit_n` and `MPZ_ROINIT_N`) is also left out on purpose. Lean values are shared, not
copied (`mpz_set` shares the object), so a pointer into a number's limbs that C could write to
would change every variable holding it, and could leave high zero limbs that the proofs rule out.
A safe version would go through a private buffer and a copy, which loses the point of these
functions; `mpz_roinit_n` would also have to copy the caller's limbs into an object that GMP never
asks to be cleared. They mostly serve to mix `mpz_*` with `mpn_*`, which lmpn does not have; use
`mpz_import` and `mpz_export` to move limbs in and out.

The `mpn_*` layer itself is not planned. Its functions work in place on limb arrays that the
caller owns, while lmpn's numbers are immutable Lean objects, so each call would have to copy the
limbs in and copy the result out, losing the speed that is the reason to use that layer. Move limbs
with `mpz_import` and `mpz_export` instead. A single `mpn_*` function may still be added if a real
program needs it.

The `mpf_*` layer is left out on purpose, and with it everything that needs `mpf_t`: `mpz_set_f`,
`mpq_set_f`, `%F` in `gmp_printf` and `mpf_class`. GMP does not say exactly how `mpf` rounds (a
result only has at least the precision asked for), so there is little to state or prove about it.
Correctly rounded floats in the style of MPFR, where each result is the exact value rounded in a
chosen direction, would fit better, in a separate package.

`mp_set_memory_functions` is left out on purpose too: Lean's runtime allocates the numbers, so a
custom allocator would never see them, and accepting it silently would mislead programs that use it
to wipe secrets or count memory. `mp_get_memory_functions` is there, and returns `malloc`, `realloc`
and `free` behind GMP's signatures, which is how lmpn allocates the strings and arrays it hands out.

Differences from GMP, all where GMP's behaviour is undefined or traps:

- Division by zero gives a zero quotient and the dividend as remainder; `mpz_powm` with a zero
  modulus, or a negative exponent and no inverse, gives 0.
- `mpz_sqrt` of a negative number is the root of its absolute value; `mpz_root` and
  `mpz_rootrem` of a negative number with an even `n` give minus the root of its absolute value,
  and `n = 0` gives the number itself.
- `mpz_set_d` and `mpq_set_d` of NaN or an infinity give 0, and `mpz_cmp_d` and `mpz_cmpabs_d`
  with NaN give 0.
- `mpz_remove` by 0 leaves the number and returns 0, as for 1 and -1.
- `mpq_div` by zero and `mpq_inv` of zero give 0, and operations read a zero denominator as 0.
- `mpq_t` operands that are not in lowest terms are reduced (see above).
- `gmp_printf` and its family return -1 on a directive they do not take, and then write nothing;
  `gmp_asprintf`'s string is released with `free()`.

Other limits: LP64 platforms only (Linux and macOS; `unsigned long` must be 64 bits), and one
thread at a time per variable, read-only sharing included: the reference counts of Lean objects
that are not marked multi-threaded are not atomic.

## What is proved

The arithmetic, divisions, shifts, square and `k`-th roots, perfect powers, gcd, lcm, the extended
gcd (`gcdext` and `invert`), modular powers (`powm`), the removal of a factor (`remove`), the
two's-complement logic (`and`, `ior`,
`xor`, `com`, `tstbit`, `scan0`, `scan1`), decimal strings and comparisons are `MPN.Int` and
`MPN.Nat`'s operations, proved correct against `Int` and `Nat`, and the `mpq` arithmetic, reduction
and comparisons are `MPN.Rat`'s, proved against `Rat`. The Kronecker symbol (`jacobi`, `legendre`,
`kronecker` and their word forms) is `MPN.Int`'s, proved to compute the symbol as stated on `Int` in
`MPN.Jacobi`: the factors for the sign and the powers of 2 of the modulus, and the Jacobi symbol by
its textbook algorithm (that this algorithm gives the product of Legendre symbols, which needs
quadratic reciprocity, is not proved). The factorials, multifactorials, primorials, binomial
coefficients, and Fibonacci and Lucas numbers are proved equal to their definitions on `Nat` in
`MPN.Comb` (by their recurrences, and the primorial as the product of the primes found by trial
division; the binomial coefficients computed from their prime factors are proved equal by
Legendre's formula). The rest is glue, tested against GMP but not proved: the
shim's C (strings in other bases, `get_d`/`set_d`, import/export, the `_ui` forms, the bit functions
built on the logic, such as `popcount`, `hamdist` and `setbit`, `mpq`'s strings and the bookkeeping
of its `MPN.Rat`, `gmp_printf` and the stream functions, `get_d_2exp`, `cmp_d`,
`congruent_2exp_p`).

The Kronecker symbol runs the textbook steps in batches on the leading words, each quotient
checked, with one full step when a batch fails: against GMP 6.3 on the cloud machine, 2.3× GMP's
time at one limb, about 10× at two, 4–5.5× from 4 to 1024 limbs and 7× at 4096, where GMP's
algorithm is subquadratic. Closing that needs quadratic reciprocity, which is not proved.

## Testing

`scripts/test_capi.sh` builds `c/test.c`, which is written for `<gmp.h>`, once against GMP and
once against `liblmpn.a`, and checks that the two print the same thing: every function on
pseudo-random operands of up to 120 limbs (and a few of thousands), of both signs, with runs of 0
and 1 bits, and rational numbers of up to 60 limbs over up to 60 limbs; `gmp_printf` with every combination of
flags, width, precision and conversion on `mpz_t` and `mpq_t` operands, mixed with C's own
directives; the stream functions on tricky input; and the combinatorial functions up to
`20000!`, about 35,000 lines. `c/testxx.cpp`, written for GMP's `<gmpxx.h>`, is checked the
same way against GMP's C++ classes: every operator on pairs of integers and of rational numbers
and with every built-in type, the functions, strings, exceptions, and the stream operators with
every combination of flags, on output and on tricky input, about 8,800 lines. It then builds
`c/test_rand.c` against both, which checks properties
of the random numbers rather than their values: ranges and sizes, repeatability from a seed, every
value and bit coming up about as often, and, against lmpn, MT19937's reference outputs. CI runs it
on Linux.

## Speed

`scripts/bench_capi_small.sh [OTHER_CHECKOUT]` times small operations (`bench/small.c`: `add`,
`sub`, the `_ui` forms, `mul`, `addmul` and others, at 1 to 16 limbs) against GMP's, and
against another checkout of this repository when one is given, such as `main` in its own
worktree.

On a shared cloud x86-64 core (noisy), time of one call against GMP 6.3's:

| operation | 1 limb | 4 | 16 | 256 | 4096 |
|---|---:|---:|---:|---:|---:|
| `mpz_add` | 30 / 10 ns | 40 / 10 ns | 50 / 10 ns | 0.27 / 0.11 µs | 3.5 / 1.9 µs |
| `mpz_mul` | 40 / 10 ns | 130 / 10 ns | 0.27 / 0.20 µs | 25 / 18 µs | 0.77 / 0.89 ms |
| `mpz_tdiv_q` (2n by n) | 50 / 10 ns | 170 / 70 ns | 0.51 / 0.39 µs | 47 / 65 µs | 5.5 / 2.7 ms |
| `mpz_gcd` | 90 / 110 ns | 1.1 / 0.7 µs | 5.8 / 3.7 µs | 223 / 204 µs | 20 / 14 ms |
| `mpz_get_str` (base 10) | 30 / 50 ns | 0.44 / 0.18 µs | 1.7 / 0.9 µs | 84 / 38 µs | 6.2 / 2.6 ms |

`mpz_powm` with operands of the modulus's size and an odd modulus takes 1 µs against 0.4 µs at
64 bits, 10 µs against 1.8 µs at 128 bits, 86 µs against 9 µs at 256 bits, 0.24 ms against
0.044 ms at 512 bits, 1.2 ms against 0.28 ms at 1024 bits, 7 ms against 2.6 ms at 2048 bits and
51 ms against 16–21 ms at 4096 bits (timings on a noisy cloud machine). Odd moduli use
Montgomery's reduction, in place below 64 limbs and in words for two limbs; even moduli reduce
by division, 2–6 times slower than odd ones below 1024 bits. `mpz_invert` takes 26 µs against 9 µs at 2048 bits. `mpq_add` of operands with
numerators and denominators of 64, 1024 and 4096 bits takes 0.4, 11 and 61 µs against 0.13, 3.7
and 21 µs, `mpq_mul` 0.4, 18 and 107 µs against 0.18, 7 and 47 µs. Small numbers pay for the
generic path of each operation and the shim's calls. `mpz_add`, `mpz_sub`, `mpz_mul`, their
`_ui` forms, `mpz_addmul` and `mpz_submul` write their result over the old value of the result
variable when nothing else holds it, as GMP writes over its limbs; when the result variable is
also an operand, over a spare value that an earlier call dropped (at most two per thread).

The combinatorial functions are product trees, against GMP's prime-factor methods: `mpz_fac_ui`
takes 3.5 to 7 times GMP's time (33 µs against 4.4 µs for `1000!`, 22 ms against 6.3 ms for
`100000!`, 0.42 s against 0.11 s for `1000000!`), `mpz_primorial_ui` 2 to 5 times from `n = 10⁴`
to `10⁶` (23 ms against 11 ms at `10⁶`), and `mpz_bin_uiui` 2.5 to 5 times for `k = n / 3` and
`k = n / 2` from `n = 10⁴` to `10⁶` (17 ms against 6.8 ms for `k = n / 2` at `10⁶`), where both
multiply the prime powers of the result, and 3.5 times at `n = 10⁹`, `k = 100`, where it is a
product divided by `k!`. `mpz_fib_ui` and
`mpz_lucnum_ui` take 3 to 8 times GMP's time (0.34 ms against 0.07 ms for `F₁₀₀₀₀₀`, 68 ms against
25 ms for `F₁₀₀₀₀₀₀₀`), and `mpz_remove`, which removes the squares `f²`, `f⁴`, … of the factor first,
15 to 30 times.
