# A GMP-style C API

`liblmpn.a` gives C and C++ programs GMP's `mpz` interface over `MPN.Int`, the integers of this
library. Code written for GMP compiles unchanged against its header and links against it instead
of `-lgmp`:

```sh
scripts/build_capi.sh                  # .lake/build/capi/{include,lib}
cc -O2 -I.lake/build/capi/include prog.c .lake/build/capi/lib/liblmpn.a -lpthread -ldl -lm
```

The archive holds everything: the shim (`c/lmpn.c`), the Lean side (`Mpz.lean`, the library
`CApi`), `MPN`, `MPN64`, lean4-scalar-arrays, and Lean's runtime with the parts of `Init` and
`Std` it needs. On Linux, `-Wl,--gc-sections` brings a program down to about 5 MB. The library
starts Lean's runtime by itself before `main` (define `LMPN_NO_AUTO_INIT` when compiling `lmpn.c`
to call `lmpn_initialize()` yourself).

## What it is, and is not

Source-compatible, not ABI-compatible. An `mpz_t` holds a reference to an immutable Lean object,
not GMP's limbs, so a program built against GMP must be recompiled, and code that reads
`_mp_d`, `_mp_size` or `_mp_alloc`, or calls `mpn_*`, is not supported (`mpz_getlimbn`,
`mpz_size`, `mpz_import` and `mpz_export` cover most of what such code does).

Supported: initialization and assignment (with `mpz_inits`, `mpz_swap`, `_d`, `_str`), conversion
(`get_ui`, `get_si`, `get_d`, `get_str` in bases 2 to 62 and -2 to -36, the `fits` tests),
arithmetic with the `_ui` and `_si` forms, `addmul`, `submul` and `mul_2exp`; every division of
GMP (`tdiv`, `fdiv`, `cdiv` with `_q`, `_r`, `_qr`, `_ui`, `_2exp`; `mod`, `divexact`,
`divisible`, `congruent`); `pow_ui`, `ui_pow_ui`, `powm`, `powm_ui`; `sqrt`, `sqrtrem`,
`perfect_square_p`; `gcd`, `gcd_ui`, `gcdext`, `lcm`, `invert`; the comparisons; the
two's-complement logic and bit functions (`and`, `ior`, `xor`, `com`, `popcount`, `setbit`,
`clrbit`, `combit`, `tstbit`); `out_str`, `import`, `export`, `size`, `getlimbn` and
`sizeinbase`. The full list is `c/lmpn.h`.

Not yet: `mpq_*` (over `MPN.Rat`), `mpf_*`, `probab_prime_p` and the other number
theory functions, `root` and `rootrem`, `scan0`, `scan1` and `hamdist`, random numbers,
`gmp_printf` and `mpz_inp_str`, custom allocation functions, and nails.

Differences from GMP, all where GMP's behaviour is undefined or traps:

- Division by zero gives a zero quotient and the dividend as remainder; `mpz_powm` with a zero
  modulus, or a negative exponent and no inverse, gives 0.
- `mpz_sqrt` of a negative number is the root of its absolute value.
- `mpz_set_d` of NaN or an infinity gives 0.
- `mpz_powm_sec` is `mpz_powm`, which is **not** constant-time.

Other limits: LP64 platforms only (Linux and macOS; `unsigned long` must be 64 bits), and one
thread at a time per variable, read-only sharing included: the reference counts of Lean objects
that are not marked multi-threaded are not atomic.

## What is proved

The arithmetic, divisions, shifts, square roots, gcd, lcm, the extended gcd (`gcdext` and
`invert`), modular powers (`powm`), decimal strings and comparisons are `MPN.Int` and `MPN.Nat`'s operations, proved
correct against `Int` and `Nat`. The rest is glue,
tested against GMP but not proved: the shim's C (strings in other bases, `get_d`/`set_d`,
import/export, the `_ui` forms), and in `Mpz.lean` the two's-complement logic and `tstbit`.

## Testing

`scripts/test_capi.sh` builds `c/test.c`, which is written for `<gmp.h>`, once against GMP and
once against `liblmpn.a`, and checks that the two print the same thing: every function on
pseudo-random operands of up to 120 limbs (and a few of thousands), of both signs, with runs of 0
and 1 bits, about 21,000 lines. CI runs it on Linux.

## Speed

On a shared cloud x86-64 core (noisy), time of one call against GMP 6.3's:

| operation | 1 limb | 4 | 16 | 256 | 4096 |
|---|---:|---:|---:|---:|---:|
| `mpz_add` | 30 / 10 ns | 40 / 10 ns | 50 / 10 ns | 0.27 / 0.11 µs | 3.5 / 1.9 µs |
| `mpz_mul` | 40 / 10 ns | 130 / 10 ns | 0.27 / 0.20 µs | 25 / 18 µs | 0.77 / 0.89 ms |
| `mpz_tdiv_q` (2n by n) | 50 / 10 ns | 170 / 70 ns | 0.51 / 0.39 µs | 47 / 65 µs | 5.5 / 2.7 ms |
| `mpz_gcd` | 90 / 110 ns | 1.1 / 0.7 µs | 5.8 / 3.7 µs | 223 / 204 µs | 20 / 14 ms |
| `mpz_get_str` (base 10) | 30 / 50 ns | 0.44 / 0.18 µs | 1.7 / 0.9 µs | 84 / 38 µs | 6.2 / 2.6 ms |

`mpz_powm` with operands of the modulus's size takes 1 µs against 0.4 µs at 64 bits, 60–80 µs
against 2 µs at 128 bits, 1.2 ms against 0.3 ms at 1024 bits, 5 ms against 2.5 ms at 2048 bits
and 28 ms against 16–21 ms at 4096 bits; it reduces by division where GMP uses Montgomery's
reduction. `mpz_invert` takes 26 µs against 9 µs at 2048 bits. Small numbers pay for an
allocation per result and the shim's calls.
