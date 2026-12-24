/*
 * Copyright © 2026 François G. Dorais. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * lmpn: GMP's mpz and mpq interfaces over lean4-mpn's verified integers and rational numbers
 * (MPN.Int, MPN.Rat).
 *
 * Source-compatible with the part of <gmp.h> below: code written for GMP compiles unchanged
 * (include "gmp.h" from this directory, or this file) and links against liblmpn.a. It is not
 * ABI-compatible: an mpz_t holds a reference to an immutable Lean object, not limbs, so code
 * that reaches into _mp_d, _mp_size or _mp_alloc, and the mpn_* layer, are not supported.
 * See CApi/README.md for the differences from GMP.
 */
#ifndef LMPN_H
#define LMPN_H
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#ifdef __cplusplus
extern "C" {
#endif

#define __GNU_MP__ 6
#define __GNU_MP_VERSION 6
#define __GNU_MP_VERSION_MINOR 3
#define __GNU_MP_VERSION_PATCHLEVEL 0
#define __GNU_MP_RELEASE 60300
#define GMP_LIMB_BITS 64
#define GMP_NAIL_BITS 0
#define GMP_NUMB_BITS 64
#define LMPN_VERSION "1.2.0"

/* "6.3.0", the GMP version whose interface lmpn follows (LMPN_VERSION is lmpn's own), and 64. */
extern const char *const gmp_version;
extern const int mp_bits_per_limb;

/*
 * The functions that allocate the strings and arrays lmpn hands out (mpz_get_str and mpq_get_str
 * with a NULL buffer, mpz_export with a NULL array): malloc, realloc and free behind GMP's
 * signatures. mp_set_memory_functions is not provided: Lean's runtime allocates the numbers.
 */
void mp_get_memory_functions(void *(**)(size_t), void *(**)(void *, size_t, size_t),
                             void (**)(void *, size_t));
/* Kept for source compatibility: lmpn never sets it. */
extern int gmp_errno;

typedef unsigned long mp_limb_t;   /* 64 bits on the LP64 platforms that are supported */
typedef long mp_size_t;
typedef long mp_exp_t;
#define GMP_NUMB_MASK ((~(mp_limb_t)0) >> GMP_NAIL_BITS)
#define GMP_NAIL_MASK (~GMP_NUMB_MASK)
#define GMP_NUMB_MAX GMP_NUMB_MASK
typedef unsigned long mp_bitcnt_t;

typedef struct { void *_lmpn_obj; } __mpz_struct;   /* an MPN.Int, owned */
typedef __mpz_struct mpz_t[1];
typedef __mpz_struct *mpz_ptr;
typedef const __mpz_struct *mpz_srcptr;

/*
 * Starts Lean's runtime and the library. The library calls it by itself before main() (as a
 * constructor), so GMP code needs no change; it may be called again, and returns 0 on success.
 * Define LMPN_NO_AUTO_INIT when building lmpn.c to call it yourself, for instance from a program
 * that already starts Lean's runtime.
 */
int lmpn_initialize(void);

/* Initialization and assignment */
void mpz_init(mpz_ptr);
void mpz_init2(mpz_ptr, mp_bitcnt_t);
void mpz_inits(mpz_ptr, ...);
void mpz_clear(mpz_ptr);
void mpz_clears(mpz_ptr, ...);
void mpz_realloc2(mpz_ptr, mp_bitcnt_t);
void *_mpz_realloc(mpz_ptr, mp_size_t);
#define mpz_realloc _mpz_realloc
void mpz_array_init(mpz_ptr, mp_size_t, mp_size_t);
void mpz_set(mpz_ptr, mpz_srcptr);
void mpz_set_ui(mpz_ptr, unsigned long);
void mpz_set_si(mpz_ptr, long);
void mpz_set_d(mpz_ptr, double);
int  mpz_set_str(mpz_ptr, const char *, int);
void mpz_swap(mpz_ptr, mpz_ptr);
void mpz_init_set(mpz_ptr, mpz_srcptr);
void mpz_init_set_ui(mpz_ptr, unsigned long);
void mpz_init_set_si(mpz_ptr, long);
void mpz_init_set_d(mpz_ptr, double);
int  mpz_init_set_str(mpz_ptr, const char *, int);

/* Conversion */
unsigned long mpz_get_ui(mpz_srcptr);
long mpz_get_si(mpz_srcptr);
double mpz_get_d(mpz_srcptr);
double mpz_get_d_2exp(long *, mpz_srcptr);
char *mpz_get_str(char *, int, mpz_srcptr);
int mpz_fits_ulong_p(mpz_srcptr);
int mpz_fits_slong_p(mpz_srcptr);
int mpz_fits_uint_p(mpz_srcptr);
int mpz_fits_sint_p(mpz_srcptr);
int mpz_fits_ushort_p(mpz_srcptr);
int mpz_fits_sshort_p(mpz_srcptr);

/* Arithmetic */
void mpz_add(mpz_ptr, mpz_srcptr, mpz_srcptr);
void mpz_add_ui(mpz_ptr, mpz_srcptr, unsigned long);
void mpz_sub(mpz_ptr, mpz_srcptr, mpz_srcptr);
void mpz_sub_ui(mpz_ptr, mpz_srcptr, unsigned long);
void mpz_ui_sub(mpz_ptr, unsigned long, mpz_srcptr);
void mpz_mul(mpz_ptr, mpz_srcptr, mpz_srcptr);
void mpz_mul_si(mpz_ptr, mpz_srcptr, long);
void mpz_mul_ui(mpz_ptr, mpz_srcptr, unsigned long);
void mpz_addmul(mpz_ptr, mpz_srcptr, mpz_srcptr);
void mpz_addmul_ui(mpz_ptr, mpz_srcptr, unsigned long);
void mpz_submul(mpz_ptr, mpz_srcptr, mpz_srcptr);
void mpz_submul_ui(mpz_ptr, mpz_srcptr, unsigned long);
void mpz_mul_2exp(mpz_ptr, mpz_srcptr, mp_bitcnt_t);
void mpz_neg(mpz_ptr, mpz_srcptr);
void mpz_abs(mpz_ptr, mpz_srcptr);

/* Division: q rounded toward zero (tdiv), -infinity (fdiv) or +infinity (cdiv) */
#define LMPN_DIV_DECL(R) \
  void mpz_##R##div_q(mpz_ptr, mpz_srcptr, mpz_srcptr); \
  void mpz_##R##div_r(mpz_ptr, mpz_srcptr, mpz_srcptr); \
  void mpz_##R##div_qr(mpz_ptr, mpz_ptr, mpz_srcptr, mpz_srcptr); \
  unsigned long mpz_##R##div_q_ui(mpz_ptr, mpz_srcptr, unsigned long); \
  unsigned long mpz_##R##div_r_ui(mpz_ptr, mpz_srcptr, unsigned long); \
  unsigned long mpz_##R##div_qr_ui(mpz_ptr, mpz_ptr, mpz_srcptr, unsigned long); \
  unsigned long mpz_##R##div_ui(mpz_srcptr, unsigned long); \
  void mpz_##R##div_q_2exp(mpz_ptr, mpz_srcptr, mp_bitcnt_t); \
  void mpz_##R##div_r_2exp(mpz_ptr, mpz_srcptr, mp_bitcnt_t);
LMPN_DIV_DECL(t)
LMPN_DIV_DECL(f)
LMPN_DIV_DECL(c)
#undef LMPN_DIV_DECL
void mpz_mod(mpz_ptr, mpz_srcptr, mpz_srcptr);
unsigned long mpz_mod_ui(mpz_ptr, mpz_srcptr, unsigned long);
void mpz_divexact(mpz_ptr, mpz_srcptr, mpz_srcptr);
void mpz_divexact_ui(mpz_ptr, mpz_srcptr, unsigned long);
int mpz_divisible_p(mpz_srcptr, mpz_srcptr);
int mpz_divisible_ui_p(mpz_srcptr, unsigned long);
int mpz_divisible_2exp_p(mpz_srcptr, mp_bitcnt_t);
int mpz_congruent_p(mpz_srcptr, mpz_srcptr, mpz_srcptr);
int mpz_congruent_ui_p(mpz_srcptr, unsigned long, unsigned long);
int mpz_congruent_2exp_p(mpz_srcptr, mpz_srcptr, mp_bitcnt_t);

/* Exponentiation */
void mpz_powm(mpz_ptr, mpz_srcptr, mpz_srcptr, mpz_srcptr);
void mpz_powm_ui(mpz_ptr, mpz_srcptr, unsigned long, mpz_srcptr);
void mpz_pow_ui(mpz_ptr, mpz_srcptr, unsigned long);
void mpz_ui_pow_ui(mpz_ptr, unsigned long, unsigned long);

/* Primes */
int mpz_probab_prime_p(mpz_srcptr, int);
void mpz_nextprime(mpz_ptr, mpz_srcptr);
int mpz_prevprime(mpz_ptr, mpz_srcptr);

/* Roots */
void mpz_sqrt(mpz_ptr, mpz_srcptr);
void mpz_sqrtrem(mpz_ptr, mpz_ptr, mpz_srcptr);
int mpz_root(mpz_ptr, mpz_srcptr, unsigned long);
void mpz_rootrem(mpz_ptr, mpz_ptr, mpz_srcptr, unsigned long);
int mpz_perfect_square_p(mpz_srcptr);
int mpz_perfect_power_p(mpz_srcptr);

/* Combinatorics */
void mpz_fac_ui(mpz_ptr, unsigned long);
void mpz_2fac_ui(mpz_ptr, unsigned long);
void mpz_mfac_uiui(mpz_ptr, unsigned long, unsigned long);
void mpz_primorial_ui(mpz_ptr, unsigned long);
void mpz_bin_ui(mpz_ptr, mpz_srcptr, unsigned long);
void mpz_bin_uiui(mpz_ptr, unsigned long, unsigned long);
void mpz_fib_ui(mpz_ptr, unsigned long);
void mpz_fib2_ui(mpz_ptr, mpz_ptr, unsigned long);
void mpz_lucnum_ui(mpz_ptr, unsigned long);
void mpz_lucnum2_ui(mpz_ptr, mpz_ptr, unsigned long);

/* Number theory */
mp_bitcnt_t mpz_remove(mpz_ptr, mpz_srcptr, mpz_srcptr);
void mpz_gcd(mpz_ptr, mpz_srcptr, mpz_srcptr);
unsigned long mpz_gcd_ui(mpz_ptr, mpz_srcptr, unsigned long);
void mpz_gcdext(mpz_ptr, mpz_ptr, mpz_ptr, mpz_srcptr, mpz_srcptr);
void mpz_lcm(mpz_ptr, mpz_srcptr, mpz_srcptr);
void mpz_lcm_ui(mpz_ptr, mpz_srcptr, unsigned long);
int mpz_invert(mpz_ptr, mpz_srcptr, mpz_srcptr);
int mpz_jacobi(mpz_srcptr, mpz_srcptr);  /* the Kronecker symbol, as in GMP */
#define mpz_kronecker mpz_jacobi
#define mpz_legendre mpz_jacobi
int mpz_kronecker_si(mpz_srcptr, long);
int mpz_kronecker_ui(mpz_srcptr, unsigned long);
int mpz_si_kronecker(long, mpz_srcptr);
int mpz_ui_kronecker(unsigned long, mpz_srcptr);

/* Comparison */
int mpz_cmp(mpz_srcptr, mpz_srcptr);
int mpz_cmp_ui(mpz_srcptr, unsigned long);
int mpz_cmp_si(mpz_srcptr, long);
int mpz_cmpabs(mpz_srcptr, mpz_srcptr);
int mpz_cmpabs_ui(mpz_srcptr, unsigned long);
int mpz_cmp_d(mpz_srcptr, double);
int mpz_cmpabs_d(mpz_srcptr, double);
int mpz_sgn(mpz_srcptr);

/* Logic and bits, in two's complement */
void mpz_and(mpz_ptr, mpz_srcptr, mpz_srcptr);
void mpz_ior(mpz_ptr, mpz_srcptr, mpz_srcptr);
void mpz_xor(mpz_ptr, mpz_srcptr, mpz_srcptr);
#define mpz_eor mpz_xor
void mpz_com(mpz_ptr, mpz_srcptr);
mp_bitcnt_t mpz_popcount(mpz_srcptr);
mp_bitcnt_t mpz_hamdist(mpz_srcptr, mpz_srcptr);
mp_bitcnt_t mpz_scan0(mpz_srcptr, mp_bitcnt_t);
mp_bitcnt_t mpz_scan1(mpz_srcptr, mp_bitcnt_t);
void mpz_setbit(mpz_ptr, mp_bitcnt_t);
void mpz_clrbit(mpz_ptr, mp_bitcnt_t);
void mpz_combit(mpz_ptr, mp_bitcnt_t);
int mpz_tstbit(mpz_srcptr, mp_bitcnt_t);

/* Input and output (a NULL stream is stdin or stdout) */
size_t mpz_out_str(FILE *, int, mpz_srcptr);
size_t mpz_inp_str(mpz_ptr, FILE *, int);
size_t mpz_out_raw(FILE *, mpz_srcptr);
size_t mpz_inp_raw(mpz_ptr, FILE *);
void mpz_dump(mpz_srcptr);

/* Import, export and size */
void mpz_import(mpz_ptr, size_t, int, size_t, int, size_t, const void *);
void *mpz_export(void *, size_t *, int, size_t, int, size_t, mpz_srcptr);
size_t mpz_size(mpz_srcptr);
mp_limb_t mpz_getlimbn(mpz_srcptr, mp_size_t);
size_t mpz_sizeinbase(mpz_srcptr, int);

/*
 * Rational numbers. As in GMP, an mpq_t is a numerator and a denominator, mpq_numref and
 * mpq_denref give them as mpz_t, and the operations expect them in lowest terms with a positive
 * denominator (mpq_canonicalize). lmpn also keeps the MPN.Rat they make; when the numerator or
 * the denominator was changed through mpz functions, the operations reduce them first.
 */
typedef struct {
  __mpz_struct _mp_num;
  __mpz_struct _mp_den;
  void *_lmpn_q;      /* the MPN.Rat of _mp_num / _mp_den, owned, or NULL */
  void *_lmpn_qnum;   /* the numerator object it was made with (kept alive by _lmpn_q) */
  void *_lmpn_qden;   /* the denominator object it was made with, owned */
} __mpq_struct;
typedef __mpq_struct mpq_t[1];
typedef __mpq_struct *mpq_ptr;
typedef const __mpq_struct *mpq_srcptr;

#define mpq_numref(q) (&((q)->_mp_num))
#define mpq_denref(q) (&((q)->_mp_den))
#define mpq_sgn(q) mpz_sgn(mpq_numref(q))

void mpq_init(mpq_ptr);
void mpq_inits(mpq_ptr, ...);
void mpq_clear(mpq_ptr);
void mpq_clears(mpq_ptr, ...);
void mpq_set(mpq_ptr, mpq_srcptr);
void mpq_set_z(mpq_ptr, mpz_srcptr);
void mpq_set_ui(mpq_ptr, unsigned long, unsigned long);
void mpq_set_si(mpq_ptr, long, unsigned long);
int  mpq_set_str(mpq_ptr, const char *, int);
void mpq_set_d(mpq_ptr, double);
void mpq_swap(mpq_ptr, mpq_ptr);
void mpq_canonicalize(mpq_ptr);
double mpq_get_d(mpq_srcptr);
char *mpq_get_str(char *, int, mpq_srcptr);
size_t mpq_out_str(FILE *, int, mpq_srcptr);
size_t mpq_inp_str(mpq_ptr, FILE *, int);
void mpz_set_q(mpz_ptr, mpq_srcptr);
void mpq_get_num(mpz_ptr, mpq_srcptr);
void mpq_get_den(mpz_ptr, mpq_srcptr);
void mpq_set_num(mpq_ptr, mpz_srcptr);
void mpq_set_den(mpq_ptr, mpz_srcptr);
void mpq_add(mpq_ptr, mpq_srcptr, mpq_srcptr);
void mpq_sub(mpq_ptr, mpq_srcptr, mpq_srcptr);
void mpq_mul(mpq_ptr, mpq_srcptr, mpq_srcptr);
void mpq_div(mpq_ptr, mpq_srcptr, mpq_srcptr);
void mpq_mul_2exp(mpq_ptr, mpq_srcptr, mp_bitcnt_t);
void mpq_div_2exp(mpq_ptr, mpq_srcptr, mp_bitcnt_t);
void mpq_neg(mpq_ptr, mpq_srcptr);
void mpq_abs(mpq_ptr, mpq_srcptr);
void mpq_inv(mpq_ptr, mpq_srcptr);
int mpq_cmp(mpq_srcptr, mpq_srcptr);
int mpq_cmp_z(mpq_srcptr, mpz_srcptr);
int mpq_cmp_ui(mpq_srcptr, unsigned long, unsigned long);
int mpq_cmp_si(mpq_srcptr, long, unsigned long);
int mpq_equal(mpq_srcptr, mpq_srcptr);

/*
 * Random numbers. A gmp_randstate_t holds a reference to a Lean generator: the Mersenne Twister
 * MT19937 (randinit_default, randinit_mt) or a linear congruential generator (randinit_lc_2exp,
 * randinit_lc_2exp_size, the latter up to 64 bits only). The numbers differ from GMP's for the
 * same seed; gmp_randseed_ui(s, n) on MT19937 gives the 32-bit words of C++'s std::mt19937(n).
 * See CApi/Random.lean.
 */
typedef struct { void *_lmpn_obj; } __gmp_randstate_struct;   /* a CApi.Random.Gen, owned */
typedef __gmp_randstate_struct gmp_randstate_t[1];
typedef __gmp_randstate_struct *gmp_randstate_ptr;
typedef const __gmp_randstate_struct *gmp_randstate_srcptr;
typedef enum { GMP_RAND_ALG_DEFAULT = 0, GMP_RAND_ALG_LC = GMP_RAND_ALG_DEFAULT } gmp_randalg_t;

void gmp_randinit_default(gmp_randstate_ptr);
void gmp_randinit_mt(gmp_randstate_ptr);
void gmp_randinit_lc_2exp(gmp_randstate_ptr, mpz_srcptr, unsigned long, mp_bitcnt_t);
int  gmp_randinit_lc_2exp_size(gmp_randstate_ptr, mp_bitcnt_t);
void gmp_randinit_set(gmp_randstate_ptr, gmp_randstate_srcptr);
void gmp_randinit(gmp_randstate_ptr, gmp_randalg_t, ...);
void gmp_randclear(gmp_randstate_ptr);
void gmp_randseed(gmp_randstate_ptr, mpz_srcptr);
void gmp_randseed_ui(gmp_randstate_ptr, unsigned long);
unsigned long gmp_urandomb_ui(gmp_randstate_ptr, unsigned long);
unsigned long gmp_urandomm_ui(gmp_randstate_ptr, unsigned long);
void mpz_urandomb(mpz_ptr, gmp_randstate_ptr, mp_bitcnt_t);
void mpz_urandomm(mpz_ptr, gmp_randstate_ptr, mpz_srcptr);
void mpz_rrandomb(mpz_ptr, gmp_randstate_ptr, mp_bitcnt_t);
void mpz_random(mpz_ptr, mp_size_t);
void mpz_random2(mpz_ptr, mp_size_t);

/*
 * Formatted output: printf with the types Z (mpz_t), Q (mpq_t), M (mp_limb_t) and N (mp_limb_t *
 * and mp_size_t) for the conversions d, i, u, o, x, X and n, as in GMP. Not F (no mpf_t) nor
 * positional arguments. gmp_asprintf's string is to be released with free().
 */
int gmp_printf(const char *, ...);
int gmp_vprintf(const char *, va_list);
int gmp_fprintf(FILE *, const char *, ...);
int gmp_vfprintf(FILE *, const char *, va_list);
int gmp_sprintf(char *, const char *, ...);
int gmp_vsprintf(char *, const char *, va_list);
int gmp_snprintf(char *, size_t, const char *, ...);
int gmp_vsnprintf(char *, size_t, const char *, va_list);
int gmp_asprintf(char **, const char *, ...);
int gmp_vasprintf(char **, const char *, va_list);

#define mpz_odd_p(z) ((int)(mpz_get_ui(z) & 1))
#define mpz_even_p(z) (!mpz_odd_p(z))

/* The old names that GMP keeps, from GMP 1: division rounding the quotient down. */
#define mpz_div mpz_fdiv_q
#define mpz_divmod mpz_fdiv_qr
#define mpz_div_ui mpz_fdiv_q_ui
#define mpz_divmod_ui mpz_fdiv_qr_ui
#define mpz_div_2exp mpz_fdiv_q_2exp
#define mpz_mod_2exp mpz_fdiv_r_2exp
#define mpz_mdiv mpz_fdiv_q
#define mpz_mdivmod mpz_fdiv_qr
#define mpz_mmod mpz_fdiv_r
#define mpz_mdiv_ui mpz_fdiv_q_ui
/* r may be a null pointer constant: then only the quotient, or only the remainder's value. */
#define mpz_mdivmod_ui(q, r, n, d) (((r) == 0) ? mpz_fdiv_q_ui(q, n, d) : mpz_fdiv_qr_ui(q, r, n, d))
#define mpz_mmod_ui(r, n, d) (((r) == 0) ? mpz_fdiv_ui(n, d) : mpz_fdiv_r_ui(r, n, d))

#ifdef __cplusplus
}
#endif
#endif
