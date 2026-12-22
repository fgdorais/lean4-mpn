/*
 * Copyright © 2026 François G. Dorais. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * lmpn: GMP's mpz interface over lean4-mpn's verified integers (MPN.Int).
 *
 * Source-compatible with the part of <gmp.h> below: code written for GMP compiles unchanged
 * (include "gmp.h" from this directory, or this file) and links against liblmpn.a. It is not
 * ABI-compatible: an mpz_t holds a reference to an immutable Lean object, not limbs, so code
 * that reaches into _mp_d, _mp_size or _mp_alloc, and the mpn_* layer, are not supported.
 * See CApi/README.md for the differences from GMP.
 */
#ifndef LMPN_H
#define LMPN_H
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#ifdef __cplusplus
extern "C" {
#endif

#define __GNU_MP__ 6
#define LMPN_VERSION "0.1.0"

typedef unsigned long mp_limb_t;   /* 64 bits on the LP64 platforms that are supported */
typedef long mp_size_t;
typedef long mp_exp_t;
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

/* Exponentiation */
void mpz_powm(mpz_ptr, mpz_srcptr, mpz_srcptr, mpz_srcptr);
void mpz_powm_ui(mpz_ptr, mpz_srcptr, unsigned long, mpz_srcptr);
void mpz_powm_sec(mpz_ptr, mpz_srcptr, mpz_srcptr, mpz_srcptr);  /* NOT constant time */
void mpz_pow_ui(mpz_ptr, mpz_srcptr, unsigned long);
void mpz_ui_pow_ui(mpz_ptr, unsigned long, unsigned long);

/* Roots */
void mpz_sqrt(mpz_ptr, mpz_srcptr);
void mpz_sqrtrem(mpz_ptr, mpz_ptr, mpz_srcptr);
int mpz_perfect_square_p(mpz_srcptr);

/* Number theory */
void mpz_gcd(mpz_ptr, mpz_srcptr, mpz_srcptr);
unsigned long mpz_gcd_ui(mpz_ptr, mpz_srcptr, unsigned long);
void mpz_gcdext(mpz_ptr, mpz_ptr, mpz_ptr, mpz_srcptr, mpz_srcptr);
void mpz_lcm(mpz_ptr, mpz_srcptr, mpz_srcptr);
void mpz_lcm_ui(mpz_ptr, mpz_srcptr, unsigned long);
int mpz_invert(mpz_ptr, mpz_srcptr, mpz_srcptr);

/* Comparison */
int mpz_cmp(mpz_srcptr, mpz_srcptr);
int mpz_cmp_ui(mpz_srcptr, unsigned long);
int mpz_cmp_si(mpz_srcptr, long);
int mpz_cmpabs(mpz_srcptr, mpz_srcptr);
int mpz_cmpabs_ui(mpz_srcptr, unsigned long);
int mpz_sgn(mpz_srcptr);

/* Logic and bits, in two's complement */
void mpz_and(mpz_ptr, mpz_srcptr, mpz_srcptr);
void mpz_ior(mpz_ptr, mpz_srcptr, mpz_srcptr);
void mpz_xor(mpz_ptr, mpz_srcptr, mpz_srcptr);
void mpz_com(mpz_ptr, mpz_srcptr);
mp_bitcnt_t mpz_popcount(mpz_srcptr);
void mpz_setbit(mpz_ptr, mp_bitcnt_t);
void mpz_clrbit(mpz_ptr, mp_bitcnt_t);
void mpz_combit(mpz_ptr, mp_bitcnt_t);
int mpz_tstbit(mpz_srcptr, mp_bitcnt_t);

/* Input and output */
size_t mpz_out_str(FILE *, int, mpz_srcptr);

/* Import, export and size */
void mpz_import(mpz_ptr, size_t, int, size_t, int, size_t, const void *);
void *mpz_export(void *, size_t *, int, size_t, int, size_t, mpz_srcptr);
size_t mpz_size(mpz_srcptr);
mp_limb_t mpz_getlimbn(mpz_srcptr, mp_size_t);
size_t mpz_sizeinbase(mpz_srcptr, int);

#define mpz_odd_p(z) ((int)(mpz_get_ui(z) & 1))
#define mpz_even_p(z) (!mpz_odd_p(z))

#ifdef __cplusplus
}
#endif
#endif
