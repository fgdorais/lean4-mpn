/*
 * Copyright © 2026 François G. Dorais. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * GMP's mpz names over the functions that CApi/Mpz.lean exports. Each mpz_t owns one reference
 * to an immutable MPN.Int; an operation computes a new object and drops the reference that its
 * result variable held, so aliasing (mpz_add(a, a, a)) is always fine. The most common operations
 * build their result over the old value's memory instead, when nothing else holds it (below).
 */
#include <lean/lean.h>
#include <limits.h>
#include <math.h>
#include <stdarg.h>
#include <stdlib.h>
#include <string.h>
#include "lmpn.h"

typedef lean_object *O;

_Static_assert(sizeof(unsigned long) == 8 && sizeof(long) == 8, "lmpn needs an LP64 platform");

extern O runtime_initialize_lean4_x2dmpn_CApi_Mpz(uint8_t builtin);
extern O runtime_initialize_lean4_x2dmpn_CApi_Random(uint8_t builtin);
extern void lean_initialize_runtime_module(void);

extern O lmpn_z_zero(O);
extern O lmpn_z_of_i64(uint64_t);
extern O lmpn_z_of_u64(uint64_t);
extern O lmpn_z_of_limbs(O, uint8_t);
extern O lmpn_z_limbs(O);
extern size_t lmpn_z_size(O);
extern uint64_t lmpn_z_low(O);
extern uint64_t lmpn_z_bits(O);
extern O lmpn_z_get_str(O);
extern O lmpn_z_of_digits(O, uint8_t);
extern O lmpn_z_add(O, O);
extern O lmpn_z_add_u(O, uint64_t);
extern O lmpn_z_sub_u(O, uint64_t);
extern O lmpn_z_mul_u(O, uint64_t);
extern O lmpn_z_sub(O, O);
extern O lmpn_z_mul(O, O);
extern O lmpn_z_add_in(O, O, O);
extern O lmpn_z_sub_in(O, O, O);
extern O lmpn_z_mul_in(O, O, O);
extern O lmpn_z_add_u_in(O, O, uint64_t);
extern O lmpn_z_sub_u_in(O, O, uint64_t);
extern O lmpn_z_mul_u_in(O, O, uint64_t);
extern O lmpn_z_sqr(O);
extern O lmpn_z_neg(O);
extern O lmpn_z_abs(O);
extern O lmpn_z_pow(O, uint64_t);
extern O lmpn_z_tdiv_q(O, O);
extern O lmpn_z_tdiv_r(O, O);
extern O lmpn_z_fdiv_q(O, O);
extern O lmpn_z_fdiv_r(O, O);
extern O lmpn_z_cdiv_q(O, O);
extern O lmpn_z_cdiv_r(O, O);
extern O lmpn_z_ediv_r(O, O);
extern O lmpn_z_tdiv_qr(O, O);
extern O lmpn_z_fdiv_qr(O, O);
extern O lmpn_z_cdiv_qr(O, O);
extern O lmpn_z_divexact(O, O);
extern O lmpn_z_mul_2exp(O, uint64_t);
extern O lmpn_z_fdiv_q_2exp(O, uint64_t);
extern O lmpn_z_tdiv_q_2exp(O, uint64_t);
extern O lmpn_z_cdiv_q_2exp(O, uint64_t);
extern O lmpn_z_sqrt(O);
extern O lmpn_z_rootrem(O, uint64_t);
extern O lmpn_z_root(O, uint64_t);
extern uint8_t lmpn_z_perfect_power_p(O);
extern O lmpn_z_gcd(O, O);
extern O lmpn_z_lcm(O, O);
extern uint32_t lmpn_z_cmp(O, O);
extern uint32_t lmpn_z_cmpabs(O, O);
extern uint32_t lmpn_z_sgn(O);
extern O lmpn_z_com(O);
extern O lmpn_z_and(O, O);
extern O lmpn_z_ior(O, O);
extern O lmpn_z_xor(O, O);
extern uint8_t lmpn_z_tstbit(O, uint64_t);
extern uint64_t lmpn_z_scan0(O, uint64_t);
extern uint64_t lmpn_z_scan1(O, uint64_t);
extern uint32_t lmpn_z_kronecker(O, O);
extern O lmpn_z_invert(O, O);
extern O lmpn_z_gcdext(O, O);
extern uint8_t lmpn_z_probab_prime_p(O, uint32_t);
extern O lmpn_z_nextprime(O);
extern O lmpn_z_prevprime(O);
extern O lmpn_z_powm(O, O, O);
extern O lmpn_z_fac(uint64_t);
extern O lmpn_z_mfac(uint64_t, uint64_t);
extern O lmpn_z_primorial(uint64_t);
extern O lmpn_z_bin(O, uint64_t);
extern O lmpn_z_bin_uu(uint64_t, uint64_t);
extern O lmpn_z_fib2(uint64_t);
extern O lmpn_z_luc2(uint64_t);
extern O lmpn_z_remove(O, O);
extern O lmpn_q_of(O, O);
extern O lmpn_q_num(O);
extern O lmpn_q_den(O);
extern O lmpn_q_add(O, O);
extern O lmpn_q_sub(O, O);
extern O lmpn_q_mul(O, O);
extern O lmpn_q_div(O, O);
extern O lmpn_q_neg(O);
extern O lmpn_q_abs(O);
extern O lmpn_q_inv(O);
extern O lmpn_q_mul_2exp(O, uint64_t);
extern O lmpn_q_div_2exp(O, uint64_t);
extern uint32_t lmpn_q_cmp(O, O);
extern uint8_t lmpn_q_equal(O, O);
extern O lmpn_r_mt(O);
extern O lmpn_r_lc(O, uint64_t, uint64_t);
extern O lmpn_r_lc_size(uint64_t);
extern O lmpn_r_seed(O, O);
extern O lmpn_r_urandomb(O, uint64_t);
extern O lmpn_r_urandomm(O, O);
extern O lmpn_r_rrandomb(O, uint64_t);

/* ## Runtime */

static int lmpn_ready = 0;

int lmpn_initialize(void) {
  if (lmpn_ready) return 0;
  lean_initialize_runtime_module();
  O res = runtime_initialize_lean4_x2dmpn_CApi_Mpz(1);
  if (!lean_io_result_is_ok(res)) return -1;
  lean_dec_ref(res);
  res = runtime_initialize_lean4_x2dmpn_CApi_Random(1);
  if (!lean_io_result_is_ok(res)) return -1;
  lean_dec_ref(res);
  lean_io_mark_end_initialization();
  lmpn_ready = 1;
  return 0;
}

#ifndef LMPN_NO_AUTO_INIT
__attribute__((constructor)) static void lmpn_auto_init(void) {
  if (lmpn_initialize()) abort();
}
#endif

/* ## Constants */

const char *const gmp_version = "6.3.0";   /* the GMP version whose interface lmpn follows */
const int mp_bits_per_limb = 64;

static void *lmpn_alloc(size_t n) { return malloc(n); }
static void *lmpn_realloc(void *p, size_t old, size_t n) { (void)old; return realloc(p, n); }
static void lmpn_free(void *p, size_t n) { (void)n; free(p); }

void mp_get_memory_functions(void *(**a)(size_t), void *(**r)(void *, size_t, size_t),
                             void (**f)(void *, size_t)) {
  if (a) *a = lmpn_alloc;
  if (r) *r = lmpn_realloc;
  if (f) *f = lmpn_free;
}
int gmp_errno = 0;

/* ## Helpers */

#define V(x) ((O)(x)->_lmpn_obj)
/* Store the owned n in r, dropping r's old reference. */
static inline void put(mpz_ptr r, O n) { O old = V(r); r->_lmpn_obj = n; lean_dec(old); }
static inline O u64(unsigned long n) { return lmpn_z_of_u64(n); }
static inline O i64(long n) { return lmpn_z_of_i64((uint64_t)(int64_t)n); }
static inline int sgn(O a) { return (int)(int32_t)lmpn_z_sgn(a); }
static inline int cmp(O a, O b) { return (int)(int32_t)lmpn_z_cmp(a, b); }

/*
 * Results over the memory of an old value. The *_in functions take one more owned argument first,
 * a value whose limbs the result may reuse (CApi/Mpz.lean, MPN/Reuse.lean): GMP's mpz_add(r, a, b)
 * writes over r's limbs, and lmpn does too when r held the only reference to its value. When r is
 * also an operand, its value is still needed, so the destination is instead a spare value, one that
 * an earlier call of this thread dropped, and r's old value becomes a spare: an accumulator r += a
 * alternates between two arrays, as GMP's would between its limbs and a temporary. The spares are
 * values that no variable holds, at most two per thread (addmul needs two), kept until reused.
 */
static _Thread_local O spares[2];
static _Thread_local int nspares = 0;

/* A spare value, or 0 when there is none, which the result cannot reuse. */
static inline O take_spare(void) {
  return nspares ? spares[--nspares] : lmpn_z_zero(lean_box(0));
}
/* Drop the owned value o, keeping it as a spare when nothing else holds it. */
static inline void give_spare(O o) {
  if (nspares < 2 && lean_is_exclusive(o)) spares[nspares++] = o; else lean_dec(o);
}
/* The destination of a result into r over the operands a and b; r keeps its value. */
static inline O dest_of(mpz_srcptr r, O a, O b, int *alias) {
  O d = V(r);
  if (d != a && d != b) { *alias = 0; return d; }
  *alias = 1;
  return take_spare();
}
/* Store the owned result n in r: r's old value went to the call as its destination, unless alias. */
static inline void put_in(mpz_ptr r, O n, int alias) {
  O old = V(r); r->_lmpn_obj = n;
  if (alias) give_spare(old);
}
#define BIN_IN(f, r, a, b) do { int al_; O d_ = dest_of(r, V(a), V(b), &al_); \
    put_in(r, f(d_, V(a), V(b)), al_); } while (0)
#define UI_IN(f, r, a, n) do { int al_; O d_ = dest_of(r, V(a), V(a), &al_); \
    put_in(r, f(d_, V(a), n), al_); } while (0)

/* f(a, n) with n a temporary of an unsigned long. */
static inline O with_u(O (*f)(O, O), O a, unsigned long n) {
  O t = u64(n); O r = f(a, t); lean_dec(t); return r;
}

/* ## Initialization and assignment */

void mpz_init(mpz_ptr r) { r->_lmpn_obj = lmpn_z_zero(lean_box(0)); }
void mpz_init2(mpz_ptr r, mp_bitcnt_t n) { (void)n; mpz_init(r); }
void mpz_realloc2(mpz_ptr r, mp_bitcnt_t n) { (void)n; mpz_set_ui(r, 0); }
void mpz_clear(mpz_ptr r) { lean_dec(V(r)); r->_lmpn_obj = NULL; }
/* Keeps the value if it fits in n limbs, else sets 0, like GMP; returns r, which is of no use. */
void *_mpz_realloc(mpz_ptr r, mp_size_t n) {
  if (lmpn_z_size(V(r)) > (size_t)(n < 0 ? 0 : n)) mpz_set_ui(r, 0);
  return r;
}
void mpz_array_init(mpz_ptr a, mp_size_t n, mp_size_t bits) {
  (void)bits;
  for (mp_size_t i = 0; i < n; i++) mpz_init(a + i);
}

void mpz_inits(mpz_ptr r, ...) {
  va_list ap; va_start(ap, r);
  for (; r; r = va_arg(ap, mpz_ptr)) mpz_init(r);
  va_end(ap);
}

void mpz_clears(mpz_ptr r, ...) {
  va_list ap; va_start(ap, r);
  for (; r; r = va_arg(ap, mpz_ptr)) mpz_clear(r);
  va_end(ap);
}

void mpz_set(mpz_ptr r, mpz_srcptr a) { lean_inc(V(a)); put(r, V(a)); }
void mpz_set_ui(mpz_ptr r, unsigned long n) { put(r, u64(n)); }
void mpz_set_si(mpz_ptr r, long n) { put(r, i64(n)); }
void mpz_swap(mpz_ptr a, mpz_ptr b) { void *t = a->_lmpn_obj; a->_lmpn_obj = b->_lmpn_obj; b->_lmpn_obj = t; }

/* Truncated toward zero, like GMP; NaN and infinities give 0, where GMP traps. */
void mpz_set_d(mpz_ptr r, double d) {
  if (!isfinite(d) || fabs(d) < 1.0) { put(r, u64(0)); return; }
  int e;
  double m = frexp(fabs(d), &e);   /* |d| = m 2^e, 1/2 <= m < 1, e >= 1 */
  O z;
  if (e <= 64) z = u64((uint64_t)fabs(d));
  else {
    O t = u64((uint64_t)ldexp(m, 64));
    z = lmpn_z_mul_2exp(t, (uint64_t)(e - 64));
    lean_dec(t);
  }
  if (d < 0) { O n = lmpn_z_neg(z); lean_dec(z); z = n; }
  put(r, z);
}

void mpz_init_set(mpz_ptr r, mpz_srcptr a) { lean_inc(V(a)); r->_lmpn_obj = V(a); }
void mpz_init_set_ui(mpz_ptr r, unsigned long n) { r->_lmpn_obj = u64(n); }
void mpz_init_set_si(mpz_ptr r, long n) { r->_lmpn_obj = i64(n); }
void mpz_init_set_d(mpz_ptr r, double d) { mpz_init(r); mpz_set_d(r, d); }
int mpz_init_set_str(mpz_ptr r, const char *s, int base) { mpz_init(r); return mpz_set_str(r, s, base); }

/* ## Limbs */

/* The limbs of |a| (at least one), as a Lean scalar array the caller must release. */
static inline O limbs(O a, const uint64_t **p, size_t *n) {
  O l = lmpn_z_limbs(a);
  *p = (const uint64_t *)lean_sarray_cptr(l);
  *n = lean_sarray_size(l);
  return l;
}

/* An array of n limbs, to fill and pass to of_limbs. */
static inline O new_limbs(size_t n, uint64_t **p) {
  O l = lean_alloc_sarray(sizeof(uint64_t), n, n);
  *p = (uint64_t *)lean_sarray_cptr(l);
  return l;
}

static inline O of_limbs(O l, int neg) { return lmpn_z_of_limbs(l, neg ? 1 : 0); }

size_t mpz_size(mpz_srcptr a) { return lmpn_z_size(V(a)); }

mp_limb_t mpz_getlimbn(mpz_srcptr a, mp_size_t i) {
  if (i < 0 || (size_t)i >= lmpn_z_size(V(a))) return 0;
  if (i == 0) return lmpn_z_low(V(a));
  const uint64_t *p; size_t n;
  O l = limbs(V(a), &p, &n);
  mp_limb_t w = p[i];
  lean_dec(l);
  return w;
}

/* ## Conversion */

unsigned long mpz_get_ui(mpz_srcptr a) { return lmpn_z_low(V(a)); }

long mpz_get_si(mpz_srcptr a) {
  uint64_t w = lmpn_z_low(V(a));
  if (sgn(V(a)) < 0) return -(long)((w - 1) & LONG_MAX) - 1;
  return (long)(w & LONG_MAX);
}

/* The top 53 bits of |a|, truncated, times 2^-bits for the bits of a: in [1/2, 1). */
static double top_bits(O a, uint64_t bits) {
  const uint64_t *p; size_t n;
  O l = limbs(a, &p, &n);
  uint64_t top;   /* bits [bits - 64, bits) of |a|, or all of |a| */
  if (bits <= 64) top = p[0];
  else {
    uint64_t shift = bits - 64;
    size_t k = (size_t)(shift / 64), s = (size_t)(shift % 64);
    top = p[k] >> s;
    if (s && k + 1 < n) top |= p[k + 1] << (64 - s);
  }
  lean_dec(l);
  int tb = bits < 64 ? (int)bits : 64;
  if (tb > 53) top &= ~((UINT64_C(1) << (tb - 53)) - 1);   /* keep 53 bits: exact below */
  return ldexp((double)top, -tb);
}

/* Truncated toward zero, like GMP. */
double mpz_get_d(mpz_srcptr a) {
  uint64_t bits = lmpn_z_bits(V(a));
  if (bits == 0) return 0.0;
  double d = ldexp(top_bits(V(a), bits), bits > INT_MAX ? INT_MAX : (int)bits);
  return sgn(V(a)) < 0 ? -d : d;
}

/* a = d 2^e with 1/2 <= |d| < 1, d truncated toward zero, like GMP; d = 0 and e = 0 for 0. */
double mpz_get_d_2exp(long *e, mpz_srcptr a) {
  uint64_t bits = lmpn_z_bits(V(a));
  *e = (long)bits;
  if (bits == 0) return 0.0;
  double d = top_bits(V(a), bits);
  return sgn(V(a)) < 0 ? -d : d;
}

static int fits(O a, long lo, unsigned long hi) {
  if (lmpn_z_size(a) > 1) return 0;
  uint64_t w = lmpn_z_low(a);
  if (sgn(a) < 0) return lo < 0 && w <= (uint64_t)(-(lo + 1)) + 1;
  return w <= hi;
}
int mpz_fits_ulong_p(mpz_srcptr a) { return fits(V(a), 0, ULONG_MAX); }
int mpz_fits_slong_p(mpz_srcptr a) { return fits(V(a), LONG_MIN, LONG_MAX); }
int mpz_fits_uint_p(mpz_srcptr a) { return fits(V(a), 0, UINT_MAX); }
int mpz_fits_sint_p(mpz_srcptr a) { return fits(V(a), INT_MIN, INT_MAX); }
int mpz_fits_ushort_p(mpz_srcptr a) { return fits(V(a), 0, USHRT_MAX); }
int mpz_fits_sshort_p(mpz_srcptr a) { return fits(V(a), SHRT_MIN, SHRT_MAX); }

/* ## Strings */

static const char lower36[] = "0123456789abcdefghijklmnopqrstuvwxyz";
static const char upper36[] = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ";
static const char digits62[] = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";

static int log2_of_pow2(int b) {
  return (b & (b - 1)) ? 0 : __builtin_ctz((unsigned)b);
}

size_t mpz_sizeinbase(mpz_srcptr a, int base) {
  uint64_t bits = lmpn_z_bits(V(a));
  if (bits == 0) return 1;
  int k = log2_of_pow2(base);
  if (k) return (size_t)((bits + (uint64_t)k - 1) / (uint64_t)k);
  /* digits = floor(log_base |a|) + 1 <= floor(bits log_base 2) + 1; may exceed by 1, like GMP */
  return (size_t)((double)bits * (log(2.0) / log((double)base)) * (1 + 1e-12)) + 1;
}

/*
 * The digits of |a| in base b, most significant first, into buf (with room for them all).
 * Returns their number.
 */
static size_t digits_of(char *buf, O a, int b, const char *alphabet) {
  size_t cap = mpz_sizeinbase((mpz_srcptr) & (__mpz_struct){a}, b);
  int k = log2_of_pow2(b);
  size_t n = 0;
  char *tmp = malloc(cap + 1);
  if (k) {   /* from the limbs, k bits at a time */
    const uint64_t *p; size_t nl;
    O l = limbs(a, &p, &nl);
    uint64_t bits = lmpn_z_bits(a);
    for (uint64_t i = 0; i < bits || n == 0; i += (uint64_t)k) {
      size_t w = (size_t)(i / 64), s = (size_t)(i % 64);
      uint64_t v = p[w] >> s;
      if (s + (size_t)k > 64 && w + 1 < nl) v |= p[w + 1] << (64 - s);
      tmp[n++] = alphabet[v & (uint64_t)(b - 1)];
    }
    lean_dec(l);
  } else {   /* chunks of the largest power of b below 2^64, by repeated division */
    uint64_t big = (uint64_t)b; int per = 1;
    while (big <= UINT64_MAX / (uint64_t)b) { big *= (uint64_t)b; per++; }
    O q = lmpn_z_abs(a);
    O d = u64(big);
    while (1) {
      O q2 = lmpn_z_tdiv_q(q, d), r = lmpn_z_tdiv_r(q, d);
      uint64_t c = lmpn_z_low(r);
      lean_dec(r); lean_dec(q); q = q2;
      int last = sgn(q) == 0;
      for (int i = 0; i < per && (!last || c != 0 || i == 0); i++) {
        tmp[n++] = alphabet[c % (uint64_t)b];
        c /= (uint64_t)b;
      }
      if (last) break;
    }
    lean_dec(q); lean_dec(d);
    while (n > 1 && tmp[n - 1] == '0') n--;
  }
  for (size_t i = 0; i < n; i++) buf[i] = tmp[n - 1 - i];
  free(tmp);
  return n;
}

char *mpz_get_str(char *buf, int base, mpz_srcptr a) {
  const char *alphabet = lower36;
  if (base == 0) base = 10;
  if (base < 0) { base = -base; alphabet = upper36; }
  if (base < 2 || base > 62) return NULL;
  if (base > 36) alphabet = digits62;
  if (base == 10) {
    O s = lmpn_z_get_str(V(a));
    size_t n = lean_string_size(s);   /* bytes, with the final 0 */
    if (!buf) buf = malloc(n);
    memcpy(buf, lean_string_cstr(s), n);
    lean_dec(s);
    return buf;
  }
  if (!buf) buf = malloc(mpz_sizeinbase(a, base) + 2);
  char *p = buf;
  if (sgn(V(a)) < 0) *p++ = '-';
  p[digits_of(p, V(a), base, alphabet)] = 0;
  return buf;
}

size_t mpz_out_str(FILE *f, int base, mpz_srcptr a) {
  if (!f) f = stdout;
  char *s = mpz_get_str(NULL, base, a);
  if (!s) return 0;
  size_t n = strlen(s);
  size_t w = fwrite(s, 1, n, f);
  free(s);
  return w == n ? n : 0;
}

/* The decimal digits and a newline on stdout, like GMP's debugging function. */
void mpz_dump(mpz_srcptr a) { mpz_out_str(stdout, 10, a); fputc('\n', stdout); }

static int digit_value(char c, int base) {
  int v;
  if (c >= '0' && c <= '9') v = c - '0';
  else if (c >= 'a' && c <= 'z') v = base <= 36 ? c - 'a' + 10 : c - 'a' + 36;
  else if (c >= 'A' && c <= 'Z') v = c - 'A' + 10;
  else return -1;
  return v < base ? v : -1;
}

/*
 * Like GMP: leading whitespace, then an optional '-' right before the first digit, then digits
 * with whitespace anywhere among them; base 0 reads the prefixes 0x, 0b and 0.
 */
int mpz_set_str(mpz_ptr r, const char *s, int base) {
  if (base != 0 && (base < 2 || base > 62)) return -1;
  while (*s == ' ' || (*s >= '\t' && *s <= '\r')) s++;
  int neg = 0;
  if (*s == '-') { neg = 1; s++; }
  if (digit_value(*s, base ? base : 10) < 0) return -1;
  if (base == 0) {
    base = 10;
    if (*s == '0') {
      base = 8; s++;
      if (*s == 'x' || *s == 'X') { base = 16; s++; }
      else if (*s == 'b' || *s == 'B') { base = 2; s++; }
    }
  }
  size_t len = strlen(s);
  char *d = malloc(len + 1);
  size_t n = 0;
  for (const char *c = s; *c; c++) {
    if (*c == ' ' || (*c >= '\t' && *c <= '\r')) continue;
    if (digit_value(*c, base) < 0) { free(d); return -1; }
    d[n++] = *c;
  }
  d[n] = 0;
  const char *t = d;
  if (n == 0) { free(d); put(r, u64(0)); return 0; }
  O z;
  int k = log2_of_pow2(base);
  if (base == 10) {
    O str = lean_mk_string(t);
    z = lmpn_z_of_digits(str, (uint8_t)neg);
    lean_dec(str);
  } else if (k) {   /* into the limbs, k bits at a time */
    size_t nl = (n * (size_t)k + 63) / 64;
    uint64_t *p;
    O l = new_limbs(nl, &p);
    memset(p, 0, nl * sizeof(uint64_t));
    for (size_t i = 0; i < n; i++) {
      uint64_t v = (uint64_t)digit_value(t[n - 1 - i], base);
      size_t bit = i * (size_t)k, w = bit / 64, sft = bit % 64;
      p[w] |= v << sft;
      if (sft + (size_t)k > 64) p[w + 1] |= v >> (64 - sft);
    }
    z = of_limbs(l, neg);
  } else {   /* by chunks of the largest power of base below 2^64 */
    uint64_t big = (uint64_t)base; int per = 1;
    while (big <= UINT64_MAX / (uint64_t)base) { big *= (uint64_t)base; per++; }
    z = u64(0);
    size_t i = 0, first = n % (size_t)per;
    while (i < n) {
      size_t m = i == 0 && first ? first : (size_t)per;
      uint64_t c = 0, scale = 1;
      for (size_t j = 0; j < m; j++, i++) { c = c * (uint64_t)base + (uint64_t)digit_value(t[i], base); scale *= (uint64_t)base; }
      O sc = u64(scale), cc = u64(c);
      O z1 = lmpn_z_mul(z, sc); O z2 = lmpn_z_add(z1, cc);
      lean_dec(sc); lean_dec(cc); lean_dec(z1); lean_dec(z); z = z2;
    }
    if (neg) { O z1 = lmpn_z_neg(z); lean_dec(z); z = z1; }
  }
  free(d);
  put(r, z);
  return 0;
}

/* ## Streams */

static int is_space(int c) { return c == ' ' || (c >= '\t' && c <= '\r'); }

/*
 * Reads an integer from f, c being its first character (already read), like GMP: an optional '-'
 * right before the digits; base 0 reads the prefixes 0x, 0b and 0, and a prefix with no digit
 * after it reads as 0. The character after the digits is put back. Returns the number of
 * characters read (c included), or 0 with r unchanged when there is no digit.
 */
static size_t inp_digits(mpz_ptr r, FILE *f, int c, int base) {
  if (base != 0 && (base < 2 || base > 62)) return 0;
  size_t nread = 1;
  int neg = 0;
  if (c == '-') { neg = 1; c = getc(f); nread++; }
  if (c == EOF || digit_value((char)c, base ? base : 10) < 0) return 0;
  size_t cap = 64, n = 0;
  char *d = malloc(cap);
  if (base == 0) {
    base = 10;
    if (c == '0') {
      base = 8; d[n++] = '0';
      c = getc(f); nread++;
      if (c == 'x' || c == 'X') { base = 16; c = getc(f); nread++; }
      else if (c == 'b' || c == 'B') { base = 2; c = getc(f); nread++; }
    }
  }
  while (c != EOF && digit_value((char)c, base) >= 0) {
    if (n + 1 >= cap) { cap *= 2; d = realloc(d, cap); }
    d[n++] = (char)c;
    c = getc(f); nread++;
  }
  nread--;   /* the character after the digits */
  if (c != EOF) ungetc(c, f);
  d[n] = 0;
  if (n == 0) mpz_set_ui(r, 0);
  else mpz_set_str(r, d, base);
  if (neg) mpz_neg(r, r);
  free(d);
  return nread;
}

size_t mpz_inp_str(mpz_ptr r, FILE *f, int base) {
  if (!f) f = stdin;
  size_t ws = 0;
  int c;
  while ((c = getc(f)) != EOF && is_space(c)) ws++;
  size_t n = inp_digits(r, f, c, base);
  return n ? ws + n : 0;
}

/* GMP's format: a 4-byte size in bytes, negative for a negative number, then |r|'s bytes, all big-endian. */
size_t mpz_out_raw(FILE *f, mpz_srcptr a) {
  if (!f) f = stdout;
  size_t count;
  uint8_t *bytes = mpz_export(NULL, &count, 1, 1, 1, 0, a);
  if (count > 0x7fffffff) { free(bytes); return 0; }
  uint32_t sz = (uint32_t)count;
  if (mpz_sgn(a) < 0) sz = (uint32_t)-(int32_t)sz;
  uint8_t head[4] = {(uint8_t)(sz >> 24), (uint8_t)(sz >> 16), (uint8_t)(sz >> 8), (uint8_t)sz};
  size_t w = fwrite(head, 1, 4, f);
  if (count) w += fwrite(bytes, 1, count, f);
  free(bytes);
  return w == 4 + count ? w : 0;
}

size_t mpz_inp_raw(mpz_ptr r, FILE *f) {
  if (!f) f = stdin;
  uint8_t head[4];
  if (fread(head, 1, 4, f) != 4) return 0;
  int32_t sz = (int32_t)((uint32_t)head[0] << 24 | (uint32_t)head[1] << 16 | (uint32_t)head[2] << 8 | head[3]);
  size_t count = sz < 0 ? (size_t)(-(int64_t)sz) : (size_t)sz;
  uint8_t *bytes = malloc(count ? count : 1);
  if (fread(bytes, 1, count, f) != count) { free(bytes); return 0; }
  if (count) mpz_import(r, count, 1, 1, 1, 0, bytes); else mpz_set_ui(r, 0);
  if (sz < 0) mpz_neg(r, r);
  free(bytes);
  return 4 + count;
}

/* ## Arithmetic */

#define BIN(name, f) void mpz_##name(mpz_ptr r, mpz_srcptr a, mpz_srcptr b) { put(r, f(V(a), V(b))); }
BIN(tdiv_q, lmpn_z_tdiv_q)
BIN(tdiv_r, lmpn_z_tdiv_r)
BIN(fdiv_q, lmpn_z_fdiv_q)
BIN(fdiv_r, lmpn_z_fdiv_r)
BIN(cdiv_q, lmpn_z_cdiv_q)
BIN(cdiv_r, lmpn_z_cdiv_r)
BIN(mod, lmpn_z_ediv_r)
BIN(divexact, lmpn_z_divexact)
BIN(gcd, lmpn_z_gcd)
BIN(lcm, lmpn_z_lcm)
BIN(and, lmpn_z_and)
BIN(ior, lmpn_z_ior)
BIN(xor, lmpn_z_xor)
#undef BIN

void mpz_add(mpz_ptr r, mpz_srcptr a, mpz_srcptr b) { BIN_IN(lmpn_z_add_in, r, a, b); }
void mpz_sub(mpz_ptr r, mpz_srcptr a, mpz_srcptr b) { BIN_IN(lmpn_z_sub_in, r, a, b); }
void mpz_mul(mpz_ptr r, mpz_srcptr a, mpz_srcptr b) {
  if (V(a) == V(b)) put(r, lmpn_z_sqr(V(a))); else BIN_IN(lmpn_z_mul_in, r, a, b);
}

void mpz_add_ui(mpz_ptr r, mpz_srcptr a, unsigned long n) { UI_IN(lmpn_z_add_u_in, r, a, n); }
void mpz_sub_ui(mpz_ptr r, mpz_srcptr a, unsigned long n) { UI_IN(lmpn_z_sub_u_in, r, a, n); }
void mpz_ui_sub(mpz_ptr r, unsigned long n, mpz_srcptr a) {
  O t = u64(n); put(r, lmpn_z_sub(t, V(a))); lean_dec(t);
}
void mpz_mul_ui(mpz_ptr r, mpz_srcptr a, unsigned long n) { UI_IN(lmpn_z_mul_u_in, r, a, n); }
void mpz_mul_si(mpz_ptr r, mpz_srcptr a, long n) {
  O t = i64(n); put(r, lmpn_z_mul(V(a), t)); lean_dec(t);
}

/* r ± p for the owned product p, over spares: p and r's old value become the spares. */
static void addmul_obj(mpz_ptr r, O p, int sub) {
  O s = (sub ? lmpn_z_sub_in : lmpn_z_add_in)(take_spare(), V(r), p);
  give_spare(p); put_in(r, s, 1);
}
void mpz_addmul(mpz_ptr r, mpz_srcptr a, mpz_srcptr b) {
  addmul_obj(r, V(a) == V(b) ? lmpn_z_sqr(V(a)) : lmpn_z_mul_in(take_spare(), V(a), V(b)), 0);
}
void mpz_submul(mpz_ptr r, mpz_srcptr a, mpz_srcptr b) {
  addmul_obj(r, V(a) == V(b) ? lmpn_z_sqr(V(a)) : lmpn_z_mul_in(take_spare(), V(a), V(b)), 1);
}
void mpz_addmul_ui(mpz_ptr r, mpz_srcptr a, unsigned long n) {
  addmul_obj(r, lmpn_z_mul_u_in(take_spare(), V(a), n), 0);
}
void mpz_submul_ui(mpz_ptr r, mpz_srcptr a, unsigned long n) {
  addmul_obj(r, lmpn_z_mul_u_in(take_spare(), V(a), n), 1);
}

void mpz_mul_2exp(mpz_ptr r, mpz_srcptr a, mp_bitcnt_t n) { put(r, lmpn_z_mul_2exp(V(a), n)); }
void mpz_neg(mpz_ptr r, mpz_srcptr a) { put(r, lmpn_z_neg(V(a))); }
void mpz_abs(mpz_ptr r, mpz_srcptr a) { put(r, lmpn_z_abs(V(a))); }

/* ## Division */

/* q and r together; q and r may be the same variable as a or b. */
static void divqr(mpz_ptr q, mpz_ptr r, O p) {
  O qq = lean_ctor_get(p, 0), rr = lean_ctor_get(p, 1);
  lean_inc(qq); lean_inc(rr); lean_dec(p);
  put(q, qq); put(r, rr);
}

/* The _ui divisions return |r|. */
static unsigned long absrem(O r) { return lmpn_z_low(r); }

#define DIVS(R)                                                                                    \
  void mpz_##R##div_qr(mpz_ptr q, mpz_ptr r, mpz_srcptr a, mpz_srcptr b) {                         \
    divqr(q, r, lmpn_z_##R##div_qr(V(a), V(b)));                                                 \
  }                                                                                                \
  unsigned long mpz_##R##div_q_ui(mpz_ptr q, mpz_srcptr a, unsigned long d) {                      \
    O t = u64(d), p = lmpn_z_##R##div_qr(V(a), t);                                                 \
    O qq = lean_ctor_get(p, 0); lean_inc(qq); put(q, qq);                                          \
    unsigned long w = absrem(lean_ctor_get(p, 1)); lean_dec(p); lean_dec(t); return w;             \
  }                                                                                                \
  unsigned long mpz_##R##div_r_ui(mpz_ptr r, mpz_srcptr a, unsigned long d) {                      \
    O rr = with_u(lmpn_z_##R##div_r, V(a), d);                                                     \
    unsigned long w = absrem(rr); put(r, rr); return w;                                            \
  }                                                                                                \
  unsigned long mpz_##R##div_qr_ui(mpz_ptr q, mpz_ptr r, mpz_srcptr a, unsigned long d) {          \
    O t = u64(d);                                                                                  \
    divqr(q, r, lmpn_z_##R##div_qr(V(a), t));                                                    \
    lean_dec(t); return absrem(V(r));                                                              \
  }                                                                                                \
  unsigned long mpz_##R##div_ui(mpz_srcptr a, unsigned long d) {                                   \
    O rr = with_u(lmpn_z_##R##div_r, V(a), d);                                                     \
    unsigned long w = absrem(rr); lean_dec(rr); return w;                                          \
  }
DIVS(t)
DIVS(f)
DIVS(c)
#undef DIVS

void mpz_tdiv_q_2exp(mpz_ptr q, mpz_srcptr a, mp_bitcnt_t n) { put(q, lmpn_z_tdiv_q_2exp(V(a), n)); }
void mpz_fdiv_q_2exp(mpz_ptr q, mpz_srcptr a, mp_bitcnt_t n) { put(q, lmpn_z_fdiv_q_2exp(V(a), n)); }
void mpz_cdiv_q_2exp(mpz_ptr q, mpz_srcptr a, mp_bitcnt_t n) { put(q, lmpn_z_cdiv_q_2exp(V(a), n)); }

/* a - (q << n) for the quotient q of f */
static O rem_2exp(O a, mp_bitcnt_t n, O (*f)(O, uint64_t)) {
  O q = f(a, n), s = lmpn_z_mul_2exp(q, n), r = lmpn_z_sub(a, s);
  lean_dec(q); lean_dec(s);
  return r;
}
void mpz_tdiv_r_2exp(mpz_ptr r, mpz_srcptr a, mp_bitcnt_t n) { put(r, rem_2exp(V(a), n, lmpn_z_tdiv_q_2exp)); }
void mpz_fdiv_r_2exp(mpz_ptr r, mpz_srcptr a, mp_bitcnt_t n) { put(r, rem_2exp(V(a), n, lmpn_z_fdiv_q_2exp)); }
void mpz_cdiv_r_2exp(mpz_ptr r, mpz_srcptr a, mp_bitcnt_t n) { put(r, rem_2exp(V(a), n, lmpn_z_cdiv_q_2exp)); }

unsigned long mpz_mod_ui(mpz_ptr r, mpz_srcptr a, unsigned long d) { return mpz_fdiv_r_ui(r, a, d); }
void mpz_divexact_ui(mpz_ptr r, mpz_srcptr a, unsigned long d) { put(r, with_u(lmpn_z_divexact, V(a), d)); }

/* Like GMP, 0 divides only 0. */
int mpz_divisible_p(mpz_srcptr a, mpz_srcptr d) {
  if (sgn(V(d)) == 0) return sgn(V(a)) == 0;
  O r = lmpn_z_tdiv_r(V(a), V(d)); int z = sgn(r) == 0; lean_dec(r); return z;
}
int mpz_divisible_ui_p(mpz_srcptr a, unsigned long d) {
  if (d == 0) return sgn(V(a)) == 0;
  return mpz_tdiv_ui(a, d) == 0;
}
int mpz_divisible_2exp_p(mpz_srcptr a, mp_bitcnt_t n) {
  O r = rem_2exp(V(a), n, lmpn_z_tdiv_q_2exp); int z = sgn(r) == 0; lean_dec(r); return z;
}
int mpz_congruent_p(mpz_srcptr a, mpz_srcptr c, mpz_srcptr d) {
  O t = lmpn_z_sub(V(a), V(c));
  mpz_t x = {{t}};
  int z = mpz_divisible_p(x, d);
  lean_dec(t);
  return z;
}
int mpz_congruent_ui_p(mpz_srcptr a, unsigned long c, unsigned long d) {
  O tc = u64(c), t = lmpn_z_sub(V(a), tc), td = u64(d);
  mpz_t x = {{t}}, y = {{td}};
  int z = mpz_divisible_p(x, y);
  lean_dec(tc); lean_dec(t); lean_dec(td);
  return z;
}

/* (a - c) is a multiple of 2^n. */
int mpz_congruent_2exp_p(mpz_srcptr a, mpz_srcptr c, mp_bitcnt_t n) {
  O t = lmpn_z_sub(V(a), V(c));
  mpz_t x = {{t}};
  int z = mpz_divisible_2exp_p(x, n);
  lean_dec(t);
  return z;
}

/* ## Exponentiation and roots */

void mpz_pow_ui(mpz_ptr r, mpz_srcptr a, unsigned long n) { put(r, lmpn_z_pow(V(a), n)); }
void mpz_ui_pow_ui(mpz_ptr r, unsigned long a, unsigned long n) {
  O t = u64(a); put(r, lmpn_z_pow(t, n)); lean_dec(t);
}

/* Where GMP traps (m = 0, or e < 0 and no inverse), r becomes 0. */
void mpz_powm(mpz_ptr r, mpz_srcptr b, mpz_srcptr e, mpz_srcptr m) {
  O o = lmpn_z_powm(V(b), V(e), V(m));
  if (lean_obj_tag(o) == 0) { put(r, u64(0)); return; }
  O v = lean_ctor_get(o, 0); lean_inc(v); lean_dec(o);
  put(r, v);
}
void mpz_powm_ui(mpz_ptr r, mpz_srcptr b, unsigned long e, mpz_srcptr m) {
  O t = u64(e); mpz_t x = {{t}};
  mpz_powm(r, b, x, m);
  lean_dec(t);
}

int mpz_invert(mpz_ptr r, mpz_srcptr a, mpz_srcptr m) {
  O o = lmpn_z_invert(V(a), V(m));
  if (lean_obj_tag(o) == 0) return 0;
  O v = lean_ctor_get(o, 0); lean_inc(v); lean_dec(o);
  put(r, v);
  return 1;
}

/* ## Primes */

int mpz_probab_prime_p(mpz_srcptr a, int reps) {
  return lmpn_z_probab_prime_p(V(a), reps < 0 ? 0 : (uint32_t)reps);
}
void mpz_nextprime(mpz_ptr r, mpz_srcptr a) { put(r, lmpn_z_nextprime(V(a))); }
/* 0 and r unchanged when there is no prime below a, else 2 or 1 as mpz_probab_prime_p(r, 25). */
int mpz_prevprime(mpz_ptr r, mpz_srcptr a) {
  O o = lmpn_z_prevprime(V(a));
  if (lean_obj_tag(o) == 0) return 0;
  O v = lean_ctor_get(o, 0); lean_inc(v); lean_dec(o);
  put(r, v);
  return mpz_probab_prime_p(r, 25);
}

/* For a < 0, GMP traps; here the root is that of |a|. */
void mpz_sqrt(mpz_ptr r, mpz_srcptr a) { put(r, lmpn_z_sqrt(V(a))); }
void mpz_sqrtrem(mpz_ptr s, mpz_ptr r, mpz_srcptr a) {
  O q = lmpn_z_sqrt(V(a)), q2 = lmpn_z_sqr(q), rr = lmpn_z_sub(V(a), q2);
  lean_dec(q2);
  put(s, q); put(r, rr);
}
/* For a < 0 and even n, GMP traps; here the root is minus that of |a|, and n = 0 gives a. */
int mpz_root(mpz_ptr s, mpz_srcptr a, unsigned long n) {
  O p = lmpn_z_root(V(a), n);
  O ss = lean_ctor_get(p, 0);
  int exact = lean_unbox(lean_ctor_get(p, 1)) != 0;
  lean_inc(ss); lean_dec(p);
  put(s, ss);
  return exact;
}
void mpz_rootrem(mpz_ptr s, mpz_ptr r, mpz_srcptr a, unsigned long n) {
  O p = lmpn_z_rootrem(V(a), n);
  O ss = lean_ctor_get(p, 0), rr = lean_ctor_get(p, 1);
  lean_inc(ss); lean_inc(rr); lean_dec(p);
  put(s, ss); put(r, rr);
}
int mpz_perfect_power_p(mpz_srcptr a) { return lmpn_z_perfect_power_p(V(a)); }
int mpz_perfect_square_p(mpz_srcptr a) {
  if (sgn(V(a)) < 0) return 0;
  O q = lmpn_z_sqrt(V(a)), q2 = lmpn_z_sqr(q);
  int e = cmp(q2, V(a)) == 0;
  lean_dec(q); lean_dec(q2);
  return e;
}

/* ## Combinatorics */

void mpz_fac_ui(mpz_ptr r, unsigned long n) { put(r, lmpn_z_fac(n)); }
void mpz_2fac_ui(mpz_ptr r, unsigned long n) { put(r, lmpn_z_mfac(n, 2)); }
void mpz_mfac_uiui(mpz_ptr r, unsigned long n, unsigned long m) { put(r, lmpn_z_mfac(n, m)); }
void mpz_primorial_ui(mpz_ptr r, unsigned long n) { put(r, lmpn_z_primorial(n)); }
void mpz_bin_ui(mpz_ptr r, mpz_srcptr n, unsigned long k) { put(r, lmpn_z_bin(V(n), k)); }
void mpz_bin_uiui(mpz_ptr r, unsigned long n, unsigned long k) { put(r, lmpn_z_bin_uu(n, k)); }

/* The two results of a pair p, the first into a, the second into b (if not NULL). */
static void pair(mpz_ptr a, mpz_ptr b, O p) {
  O x = lean_ctor_get(p, 0), y = lean_ctor_get(p, 1);
  lean_inc(x); lean_inc(y); lean_dec(p);
  if (b) put(b, y); else lean_dec(y);
  put(a, x);
}
void mpz_fib_ui(mpz_ptr r, unsigned long n) { pair(r, NULL, lmpn_z_fib2(n)); }
void mpz_fib2_ui(mpz_ptr r, mpz_ptr s, unsigned long n) { pair(r, s, lmpn_z_fib2(n)); }
void mpz_lucnum_ui(mpz_ptr r, unsigned long n) { pair(r, NULL, lmpn_z_luc2(n)); }
void mpz_lucnum2_ui(mpz_ptr r, mpz_ptr s, unsigned long n) { pair(r, s, lmpn_z_luc2(n)); }

/* ## Number theory */

/* For f = 0, where GMP traps, r = a and 0, as for f = 1 and f = -1. */
mp_bitcnt_t mpz_remove(mpz_ptr r, mpz_srcptr a, mpz_srcptr f) {
  O p = lmpn_z_remove(V(a), V(f));
  O y = lean_ctor_get(p, 0);
  uint64_t k = lean_unbox_uint64(lean_ctor_get(p, 1));
  lean_inc(y); lean_dec(p);
  put(r, y);
  return k;
}

unsigned long mpz_gcd_ui(mpz_ptr r, mpz_srcptr a, unsigned long n) {
  O g = with_u(lmpn_z_gcd, V(a), n);
  unsigned long w = lmpn_z_size(g) <= 1 ? lmpn_z_low(g) : 0;
  if (r) put(r, g); else lean_dec(g);
  return w;
}
/* s and t may be NULL, like GMP's. */
void mpz_gcdext(mpz_ptr g, mpz_ptr s, mpz_ptr t, mpz_srcptr a, mpz_srcptr b) {
  O r = lmpn_z_gcdext(V(a), V(b));
  O gg = lean_ctor_get(r, 0), st = lean_ctor_get(r, 1);
  O ss = lean_ctor_get(st, 0), tt = lean_ctor_get(st, 1);
  lean_inc(gg); lean_inc(ss); lean_inc(tt);
  lean_dec(r);
  if (s) put(s, ss); else lean_dec(ss);
  if (t) put(t, tt); else lean_dec(tt);
  put(g, gg);
}
void mpz_lcm_ui(mpz_ptr r, mpz_srcptr a, unsigned long n) { put(r, with_u(lmpn_z_lcm, V(a), n)); }

/* The Kronecker symbol; mpz_kronecker and mpz_legendre are this function, as in GMP. */
int mpz_jacobi(mpz_srcptr a, mpz_srcptr b) { return (int)(int32_t)lmpn_z_kronecker(V(a), V(b)); }
static int kronecker(O a, O b, O t) {
  int r = (int)(int32_t)lmpn_z_kronecker(a, b); lean_dec(t); return r;
}
int mpz_kronecker_si(mpz_srcptr a, long b) { O t = i64(b); return kronecker(V(a), t, t); }
int mpz_kronecker_ui(mpz_srcptr a, unsigned long b) { O t = u64(b); return kronecker(V(a), t, t); }
int mpz_si_kronecker(long a, mpz_srcptr b) { O t = i64(a); return kronecker(t, V(b), t); }
int mpz_ui_kronecker(unsigned long a, mpz_srcptr b) { O t = u64(a); return kronecker(t, V(b), t); }

/* ## Comparison */

int mpz_cmp(mpz_srcptr a, mpz_srcptr b) { return cmp(V(a), V(b)); }
int mpz_cmpabs(mpz_srcptr a, mpz_srcptr b) { return (int)(int32_t)lmpn_z_cmpabs(V(a), V(b)); }
int mpz_sgn(mpz_srcptr a) { return sgn(V(a)); }

int mpz_cmp_ui(mpz_srcptr a, unsigned long n) {
  if (sgn(V(a)) < 0) return -1;
  if (lmpn_z_size(V(a)) > 1) return 1;
  uint64_t w = lmpn_z_low(V(a));
  return w < n ? -1 : w > n;
}
int mpz_cmp_si(mpz_srcptr a, long n) {
  O t = i64(n); int c = cmp(V(a), t); lean_dec(t); return c;
}
int mpz_cmpabs_ui(mpz_srcptr a, unsigned long n) {
  if (lmpn_z_size(V(a)) > 1) return 1;
  uint64_t w = lmpn_z_low(V(a));
  return w < n ? -1 : w > n;
}

/* Against a double: an infinity is above or below every integer; for NaN, where GMP traps, 0. */
static int cmp_d(O a, double d) {
  if (isnan(d)) return 0;
  if (isinf(d)) return d > 0 ? -1 : 1;
  double t = trunc(d);
  mpz_t z; mpz_init(z); mpz_set_d(z, t);
  int c = cmp(a, V(z));
  mpz_clear(z);
  if (c) return c;
  return d > t ? -1 : d < t ? 1 : 0;   /* a = trunc(d): the fraction decides */
}
int mpz_cmp_d(mpz_srcptr a, double d) { return cmp_d(V(a), d); }
int mpz_cmpabs_d(mpz_srcptr a, double d) {
  O t = lmpn_z_abs(V(a)); int c = cmp_d(t, fabs(d)); lean_dec(t); return c;
}

/* ## Bits */

void mpz_com(mpz_ptr r, mpz_srcptr a) { put(r, lmpn_z_com(V(a))); }
int mpz_tstbit(mpz_srcptr a, mp_bitcnt_t n) { return lmpn_z_tstbit(V(a), n); }

/* The number of one bits of a >= 0. */
static mp_bitcnt_t popcount(O a) {
  if (sgn(a) == 0) return 0;
  const uint64_t *p; size_t n;
  O l = limbs(a, &p, &n);
  mp_bitcnt_t c = 0;
  for (size_t i = 0; i < n; i++) c += (mp_bitcnt_t)__builtin_popcountll(p[i]);
  lean_dec(l);
  return c;
}
/* Like GMP, the largest mp_bitcnt_t for a < 0. */
mp_bitcnt_t mpz_popcount(mpz_srcptr a) {
  return sgn(V(a)) < 0 ? ~(mp_bitcnt_t)0 : popcount(V(a));
}
/* The one bits of a ^ b, which is >= 0 when a and b have the same sign; like GMP, the largest
   mp_bitcnt_t when they do not. */
mp_bitcnt_t mpz_hamdist(mpz_srcptr a, mpz_srcptr b) {
  if ((sgn(V(a)) < 0) != (sgn(V(b)) < 0)) return ~(mp_bitcnt_t)0;
  O x = lmpn_z_xor(V(a), V(b));
  mp_bitcnt_t c = popcount(x);
  lean_dec(x);
  return c;
}
mp_bitcnt_t mpz_scan0(mpz_srcptr a, mp_bitcnt_t n) { return lmpn_z_scan0(V(a), n); }
mp_bitcnt_t mpz_scan1(mpz_srcptr a, mp_bitcnt_t n) { return lmpn_z_scan1(V(a), n); }

static O bit(mp_bitcnt_t n) { O one = u64(1), b = lmpn_z_mul_2exp(one, n); lean_dec(one); return b; }
void mpz_setbit(mpz_ptr r, mp_bitcnt_t n) {
  if (lmpn_z_tstbit(V(r), n)) return;
  O b = bit(n); put(r, lmpn_z_ior(V(r), b)); lean_dec(b);
}
void mpz_clrbit(mpz_ptr r, mp_bitcnt_t n) {
  if (!lmpn_z_tstbit(V(r), n)) return;
  O b = bit(n); put(r, lmpn_z_xor(V(r), b)); lean_dec(b);
}
void mpz_combit(mpz_ptr r, mp_bitcnt_t n) {
  O b = bit(n); put(r, lmpn_z_xor(V(r), b)); lean_dec(b);
}

/* ## Import and export, without nails */

static int host_endian(void) { const uint16_t x = 1; return *(const uint8_t *)&x ? -1 : 1; }

/* Byte j (from the least significant) of word i (from the least significant). */
static size_t byte_index(size_t i, size_t j, size_t count, int order, size_t size, int endian) {
  size_t w = order < 0 ? i : count - 1 - i;
  size_t b = endian < 0 ? j : size - 1 - j;
  return w * size + b;
}

void mpz_import(mpz_ptr r, size_t count, int order, size_t size, int endian, size_t nails, const void *op) {
  if (nails) abort();
  if (endian == 0) endian = host_endian();
  const uint8_t *src = op;
  size_t bytes = count * size, nl = bytes / 8 + 1;
  uint64_t *p;
  O l = new_limbs(nl, &p);
  memset(p, 0, nl * sizeof(uint64_t));
  for (size_t i = 0; i < count; i++)
    for (size_t j = 0; j < size; j++) {
      size_t k = i * size + j;   /* byte k of the number, from the least significant */
      p[k / 8] |= (uint64_t)src[byte_index(i, j, count, order, size, endian)] << (8 * (k % 8));
    }
  put(r, of_limbs(l, 0));
}

void *mpz_export(void *rop, size_t *countp, int order, size_t size, int endian, size_t nails, mpz_srcptr a) {
  if (nails) abort();
  if (endian == 0) endian = host_endian();
  uint64_t bits = lmpn_z_bits(V(a));
  size_t count = (size_t)((bits + 8 * size - 1) / (8 * size));
  if (countp) *countp = count;
  if (count == 0) return rop;
  if (!rop) rop = malloc(count * size);
  uint8_t *dst = rop;
  const uint64_t *p; size_t n;
  O l = limbs(V(a), &p, &n);
  for (size_t i = 0; i < count; i++)
    for (size_t j = 0; j < size; j++) {
      size_t k = i * size + j;
      dst[byte_index(i, j, count, order, size, endian)] = k / 8 < n ? (uint8_t)(p[k / 8] >> (8 * (k % 8))) : 0;
    }
  lean_dec(l);
  return rop;
}

/* ## Rational numbers */

/* Drop the MPN.Rat that q keeps. */
static inline void q_drop(mpq_ptr q) {
  if (q->_lmpn_q) { lean_dec((O)q->_lmpn_q); lean_dec((O)q->_lmpn_qden); }
  q->_lmpn_q = q->_lmpn_qnum = q->_lmpn_qden = NULL;
}

/* Whether q's MPN.Rat is that of its numerator and denominator. */
static inline int q_valid(mpq_srcptr q) {
  return q->_lmpn_q && q->_mp_num._lmpn_obj == q->_lmpn_qnum && q->_mp_den._lmpn_obj == q->_lmpn_qden;
}

/* The MPN.Rat of q: borrowed when *owned is 0, otherwise made now and owned by the caller. */
static inline O q_get(mpq_srcptr q, int *owned) {
  if (q_valid(q)) { *owned = 0; return (O)q->_lmpn_q; }
  *owned = 1;
  return lmpn_q_of(V(&q->_mp_num), V(&q->_mp_den));
}

/* Store the owned MPN.Rat x in r, with its numerator and denominator. */
static void q_put(mpq_ptr r, O x) {
  O n = lmpn_q_num(x), d = lmpn_q_den(x);
  q_drop(r);
  put(&r->_mp_num, n);
  put(&r->_mp_den, d);
  lean_inc(d);
  r->_lmpn_q = x; r->_lmpn_qnum = n; r->_lmpn_qden = d;
}

void mpq_init(mpq_ptr q) {
  q->_mp_num._lmpn_obj = u64(0);
  q->_mp_den._lmpn_obj = u64(1);
  q->_lmpn_q = q->_lmpn_qnum = q->_lmpn_qden = NULL;
}

void mpq_clear(mpq_ptr q) { q_drop(q); mpz_clear(&q->_mp_num); mpz_clear(&q->_mp_den); }

void mpq_inits(mpq_ptr q, ...) {
  va_list ap; va_start(ap, q);
  for (; q; q = va_arg(ap, mpq_ptr)) mpq_init(q);
  va_end(ap);
}

void mpq_clears(mpq_ptr q, ...) {
  va_list ap; va_start(ap, q);
  for (; q; q = va_arg(ap, mpq_ptr)) mpq_clear(q);
  va_end(ap);
}

void mpq_set(mpq_ptr r, mpq_srcptr a) {
  if (r == a) return;
  if (q_valid(a)) { lean_inc((O)a->_lmpn_q); q_put(r, (O)a->_lmpn_q); return; }
  q_drop(r);
  mpz_set(&r->_mp_num, &a->_mp_num);
  mpz_set(&r->_mp_den, &a->_mp_den);
}

void mpq_set_z(mpq_ptr r, mpz_srcptr a) {
  q_drop(r); mpz_set(&r->_mp_num, a); mpz_set_ui(&r->_mp_den, 1);
}

void mpq_set_ui(mpq_ptr r, unsigned long n, unsigned long d) {
  q_drop(r); mpz_set_ui(&r->_mp_num, n); mpz_set_ui(&r->_mp_den, d);
}

void mpq_set_si(mpq_ptr r, long n, unsigned long d) {
  q_drop(r); mpz_set_si(&r->_mp_num, n); mpz_set_ui(&r->_mp_den, d);
}

void mpq_swap(mpq_ptr a, mpq_ptr b) { __mpq_struct t = *a; *a = *b; *b = t; }

void mpq_canonicalize(mpq_ptr q) {
  int owned; O x = q_get(q, &owned);
  if (owned) q_put(q, x);
}

void mpq_get_num(mpz_ptr r, mpq_srcptr q) { mpz_set(r, &q->_mp_num); }
void mpq_get_den(mpz_ptr r, mpq_srcptr q) { mpz_set(r, &q->_mp_den); }
void mpq_set_num(mpq_ptr q, mpz_srcptr a) { mpz_set(&q->_mp_num, a); }
void mpq_set_den(mpq_ptr q, mpz_srcptr a) { mpz_set(&q->_mp_den, a); }

/* Truncated toward zero, like GMP. */
void mpz_set_q(mpz_ptr r, mpq_srcptr q) { mpz_tdiv_q(r, &q->_mp_num, &q->_mp_den); }

static void q_un(O (*f)(O), mpq_ptr r, mpq_srcptr a) {
  int oa; O x = q_get(a, &oa);
  O z = f(x);
  if (oa) lean_dec(x);
  q_put(r, z);
}

static void q_bin(O (*f)(O, O), mpq_ptr r, mpq_srcptr a, mpq_srcptr b) {
  int oa, ob; O x = q_get(a, &oa), y = q_get(b, &ob);
  O z = f(x, y);
  if (oa) lean_dec(x);
  if (ob) lean_dec(y);
  q_put(r, z);
}

void mpq_add(mpq_ptr r, mpq_srcptr a, mpq_srcptr b) { q_bin(lmpn_q_add, r, a, b); }
void mpq_sub(mpq_ptr r, mpq_srcptr a, mpq_srcptr b) { q_bin(lmpn_q_sub, r, a, b); }
void mpq_mul(mpq_ptr r, mpq_srcptr a, mpq_srcptr b) { q_bin(lmpn_q_mul, r, a, b); }
void mpq_div(mpq_ptr r, mpq_srcptr a, mpq_srcptr b) { q_bin(lmpn_q_div, r, a, b); }
void mpq_neg(mpq_ptr r, mpq_srcptr a) { q_un(lmpn_q_neg, r, a); }
void mpq_abs(mpq_ptr r, mpq_srcptr a) { q_un(lmpn_q_abs, r, a); }
void mpq_inv(mpq_ptr r, mpq_srcptr a) { q_un(lmpn_q_inv, r, a); }

void mpq_mul_2exp(mpq_ptr r, mpq_srcptr a, mp_bitcnt_t n) {
  int oa; O x = q_get(a, &oa);
  O z = lmpn_q_mul_2exp(x, n);
  if (oa) lean_dec(x);
  q_put(r, z);
}

void mpq_div_2exp(mpq_ptr r, mpq_srcptr a, mp_bitcnt_t n) {
  int oa; O x = q_get(a, &oa);
  O z = lmpn_q_div_2exp(x, n);
  if (oa) lean_dec(x);
  q_put(r, z);
}

static int q_cmp_obj(mpq_srcptr a, O y) {
  int oa; O x = q_get(a, &oa);
  int c = (int)(int32_t)lmpn_q_cmp(x, y);
  if (oa) lean_dec(x);
  return c;
}

int mpq_cmp(mpq_srcptr a, mpq_srcptr b) {
  int ob; O y = q_get(b, &ob);
  int c = q_cmp_obj(a, y);
  if (ob) lean_dec(y);
  return c;
}

static int q_cmp_nd(mpq_srcptr a, O n, O d) {
  O y = lmpn_q_of(n, d);
  int c = q_cmp_obj(a, y);
  lean_dec(y); lean_dec(n); lean_dec(d);
  return c;
}

int mpq_cmp_z(mpq_srcptr a, mpz_srcptr b) { lean_inc(V(b)); return q_cmp_nd(a, V(b), u64(1)); }
int mpq_cmp_ui(mpq_srcptr a, unsigned long n, unsigned long d) { return q_cmp_nd(a, u64(n), u64(d)); }
int mpq_cmp_si(mpq_srcptr a, long n, unsigned long d) { return q_cmp_nd(a, i64(n), u64(d)); }

int mpq_equal(mpq_srcptr a, mpq_srcptr b) {
  int oa, ob; O x = q_get(a, &oa), y = q_get(b, &ob);
  int e = lmpn_q_equal(x, y);
  if (oa) lean_dec(x);
  if (ob) lean_dec(y);
  return e;
}

/* Exact, like GMP; NaN and infinities give 0, where GMP traps. */
void mpq_set_d(mpq_ptr r, double d) {
  q_drop(r);
  mpz_set_ui(&r->_mp_den, 1);
  if (!isfinite(d) || d == 0.0) { mpz_set_ui(&r->_mp_num, 0); return; }
  int e;
  double m = frexp(fabs(d), &e);   /* |d| = m 2^e, 1/2 <= m < 1 */
  uint64_t w = (uint64_t)ldexp(m, 53);
  e -= 53;
  int tz = __builtin_ctzll(w);
  w >>= tz; e += tz;
  mpz_set_ui(&r->_mp_num, w);
  if (e > 0) mpz_mul_2exp(&r->_mp_num, &r->_mp_num, (mp_bitcnt_t)e);
  else if (e < 0) mpz_mul_2exp(&r->_mp_den, &r->_mp_den, (mp_bitcnt_t)-e);
  if (d < 0) mpz_neg(&r->_mp_num, &r->_mp_num);
}

/* Truncated toward zero, like GMP: the quotient to 54 bits or more, then mpz_get_d. */
double mpq_get_d(mpq_srcptr q) {
  if (mpz_sgn(&q->_mp_num) == 0 || mpz_sgn(&q->_mp_den) == 0) return 0.0;
  mpz_t n, d;
  mpz_init(n); mpz_init(d);
  mpz_abs(n, &q->_mp_num);
  mpz_abs(d, &q->_mp_den);
  long k = 54 - ((long)mpz_sizeinbase(n, 2) - (long)mpz_sizeinbase(d, 2));
  if (k > 0) mpz_mul_2exp(n, n, (mp_bitcnt_t)k);
  else if (k < 0) mpz_mul_2exp(d, d, (mp_bitcnt_t)-k);
  mpz_tdiv_q(n, n, d);
  double r = ldexp(mpz_get_d(n), (int)-k);
  if ((mpz_sgn(&q->_mp_num) < 0) != (mpz_sgn(&q->_mp_den) < 0)) r = -r;
  mpz_clear(n); mpz_clear(d);
  return r;
}

/* num/den as they are, or num alone when den is 1, like GMP. */
char *mpq_get_str(char *buf, int base, mpq_srcptr q) {
  char *n = mpz_get_str(NULL, base, &q->_mp_num);
  if (!n) return NULL;
  char *d = mpz_cmp_ui(&q->_mp_den, 1) == 0 ? NULL : mpz_get_str(NULL, base, &q->_mp_den);
  size_t ln = strlen(n), ld = d ? strlen(d) : 0;
  if (!buf) buf = malloc(ln + (d ? ld + 1 : 0) + 1);
  memcpy(buf, n, ln);
  if (d) { buf[ln] = '/'; memcpy(buf + ln + 1, d, ld); ln += ld + 1; }
  buf[ln] = 0;
  free(n); free(d);
  return buf;
}

size_t mpq_out_str(FILE *f, int base, mpq_srcptr q) {
  if (!f) f = stdout;
  char *s = mpq_get_str(NULL, base, q);
  if (!s) return 0;
  size_t n = strlen(s);
  size_t w = fwrite(s, 1, n, f);
  free(s);
  return w == n ? n : 0;
}

/* Like GMP: num, or num/den, each read by mpz_set_str; not reduced. */
int mpq_set_str(mpq_ptr r, const char *s, int base) {
  q_drop(r);
  const char *slash = strchr(s, '/');
  if (!slash) { mpz_set_ui(&r->_mp_den, 1); return mpz_set_str(&r->_mp_num, s, base); }
  size_t ln = (size_t)(slash - s);
  char *n = malloc(ln + 1);
  memcpy(n, s, ln); n[ln] = 0;
  int rc = mpz_set_str(&r->_mp_num, n, base);
  free(n);
  if (rc) return -1;
  return mpz_set_str(&r->_mp_den, slash + 1, base);
}

/*
 * Like GMP: a numerator as by mpz_inp_str, then, right after it, '/' and a denominator with no
 * whitespace before it; base 0 reads the prefix of each. Not reduced.
 */
size_t mpq_inp_str(mpq_ptr r, FILE *f, int base) {
  if (!f) f = stdin;
  q_drop(r);
  mpz_set_ui(&r->_mp_den, 1);
  size_t n = mpz_inp_str(&r->_mp_num, f, base);
  if (!n) return 0;
  int c = getc(f);
  if (c != '/') { if (c != EOF) ungetc(c, f); return n; }
  size_t d = inp_digits(&r->_mp_den, f, getc(f), base);
  return d ? n + 1 + d : 0;
}

/* ## Random numbers */

#define G(s) ((O)(s)->_lmpn_obj)

static void rand_put(gmp_randstate_ptr s, O g) { s->_lmpn_obj = g; }

void gmp_randinit_default(gmp_randstate_ptr s) { rand_put(s, lmpn_r_mt(lean_box(0))); }
void gmp_randinit_mt(gmp_randstate_ptr s) { rand_put(s, lmpn_r_mt(lean_box(0))); }

void gmp_randinit_lc_2exp(gmp_randstate_ptr s, mpz_srcptr a, unsigned long c, mp_bitcnt_t m) {
  rand_put(s, lmpn_r_lc(V(a), c, m));
}

int gmp_randinit_lc_2exp_size(gmp_randstate_ptr s, mp_bitcnt_t size) {
  O o = lmpn_r_lc_size(size);
  if (lean_is_scalar(o)) return 0;
  O g = lean_ctor_get(o, 0); lean_inc(g); lean_dec(o);
  rand_put(s, g);
  return 1;
}

/* GMP's obsolete form: GMP_RAND_ALG_LC (= GMP_RAND_ALG_DEFAULT) with the size in bits. */
void gmp_randinit(gmp_randstate_ptr s, gmp_randalg_t alg, ...) {
  va_list ap;
  va_start(ap, alg);
  unsigned long size = va_arg(ap, unsigned long);
  va_end(ap);
  (void)alg;
  if (!gmp_randinit_lc_2exp_size(s, size)) gmp_randinit_default(s);
}

void gmp_randinit_set(gmp_randstate_ptr s, gmp_randstate_srcptr t) {
  lean_inc(G(t)); rand_put(s, G(t));
}

void gmp_randclear(gmp_randstate_ptr s) { lean_dec(G(s)); s->_lmpn_obj = NULL; }

void gmp_randseed(gmp_randstate_ptr s, mpz_srcptr seed) { rand_put(s, lmpn_r_seed(G(s), V(seed))); }

void gmp_randseed_ui(gmp_randstate_ptr s, unsigned long seed) {
  O t = u64(seed); rand_put(s, lmpn_r_seed(G(s), t)); lean_dec(t);
}

/* The integer of the pair p = (x, g), with g stored back in s. */
static O rand_take(gmp_randstate_ptr s, O p) {
  O x = lean_ctor_get(p, 0), g = lean_ctor_get(p, 1);
  lean_inc(x); lean_inc(g); lean_dec(p);
  rand_put(s, g);
  return x;
}

void mpz_urandomb(mpz_ptr r, gmp_randstate_ptr s, mp_bitcnt_t n) {
  put(r, rand_take(s, lmpn_r_urandomb(G(s), n)));
}

void mpz_urandomm(mpz_ptr r, gmp_randstate_ptr s, mpz_srcptr m) {
  put(r, rand_take(s, lmpn_r_urandomm(G(s), V(m))));
}

void mpz_rrandomb(mpz_ptr r, gmp_randstate_ptr s, mp_bitcnt_t n) {
  put(r, rand_take(s, lmpn_r_rrandomb(G(s), n)));
}

unsigned long gmp_urandomb_ui(gmp_randstate_ptr s, unsigned long n) {
  O x = rand_take(s, lmpn_r_urandomb(G(s), n > 64 ? 64 : n));
  unsigned long w = lmpn_z_low(x); lean_dec(x); return w;
}

unsigned long gmp_urandomm_ui(gmp_randstate_ptr s, unsigned long n) {
  O m = u64(n), x = rand_take(s, lmpn_r_urandomm(G(s), m));
  unsigned long w = lmpn_z_low(x); lean_dec(x); lean_dec(m); return w;
}

/* The obsolete mpz_random and mpz_random2 draw from one state of the library, as in GMP. */
static gmp_randstate_t lmpn_rands;
static int lmpn_rands_ready = 0;

static gmp_randstate_ptr rands(void) {
  if (!lmpn_rands_ready) { gmp_randinit_default(lmpn_rands); lmpn_rands_ready = 1; }
  return lmpn_rands;
}

static void random_limbs(mpz_ptr r, mp_size_t size, int runs) {
  unsigned long n = (unsigned long)(size < 0 ? -size : size) * 64;
  if (runs) mpz_rrandomb(r, rands(), n); else mpz_urandomb(r, rands(), n);
  if (size < 0) mpz_neg(r, r);
}

void mpz_random(mpz_ptr r, mp_size_t size) { random_limbs(r, size, 0); }
void mpz_random2(mpz_ptr r, mp_size_t size) { random_limbs(r, size, 1); }
