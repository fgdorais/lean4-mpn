/*
 * Copyright © 2026 François G. Dorais. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * GMP's formatted output (gmp_printf and its family) over lmpn.h, written from GMP's documented
 * behaviour and checked against GMP 6.3 by CApi/c/test.c.
 *
 * A directive is C's, %[flags][width][.precision][length]conversion, with the extra types
 *   Z  mpz_t          Q  mpq_t          M  mp_limb_t     N  mp_limb_t *, mp_size_t
 * for the integer conversions d, i, u, o, x, X and n (any length modifier before them is
 * ignored). The other directives go to the C library's snprintf, one at a time. Not supported:
 * F (mpf_t, which lmpn lacks) and positional arguments (%2$d); they make the call return -1.
 *
 * GMP's types follow GMP's rules, which differ from C's in places:
 *  - the last of the flags '+' and ' ' wins;
 *  - '0' pads with zeros also with '-', on the right, and is not cancelled by a precision;
 *  - '#' prefixes 0, 0x or 0X unless the digits start with 0 (so 0 gets none, except with
 *    precision 0, which prints no digit for 0: "%#.0Zx" is "0x");
 *  - a '.' with no number means no precision;
 *  - for an mpq_t that is not an integer, the precision counts the digits of the numerator, the
 *    slash and the denominator, and '#' prefixes both.
 */
#include <stdarg.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <wchar.h>
#include "lmpn.h"

/* ## A growing output buffer */

typedef struct { char *p; size_t n, cap; int err; } buf_t;

static void reserve(buf_t *b, size_t more) {
  if (b->err || b->n + more + 1 <= b->cap) return;
  size_t cap = b->cap ? b->cap : 64;
  while (cap < b->n + more + 1) cap *= 2;
  char *p = realloc(b->p, cap);
  if (!p) { b->err = 1; return; }
  b->p = p; b->cap = cap;
}
static void put_mem(buf_t *b, const char *s, size_t n) {
  reserve(b, n);
  if (b->err) return;
  memcpy(b->p + b->n, s, n); b->n += n; b->p[b->n] = 0;
}
static void put_rep(buf_t *b, char c, size_t n) {
  reserve(b, n);
  if (b->err) return;
  memset(b->p + b->n, c, n); b->n += n; b->p[b->n] = 0;
}
static void put_str(buf_t *b, const char *s) { put_mem(b, s, strlen(s)); }

/* ## A directive */

typedef struct {
  int left, zero, alt, sign;   /* flags '-', '0', '#'; sign is '+', ' ' or 0 */
  int width, prec;             /* -1 when absent */
  char conv;                   /* d i u o x X */
} spec_t;

static int conv_base(char c) { return c == 'o' ? 8 : c == 'x' || c == 'X' ? 16 : 10; }

/*
 * Lays out a number from its sign and the digits of its absolute value: num, and for a fraction
 * den (or NULL). The digits are those of mpz_get_str, "0" for zero.
 */
static void put_number(buf_t *b, const spec_t *s, int neg, const char *num, const char *den) {
  int base = conv_base(s->conv);
  const char *pre = !s->alt || base == 10 ? "" : base == 8 ? "0" : s->conv == 'x' ? "0x" : "0X";
  if (s->prec == 0 && !den && num[0] == '0' && !num[1]) num = "";   /* no digit for 0 */
  size_t ln = strlen(num), ld = den ? strlen(den) : 0;
  size_t digits = ln + (den ? 1 + ld : 0);
  size_t pad = s->prec > 0 && (size_t)s->prec > digits ? (size_t)s->prec - digits : 0;
  const char *npre = num[0] == '0' ? "" : pre;
  const char *dpre = den ? pre : "";
  char sg = neg ? '-' : (char)s->sign;
  size_t len = (sg ? 1 : 0) + strlen(npre) + pad + digits + strlen(dpre);
  size_t fill = s->width > 0 && (size_t)s->width > len ? (size_t)s->width - len : 0;
  if (!s->left && !s->zero) put_rep(b, ' ', fill);
  if (sg) put_mem(b, &sg, 1);
  put_str(b, npre);
  if (!s->left && s->zero) put_rep(b, '0', fill);
  put_rep(b, '0', pad);
  put_str(b, num);
  if (den) { put_mem(b, "/", 1); put_str(b, dpre); put_str(b, den); }
  if (s->left) put_rep(b, s->zero ? '0' : ' ', fill);
}

static char *digits_z(mpz_srcptr a, char conv) {
  char *t = mpz_get_str(NULL, conv == 'X' ? -16 : conv_base(conv), a);
  if (t && t[0] == '-') memmove(t, t + 1, strlen(t));
  return t;
}

static void put_z(buf_t *b, const spec_t *s, mpz_srcptr a) {
  char *t = digits_z(a, s->conv);
  if (!t) { b->err = 1; return; }
  put_number(b, s, mpz_sgn(a) < 0, t, NULL);
  free(t);
}

static void put_q(buf_t *b, const spec_t *s, mpq_srcptr q) {
  if (mpz_cmp_ui(mpq_denref(q), 1) == 0) { put_z(b, s, mpq_numref(q)); return; }
  char *n = digits_z(mpq_numref(q), s->conv), *d = digits_z(mpq_denref(q), s->conv);
  if (n && d) put_number(b, s, mpz_sgn(mpq_numref(q)) < 0, n, d);
  else b->err = 1;
  free(n); free(d);
}

/* One C directive, its argument of type T next in ap, with explicit width and precision (-1 when absent). */
#define PUT_C(b, f, width, prec, T) do { \
    T x = va_arg(ap, T); \
    int k_ = (width) >= 0 && (prec) >= 0 ? snprintf(NULL, 0, f, width, prec, x) \
           : (width) >= 0 ? snprintf(NULL, 0, f, width, x) \
           : (prec) >= 0 ? snprintf(NULL, 0, f, prec, x) : snprintf(NULL, 0, f, x); \
    if (k_ < 0) { (b)->err = 1; break; } \
    reserve(b, (size_t)k_); \
    if ((b)->err) break; \
    char *at_ = (b)->p + (b)->n; \
    if ((width) >= 0 && (prec) >= 0) snprintf(at_, (size_t)k_ + 1, f, width, prec, x); \
    else if ((width) >= 0) snprintf(at_, (size_t)k_ + 1, f, width, x); \
    else if ((prec) >= 0) snprintf(at_, (size_t)k_ + 1, f, prec, x); \
    else snprintf(at_, (size_t)k_ + 1, f, x); \
    (b)->n += (size_t)k_; \
  } while (0)

/* ## The formatter */

/* Formats into a malloc'd buffer; returns its length, or -1 (and NULL) on error. */
static int format(char **out, const char *fmt, va_list ap0) {
  buf_t b = {0};
  va_list ap;
  va_copy(ap, ap0);
  put_mem(&b, "", 0);
  const char *p = fmt;
  while (*p && !b.err) {
    if (*p != '%') {
      const char *q = strchr(p, '%');
      size_t n = q ? (size_t)(q - p) : strlen(p);
      put_mem(&b, p, n); p += n;
      continue;
    }
    p++;
    spec_t s = { .width = -1, .prec = -1 };
    char cflags[8]; int nf = 0;   /* the flags, for the C library */
    for (;; p++) {
      if (*p == '-') s.left = 1;
      else if (*p == '0') s.zero = 1;
      else if (*p == '#') s.alt = 1;
      else if (*p == '+' || *p == ' ') s.sign = *p;
      else if (*p == '\'') {}
      else break;
      if (nf < 7 && !memchr(cflags, *p, (size_t)nf)) cflags[nf++] = *p;
    }
    if (*p == '*') {
      p++;
      s.width = va_arg(ap, int);
      if (s.width < 0) { s.left = 1; s.width = -s.width; if (nf < 7) cflags[nf++] = '-'; }
    } else if (*p >= '1' && *p <= '9') {
      s.width = 0;
      while (*p >= '0' && *p <= '9') s.width = s.width * 10 + (*p++ - '0');
      if (*p == '$') { b.err = 1; break; }   /* positional arguments */
    }
    if (*p == '.') {
      p++;
      if (*p == '*') { p++; s.prec = va_arg(ap, int); if (s.prec < 0) s.prec = -1; }
      else if (*p >= '0' && *p <= '9') {
        s.prec = 0;
        while (*p >= '0' && *p <= '9') s.prec = s.prec * 10 + (*p++ - '0');
      }
    }
    /* Length modifiers, then GMP's type, if any. */
    char len[3] = {0}; int nl = 0;
    char type = 0;
    for (;; p++) {
      if (*p == 'h' || *p == 'l') { if (nl < 2) len[nl++] = *p; }
      else if (*p == 'L' || *p == 'q' || *p == 'j' || *p == 'z' || *p == 't') { len[0] = *p; len[1] = 0; nl = 1; }
      else if (*p == 'Z' || *p == 'Q' || *p == 'M' || *p == 'N') type = *p;
      else if (*p == 'F') { b.err = 1; break; }
      else break;
    }
    if (b.err) break;
    if (len[0] == 'q') { len[0] = len[1] = 'l'; nl = 2; }   /* BSD's 'q' is 'll' */
    char c = *p;
    if (!c) { b.err = 1; break; }
    p++;
    if (type) {
      if (!strchr("diuoxXn", c)) { b.err = 1; break; }
      s.conv = c;
      if (type == 'Z') {
        mpz_ptr z = va_arg(ap, mpz_ptr);
        if (c == 'n') mpz_set_ui(z, b.n); else put_z(&b, &s, z);
      } else if (type == 'Q') {
        mpq_ptr q = va_arg(ap, mpq_ptr);
        if (c == 'n') mpq_set_ui(q, b.n, 1); else put_q(&b, &s, q);
      } else if (type == 'M') {
        if (c == 'n') { *va_arg(ap, mp_limb_t *) = b.n; continue; }
        mpz_t z; mpz_init_set_ui(z, va_arg(ap, mp_limb_t));
        put_z(&b, &s, z); mpz_clear(z);
      } else {   /* N: limbs, then their signed count */
        if (c == 'n') { b.err = 1; break; }
        const mp_limb_t *l = va_arg(ap, const mp_limb_t *);
        mp_size_t n = va_arg(ap, mp_size_t);
        mpz_t z; mpz_init(z);
        size_t an = n < 0 ? (size_t)-n : (size_t)n;
        if (an) mpz_import(z, an, -1, sizeof(mp_limb_t), 0, 0, l);
        if (n < 0) mpz_neg(z, z);
        put_z(&b, &s, z); mpz_clear(z);
      }
      continue;
    }
    if (c == '%') { put_mem(&b, "%", 1); continue; }
    if (c == 'n') {
      void *ptr = va_arg(ap, void *);
      long long n = (long long)b.n;
      if (!nl) *(int *)ptr = (int)n;
      else if (len[0] == 'h') { if (len[1] == 'h') *(signed char *)ptr = (signed char)n; else *(short *)ptr = (short)n; }
      else if (len[0] == 'l') { if (len[1] == 'l') *(long long *)ptr = n; else *(long *)ptr = (long)n; }
      else if (len[0] == 'j') *(intmax_t *)ptr = (intmax_t)n;
      else if (len[0] == 'z') *(size_t *)ptr = (size_t)n;
      else if (len[0] == 't') *(ptrdiff_t *)ptr = (ptrdiff_t)n;
      else { b.err = 1; break; }
      continue;
    }
    /* A C directive: rebuilt with '*' for the width and the precision. */
    char f[24]; int k = 0;
    f[k++] = '%';
    memcpy(f + k, cflags, (size_t)nf); k += nf;
    if (s.width >= 0) f[k++] = '*';
    if (s.prec >= 0) { f[k++] = '.'; f[k++] = '*'; }
    memcpy(f + k, len, (size_t)nl); k += nl;
    f[k++] = c; f[k] = 0;
    int w = s.width, pr = s.prec;
    int ll = nl == 2 && len[0] == 'l', l1 = nl == 1 && len[0] == 'l';
    switch (c) {
      case 'd': case 'i':
        if (ll) PUT_C(&b, f, w, pr, long long);
        else if (l1) PUT_C(&b, f, w, pr, long);
        else if (len[0] == 'j') PUT_C(&b, f, w, pr, intmax_t);
        else if (len[0] == 'z') PUT_C(&b, f, w, pr, size_t);
        else if (len[0] == 't') PUT_C(&b, f, w, pr, ptrdiff_t);
        else if (len[0] == 'L') { b.err = 1; }
        else PUT_C(&b, f, w, pr, int);
        break;
      case 'o': case 'u': case 'x': case 'X':
        if (ll) PUT_C(&b, f, w, pr, unsigned long long);
        else if (l1) PUT_C(&b, f, w, pr, unsigned long);
        else if (len[0] == 'j') PUT_C(&b, f, w, pr, uintmax_t);
        else if (len[0] == 'z') PUT_C(&b, f, w, pr, size_t);
        else if (len[0] == 't') PUT_C(&b, f, w, pr, ptrdiff_t);
        else if (len[0] == 'L') { b.err = 1; }
        else PUT_C(&b, f, w, pr, unsigned int);
        break;
      case 'e': case 'E': case 'f': case 'F': case 'g': case 'G': case 'a': case 'A':
        if (len[0] == 'L') PUT_C(&b, f, w, pr, long double);
        else PUT_C(&b, f, w, pr, double);
        break;
      case 'c':
        if (l1) PUT_C(&b, f, w, pr, wint_t);
        else PUT_C(&b, f, w, pr, int);
        break;
      case 's':
        if (l1) PUT_C(&b, f, w, pr, const wchar_t *);
        else PUT_C(&b, f, w, pr, const char *);
        break;
      case 'p':
        PUT_C(&b, f, w, pr, void *);
        break;
      default:
        b.err = 1;
    }
  }
  va_end(ap);
  if (b.err || b.n > INT32_MAX) { free(b.p); *out = NULL; return -1; }
  *out = b.p;
  return (int)b.n;
}

/* ## The family */

int gmp_vasprintf(char **pp, const char *fmt, va_list ap) {
  char *s;
  int n = format(&s, fmt, ap);
  if (n >= 0) *pp = s;
  return n;
}

int gmp_vsnprintf(char *buf, size_t size, const char *fmt, va_list ap) {
  char *s;
  int n = format(&s, fmt, ap);
  if (n < 0) return n;
  if (size) {
    size_t k = (size_t)n < size - 1 ? (size_t)n : size - 1;
    memcpy(buf, s, k); buf[k] = 0;
  }
  free(s);
  return n;
}

int gmp_vsprintf(char *buf, const char *fmt, va_list ap) {
  return gmp_vsnprintf(buf, SIZE_MAX, fmt, ap);
}

int gmp_vfprintf(FILE *f, const char *fmt, va_list ap) {
  char *s;
  int n = format(&s, fmt, ap);
  if (n < 0) return n;
  size_t w = fwrite(s, 1, (size_t)n, f);
  free(s);
  return w == (size_t)n ? n : -1;
}

int gmp_vprintf(const char *fmt, va_list ap) { return gmp_vfprintf(stdout, fmt, ap); }

#define VARIADIC(call) { va_list ap; va_start(ap, fmt); int n = call; va_end(ap); return n; }
int gmp_printf(const char *fmt, ...) VARIADIC(gmp_vprintf(fmt, ap))
int gmp_fprintf(FILE *f, const char *fmt, ...) VARIADIC(gmp_vfprintf(f, fmt, ap))
int gmp_sprintf(char *buf, const char *fmt, ...) VARIADIC(gmp_vsprintf(buf, fmt, ap))
int gmp_snprintf(char *buf, size_t size, const char *fmt, ...) VARIADIC(gmp_vsnprintf(buf, size, fmt, ap))
int gmp_asprintf(char **pp, const char *fmt, ...) VARIADIC(gmp_vasprintf(pp, fmt, ap))
#undef VARIADIC
