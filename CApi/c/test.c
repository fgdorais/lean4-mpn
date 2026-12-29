/*
 * Differential test of lmpn against GMP: written for <gmp.h>, it prints the results of every
 * function of lmpn.h on pseudo-random operands of many sizes and signs. Built once against GMP and
 * once against lmpn (scripts/test_capi.sh), the two outputs must be identical.
 *
 * It stays away from what GMP leaves undefined or traps on: division by zero (mpz_remove by 0
 * too), square roots of negative numbers, mpz_divexact of a non-multiple, mpz_powm with a zero
 * modulus, comparisons with NaN, and mpq_t
 * operands that are not in lowest terms; and, for input, the value it leaves after an error.
 */
#include <stdarg.h>
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <limits.h>
#include <gmp.h>

static unsigned long long rng = 0x9E3779B97F4A7C15ULL;
static unsigned long long next(void) {
  rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
  return rng;
}

/* A pseudo-random number of up to `limbs` limbs, with runs of 0 and 1 bits, negative at times. */
static void random_z(mpz_ptr r, int limbs) {
  int n = limbs ? (int)(next() % (unsigned)(limbs + 1)) : 0;
  unsigned long long *w = malloc(sizeof(unsigned long long) * (size_t)(n + 1));
  for (int i = 0; i < n; i++) {
    switch (next() % 4) {
      case 0: w[i] = 0; break;
      case 1: w[i] = ~0ULL; break;
      default: w[i] = next();
    }
  }
  mpz_import(r, (size_t)n, -1, sizeof(unsigned long long), 0, 0, w);
  free(w);
  if (next() % 3 == 0) mpz_neg(r, r);
}

/* GMP's comparisons promise only a sign. */
#define SG(x) (((x) > 0) - ((x) < 0))

static void show(const char *what, mpz_srcptr a) {
  char *s = mpz_get_str(NULL, 16, a);
  printf("%s %s\n", what, s);
  free(s);
}

static const int sizes[] = {0, 1, 2, 3, 5, 9, 17, 40, 120};
#define NSIZES (int)(sizeof sizes / sizeof sizes[0])

static void test_binary(mpz_ptr a, mpz_ptr b, mpz_ptr c, mpz_ptr d) {
  mpz_add(c, a, b); show("add", c);
  mpz_sub(c, a, b); show("sub", c);
  mpz_mul(c, a, b); show("mul", c);
  mpz_mul(c, a, a); show("sqr", c);
  mpz_set(c, a); mpz_addmul(c, a, b); show("addmul", c);
  mpz_set(c, b); mpz_submul(c, a, b); show("submul", c);
  printf("cmp %d %d cmpabs %d sgn %d\n", SG(mpz_cmp(a, b)), SG(mpz_cmp(b, a)), SG(mpz_cmpabs(a, b)), mpz_sgn(a));
  mpz_and(c, a, b); show("and", c);
  mpz_ior(c, a, b); show("ior", c);
  mpz_xor(c, a, b); show("xor", c);
  mpz_gcd(c, a, b); show("gcd", c);
  {
    mpz_t g, s, t; mpz_inits(g, s, t, NULL);
    mpz_gcdext(g, s, t, a, b); show("gcdext g", g); show("gcdext s", s); show("gcdext t", t);
    mpz_gcdext(g, s, NULL, b, a); show("gcdext g'", g); show("gcdext s'", s);
    mpz_clears(g, s, t, NULL);
  }
  mpz_lcm(c, a, b); show("lcm", c);
  printf("kronecker %d %d hamdist %lu\n", mpz_kronecker(a, b), mpz_jacobi(b, a), mpz_hamdist(a, b));
  {
    long sl = (long)next(), ss = (long)(next() % 41) - 20;
    unsigned long ul = next(), us = next() % 41;
    printf("kronecker_si %d %d %d %d\n", mpz_kronecker_si(a, sl), mpz_kronecker_si(a, ss),
           mpz_si_kronecker(sl, b), mpz_si_kronecker(ss, b));
    printf("kronecker_ui %d %d %d %d\n", mpz_kronecker_ui(a, ul), mpz_kronecker_ui(a, us),
           mpz_ui_kronecker(ul, b), mpz_ui_kronecker(us, b));
  }
  if (mpz_odd_p(b)) {
    mpz_abs(d, b);
    printf("legendre %d\n", mpz_legendre(a, d));
  }
  if (mpz_sgn(b) != 0) {
    mpz_tdiv_qr(c, d, a, b); show("tq", c); show("tr", d);
    mpz_fdiv_qr(c, d, a, b); show("fq", c); show("fr", d);
    mpz_cdiv_qr(c, d, a, b); show("cq", c); show("cr", d);
    mpz_tdiv_q(c, a, b); show("tq1", c);
    mpz_fdiv_r(c, a, b); show("fr1", c);
    mpz_mod(c, a, b); show("mod", c);
    mpz_mul(c, a, b); mpz_divexact(c, c, b); show("divexact", c);
    printf("divisible %d %d\n", mpz_divisible_p(a, b), mpz_divisible_p(c, b));
    mpz_set_ui(d, 12345); mpz_mul(c, b, d); mpz_add(c, c, a);
    printf("congruent %d %d\n", mpz_congruent_p(c, a, b), mpz_congruent_p(c, d, b));
    mpz_abs(d, b);
    if (SG(mpz_cmp_ui(d, 1)) > 0) {
      int ok = mpz_invert(c, a, b);
      printf("invert %d", ok); if (ok) show("", c); else printf("\n");
      mpz_set_ui(d, next() % 1000);
      mpz_powm(c, a, d, b); show("powm", c);
      mpz_powm_ui(c, a, next() % 1000, b); show("powm_ui", c);
      if (ok) { mpz_neg(d, d); mpz_powm(c, a, d, b); show("powm_neg", c); }
      if (mpz_size(a) < 20) { mpz_abs(d, a); mpz_powm(c, b, d, b); show("powm_big", c); }
    }
  }
  printf("divisible0 %d\n", mpz_divisible_p(a, d));
  if (mpz_sgn(b) != 0) {
    /* old names */
    mpz_div(c, a, b); show("div", c);
    mpz_divmod(c, d, a, b); show("divmod q", c); show("divmod r", d);
    mpz_mdiv(c, a, b); show("mdiv", c);
    mpz_mmod(c, a, b); show("mmod", c);
    mpz_mdivmod(c, d, a, b); show("mdivmod q", c); show("mdivmod r", d);
    /* remove: b^k times a, for small b too */
    for (int k = 0; k < 4; k++) {
      mpz_pow_ui(d, b, (unsigned long)k); mpz_mul(d, d, a);
      printf("remove %lu", mpz_remove(c, d, b)); show("", c);
    }
    mpz_set_si(d, (long)(next() % 13) - 6);
    if (mpz_sgn(d) != 0) {
      mpz_pow_ui(c, d, next() % 70); mpz_mul(c, c, a);
      printf("remove small %lu", mpz_remove(c, c, d)); show("", c);
    }
  }
  {
    unsigned long n = next() % 200;
    printf("congruent_2exp %d", mpz_congruent_2exp_p(a, b, n));
    mpz_mul_2exp(c, b, n); mpz_add(c, c, a);
    printf(" %d %d\n", mpz_congruent_2exp_p(c, a, n), mpz_congruent_2exp_p(c, a, n + 1));
  }
  {
    double x = mpz_get_d(b);
    printf("cmp_d %d %d %d %d cmpabs_d %d %d\n", SG(mpz_cmp_d(a, x)), SG(mpz_cmp_d(b, x)),
           SG(mpz_cmp_d(a, x + 0.5)), SG(mpz_cmp_d(b, x * 0.75)), SG(mpz_cmpabs_d(a, x)),
           SG(mpz_cmpabs_d(b, -x)));
  }
}

static void test_unary(mpz_ptr a, mpz_ptr c, mpz_ptr d) {
  show("a", a);
  char *s = mpz_get_str(NULL, 10, a); printf("dec %s\n", s);
  mpz_set_str(c, s, 10); printf("dec back %d\n", SG(mpz_cmp(c, a))); free(s);
  static const int bases[] = {2, 3, 7, 8, 32, 36, -16, -36, 37, 62};
  for (int i = 0; i < 10; i++) {
    s = mpz_get_str(NULL, bases[i], a);
    printf("base %d %s", bases[i], s);
    int ok = mpz_set_str(c, s, bases[i] < 0 ? -bases[i] : bases[i]);
    printf(" back %d %d\n", ok, SG(mpz_cmp(c, a)));
    size_t len = strlen(s) - (mpz_sgn(a) < 0), sz = mpz_sizeinbase(a, bases[i] < 0 ? -bases[i] : bases[i]);
    printf("sizeinbase ok %d\n", sz == len || sz == len + 1);
    free(s);
  }
  printf("sizeinbase2 %zu 16 %zu size %zu\n", mpz_sizeinbase(a, 2), mpz_sizeinbase(a, 16), mpz_size(a));
  printf("limbs %lx %lx %lx\n", mpz_getlimbn(a, 0), mpz_getlimbn(a, 1), mpz_getlimbn(a, 100));
  printf("get %lu %ld %.17g\n", mpz_get_ui(a), mpz_get_si(a), mpz_get_d(a));
  printf("fits %d %d %d %d %d %d odd %d even %d\n", mpz_fits_ulong_p(a), mpz_fits_slong_p(a),
         mpz_fits_uint_p(a), mpz_fits_sint_p(a), mpz_fits_ushort_p(a), mpz_fits_sshort_p(a),
         mpz_odd_p(a), mpz_even_p(a));
  mpz_neg(c, a); show("neg", c);
  mpz_abs(c, a); show("abs", c);
  mpz_com(c, a); show("com", c);
  printf("popcount %lu\n", mpz_popcount(a));
  for (unsigned long n = 0; n < 8000; n = 2 * n + 1 + n % 7)
    printf("scan %lu %lu %lu\n", n, mpz_scan0(a, n), mpz_scan1(a, n));
  printf("scan far %lu %lu\n", mpz_scan0(a, 1UL << 40), mpz_scan1(a, 1UL << 40));
  for (unsigned long n = 0; n < 200; n += 13) {
    printf("bit %lu %d", n, mpz_tstbit(a, n));
    mpz_set(c, a); mpz_setbit(c, n); show(" set", c);
    mpz_set(c, a); mpz_clrbit(c, n); show(" clr", c);
    mpz_set(c, a); mpz_combit(c, n); show(" com", c);
  }
  for (unsigned long n = 0; n < 300; n += 37) {
    printf("2exp %lu", n);
    mpz_mul_2exp(c, a, n); show(" mul", c);
    mpz_tdiv_q_2exp(c, a, n); show(" tq", c);
    mpz_tdiv_r_2exp(c, a, n); show(" tr", c);
    mpz_fdiv_q_2exp(c, a, n); show(" fq", c);
    mpz_fdiv_r_2exp(c, a, n); show(" fr", c);
    mpz_cdiv_q_2exp(c, a, n); show(" cq", c);
    mpz_cdiv_r_2exp(c, a, n); show(" cr", c);
    printf(" divisible %d\n", mpz_divisible_2exp_p(a, n));
  }
  static const unsigned long us[] = {1, 2, 3, 10, 1000000007, 0xFFFFFFFFUL, ULONG_MAX, ULONG_MAX - 58};
  for (int i = 0; i < 8; i++) {
    unsigned long u = us[i];
    unsigned long rt, rf, rc;
    mpz_add_ui(c, a, u); show("add_ui", c);
    mpz_sub_ui(c, a, u); show("sub_ui", c);
    mpz_ui_sub(c, u, a); show("ui_sub", c);
    mpz_mul_ui(c, a, u); show("mul_ui", c);
    mpz_mul_si(c, a, -(long)(u >> 1)); show("mul_si", c);
    mpz_set(c, a); mpz_addmul_ui(c, a, u); show("addmul_ui", c);
    mpz_set(c, a); mpz_submul_ui(c, a, u); show("submul_ui", c);
    rt = mpz_tdiv_qr_ui(c, d, a, u); printf("tdiv_ui %lu", rt); show("", c); show(" r", d);
    rf = mpz_fdiv_qr_ui(c, d, a, u); printf("fdiv_ui %lu", rf); show("", c); show(" r", d);
    rc = mpz_cdiv_qr_ui(c, d, a, u); printf("cdiv_ui %lu", rc); show("", c); show(" r", d);
    printf("div_ui %lu %lu %lu\n", mpz_tdiv_ui(a, u), mpz_fdiv_ui(a, u), mpz_cdiv_ui(a, u));
    printf("q_ui %lu", mpz_tdiv_q_ui(c, a, u)); show("", c);
    printf("r_ui %lu", mpz_fdiv_r_ui(c, a, u)); show("", c);
    printf("cr_ui %lu", mpz_cdiv_r_ui(c, a, u)); show("", c);
    printf("mod_ui %lu", mpz_mod_ui(c, a, u)); show("", c);
    mpz_mul_ui(c, a, u); mpz_divexact_ui(c, c, u); show("divexact_ui", c);
    printf("divisible_ui %d congruent_ui %d\n", mpz_divisible_ui_p(a, u), mpz_congruent_ui_p(a, u % 7, 7));
    printf("gcd_ui %lu", mpz_gcd_ui(c, a, u)); show("", c);
    mpz_lcm_ui(c, a, u); show("lcm_ui", c);
    printf("cmp_ui %d cmp_si %d %d cmpabs_ui %d\n", SG(mpz_cmp_ui(a, u)), SG(mpz_cmp_si(a, (long)u)),
           SG(mpz_cmp_si(a, -(long)(u >> 1))), SG(mpz_cmpabs_ui(a, u)));
  }
  printf("cmp_si %d %d\n", SG(mpz_cmp_si(a, LONG_MIN)), SG(mpz_cmp_si(a, LONG_MAX)));
  printf("divisible_ui0 %d\n", mpz_divisible_ui_p(a, 0));
  printf("gcd_ui0 %lu\n", mpz_gcd_ui(NULL, a, 0));
  if (mpz_sgn(a) >= 0) {
    mpz_sqrtrem(c, d, a); show("sqrt", c); show("sqrtrem", d);
    mpz_sqrt(c, a); show("sqrt1", c);
    mpz_mul(d, c, c);
    printf("square %d %d\n", mpz_perfect_square_p(a), mpz_perfect_square_p(d));
  }
  printf("square_neg %d\n", mpz_sgn(a) < 0 ? mpz_perfect_square_p(a) : 0);
  printf("perfect_power %d\n", mpz_perfect_power_p(a));
  for (unsigned long n = 1; n <= 9; n += (n < 5 ? 1 : 4)) {
    if (mpz_sgn(a) < 0 && n % 2 == 0) continue;
    mpz_rootrem(c, d, a, n); show("root", c); show("rootrem", d);
    printf("root_exact %d", mpz_root(c, a, n) != 0); show("", c);
    mpz_pow_ui(d, c, n);
    printf("root_pow %d\n", mpz_root(c, d, n) != 0);
  }
  for (unsigned long e = 0; e < 5; e++) { mpz_pow_ui(c, a, e); show("pow", c); }
  {
    long e; double m = mpz_get_d_2exp(&e, a);
    printf("get_d_2exp %a %ld\n", m, e);
    double x = mpz_get_d(a);
    printf("cmp_d %d %d %d %d %d cmpabs_d %d %d\n", SG(mpz_cmp_d(a, x)), SG(mpz_cmp_d(a, x + 0.5)),
           SG(mpz_cmp_d(a, x - 0.5)), SG(mpz_cmp_d(a, 1.0 / 0.0)), SG(mpz_cmp_d(a, -1.0 / 0.0)),
           SG(mpz_cmpabs_d(a, x)), SG(mpz_cmpabs_d(a, -1e300)));
    printf("cmp_d small %d %d %d\n", SG(mpz_cmp_d(a, 0.25)), SG(mpz_cmp_d(a, -0.25)),
           SG(mpz_cmp_d(a, 1e300)));
  }
  if (mpz_size(a) <= 40)
    for (unsigned long k = 0; k < 12; k += 1 + k / 3) { mpz_bin_ui(c, a, k); show("bin_ui", c); }
  for (long f = -5; f <= 5; f++) {
    if (f == 0) continue;
    mpz_set_si(d, f);
    printf("remove_si %ld %lu", f, mpz_remove(c, a, d)); show("", c);
  }
  mpz_set(c, a); mpz_realloc(c, 1); show("realloc", c);
  /* export in every order, size and endianness, and import back */
  static const size_t wsizes[] = {1, 2, 3, 8, 16};
  for (int i = 0; i < 5; i++)
    for (int order = -1; order <= 1; order += 2)
      for (int endian = -1; endian <= 1; endian++) {
        size_t count;
        unsigned char *buf = mpz_export(NULL, &count, order, wsizes[i], endian, 0, a);
        unsigned long h = 5381;
        for (size_t k = 0; k < count * wsizes[i]; k++) h = h * 33 + buf[k];
        mpz_import(c, count, order, wsizes[i], endian, 0, buf);
        mpz_abs(d, a);
        printf("export %zu %d %d count %zu hash %lx back %d\n", wsizes[i], order, endian, count, h, SG(mpz_cmp(c, d)));
        free(buf);
      }
}

static void showq(const char *what, mpq_srcptr a) {
  char *s = mpq_get_str(NULL, 16, a);
  printf("%s %s\n", what, s);
  free(s);
}

/* A pseudo-random rational number, in lowest terms. */
static void random_q(mpq_ptr r, int nl, int dl) {
  random_z(mpq_numref(r), nl);
  do random_z(mpq_denref(r), dl ? dl : 1); while (mpz_sgn(mpq_denref(r)) == 0);
  mpz_abs(mpq_denref(r), mpq_denref(r));
  mpq_canonicalize(r);
}

static void test_q(mpq_ptr a, mpq_ptr b, mpq_ptr c, mpz_ptr z, int small) {
  mpq_add(c, a, b); showq("q add", c);
  mpq_sub(c, a, b); showq("q sub", c);
  mpq_mul(c, a, b); showq("q mul", c);
  if (mpq_sgn(b)) { mpq_div(c, a, b); showq("q div", c); }
  mpq_neg(c, a); showq("q neg", c);
  mpq_abs(c, a); showq("q abs", c);
  if (mpq_sgn(a)) { mpq_inv(c, a); showq("q inv", c); }
  static const unsigned long sh[] = {0, 1, 63, 64, 130};
  for (int i = 0; i < 5; i++) {
    mpq_mul_2exp(c, a, sh[i]); showq("q mul_2exp", c);
    mpq_div_2exp(c, a, sh[i]); showq("q div_2exp", c);
  }
  printf("q cmp %d %d equal %d %d sgn %d\n", SG(mpq_cmp(a, b)), SG(mpq_cmp(b, a)), mpq_equal(a, b),
         mpq_equal(a, a), mpq_sgn(a));
  mpz_tdiv_q(z, mpq_numref(b), mpq_denref(b));
  printf("q cmp_z %d cmp_ui %d %d cmp_si %d %d\n", SG(mpq_cmp_z(a, z)), SG(mpq_cmp_ui(a, 3, 7)),
         SG(mpq_cmp_ui(a, 0, 1)), SG(mpq_cmp_si(a, -5, 2)), SG(mpq_cmp_si(a, 1, 1)));
  mpz_set_q(z, a); show("q set_q", z);
  mpq_get_num(z, a); show("q num", z);
  mpq_get_den(z, a); show("q den", z);
  if (small) printf("q get_d %a\n", mpq_get_d(a));
  char *s = mpq_get_str(NULL, 10, a); printf("q dec %s\n", s);
  mpq_set_str(c, s, 10); printf("q dec back %d\n", mpq_equal(a, c)); free(s);
  s = mpq_get_str(NULL, -36, a); printf("q b36 %s\n", s); free(s);
  /* aliasing and changes through numref */
  mpq_set(c, a); mpq_add(c, c, c); showq("q alias add", c);
  mpq_set(c, a); mpq_mul(c, c, b); showq("q alias mul", c);
  mpq_set(c, a); mpz_mul_ui(mpq_numref(c), mpq_numref(c), 6); mpz_mul_ui(mpq_denref(c), mpq_denref(c), 4);
  mpq_canonicalize(c); mpq_add(c, c, b); showq("q numref add", c);
  mpq_set(c, b); mpz_mul_ui(mpq_numref(c), mpq_numref(c), 10); mpz_mul_ui(mpq_denref(c), mpq_denref(c), 10);
  showq("q unreduced", c); mpq_canonicalize(c); showq("q canonical", c);
}

/* ## Input and output */

/* gmp_printf's directives on a, each through gmp_asprintf. */
static void test_printf_z(mpz_srcptr a, mpq_srcptr q) {
  static const char *flags[] = {"", "-", "0", "-0", "+", " ", "#", "+ ", " +", "#0", "-#", "+#0"};
  static const char *widths[] = {"", "7", "45"};
  static const char *precs[] = {"", ".", ".0", ".1", ".5", ".50"};
  static const char convs[] = "diuoxX";
  char fz[32], fq[32];
  for (int f = 0; f < 12; f++)
    for (int w = 0; w < 3; w++)
      for (int p = 0; p < 6; p++) {
        printf("printf %s%s%s:", flags[f], widths[w], precs[p]);
        for (int c = 0; c < 6; c++) {
          snprintf(fz, sizeof fz, "%%%s%s%sZ%c", flags[f], widths[w], precs[p], convs[c]);
          snprintf(fq, sizeof fq, "%%%s%s%sQ%c", flags[f], widths[w], precs[p], convs[c]);
          char *s, *t;
          int n = gmp_asprintf(&s, fz, a), m = gmp_asprintf(&t, fq, q);
          printf(" [%s]%d [%s]%d", s, n, t, m);
          free(s); free(t);
        }
        printf("\n");
      }
}

static int via_vsnprintf(char *buf, size_t size, const char *fmt, ...) {
  va_list ap; va_start(ap, fmt);
  int n = gmp_vsnprintf(buf, size, fmt, ap);
  va_end(ap);
  return n;
}

static void test_printf(void) {
  mpz_t a, n; mpq_t q, qn;
  mpz_inits(a, n, NULL); mpq_init(q); mpq_init(qn);
  for (int i = 0; i < 12; i++) {
    switch (i) {
      case 0: mpz_set_ui(a, 0); break;
      case 1: mpz_set_ui(a, 255); break;
      case 2: mpz_set_si(a, -255); break;
      case 3: mpz_set_si(a, -1); break;
      default: random_z(a, i < 8 ? 1 : 3);
    }
    if (i < 6) mpq_set_si(q, i == 0 ? 0 : -255, i < 3 ? 1 : 16);
    else random_q(q, i < 8 ? 1 : 3, i < 10 ? 1 : 2);
    printf("# printf %d\n", i);
    test_printf_z(a, q);
  }
  random_z(a, 40); random_q(q, 30, 20);
  gmp_printf("big %Zd %#Zx %Qd %#QX\n", a, a, q, q);
  /* C's own directives, mixed with GMP's types */
  int cn = 0; signed char hhn = 0; short hn = 0; long ln = 0; long long lln = 0; size_t zn = 0;
  mp_limb_t mn = 0;
  mpz_set_si(a, -123456789);
  mpq_set_si(q, 22, 7);
  int r = gmp_printf("C %d %5i %-5u| %o %#x %X %hhd %hu %ld %lld %llx %qd %jd %zu %td %c%c %s %.3s %10s %p "
                     "%e %.3E %f %10.2f %-10.4g| %G %a %Lf %% %Zd%n %Qd%hhn %Mx%hn %Nd%ln %Zn%lln%zn%Qn%Mn\n",
                     -42, 42, 42, 8, 255, 255, (signed char)-5, (unsigned short)65535, -1234567890123L,
                     -1234567890123456789LL, 0xfedcba9876543210ULL, 77LL, (intmax_t)-9, (size_t)12345,
                     (ptrdiff_t)-3, 'a', 'b', "str", "abcdef", "right", (void *)0x1234, 12345.678, 0.000123,
                     3.25, 2.5, 1e-5, 1e30, 1.0, (long double)0.5, a, &cn, q, &hhn, (mp_limb_t)0xabc, &hn,
                     (mp_limb_t[]){1, 2}, (mp_size_t)-2, &ln, n, &lln, &zn, qn, &mn);
  printf("C -> %d n %d %d %d %ld %lld %zu %lu ", r, cn, hhn, hn, ln, lln, zn, (unsigned long)mn);
  gmp_printf("%Zd %Qd\n", n, qn);
  r = gmp_printf("star [%*Zd] [%-*Zd] [%*Zd] [%.*Zd] [%.*Zd] [%*.*Qd] [%*d] [%.*f]\n",
                 9, a, 9, a, -9, a, 12, a, -4, a, 12, 3, q, -6, 5, 3, 2.0);
  printf("star -> %d\n", r);
  char buf[64];
  for (size_t size = 0; size < 16; size += 3) {
    memset(buf, '*', sizeof buf);
    r = gmp_snprintf(buf, size, "%Zd|%Qx|%s", a, q, "tail");
    buf[sizeof buf - 1] = 0;
    printf("snprintf %zu -> %d %.20s\n", size, r, buf);
  }
  r = via_vsnprintf(buf, sizeof buf, "v %Zd %Qd %d", a, q, 5); printf("vsnprintf -> %d %s\n", r, buf);
  r = gmp_sprintf(buf, "%+Zd/%#Qo", a, q); printf("sprintf -> %d %s\n", r, buf);
  char *s; r = gmp_asprintf(&s, "%40Zx", a); printf("asprintf -> %d %s\n", r, s); free(s);
  r = gmp_fprintf(stdout, "fprintf %Zd %Qd\n", a, q); printf("fprintf -> %d\n", r);
  mpz_clears(a, n, NULL); mpq_clear(q); mpq_clear(qn);
}

static FILE *reader(const char *s) { return fmemopen((void *)s, strlen(s), "r"); }

static void test_inp(void) {
  static const char *zs[] = {"123", "  123 456", "\n\t-42x", "-", "- 5", "--5", "0x1fg", "0x", "0X1F",
                             "0b101", "0b", "017", "08", "0", "00", "  ", "abc", "zz", "Zz", "+5", "-0",
                             "1 2", "12\n", "-0x80000000000000000000001", "ff", "FF", "0xff", "777",
                             "123456789012345678901234567890123456789012345678901234567890"};
  static const int bases[] = {0, 2, 8, 10, 16, 36, 62};
  mpz_t x; mpz_init(x);
  for (int i = 0; i < (int)(sizeof zs / sizeof *zs); i++)
    for (int j = 0; j < 7; j++) {
      FILE *f = reader(zs[i]);
      mpz_set_si(x, 777);
      size_t n = mpz_inp_str(x, f, bases[j]);
      int c = getc(f);
      printf("inp_str \"%s\" %d -> %zu next %d ", zs[i], bases[j], n, c);
      if (n) show("", x); else printf("\n");
      fclose(f);
    }
  static const char *qs[] = {" 12/34x", "12/", "12/ 5", "12 /5", "0x10/0x11", "0x10/11", "-6/4", "/5",
                             "12/x", "-1f/A", "  7"};
  mpq_t q; mpq_init(q);
  for (int i = 0; i < (int)(sizeof qs / sizeof *qs); i++)
    for (int j = 0; j < 4; j++) {
      FILE *f = reader(qs[i]);
      size_t n = mpq_inp_str(q, f, bases[j * 2]);
      int c = getc(f);
      printf("q inp_str \"%s\" %d -> %zu next %d", qs[i], bases[j * 2], n, c);
      if (n) gmp_printf(" %Zd %Zd\n", mpq_numref(q), mpq_denref(q)); else printf("\n");
      fclose(f);
    }
  mpq_clear(q);
  /* raw: written, shown, read back, and read short */
  for (int i = 0; i < 40; i++) {
    random_z(x, i < 10 ? 1 : i < 30 ? 5 : 60);
    if (i == 0) mpz_set_ui(x, 0);
    char *mem; size_t len;
    FILE *f = open_memstream(&mem, &len);
    size_t w = mpz_out_raw(f, x);
    fclose(f);
    printf("out_raw %zu %zu:", w, len);
    for (size_t k = 0; k < len && k < 24; k++) printf(" %02x", (unsigned char)mem[k]);
    mpz_t y; mpz_init_set_ui(y, 5);
    f = fmemopen(mem, len, "r");
    size_t rd = mpz_inp_raw(y, f);
    fclose(f);
    printf(" | inp_raw %zu equal %d", rd, mpz_cmp(x, y) == 0);
    if (len > 4) {
      f = fmemopen(mem, len - 1, "r");
      printf(" short %zu", mpz_inp_raw(y, f));
      fclose(f);
    }
    printf("\n");
    mpz_clear(y); free(mem);
  }
  mpz_clear(x);
}

/*
 * Results into variables that hold the only reference to their value, the variable shared with
 * another (mpz_set), or the same variable as an operand: lmpn then writes the result over the old
 * value, or over a spare one (lmpn.c), which this checks against GMP over random sequences.
 */
static void test_reuse(void) {
  mpz_t v[4];
  for (int i = 0; i < 4; i++) { mpz_init(v[i]); random_z(v[i], 3); }
  for (int step = 0; step < 4000; step++) {
    mpz_ptr r = v[next() % 4], a = v[next() % 4], b = v[next() % 4];
    unsigned long n = next() % 3 == 0 ? next() : next() % 1000;
    int op = (int)(next() % 11);
    switch (op) {
      case 0: mpz_add(r, a, b); break;
      case 1: mpz_sub(r, a, b); break;
      case 2: mpz_mul(r, a, b); break;
      case 3: mpz_add_ui(r, a, n); break;
      case 4: mpz_sub_ui(r, a, n); break;
      case 5: mpz_mul_ui(r, a, n); break;
      case 6: mpz_addmul(r, a, b); break;
      case 7: mpz_submul_ui(r, a, n); break;
      case 8: mpz_set(r, a); break;
      case 9: mpz_neg(r, a); break;
      default: random_z(r, (int)(next() % 7)); break;
    }
    printf("reuse %d %d ", step, op); show("", r);
    for (int i = 0; i < 4; i++)
      if (mpz_sizeinbase(v[i], 2) > 64 * 40) random_z(v[i], 4);
  }
  for (int i = 0; i < 4; i++) { show("reuse end", v[i]); mpz_clear(v[i]); }
}

int main(void) {
  mpz_t a, b, c, d;
  mpz_inits(a, b, c, d, NULL);

  for (int i = 0; i < NSIZES; i++)
    for (int j = 0; j < NSIZES; j++)
      for (int k = 0; k < 3; k++) {
        random_z(a, sizes[i]); random_z(b, sizes[j]);
        printf("# %d %d %d\n", sizes[i], sizes[j], k);
        show("a", a); show("b", b);
        test_binary(a, b, c, d);
        /* aliasing */
        mpz_set(c, a); mpz_add(c, c, c); show("alias add", c);
        mpz_set(c, a); mpz_mul(c, c, b); show("alias mul", c);
        if (mpz_sgn(b)) { mpz_set(c, b); mpz_tdiv_qr(c, d, a, c); show("alias q", c); show("alias r", d); }
      }
  for (int i = 0; i < NSIZES; i++)
    for (int k = 0; k < 4; k++) {
      random_z(a, sizes[i]);
      printf("## %d %d\n", sizes[i], k);
      test_unary(a, c, d);
    }

  /* combinatorics */
  for (unsigned long n = 0; n < 40; n++) {
    mpz_fac_ui(c, n); show("fac", c);
    mpz_2fac_ui(c, n); show("2fac", c);
    for (unsigned long m = 0; m < 6; m++) { mpz_mfac_uiui(c, n, m); show("mfac", c); }
    mpz_primorial_ui(c, n); show("primorial", c);
    for (unsigned long k = 0; k <= n + 2; k += 1 + n / 8) { mpz_bin_uiui(c, n, k); show("bin_uiui", c); }
    mpz_set_si(d, -(long)n);
    for (unsigned long k = 0; k < 6; k++) { mpz_bin_ui(c, d, k); show("bin_ui neg", c); }
  }
  for (unsigned long n = 0; n < 200; n += 1 + n / 10) {
    mpz_fib_ui(c, n); show("fib", c);
    mpz_fib2_ui(c, d, n); show("fib2", c); show("fib2 sub", d);
    mpz_lucnum_ui(c, n); show("luc", c);
    mpz_lucnum2_ui(c, d, n); show("luc2", c); show("luc2 sub", d);
  }
  { static const unsigned long big[] = {1000, 4321, 20000};
    for (int i = 0; i < 3; i++) {
      unsigned long n = big[i];
      mpz_fac_ui(c, n); show("fac big", c);
      mpz_2fac_ui(c, n); show("2fac big", c);
      mpz_mfac_uiui(c, n, 7); show("mfac big", c);
      mpz_primorial_ui(c, 5 * n); show("primorial big", c);
      mpz_bin_uiui(c, 3 * n, n); show("bin_uiui big", c);
      mpz_bin_uiui(c, 1000 * n, 17); show("bin_uiui big k", c);
      mpz_fib2_ui(c, d, 10 * n); show("fib2 big", c); show("fib2 big sub", d);
      mpz_lucnum2_ui(c, d, 10 * n); show("luc2 big", c); show("luc2 big sub", d);
    }
    random_z(a, 30); mpz_bin_ui(c, a, 50); show("bin_ui big", c);
    mpz_ui_pow_ui(b, 3, 4000); mpz_mul_ui(a, b, 10); mpz_remove(c, a, b); show("remove big", c);
    mpz_set_ui(b, 3); printf("remove pow %lu", mpz_remove(c, a, b)); show("", c);
  }
  printf("version %s %d %d\n", gmp_version, mp_bits_per_limb, __GNU_MP_VERSION * 100 + __GNU_MP_VERSION_MINOR);
  { /* never cleared, as GMP requires */
    static mpz_t arr[3]; mpz_array_init(arr[0], 3, 64);
    for (int i = 0; i < 3; i++) { mpz_set_ui(arr[i], (unsigned long)i); show("array", arr[i]); } }
  mpz_set_si(c, -42); fflush(stdout); mpz_dump(c); fflush(stdout);
  mpz_eor(c, c, a); show("eor", c);
  mpz_set_ui(c, 1000); mpz_div_ui(c, c, 7); show("div_ui", c);
  mpz_set_si(c, -1000); mpz_mod_2exp(c, c, 5); show("mod_2exp", c);
  mpz_set_si(c, -1000); mpz_div_2exp(c, c, 5); show("div_2exp", c);
  mpz_set_si(c, -1000); printf("mmod_ui %lu %lu\n", mpz_mmod_ui(NULL, c, 7), mpz_mmod_ui(d, c, 7)); show("mmod_ui r", d);
  mpz_set_si(c, -1000); printf("mdivmod_ui %lu", mpz_mdivmod_ui(a, NULL, c, 7)); show("", a);
  printf("divmod_ui %lu", mpz_divmod_ui(a, d, c, 7)); show("", a); show("divmod_ui r", d);
  printf("mdiv_ui %lu", mpz_mdiv_ui(a, c, 7)); show("", a);

  /* large operands, beyond the Toom and FFT thresholds */
  random_z(a, 3000); random_z(b, 2500);
  mpz_mul(c, a, b); mpz_tdiv_qr(a, d, c, b); show("big q", a); show("big r", d);
  mpz_mul(c, a, a); mpz_sqrt(d, c); show("big sqrt", d);
  mpz_gcd(c, a, b); show("big gcd", c);
  mpz_gcdext(c, d, NULL, a, b); show("big gcdext g", c); show("big gcdext s", d);
  { mpz_t f0, f1; mpz_inits(f0, f1, NULL); mpz_set_ui(f1, 1);
    for (int i = 0; i < 30000; i++) { mpz_add(f0, f0, f1); mpz_swap(f0, f1); }
    mpz_gcdext(c, d, a, f1, f0); show("fib gcdext s", d); show("fib gcdext t", a);
    mpz_neg(f0, f0); mpz_gcdext(c, d, a, f0, f1); show("fib gcdext s'", d); show("fib gcdext t'", a);
    mpz_mul(f0, f0, b); mpz_mul(f1, f1, b);
    mpz_gcdext(c, d, a, f1, f0); show("fib gcdext g''", c); show("fib gcdext s''", d);
    mpz_clears(f0, f1, NULL); }
  /* k-th roots: sizes past the bit-at-a-time base, exact powers and their neighbours, aliasing */
  { static const unsigned long ks[] = {3, 4, 5, 7, 10, 17, 63, 64, 65, 200, 1000, 100000};
    static const int ls[] = {2, 3, 5, 9, 17, 40, 130, 600};
    for (int i = 0; i < 8; i++)
      for (int j = 0; j < 12; j++) {
        random_z(b, ls[i]); if (ks[j] % 2 == 0 || j % 3 == 0) mpz_abs(b, b);
        mpz_rootrem(c, d, b, ks[j]);
        printf("rootk %d %lu", ls[i], ks[j]); show("", c); show("rem", d);
        mpz_pow_ui(d, c, ks[j]);
        printf("rootk pow %d", mpz_root(c, d, ks[j]) != 0); show("", c);
        if (mpz_sgn(d) > 0) { mpz_sub_ui(d, d, 1); mpz_root(c, d, ks[j]); show("rootk pow-1", c); }
      }
    /* perfect powers: powers of small and multi-limb bases, their neighbours and negatives */
    static const long pp[] = {0, 1, -1, 2, -2, 4, -4, 8, -8, 9, -27, 64, -64, 1024, -1024,
                              6, 12, 36};
    for (int i = 0; i < 18; i++) {
      mpz_set_si(c, pp[i]); printf("pp %ld %d\n", pp[i], mpz_perfect_power_p(c));
    }
    for (int i = 0; i < 40; i++) {
      unsigned long e = 2 + (unsigned long)i % 13;
      random_z(c, 1 + i % 4); if (i % 5 == 0) mpz_set_ui(c, 2 + (unsigned long)i);
      if (i % 7 == 0) mpz_mul_2exp(c, c, 3);
      mpz_pow_ui(d, c, e);
      printf("ppow %lu %d", e, mpz_perfect_power_p(d));
      mpz_add_ui(d, d, 1); printf(" %d", mpz_perfect_power_p(d));
      mpz_sub_ui(d, d, 2); printf(" %d", mpz_perfect_power_p(d));
      mpz_add_ui(d, d, 1); mpz_neg(d, d); printf(" %d\n", mpz_perfect_power_p(d));
    }
    mpz_set_ui(c, 1); mpz_mul_2exp(c, c, 1000); printf("pp 2^1000 %d\n", mpz_perfect_power_p(c));
    mpz_add_ui(c, c, 1); printf("pp 2^1000+1 %d\n", mpz_perfect_power_p(c));
    mpz_set(c, b); mpz_rootrem(c, d, c, 3); show("alias root", c); show("alias rootrem", d);
    mpz_set(d, b); mpz_rootrem(c, d, d, 5); show("alias root'", c); show("alias rootrem'", d);
    mpz_mul(a, a, a); mpz_mul(a, a, a);
    mpz_rootrem(c, d, a, 4); show("big root4", c); show("big rootrem4", d); }
  char *s = mpz_get_str(NULL, 10, a); mpz_set_str(c, s, 10); printf("big dec %zu %d\n", strlen(s), SG(mpz_cmp(a, c))); free(s);
  { void (*fr)(void *, size_t); mp_get_memory_functions(NULL, NULL, &fr);
    s = mpz_get_str(NULL, 16, a); printf("memfn free %zu\n", strlen(s)); fr(s, strlen(s) + 1); }

  /* primes: small numbers, both sides of 10^6, 35*2^46 and 2^64, pseudoprimes, random odd numbers */
  { static const char *ps[] = {"0", "1", "2", "3", "4", "97", "561", "-7", "-1000003", "999983", "1000000",
      "1194649", "3215031751", "2462906046218231", "2462906046218251", "18446744073709551557",
      "18446744073709551617", "3825123056546413051", "318665857834031151167461",
      "170141183460469231731687303715884105727", "3317044064679887385961981"};
    for (int i = 0; i < 21; i++) {
      mpz_set_str(a, ps[i], 10);
      printf("prime %s %d %d", ps[i], mpz_probab_prime_p(a, 25), mpz_probab_prime_p(a, 40));
      mpz_nextprime(c, a); show(" next", c);
      mpz_set_ui(d, 77); int t = mpz_prevprime(d, a); printf("prev %d", t); show("", d);
    }
    for (int i = 0; i < 40; i++) {
      random_z(a, 1 + i % 5); mpz_abs(a, a); mpz_setbit(a, 0);
      printf("prime? %d", mpz_probab_prime_p(a, 30)); mpz_nextprime(c, a); show(" next", c);
      mpz_prevprime(d, a); show("prev", d);
    }
    random_z(a, 16); mpz_abs(a, a); mpz_nextprime(c, a); show("next 1024-bit", c); }
  /* gcdext's exceptional cases: zeros, |a| = |b|, |a| = 2g, |b| = 2g */
  { static const long ga[] = {0, 0, 5, -5, 0, 6, -6, 6, -6, 3, -3, 9, -9, 4, 1, -1, 7, 12, -12};
    static const long gb[] = {0, 7, 0, 0, -7, 6, 6, -6, -6, 6, 6, -6, 6, 2, -1, 1, 7, 8, -8};
    for (int i = 0; i < 19; i++) {
      mpz_set_si(a, ga[i]); mpz_set_si(b, gb[i]);
      mpz_gcdext(c, d, a, a, b);
      printf("gcdext %ld %ld ->", ga[i], gb[i]); show("", c); show(" s", d); show(" t", a);
    } }
  /* Kronecker symbols of small numbers, both signs, and of large odd moduli */
  for (long i = -20; i <= 20; i++) {
    printf("kronecker %ld:", i);
    for (long j = -20; j <= 20; j++) {
      mpz_set_si(a, i); mpz_set_si(b, j);
      printf(" %d%d", mpz_kronecker(a, b), mpz_kronecker_si(a, j));
    }
    printf("\n");
  }
  for (int i = 0; i < 6; i++) {
    random_z(a, 300); random_z(b, 200 + 20 * i); mpz_setbit(b, 0);
    printf("big jacobi %d %d %d\n", mpz_jacobi(a, b), mpz_jacobi(b, a), mpz_kronecker(a, b));
  }
  mpz_set_ui(a, 1); mpz_mul_2exp(a, a, 1000); mpz_sub_ui(a, a, 1);
  printf("hamdist %lu %lu\n", mpz_hamdist(a, c), mpz_hamdist(c, a));
  /* special values */
  mpz_set_si(a, LONG_MIN); show("long_min", a); printf("get %ld fits %d\n", mpz_get_si(a), mpz_fits_slong_p(a));
  mpz_sub_ui(a, a, 1); printf("long_min-1 get %ld fits %d\n", mpz_get_si(a), mpz_fits_slong_p(a));
  mpz_set_ui(a, ULONG_MAX); show("ulong_max", a); printf("get %lu fits %d\n", mpz_get_ui(a), mpz_fits_ulong_p(a));
  static const double ds[] = {0.0, 0.5, -0.99, 1.0, -1.5, 3.7, 1e15, -9007199254740993.0, 1.8446744073709552e19,
                              -3.1e19, 1e100, -2.5e300, 123456789.987654321};
  for (int i = 0; i < 13; i++) {
    mpz_set_d(a, ds[i]); show("set_d", a);
    printf("get_d %.17g\n", mpz_get_d(a));
  }
  mpz_set_str(a, "1", 10); mpz_mul_2exp(a, a, 2000); mpz_sub_ui(a, a, 1);
  printf("get_d 2^2000-1 %g\n", mpz_get_d(a));
  mpz_set_ui(a, 1); mpz_mul_2exp(a, a, 70); mpz_sub_ui(a, a, 1); printf("get_d 2^70-1 %.17g\n", mpz_get_d(a));
  static const char *strs[] = {"0", "-0", "  12 34 ", "0x1F", "-0X1f", "0b101", "017", "0", "", "-", "12a",
                               "1_000", "+5", "zz", "0x", "  -  7"};
  static const int sbases[] = {10, 10, 10, 0, 0, 0, 0, 0, 10, 10, 10, 10, 10, 36, 0, 10};
  for (int i = 0; i < 16; i++) {
    mpz_set_ui(a, 99);
    int ok = mpz_set_str(a, strs[i], sbases[i]);
    printf("set_str \"%s\" %d -> %d", strs[i], sbases[i], ok);
    if (ok == 0) show("", a); else printf("\n");
  }
  mpz_set_si(a, -255);
  printf("out_str "); mpz_out_str(stdout, 16, a); printf(" "); mpz_out_str(stdout, -16, a);
  printf(" "); mpz_out_str(stdout, 10, a); printf("\n");
  mpz_ui_pow_ui(a, 3, 200); show("ui_pow_ui", a);
  mpz_ui_pow_ui(a, 0, 0); show("0^0", a);
  mpz_set_si(a, 3); mpz_set_si(b, -7);
  printf("invert %d", mpz_invert(c, a, b)); show("", c);
  mpz_set_si(b, 1); printf("invert mod 1 %d", mpz_invert(c, a, b)); show("", c);
  mpz_set_si(a, 6); mpz_set_si(b, 9); printf("invert none %d\n", mpz_invert(c, a, b));
  mpz_set_si(a, -2); mpz_set_si(b, 10); mpz_set_si(d, 7); mpz_powm(c, a, b, d); show("powm neg base", c);
  mpz_set_ui(b, 0); mpz_set_ui(d, 1); mpz_powm(c, a, b, d); show("powm mod 1", c);
  mpz_set_ui(d, 13); mpz_powm(c, a, b, d); show("powm e 0", c);
  mpz_init2(c, 1000); mpz_realloc2(c, 10); show("realloc2", c);
  mpz_swap(a, d); show("swap", a); show("swap", d);
  mpz_clears(a, b, c, d, NULL);
  mpz_init_set_str(a, "-123", 10); mpz_init_set_si(b, -4); mpz_init_set_ui(c, 5); mpz_init_set(d, a);
  show("init_set", a); show("init_set", b); show("init_set", c); show("init_set", d);
  mpz_clears(a, b, c, d, NULL);
  mpz_init_set_d(a, -12.75); show("init_set_d", a); mpz_clear(a);

  /* rational numbers */
  {
    mpq_t p, q, r; mpz_t z;
    mpq_inits(p, q, r, NULL); mpz_init(z);
    static const int qs[] = {0, 1, 2, 5, 17, 60};
    for (int i = 0; i < 6; i++)
      for (int j = 0; j < 6; j++)
        for (int k = 0; k < 2; k++) {
          random_q(p, qs[i], qs[(i + k) % 6]); random_q(q, qs[j], qs[(j + 1) % 6]);
          printf("# q %d %d %d\n", qs[i], qs[j], k);
          showq("p", p); showq("q", q);
          test_q(p, q, r, z, qs[i] <= 5 && qs[(i + k) % 6] <= 5);
        }
    static const double qd[] = {0.0, -0.0, 0.5, -0.1, 1.0, 3.25, 1e-300, -1e300, 6.02214076e23, 1.0 / 3.0};
    for (int i = 0; i < 10; i++) {
      mpq_set_d(p, qd[i]); showq("q set_d", p); printf("q get_d %a\n", mpq_get_d(p));
    }
    for (int i = 0; i < 300; i++) {
      random_q(p, 1 + i % 5, 1 + (i / 5) % 5);
      printf("q get_d %a\n", mpq_get_d(p));
    }
    mpq_set_ui(p, 6, 4); showq("q set_ui", p); mpq_canonicalize(p); showq("q set_ui canonical", p);
    mpq_set_si(p, -10, 15); mpq_canonicalize(p); showq("q set_si", p);
    mpz_set_si(z, -77); mpq_set_z(p, z); showq("q set_z", p);
    mpz_set_ui(z, 9); mpq_set_num(p, z); mpz_set_ui(z, 12); mpq_set_den(p, z); mpq_canonicalize(p); showq("q set_num/den", p);
    static const char *qstr[] = {"3/4", "-12/18", "0x1f/0x10", "7", "  5 / 6", "1/", "/2", "a/b"};
    static const int qb[] = {10, 10, 0, 10, 10, 10, 10, 16};
    for (int i = 0; i < 8; i++) {
      int rc = mpq_set_str(p, qstr[i], qb[i]);
      printf("q set_str \"%s\" %d -> %d", qstr[i], qb[i], rc);
      if (rc == 0) showq("", p); else printf("\n");
    }
    mpq_set_si(p, -7, 3);
    printf("q out_str "); mpq_out_str(stdout, 10, p); printf(" "); mpq_out_str(stdout, -16, p); printf("\n");
    mpq_set_ui(q, 2, 5); mpq_swap(p, q); showq("q swap", p); showq("q swap", q);
    mpq_clears(p, q, r, NULL); mpz_clear(z);
  }
  test_printf();
  test_inp();
  test_reuse();
  printf("done\n");
  return 0;
}
