/*
 * Copyright © 2026 François G. Dorais. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Differential test of the C++ classes (gmpxx.h): written for GMP's <gmpxx.h>, built once
 * against GMP and once against lmpn by scripts/test_capi.sh, which compares the outputs.
 * Random numbers differ by design, so gmp_randclass is checked by properties only.
 */
#include <gmpxx.h>

#include <climits>
#include <iomanip>
#include <cstdio>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using std::cout;

static unsigned long long rng_state = 0x9e3779b97f4a7c15ull;
static unsigned long long next() {
  rng_state ^= rng_state << 13;
  rng_state ^= rng_state >> 7;
  rng_state ^= rng_state << 17;
  return rng_state;
}

/* A number of up to `limbs` limbs, with runs of zeros and ones sometimes, either sign. */
static mpz_class random_z(int limbs) {
  int n = (int)(next() % (unsigned)(limbs + 1));
  std::string s;
  int kind = (int)(next() % 4);
  for (int i = 0; i < n; i++) {
    char buf[17];
    unsigned long long w = next();
    if (kind == 1) w = (i % 2) ? ~0ull : 0;
    if (kind == 2 && i > 0) w = (next() & 1) ? ~0ull : 0;
    std::snprintf(buf, sizeof buf, "%016llx", w);
    s += buf;
  }
  mpz_class z = s.empty() ? mpz_class(0) : mpz_class(s, 16);
  if (next() & 1) z = -z;
  return z;
}

static std::vector<mpz_class> operands() {
  std::vector<mpz_class> v;
  long smalls[] = {0, 1, -1, 2, -2, 3, 7, -7, 10, 255, -256, 1000000007};
  for (long s : smalls) v.push_back(s);
  v.push_back(LONG_MAX);
  v.push_back(LONG_MIN);
  v.push_back(ULONG_MAX);
  v.push_back(mpz_class(ULONG_MAX) + 1);
  v.push_back(-(mpz_class(ULONG_MAX) + 1));
  v.push_back(mpz_class(LONG_MIN) - 1);
  v.push_back(mpz_class(1) << 200);
  v.push_back((mpz_class(1) << 200) - 1);
  for (int i = 0; i < 24; i++) v.push_back(random_z(1 + i % 6));
  return v;
}

static int sign(int c) { return (c > 0) - (c < 0); }

static void test_mpz_binary(const std::vector<mpz_class> &v) {
  cout << "== mpz binary\n";
  for (const mpz_class &a : v)
    for (const mpz_class &b : v) {
      cout << (a + b) << ' ' << (a - b) << ' ' << (a * b) << ' ' << (a & b) << ' ' << (a | b)
           << ' ' << (a ^ b) << ' ' << (a == b) << (a != b) << (a < b) << (a <= b) << (a > b)
           << (a >= b) << sign(cmp(a, b));
      if (b != 0) cout << ' ' << (a / b) << ' ' << (a % b);
      cout << '\n';
      mpz_class c = a;
      c += b;
      c *= a;
      c -= b;
      c &= ~b;
      c |= a;
      c ^= b;
      if (b != 0) {
        c %= b;
        c += a;
        c /= b;
      }
      cout << c << '\n';
    }
}

template <class T> static void with_builtin(const mpz_class &a, T b) {
  cout << (a + b) << ' ' << (b + a) << ' ' << (a - b) << ' ' << (b - a) << ' ' << (a * b) << ' '
       << (b * a) << ' ' << (a == b) << (b == a) << (a != b) << (a < b) << (b < a) << (a <= b)
       << (a > b) << (a >= b) << (b >= a) << sign(cmp(a, b)) << sign(cmp(b, a));
  mpz_class tb(b);
  if (tb != 0) cout << ' ' << (a / b) << ' ' << (a % b);
  /* GMP's own classes divide LONG_MIN by -1 in C, which traps: left out. */
  if (a != 0 && mpz_class(b) == b && !(tb == LONG_MIN && a == -1))
    cout << ' ' << (b / a) << ' ' << (b % a);
  mpz_class c = a;
  c += b;
  c -= b;
  c -= b;
  c *= b;
  cout << ' ' << c << '\n';
}

template <class T> static void with_integral(const mpz_class &a, T b) {
  with_builtin(a, b);
  cout << (a & b) << ' ' << (b & a) << ' ' << (a | b) << ' ' << (b ^ a) << '\n';
}

static void test_mpz_builtin(const std::vector<mpz_class> &v) {
  cout << "== mpz with built-in numbers\n";
  long ls[] = {0, 1, -1, 5, -5, 1000, LONG_MAX, LONG_MIN, -12345678901234567L};
  unsigned long us[] = {0, 1, 2, 77, ULONG_MAX, 1UL << 63};
  int is[] = {0, 3, -3, INT_MAX, INT_MIN};
  double ds[] = {0.0, 2.5, -2.5, 0.75, -0.75, 1e20, -3.75e18, 123456.789, 1e300, 4503599627370497.0};
  for (const mpz_class &a : v) {
    for (long b : ls) with_integral(a, b);
    for (unsigned long b : us) with_integral(a, b);
    for (int b : is) with_integral(a, b);
    with_integral(a, (short)-300);
    with_integral(a, (unsigned short)300);
    with_integral(a, (unsigned char)200);
    with_integral(a, (signed char)-100);
    with_integral(a, 9u);
    for (double b : ds) with_builtin(a, b);
    with_builtin(a, 2.5f);
    with_builtin(a, -1e10f);
  }
}

static void test_mpz_unary(const std::vector<mpz_class> &v) {
  cout << "== mpz unary and functions\n";
  for (const mpz_class &a : v) {
    mpz_class b = a, c = a;
    mpz_class d = b++;
    mpz_class e = --c;
    cout << (-a) << ' ' << (+a) << ' ' << (~a) << ' ' << abs(a) << ' ' << sgn(a) << ' ' << b << ' '
         << c << ' ' << d << ' ' << e << ' ' << (++b) << ' ' << (c--) << ' ' << c;
    if (a >= 0) cout << ' ' << sqrt(a);
    cout << '\n';
    for (unsigned s : {0u, 1u, 3u, 63u, 64u, 65u, 130u}) {
      mpz_class f = a, g = a;
      f <<= s;
      g >>= s;
      cout << (a << s) << ' ' << (a >> s) << ' ' << f << ' ' << g << '\n';
    }
    cout << a.get_si() << ' ' << a.get_ui() << ' ' << a.get_d() << ' ' << a.fits_sint_p()
         << a.fits_uint_p() << a.fits_sshort_p() << a.fits_ushort_p() << a.fits_slong_p()
         << a.fits_ulong_p() << '\n';
    for (int base : {2, 3, 8, 10, 16, 36, 62, -16, -36}) cout << a.get_str(base) << ' ';
    cout << a.get_str() << '\n';
  }
  for (size_t i = 0; i + 1 < v.size(); i++) {
    cout << gcd(v[i], v[i + 1]) << ' ' << lcm(v[i], v[i + 1]) << '\n';
  }
  mpz_class x = 5, y = 9;
  swap(x, y);
  std::swap(x, y);
  x.swap(y);
  cout << x << ' ' << y << '\n';
}

static void test_mpz_construct() {
  cout << "== mpz construction and strings\n";
  const char *good[] = {"0", "-0", "123", "-123", "0x1F", "0X1f", "017", "0b101", "  42", "1 2 3",
                        "123456789012345678901234567890123456789"};
  for (const char *s : good) {
    mpz_class a(s);
    cout << a << '\n';
  }
  const char *bad[] = {"", "x", "12a", "0x", "--1", "1-", "0b2", "-"};
  for (const char *s : bad) {
    try {
      mpz_class a(s);
      cout << "no throw " << a << '\n';
    } catch (const std::invalid_argument &) {
      cout << "invalid_argument\n";
    }
    mpz_class b = 7;
    cout << b.set_str(s, 0) << ' ' << b << ' ';
    try {
      b = s;
      cout << "no throw " << b << '\n';
    } catch (const std::invalid_argument &) {
      cout << "invalid_argument " << b << '\n';
    }
  }
  mpz_class h("ff", 16), z("zz", 36), w(std::string("-777"), 8), u(std::string("99"));
  cout << h << ' ' << z << ' ' << w << ' ' << u << '\n';
  mpz_class s;
  cout << s.set_str("abc", 16) << ' ' << s << ' ' << s.set_str(std::string("-101"), 2) << ' ' << s
       << '\n';
  s = std::string("12345");
  cout << s << '\n';
  s = "-0x10";
  cout << s << '\n';
  mpz_t raw;
  mpz_init_set_si(raw, -99);
  mpz_class fromraw(raw);
  mpz_clear(raw);
  cout << fromraw << '\n';
  mpz_class m = 3;
  mpz_add_ui(m.get_mpz_t(), m.get_mpz_t(), 4);
  cout << m << '\n';
  mpz_class lit = 12345678901234567890_mpz;
  cout << lit << ' ' << 0x1f_mpz << ' ' << 3_mpq << '\n';
  mpz_class fd = 1e19, fn = -2.9, ff = 7.5f;
  cout << fd << ' ' << fn << ' ' << ff << '\n';
  fd = 3.99;
  cout << fd << '\n';
  mpz_class mv = std::move(fd);
  cout << mv << '\n';
  mpz_class lst[3] = {1, 2, 3};
  cout << lst[0] + lst[1] + lst[2] << '\n';
  mpz_class tern = (mv > 0) ? mv : 0;
  cout << tern << '\n';
}

static void test_mpz_static() {
  cout << "== factorial, primorial, fibonacci\n";
  for (int n : {0, 1, 2, 5, 20, 21, 100}) {
    cout << mpz_class::factorial(n) << ' ' << factorial(mpz_class(n)) << ' '
         << mpz_class::primorial(n) << ' ' << primorial(mpz_class(n)) << ' '
         << mpz_class::fibonacci(n) << ' ' << fibonacci(mpz_class(n)) << '\n';
  }
  for (int n : {-1, -2, -7, -10}) cout << mpz_class::fibonacci(n) << '\n';
  try {
    cout << mpz_class::factorial(-1) << '\n';
  } catch (const std::domain_error &) {
    cout << "domain_error\n";
  }
  try {
    cout << mpz_class::primorial(mpz_class(-5)) << '\n';
  } catch (const std::domain_error &) {
    cout << "domain_error\n";
  }
}

static std::vector<mpq_class> rationals() {
  std::vector<mpq_class> v;
  v.push_back(0);
  v.push_back(1);
  v.push_back(-1);
  v.push_back(mpq_class(1, 3));
  v.push_back(mpq_class(-22, 7));
  v.push_back(mpq_class(mpz_class(1) << 70, 3));
  v.push_back(0.375);
  v.push_back(-1e-5);
  for (int i = 0; i < 12; i++) {
    mpz_class n = random_z(3), d = abs(random_z(3)) + 1;
    mpq_class q(n, d);
    q.canonicalize();
    v.push_back(q);
  }
  return v;
}

static void test_mpq(const std::vector<mpq_class> &v, const std::vector<mpz_class> &zs) {
  cout << "== mpq\n";
  for (const mpq_class &a : v) {
    for (const mpq_class &b : v) {
      cout << (a + b) << ' ' << (a - b) << ' ' << (a * b) << ' ' << (a == b) << (a != b)
           << (a < b) << (a <= b) << (a > b) << (a >= b) << sign(cmp(a, b));
      if (b != 0) cout << ' ' << (a / b);
      mpq_class c = a;
      c += b;
      c *= a;
      c -= b;
      if (b != 0) c /= b;
      cout << ' ' << c << '\n';
    }
    for (size_t i = 0; i < zs.size(); i += 3) {
      const mpz_class &z = zs[i];
      cout << (a + z) << ' ' << (z - a) << ' ' << (a * z) << ' ' << (a == z) << (z == a)
           << (a < z) << (z < a) << (a >= z) << sign(cmp(a, z)) << sign(cmp(z, a));
      if (z != 0) cout << ' ' << (a / z);
      if (a != 0) cout << ' ' << (z / a);
      cout << '\n';
    }
    for (long b : {0L, 1L, -3L, LONG_MAX, LONG_MIN}) {
      cout << (a + b) << ' ' << (b - a) << ' ' << (a * b) << ' ' << (a == b) << (a < b)
           << (b < a) << (a >= b) << sign(cmp(a, b)) << sign(cmp(b, a));
      if (b != 0) cout << ' ' << (a / b);
      cout << '\n';
    }
    for (unsigned long b : {2UL, ULONG_MAX}) cout << (a + b) << ' ' << (a < b) << (b < a) << '\n';
    for (double b : {0.0, 0.5, -0.1, 1e10, 1.0 / 3}) {
      cout << (a + b) << ' ' << (a * b) << ' ' << (a == b) << (a < b) << (b < a) << (a >= b)
           << sign(cmp(a, b)) << '\n';
    }
    mpq_class b = a, c = a;
    mpq_class d = b++;
    cout << (-a) << ' ' << (+a) << ' ' << abs(a) << ' ' << sgn(a) << ' ' << b << ' ' << d << ' '
         << (--c) << ' ' << (a << 5) << ' ' << (a >> 5) << ' ' << a.get_d() << ' '
         << a.get_num() << ' ' << a.get_den() << '\n';
    c <<= 3;
    cout << c << ' ';
    c >>= 10;
    cout << c << '\n';
    for (int base : {2, 10, 16, 36, -16}) cout << a.get_str(base) << ' ';
    cout << a.get_str() << '\n';
    mpz_class t(a);
    cout << t << '\n';
  }
  mpq_class q(6, 4);
  cout << q.get_num() << '/' << q.get_den() << ' ';
  q.canonicalize();
  cout << q << '\n';
  q.get_num() = 10;
  q.get_den() *= 3;
  cout << q << ' ';
  q.canonicalize();
  cout << q << ' ' << mpz_class(q.get_num_mpz_t()) << ' ' << mpz_class(q.get_den_mpz_t()) << '\n';
  const char *qs[] = {"1/3", "-6/4", "0x10/3", "7", "-0", "5/0x2"};
  for (const char *s : qs) {
    mpq_class r(s);
    cout << r.get_num() << '/' << r.get_den() << ' ';
    r.canonicalize();
    cout << r << '\n';
  }
  for (const char *s : {"", "1/", "/3", "a/b", "1//2"}) {
    try {
      mpq_class r(s);
      cout << "no throw\n";
    } catch (const std::invalid_argument &) {
      cout << "invalid_argument\n";
    }
  }
  mpq_class h("ff/11", 16), w(std::string("-10/4"), 10), e;
  cout << h << ' ' << w << ' ' << e.set_str("3/9", 10) << ' ' << e << '\n';
  e = "22/8";
  cout << e << ' ';
  e = std::string("-1/2");
  cout << e << ' ';
  e = mpz_class(17);
  cout << e << ' ';
  e = 2.75;
  cout << e << ' ';
  e = -4;
  cout << e << '\n';
  mpq_class x(1, 2), y(2, 3);
  swap(x, y);
  std::swap(x, y);
  x.swap(y);
  cout << x << ' ' << y << ' ' << mpq_class(mpz_class(4), mpz_class(6)) << ' ' << mpq_class(3u, 9L)
       << '\n';
  mpq_t raw;
  mpq_init(raw);
  mpq_set_si(raw, -5, 7);
  mpq_class fromraw(raw);
  mpq_clear(raw);
  cout << fromraw << '\n';
}

static void test_output(const std::vector<mpz_class> &v, const std::vector<mpq_class> &qs) {
  cout << "== stream output\n";
  std::ios_base::fmtflags bases[] = {std::ios_base::dec, std::ios_base::hex, std::ios_base::oct,
                                     std::ios_base::fmtflags(0)};
  std::ios_base::fmtflags adjusts[] = {std::ios_base::fmtflags(0), std::ios_base::left,
                                       std::ios_base::right, std::ios_base::internal};
  std::vector<mpz_class> zs(v.begin(), v.begin() + 22);
  for (std::ios_base::fmtflags base : bases)
    for (int extra = 0; extra < 8; extra++)
      for (std::ios_base::fmtflags adj : adjusts)
        for (int width : {0, 3, 40}) {
          std::ios_base::fmtflags f = base | adj;
          if (extra & 1) f |= std::ios_base::showbase;
          if (extra & 2) f |= std::ios_base::showpos;
          if (extra & 4) f |= std::ios_base::uppercase;
          std::ostringstream o;
          for (const mpz_class &a : zs) {
            o.flags(f);
            o.fill(width == 40 ? '*' : ' ');
            o.width(width);
            o << a;
            o << '|';
            o.width(width);
            o << a.get_mpz_t() << '|';
          }
          for (const mpq_class &q : qs) {
            o.flags(f);
            o.width(width);
            o << q << '|';
            o.width(width);
            o << q.get_mpq_t() << '|';
          }
          cout << o.str() << '\n';
        }
  std::ostringstream o;
  o << mpz_class(5) << std::setw(6) << mpz_class(-7) << mpz_class(8) << '\n';
  cout << o.str();
}

static void test_input() {
  cout << "== stream input\n";
  const char *inputs[] = {"123", "  -456 rest", "+77", "0x1f", "0X1F", "-0x1fg", "017", "0b101",
                          "019", "ff", "FFz", "-", "+", "", "   ", "x", "0", "-0", "00012",
                          "1/3", "-6/4 next", "10/", "7/x", "0x10/0x3", "5 /3", "12345678901234567890123"};
  std::ios_base::fmtflags bases[] = {std::ios_base::dec, std::ios_base::hex, std::ios_base::oct,
                                     std::ios_base::fmtflags(0)};
  for (std::ios_base::fmtflags base : bases)
    for (const char *s : inputs) {
      {
        std::istringstream in(s);
        in.flags(base);
        mpz_class z = 99;
        in >> z;
        std::string rest;
        bool ok = !in.fail(), eof = in.eof();
        in.clear();
        std::getline(in, rest);
        cout << '[' << s << "] z " << ok << eof << ' ' << z << " rest[" << rest << "]\n";
      }
      {
        std::istringstream in(s);
        in.flags(base);
        mpq_class q = 99;
        in >> q;
        std::string rest;
        bool ok = !in.fail(), eof = in.eof();
        in.clear();
        std::getline(in, rest);
        cout << '[' << s << "] q " << ok << eof << ' ' << q << " rest[" << rest << "]\n";
      }
    }
  std::istringstream in("1 2 -3 4/6 5");
  mpz_class a, b, c;
  mpq_class d;
  mpz_t e;
  mpz_init(e);
  in >> a >> b >> c >> d >> e;
  cout << a << ' ' << b << ' ' << c << ' ' << d << ' ' << e << '\n';
  mpz_clear(e);
  std::istringstream in2("8/12");
  mpq_t f;
  mpq_init(f);
  in2 >> f;
  cout << mpz_class(mpq_numref(f)) << '/' << mpz_class(mpq_denref(f)) << '\n';
  mpq_clear(f);
  std::istringstream in3("  42");
  in3 >> std::noskipws;
  mpz_class g = 5;
  in3 >> g;
  cout << in3.fail() << ' ' << g << '\n';
}

static void test_limits_hash() {
  bool ok_hash = true;
  (void)ok_hash;
  cout << "== numeric_limits\n";
  typedef std::numeric_limits<mpz_class> lz;
  typedef std::numeric_limits<mpq_class> lq;
  cout << lz::is_specialized << lz::is_signed << lz::is_integer << lz::is_exact << lz::radix
       << lz::is_bounded << lz::is_modulo << lz::has_infinity << ' ' << lz::digits << '\n';
  cout << lq::is_specialized << lq::is_signed << lq::is_integer << lq::is_exact << lq::radix
       << lq::is_bounded << lq::is_modulo << lq::has_infinity << ' ' << lq::digits << '\n';
#ifdef LMPN_H
  /* std::hash is lmpn's addition: GMP 6.3's classes have none. */
  std::hash<mpz_class> hz;
  std::hash<mpq_class> hq;
  mpz_class a("123456789012345678901234567890"), b = a * 1;
  mpq_class p(1, 3), q("2/6");
  q.canonicalize();
  ok_hash = (hz(a) == hz(b)) && (hq(p) == hq(q));
  std::unordered_set<mpz_class> set;
  for (int i = 0; i < 100; i++) set.insert(mpz_class(i % 37) << 100);
  ok_hash = ok_hash && set.size() == 37;
  if (!ok_hash) cout << "std::hash failed\n";
#endif
}

/* Random numbers are lmpn's own, so only their properties are printed. */
static void test_random() {
  cout << "== gmp_randclass\n";
  gmp_randclass r1(gmp_randinit_default), r2(gmp_randinit_mt);
  gmp_randclass r3(gmp_randinit_lc_2exp_size, 32);
  gmp_randclass r4(gmp_randinit_lc_2exp, mpz_class(1103515245), 12345, 32);
  r1.seed(42);
  r2.seed(mpz_class(42));
  bool ok = true;
  mpz_class n("1000000000000000000000000000");
  for (gmp_randclass *r : {&r1, &r2, &r3, &r4}) {
    for (int i = 0; i < 200; i++) {
      mpz_class a = r->get_z_bits(100), b = r->get_z_bits(mpz_class(70)), c = r->get_z_range(n);
      ok = ok && a >= 0 && a < (mpz_class(1) << 100) && b >= 0 && b < (mpz_class(1) << 70) &&
           c >= 0 && c < n;
    }
  }
  r1.seed(7);
  mpz_class x = r1.get_z_bits(64);
  r1.seed(7);
  ok = ok && x == r1.get_z_bits(64);
  cout << ok << '\n';
  try {
    gmp_randclass r5(gmp_randinit_lc_2exp_size, 1000);
    cout << "no throw\n";
  } catch (const std::length_error &) {
    cout << "length_error\n";
  }
}

int main() {
  cout << "start\n";
  std::vector<mpz_class> v = operands();
  test_mpz_construct();
  test_mpz_binary(v);
  test_mpz_builtin(v);
  test_mpz_unary(v);
  test_mpz_static();
  std::vector<mpq_class> qs = rationals();
  test_mpq(qs, v);
  test_output(v, qs);
  test_input();
  test_limits_hash();
  test_random();
  return 0;
}
