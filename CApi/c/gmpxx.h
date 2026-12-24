/*
 * Copyright © 2026 François G. Dorais. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * lmpn's C++ classes: mpz_class, mpq_class and gmp_randclass, source-compatible with the classes
 * of GMP's <gmpxx.h> as GMP's manual documents them, over lmpn's C functions (lmpn.h). Written
 * from the manual, not from GMP's header. Header-only: a program needs liblmpn.a and nothing like
 * GMP's libgmpxx. Needs C++11.
 *
 * Differences from GMP's classes:
 * - No mpf_class (lmpn has no mpf_t), so no get_f, no floor, ceil, trunc or hypot, and no _mpf.
 * - Operators return values, not GMP's expression templates. Code that writes `auto e = a + b`
 *   gets an mpz_class (with GMP, an expression that refers to a and b), and code that names
 *   GMP's internal types (__gmp_expr and the like) does not compile.
 * - The stream operators for mpz_t and mpq_t (GMP declares them in <gmp.h> and defines them in
 *   libgmpxx) are here, so a program that prints an mpz_t with << must include this header.
 * - Operands may also be long long and unsigned long long (GMP's classes reject them), which
 *   fit in a long on the LP64 platforms lmpn supports.
 * - What lmpn's C functions do differently (CApi/README.md) applies here too: for instance
 *   division by zero gives 0 where GMP traps.
 */
#ifndef LMPN_GMPXX_H
#define LMPN_GMPXX_H

#include <cctype>
#include <cstddef>
#include <cstdlib>
#include <functional>
#include <istream>
#include <limits>
#include <ostream>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <utility>

#include "lmpn.h"

#define __GMPXX_USE_CXX11 1

class mpz_class;
class mpq_class;

namespace lmpn_detail {

/* The built-in arithmetic types that the classes take as operands (not bool, as in GMP). */
template <class T> struct is_builtin
    : std::integral_constant<bool, (std::is_integral<T>::value && !std::is_same<T, bool>::value &&
                                    sizeof(T) <= sizeof(long)) ||
                                       std::is_floating_point<T>::value> {};
#define LMPN_IF_BUILTIN(T) typename std::enable_if<lmpn_detail::is_builtin<T>::value, int>::type = 0

/* A string from lmpn (malloc'ed), released. */
inline std::string take(char *s) {
  std::string r(s);
  std::free(s);
  return r;
}

[[noreturn]] inline void invalid(const char *what) { throw std::invalid_argument(what); }

}  // namespace lmpn_detail

/* ---------------------------------------------------------------------------------------- */
/* mpz_class                                                                                */

class mpz_class {
  mpz_t mp;

  template <class T> void set_builtin(T v) {
    if (std::is_floating_point<T>::value) mpz_set_d(mp, (double)v);
    else if (std::is_signed<T>::value) mpz_set_si(mp, (long)v);
    else mpz_set_ui(mp, (unsigned long)v);
  }

public:
  mpz_class() { mpz_init(mp); }
  mpz_class(const mpz_class &a) { mpz_init_set(mp, a.mp); }
  mpz_class(mpz_class &&a) noexcept {
    mpz_init(mp);
    mpz_swap(mp, a.mp);
  }
  template <class T, LMPN_IF_BUILTIN(T)> mpz_class(T v) {
    mpz_init(mp);
    set_builtin(v);
  }
  explicit mpz_class(mpz_srcptr z) { mpz_init_set(mp, z); }
  explicit mpz_class(const mpq_class &q);
  explicit mpz_class(const char *s, int base = 0) {
    if (mpz_init_set_str(mp, s, base) != 0) {
      mpz_clear(mp);
      lmpn_detail::invalid("mpz_set_str");
    }
  }
  explicit mpz_class(const std::string &s, int base = 0) : mpz_class(s.c_str(), base) {}
  ~mpz_class() { mpz_clear(mp); }

  mpz_class &operator=(const mpz_class &a) {
    mpz_set(mp, a.mp);
    return *this;
  }
  mpz_class &operator=(mpz_class &&a) noexcept {
    mpz_swap(mp, a.mp);
    return *this;
  }
  template <class T, LMPN_IF_BUILTIN(T)> mpz_class &operator=(T v) {
    set_builtin(v);
    return *this;
  }
  mpz_class &operator=(const char *s) {
    if (mpz_set_str(mp, s, 0) != 0) lmpn_detail::invalid("mpz_set_str");
    return *this;
  }
  mpz_class &operator=(const std::string &s) { return *this = s.c_str(); }

  mpz_ptr get_mpz_t() { return mp; }
  mpz_srcptr get_mpz_t() const { return mp; }

  int set_str(const char *s, int base) { return mpz_set_str(mp, s, base); }
  int set_str(const std::string &s, int base) { return mpz_set_str(mp, s.c_str(), base); }
  std::string get_str(int base = 10) const {
    return lmpn_detail::take(mpz_get_str(NULL, base, mp));
  }
  long get_si() const { return mpz_get_si(mp); }
  unsigned long get_ui() const { return mpz_get_ui(mp); }
  double get_d() const { return mpz_get_d(mp); }
  bool fits_sint_p() const { return mpz_fits_sint_p(mp); }
  bool fits_uint_p() const { return mpz_fits_uint_p(mp); }
  bool fits_sshort_p() const { return mpz_fits_sshort_p(mp); }
  bool fits_ushort_p() const { return mpz_fits_ushort_p(mp); }
  bool fits_slong_p() const { return mpz_fits_slong_p(mp); }
  bool fits_ulong_p() const { return mpz_fits_ulong_p(mp); }
  void swap(mpz_class &a) noexcept { mpz_swap(mp, a.mp); }

  /* Compound assignments, by the binary operators below. */
  template <class U> mpz_class &operator+=(const U &b);
  template <class U> mpz_class &operator-=(const U &b);
  template <class U> mpz_class &operator*=(const U &b);
  template <class U> mpz_class &operator/=(const U &b);
  template <class U> mpz_class &operator%=(const U &b);
  template <class U> mpz_class &operator&=(const U &b);
  template <class U> mpz_class &operator|=(const U &b);
  template <class U> mpz_class &operator^=(const U &b);
  mpz_class &operator<<=(mp_bitcnt_t n) {
    mpz_mul_2exp(mp, mp, n);
    return *this;
  }
  mpz_class &operator>>=(mp_bitcnt_t n) {
    mpz_fdiv_q_2exp(mp, mp, n);
    return *this;
  }
  mpz_class &operator++() {
    mpz_add_ui(mp, mp, 1);
    return *this;
  }
  mpz_class &operator--() {
    mpz_sub_ui(mp, mp, 1);
    return *this;
  }
  mpz_class operator++(int) {
    mpz_class r(*this);
    ++*this;
    return r;
  }
  mpz_class operator--(int) {
    mpz_class r(*this);
    --*this;
    return r;
  }

  /* GMP 6.2's static forms of the functions below. */
  template <class T> static mpz_class factorial(const T &n);
  template <class T> static mpz_class primorial(const T &n);
  template <class T> static mpz_class fibonacci(const T &n);
};

/* Binary operators. Each takes two mpz_class, or an mpz_class and a built-in number, which is
   first made an mpz_class (a double is truncated, as in GMP); the comparisons are exact. */

namespace lmpn_detail {

template <class T> inline void add_builtin(mpz_ptr r, mpz_srcptr a, T b) {
  if (std::is_floating_point<T>::value) mpz_add(r, a, mpz_class(b).get_mpz_t());
  else if (std::is_signed<T>::value && (long)b < 0) mpz_sub_ui(r, a, -(unsigned long)(long)b);
  else mpz_add_ui(r, a, (unsigned long)b);
}
template <class T> inline void sub_builtin(mpz_ptr r, mpz_srcptr a, T b) {
  if (std::is_floating_point<T>::value) mpz_sub(r, a, mpz_class(b).get_mpz_t());
  else if (std::is_signed<T>::value && (long)b < 0) mpz_add_ui(r, a, -(unsigned long)(long)b);
  else mpz_sub_ui(r, a, (unsigned long)b);
}
template <class T> inline void mul_builtin(mpz_ptr r, mpz_srcptr a, T b) {
  if (std::is_floating_point<T>::value) mpz_mul(r, a, mpz_class(b).get_mpz_t());
  else if (std::is_signed<T>::value) mpz_mul_si(r, a, (long)b);
  else mpz_mul_ui(r, a, (unsigned long)b);
}
template <class T> inline int cmp_builtin(mpz_srcptr a, T b) {
  if (std::is_floating_point<T>::value) return mpz_cmp_d(a, (double)b);
  if (std::is_signed<T>::value) return mpz_cmp_si(a, (long)b);
  return mpz_cmp_ui(a, (unsigned long)b);
}

}  // namespace lmpn_detail

#define LMPN_Z_BINARY(OP, FN)                                                                \
  inline mpz_class operator OP(const mpz_class &a, const mpz_class &b) {                     \
    mpz_class r;                                                                             \
    FN(r.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());                                         \
    return r;                                                                                \
  }                                                                                          \
  template <class T, LMPN_IF_BUILTIN(T)> inline mpz_class operator OP(const mpz_class &a, T b) { \
    return a OP mpz_class(b);                                                                \
  }                                                                                          \
  template <class T, LMPN_IF_BUILTIN(T)> inline mpz_class operator OP(T a, const mpz_class &b) { \
    return mpz_class(a) OP b;                                                                \
  }

LMPN_Z_BINARY(/, mpz_tdiv_q)
LMPN_Z_BINARY(%, mpz_tdiv_r)
LMPN_Z_BINARY(&, mpz_and)
LMPN_Z_BINARY(|, mpz_ior)
LMPN_Z_BINARY(^, mpz_xor)
#undef LMPN_Z_BINARY

inline mpz_class operator+(const mpz_class &a, const mpz_class &b) {
  mpz_class r;
  mpz_add(r.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
  return r;
}
template <class T, LMPN_IF_BUILTIN(T)> inline mpz_class operator+(const mpz_class &a, T b) {
  mpz_class r;
  lmpn_detail::add_builtin(r.get_mpz_t(), a.get_mpz_t(), b);
  return r;
}
template <class T, LMPN_IF_BUILTIN(T)> inline mpz_class operator+(T a, const mpz_class &b) {
  return b + a;
}
inline mpz_class operator-(const mpz_class &a, const mpz_class &b) {
  mpz_class r;
  mpz_sub(r.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
  return r;
}
template <class T, LMPN_IF_BUILTIN(T)> inline mpz_class operator-(const mpz_class &a, T b) {
  mpz_class r;
  lmpn_detail::sub_builtin(r.get_mpz_t(), a.get_mpz_t(), b);
  return r;
}
template <class T, LMPN_IF_BUILTIN(T)> inline mpz_class operator-(T a, const mpz_class &b) {
  mpz_class r;
  lmpn_detail::sub_builtin(r.get_mpz_t(), b.get_mpz_t(), a);
  mpz_neg(r.get_mpz_t(), r.get_mpz_t());
  return r;
}
inline mpz_class operator*(const mpz_class &a, const mpz_class &b) {
  mpz_class r;
  mpz_mul(r.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
  return r;
}
template <class T, LMPN_IF_BUILTIN(T)> inline mpz_class operator*(const mpz_class &a, T b) {
  mpz_class r;
  lmpn_detail::mul_builtin(r.get_mpz_t(), a.get_mpz_t(), b);
  return r;
}
template <class T, LMPN_IF_BUILTIN(T)> inline mpz_class operator*(T a, const mpz_class &b) {
  return b * a;
}

/* Shifts: << multiplies by 2^n, >> divides rounding toward -infinity (mpz_fdiv_q_2exp). */
inline mpz_class operator<<(const mpz_class &a, mp_bitcnt_t n) {
  mpz_class r;
  mpz_mul_2exp(r.get_mpz_t(), a.get_mpz_t(), n);
  return r;
}
inline mpz_class operator>>(const mpz_class &a, mp_bitcnt_t n) {
  mpz_class r;
  mpz_fdiv_q_2exp(r.get_mpz_t(), a.get_mpz_t(), n);
  return r;
}

inline mpz_class operator+(const mpz_class &a) { return a; }
inline mpz_class operator-(const mpz_class &a) {
  mpz_class r;
  mpz_neg(r.get_mpz_t(), a.get_mpz_t());
  return r;
}
inline mpz_class operator~(const mpz_class &a) {
  mpz_class r;
  mpz_com(r.get_mpz_t(), a.get_mpz_t());
  return r;
}

template <class U> inline mpz_class &mpz_class::operator+=(const U &b) { return *this = *this + b; }
template <class U> inline mpz_class &mpz_class::operator-=(const U &b) { return *this = *this - b; }
template <class U> inline mpz_class &mpz_class::operator*=(const U &b) { return *this = *this * b; }
template <class U> inline mpz_class &mpz_class::operator/=(const U &b) { return *this = *this / b; }
template <class U> inline mpz_class &mpz_class::operator%=(const U &b) { return *this = *this % b; }
template <class U> inline mpz_class &mpz_class::operator&=(const U &b) { return *this = *this & b; }
template <class U> inline mpz_class &mpz_class::operator|=(const U &b) { return *this = *this | b; }
template <class U> inline mpz_class &mpz_class::operator^=(const U &b) { return *this = *this ^ b; }

/* cmp: negative, zero or positive, as a < b, a = b or a > b. */
inline int cmp(const mpz_class &a, const mpz_class &b) { return mpz_cmp(a.get_mpz_t(), b.get_mpz_t()); }
template <class T, LMPN_IF_BUILTIN(T)> inline int cmp(const mpz_class &a, T b) {
  return lmpn_detail::cmp_builtin(a.get_mpz_t(), b);
}
template <class T, LMPN_IF_BUILTIN(T)> inline int cmp(T a, const mpz_class &b) {
  int c = lmpn_detail::cmp_builtin(b.get_mpz_t(), a);
  return c > 0 ? -1 : c < 0;
}

#define LMPN_Z_COMPARE(OP)                                                                   \
  inline bool operator OP(const mpz_class &a, const mpz_class &b) { return cmp(a, b) OP 0; } \
  template <class T, LMPN_IF_BUILTIN(T)> inline bool operator OP(const mpz_class &a, T b) {  \
    return cmp(a, b) OP 0;                                                                   \
  }                                                                                          \
  template <class T, LMPN_IF_BUILTIN(T)> inline bool operator OP(T a, const mpz_class &b) {  \
    return cmp(a, b) OP 0;                                                                   \
  }
LMPN_Z_COMPARE(==)
LMPN_Z_COMPARE(!=)
LMPN_Z_COMPARE(<)
LMPN_Z_COMPARE(<=)
LMPN_Z_COMPARE(>)
LMPN_Z_COMPARE(>=)
#undef LMPN_Z_COMPARE

/* Functions */
inline mpz_class abs(const mpz_class &a) {
  mpz_class r;
  mpz_abs(r.get_mpz_t(), a.get_mpz_t());
  return r;
}
inline int sgn(const mpz_class &a) { return mpz_sgn(a.get_mpz_t()); }
inline mpz_class sqrt(const mpz_class &a) {
  mpz_class r;
  mpz_sqrt(r.get_mpz_t(), a.get_mpz_t());
  return r;
}
inline mpz_class gcd(const mpz_class &a, const mpz_class &b) {
  mpz_class r;
  mpz_gcd(r.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
  return r;
}
inline mpz_class lcm(const mpz_class &a, const mpz_class &b) {
  mpz_class r;
  mpz_lcm(r.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
  return r;
}
inline void swap(mpz_class &a, mpz_class &b) noexcept { a.swap(b); }

namespace lmpn_detail {
/* The argument of factorial, primorial and fibonacci: an unsigned long, or std::domain_error
   when negative and std::bad_alloc when too large, as in GMP. */
inline unsigned long comb_arg(const mpz_class &n, const char *what) {
  if (sgn(n) < 0) throw std::domain_error(what);
  if (!n.fits_ulong_p()) throw std::bad_alloc();
  return n.get_ui();
}
template <class T, LMPN_IF_BUILTIN(T)> inline unsigned long comb_arg(T n, const char *what) {
  if (n < 0) throw std::domain_error(what);
  if (std::is_floating_point<T>::value) return comb_arg(mpz_class(n), what);
  return (unsigned long)n;
}
}  // namespace lmpn_detail

template <class T> inline mpz_class factorial(const T &n) {
  mpz_class r;
  mpz_fac_ui(r.get_mpz_t(), lmpn_detail::comb_arg(n, "factorial(negative)"));
  return r;
}
template <class T> inline mpz_class primorial(const T &n) {
  mpz_class r;
  mpz_primorial_ui(r.get_mpz_t(), lmpn_detail::comb_arg(n, "primorial(negative)"));
  return r;
}
/* F(-n) = (-1)^(n+1) F(n), as in GMP 6.2's fibonacci. */
template <class T> inline mpz_class fibonacci(const T &n) {
  mpz_class m(n), r;
  bool neg = sgn(m) < 0;
  if (neg) m = -m;
  if (!m.fits_ulong_p()) throw std::bad_alloc();
  unsigned long k = m.get_ui();
  mpz_fib_ui(r.get_mpz_t(), k);
  if (neg && k % 2 == 0) r = -r;
  return r;
}
template <class T> inline mpz_class mpz_class::factorial(const T &n) { return ::factorial(n); }
template <class T> inline mpz_class mpz_class::primorial(const T &n) { return ::primorial(n); }
template <class T> inline mpz_class mpz_class::fibonacci(const T &n) { return ::fibonacci(n); }

/* ---------------------------------------------------------------------------------------- */
/* mpq_class                                                                                */

class mpq_class {
  mpq_t mp;

  template <class T> void set_builtin(T v) {
    if (std::is_floating_point<T>::value) mpq_set_d(mp, (double)v);
    else if (std::is_signed<T>::value) mpq_set_si(mp, (long)v, 1);
    else mpq_set_ui(mp, (unsigned long)v, 1);
  }
  template <class T> static mpz_class as_z(const T &v) { return mpz_class(v); }

public:
  mpq_class() { mpq_init(mp); }
  mpq_class(const mpq_class &a) {
    mpq_init(mp);
    mpq_set(mp, a.mp);
  }
  mpq_class(mpq_class &&a) noexcept {
    mpq_init(mp);
    mpq_swap(mp, a.mp);
  }
  mpq_class(const mpz_class &a) {
    mpq_init(mp);
    mpq_set_z(mp, a.get_mpz_t());
  }
  template <class T, LMPN_IF_BUILTIN(T)> mpq_class(T v) {
    mpq_init(mp);
    set_builtin(v);
  }
  /* num/den as given: call canonicalize() unless they are in lowest terms with den > 0. */
  template <class N, class D,
            typename std::enable_if<(lmpn_detail::is_builtin<N>::value ||
                                     std::is_same<N, mpz_class>::value) &&
                                        (lmpn_detail::is_builtin<D>::value ||
                                         std::is_same<D, mpz_class>::value),
                                    int>::type = 0>
  mpq_class(const N &num, const D &den) {
    mpq_init(mp);
    mpz_set(mpq_numref(mp), as_z(num).get_mpz_t());
    mpz_set(mpq_denref(mp), as_z(den).get_mpz_t());
  }
  explicit mpq_class(mpq_srcptr q) {
    mpq_init(mp);
    mpq_set(mp, q);
  }
  explicit mpq_class(const char *s, int base = 0) {
    mpq_init(mp);
    if (mpq_set_str(mp, s, base) != 0) {
      mpq_clear(mp);
      lmpn_detail::invalid("mpq_set_str");
    }
  }
  explicit mpq_class(const std::string &s, int base = 0) : mpq_class(s.c_str(), base) {}
  ~mpq_class() { mpq_clear(mp); }

  mpq_class &operator=(const mpq_class &a) {
    mpq_set(mp, a.mp);
    return *this;
  }
  mpq_class &operator=(mpq_class &&a) noexcept {
    mpq_swap(mp, a.mp);
    return *this;
  }
  mpq_class &operator=(const mpz_class &a) {
    mpq_set_z(mp, a.get_mpz_t());
    return *this;
  }
  template <class T, LMPN_IF_BUILTIN(T)> mpq_class &operator=(T v) {
    set_builtin(v);
    return *this;
  }
  mpq_class &operator=(const char *s) {
    if (mpq_set_str(mp, s, 0) != 0) lmpn_detail::invalid("mpq_set_str");
    return *this;
  }
  mpq_class &operator=(const std::string &s) { return *this = s.c_str(); }

  mpq_ptr get_mpq_t() { return mp; }
  mpq_srcptr get_mpq_t() const { return mp; }
  /* The numerator and denominator themselves, as in GMP: changing them changes the number. */
  mpz_class &get_num() { return reinterpret_cast<mpz_class &>(*mpq_numref(mp)); }
  const mpz_class &get_num() const { return reinterpret_cast<const mpz_class &>(*mpq_numref(mp)); }
  mpz_class &get_den() { return reinterpret_cast<mpz_class &>(*mpq_denref(mp)); }
  const mpz_class &get_den() const { return reinterpret_cast<const mpz_class &>(*mpq_denref(mp)); }
  mpz_ptr get_num_mpz_t() { return mpq_numref(mp); }
  mpz_srcptr get_num_mpz_t() const { return mpq_numref(mp); }
  mpz_ptr get_den_mpz_t() { return mpq_denref(mp); }
  mpz_srcptr get_den_mpz_t() const { return mpq_denref(mp); }

  void canonicalize() { mpq_canonicalize(mp); }
  int set_str(const char *s, int base) { return mpq_set_str(mp, s, base); }
  int set_str(const std::string &s, int base) { return mpq_set_str(mp, s.c_str(), base); }
  std::string get_str(int base = 10) const {
    return lmpn_detail::take(mpq_get_str(NULL, base, mp));
  }
  double get_d() const { return mpq_get_d(mp); }
  void swap(mpq_class &a) noexcept { mpq_swap(mp, a.mp); }

  template <class U> mpq_class &operator+=(const U &b);
  template <class U> mpq_class &operator-=(const U &b);
  template <class U> mpq_class &operator*=(const U &b);
  template <class U> mpq_class &operator/=(const U &b);
  mpq_class &operator<<=(mp_bitcnt_t n) {
    mpq_mul_2exp(mp, mp, n);
    return *this;
  }
  mpq_class &operator>>=(mp_bitcnt_t n) {
    mpq_div_2exp(mp, mp, n);
    return *this;
  }
  mpq_class &operator++() { return *this += 1; }
  mpq_class &operator--() { return *this -= 1; }
  mpq_class operator++(int) {
    mpq_class r(*this);
    ++*this;
    return r;
  }
  mpq_class operator--(int) {
    mpq_class r(*this);
    --*this;
    return r;
  }
};

inline mpz_class::mpz_class(const mpq_class &q) {
  mpz_init(mp);
  mpz_set_q(mp, q.get_mpq_t());
}

/* Binary operators of mpq_class: an mpz_class or a built-in number (a double exactly) is first
   made an mpq_class. */
#define LMPN_Q_BINARY(OP, FN)                                                                \
  inline mpq_class operator OP(const mpq_class &a, const mpq_class &b) {                     \
    mpq_class r;                                                                             \
    FN(r.get_mpq_t(), a.get_mpq_t(), b.get_mpq_t());                                         \
    return r;                                                                                \
  }                                                                                          \
  template <class T, LMPN_IF_BUILTIN(T)> inline mpq_class operator OP(const mpq_class &a, T b) { \
    return a OP mpq_class(b);                                                                \
  }                                                                                          \
  template <class T, LMPN_IF_BUILTIN(T)> inline mpq_class operator OP(T a, const mpq_class &b) { \
    return mpq_class(a) OP b;                                                                \
  }
LMPN_Q_BINARY(+, mpq_add)
LMPN_Q_BINARY(-, mpq_sub)
LMPN_Q_BINARY(*, mpq_mul)
LMPN_Q_BINARY(/, mpq_div)
#undef LMPN_Q_BINARY

inline mpq_class operator<<(const mpq_class &a, mp_bitcnt_t n) {
  mpq_class r;
  mpq_mul_2exp(r.get_mpq_t(), a.get_mpq_t(), n);
  return r;
}
inline mpq_class operator>>(const mpq_class &a, mp_bitcnt_t n) {
  mpq_class r;
  mpq_div_2exp(r.get_mpq_t(), a.get_mpq_t(), n);
  return r;
}
inline mpq_class operator+(const mpq_class &a) { return a; }
inline mpq_class operator-(const mpq_class &a) {
  mpq_class r;
  mpq_neg(r.get_mpq_t(), a.get_mpq_t());
  return r;
}

template <class U> inline mpq_class &mpq_class::operator+=(const U &b) { return *this = *this + b; }
template <class U> inline mpq_class &mpq_class::operator-=(const U &b) { return *this = *this - b; }
template <class U> inline mpq_class &mpq_class::operator*=(const U &b) { return *this = *this * b; }
template <class U> inline mpq_class &mpq_class::operator/=(const U &b) { return *this = *this / b; }

inline int cmp(const mpq_class &a, const mpq_class &b) { return mpq_cmp(a.get_mpq_t(), b.get_mpq_t()); }
inline int cmp(const mpq_class &a, const mpz_class &b) { return mpq_cmp_z(a.get_mpq_t(), b.get_mpz_t()); }
inline int cmp(const mpz_class &a, const mpq_class &b) {
  int c = mpq_cmp_z(b.get_mpq_t(), a.get_mpz_t());
  return c > 0 ? -1 : c < 0;
}
template <class T, LMPN_IF_BUILTIN(T)> inline int cmp(const mpq_class &a, T b) {
  if (std::is_floating_point<T>::value) return cmp(a, mpq_class(b));
  if (std::is_signed<T>::value) return mpq_cmp_si(a.get_mpq_t(), (long)b, 1);
  return mpq_cmp_ui(a.get_mpq_t(), (unsigned long)b, 1);
}
template <class T, LMPN_IF_BUILTIN(T)> inline int cmp(T a, const mpq_class &b) {
  int c = cmp(b, a);
  return c > 0 ? -1 : c < 0;
}

#define LMPN_Q_COMPARE(OP)                                                                   \
  inline bool operator OP(const mpq_class &a, const mpq_class &b) { return cmp(a, b) OP 0; } \
  inline bool operator OP(const mpq_class &a, const mpz_class &b) { return cmp(a, b) OP 0; } \
  inline bool operator OP(const mpz_class &a, const mpq_class &b) { return cmp(a, b) OP 0; } \
  template <class T, LMPN_IF_BUILTIN(T)> inline bool operator OP(const mpq_class &a, T b) {  \
    return cmp(a, b) OP 0;                                                                   \
  }                                                                                          \
  template <class T, LMPN_IF_BUILTIN(T)> inline bool operator OP(T a, const mpq_class &b) {  \
    return cmp(a, b) OP 0;                                                                   \
  }
LMPN_Q_COMPARE(!=)
LMPN_Q_COMPARE(<)
LMPN_Q_COMPARE(<=)
LMPN_Q_COMPARE(>)
LMPN_Q_COMPARE(>=)
#undef LMPN_Q_COMPARE
inline bool operator==(const mpq_class &a, const mpq_class &b) {
  return mpq_equal(a.get_mpq_t(), b.get_mpq_t()) != 0;
}
inline bool operator==(const mpq_class &a, const mpz_class &b) { return cmp(a, b) == 0; }
inline bool operator==(const mpz_class &a, const mpq_class &b) { return cmp(a, b) == 0; }
template <class T, LMPN_IF_BUILTIN(T)> inline bool operator==(const mpq_class &a, T b) {
  return cmp(a, b) == 0;
}
template <class T, LMPN_IF_BUILTIN(T)> inline bool operator==(T a, const mpq_class &b) {
  return cmp(a, b) == 0;
}

inline mpq_class abs(const mpq_class &a) {
  mpq_class r;
  mpq_abs(r.get_mpq_t(), a.get_mpq_t());
  return r;
}
inline int sgn(const mpq_class &a) { return mpq_sgn(a.get_mpq_t()); }
inline void swap(mpq_class &a, mpq_class &b) noexcept { a.swap(b); }

/* ---------------------------------------------------------------------------------------- */
/* Streams. Output follows the stream's flags as for built-in integers: the base from dec, hex
   or oct, showbase, showpos, uppercase, width, fill and left, right or internal adjustment.
   Input skips white space (with skipws) and takes a sign and digits in the base of the flags,
   without prefix, or with none of dec, hex and oct set, in the base given by a prefix (0x or 0X
   for 16, 0 for 8); it sets failbit when there are no digits. A rational number is digits,
   optionally followed by '/' and digits. */

namespace lmpn_detail {

inline int stream_base(std::ios_base::fmtflags f) {
  switch (f & std::ios_base::basefield) {
  case std::ios_base::hex: return 16;
  case std::ios_base::oct: return 8;
  case std::ios_base::dec: return 10;
  default: return 10;
  }
}

/* sign + prefix + digits of |z|, the prefix for showbase as by C's '#' flag. */
inline std::string format_z(mpz_srcptr z, std::ios_base::fmtflags f, bool sign, size_t &body) {
  int base = stream_base(f);
  bool upper = (f & std::ios_base::uppercase) != 0;
  mpz_class a(z);
  std::string digits = abs(a).get_str(upper && base == 16 ? -16 : base);
  std::string head;
  if (sgn(a) < 0) head = "-";
  else if (sign && (f & std::ios_base::showpos)) head = "+";
  if (f & std::ios_base::showbase) {
    if (base == 16) head += upper ? "0X" : "0x";
    else if (base == 8 && digits[0] != '0') head += "0";
  }
  body = head.size();
  return head + digits;
}

inline std::ostream &pad(std::ostream &o, const std::string &s, size_t head) {
  std::streamsize w = o.width(0);
  if (w <= (std::streamsize)s.size()) return o.write(s.data(), (std::streamsize)s.size());
  std::string fill((size_t)w - s.size(), o.fill());
  std::ios_base::fmtflags adj = o.flags() & std::ios_base::adjustfield;
  if (adj == std::ios_base::left) return o << s << fill;
  if (adj == std::ios_base::internal) return o << s.substr(0, head) << fill << s.substr(head);
  return o << fill << s;
}

inline std::ostream &put_z(std::ostream &o, mpz_srcptr z) {
  std::ostream::sentry ok(o);
  if (!ok) return o;
  size_t head;
  std::string s = format_z(z, o.flags(), true, head);
  return pad(o, s, head);
}

inline std::ostream &put_q(std::ostream &o, mpq_srcptr q) {
  std::ostream::sentry ok(o);
  if (!ok) return o;
  size_t head, h2;
  std::string s = format_z(mpq_numref(q), o.flags(), true, head);
  if (mpz_cmp_ui(mpq_denref(q), 1) != 0) s += "/" + format_z(mpq_denref(q), o.flags(), false, h2);
  return pad(o, s, head);
}

inline int digit_value(int c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'z') return c - 'a' + 10;
  if (c >= 'A' && c <= 'Z') return c - 'A' + 10;
  return 99;
}

/* Reads [sign] [prefix] digits into s, for mpz_set_str with base `base`; returns false, with
   failbit set, when there are no digits. */
inline bool read_integer(std::istream &in, std::string &s, int &base, bool allow_sign) {
  std::istream::int_type eof = std::istream::traits_type::eof();
  std::istream::int_type c = in.peek();
  if (allow_sign && (c == '-' || c == '+')) {
    if (c == '-') s += '-';
    in.get();
    c = in.peek();
  }
  bool any = false;
  if (base == 0) {
    base = 10;
    if (c == '0') {
      any = true;
      base = 8;
      in.get();
      c = in.peek();
      if (c == 'x' || c == 'X') {
        base = 16;
        any = false;
        in.get();
        c = in.peek();
      } else {
        s += '0';
      }
    }
  }
  while (c != eof && digit_value((int)c) < base) {
    s += (char)c;
    any = true;
    in.get();
    c = in.peek();
  }
  if (c == eof) in.clear(in.rdstate() | std::ios_base::eofbit);
  if (!any) in.setstate(std::ios_base::failbit);
  return any;
}

inline int input_base(std::istream &in) {
  switch (in.flags() & std::ios_base::basefield) {
  case std::ios_base::hex: return 16;
  case std::ios_base::oct: return 8;
  case std::ios_base::dec: return 10;
  default: return 0;
  }
}

inline std::istream &get_z(std::istream &in, mpz_ptr z) {
  std::istream::sentry ok(in);
  if (!ok) return in;
  std::string s;
  int base = input_base(in);
  if (read_integer(in, s, base, true)) mpz_set_str(z, s.c_str(), base);
  return in;
}

inline std::istream &get_q(std::istream &in, mpq_ptr q) {
  std::istream::sentry ok(in);
  if (!ok) return in;
  std::string s;
  int base = input_base(in);
  int b0 = base;
  if (!read_integer(in, s, base, true)) return in;
  mpz_set_str(mpq_numref(q), s.c_str(), base);
  mpz_set_ui(mpq_denref(q), 1);
  if (!in.eof() && in.peek() == '/') {
    in.get();
    std::string t;
    int b1 = b0;
    /* As in GMP, a missing denominator leaves the numerator over 1, with failbit set. */
    if (read_integer(in, t, b1, false)) mpz_set_str(mpq_denref(q), t.c_str(), b1);
  }
  return in;
}

}  // namespace lmpn_detail

inline std::ostream &operator<<(std::ostream &o, mpz_srcptr z) { return lmpn_detail::put_z(o, z); }
inline std::ostream &operator<<(std::ostream &o, mpq_srcptr q) { return lmpn_detail::put_q(o, q); }
inline std::ostream &operator<<(std::ostream &o, const mpz_class &z) { return o << z.get_mpz_t(); }
inline std::ostream &operator<<(std::ostream &o, const mpq_class &q) { return o << q.get_mpq_t(); }
inline std::istream &operator>>(std::istream &in, mpz_ptr z) { return lmpn_detail::get_z(in, z); }
/* A rational number is left as read, as in GMP: call canonicalize() if needed. */
inline std::istream &operator>>(std::istream &in, mpq_ptr q) { return lmpn_detail::get_q(in, q); }
inline std::istream &operator>>(std::istream &in, mpz_class &z) { return in >> z.get_mpz_t(); }
inline std::istream &operator>>(std::istream &in, mpq_class &q) { return in >> q.get_mpq_t(); }

/* ---------------------------------------------------------------------------------------- */
/* gmp_randclass: a gmp_randstate_t. Its numbers are lmpn's, not GMP's (lmpn.h). */

class gmp_randclass {
  gmp_randstate_t st;

public:
  explicit gmp_randclass(void (*init)(gmp_randstate_ptr)) { init(st); }
  gmp_randclass(void (*init)(gmp_randstate_ptr, mpz_srcptr, unsigned long, mp_bitcnt_t),
                const mpz_class &a, unsigned long c, mp_bitcnt_t m2exp) {
    init(st, a.get_mpz_t(), c, m2exp);
  }
  gmp_randclass(int (*init)(gmp_randstate_ptr, mp_bitcnt_t), mp_bitcnt_t size) {
    if (init(st, size) == 0) throw std::length_error("gmp_randinit_lc_2exp_size");
  }
  /* GMP's obsolete form. */
  gmp_randclass(gmp_randalg_t alg, unsigned long size) { gmp_randinit(st, alg, size); }
  gmp_randclass(const gmp_randclass &) = delete;
  gmp_randclass &operator=(const gmp_randclass &) = delete;
  ~gmp_randclass() { gmp_randclear(st); }

  gmp_randstate_ptr get_randstate_t() { return st; }

  void seed(unsigned long s) { gmp_randseed_ui(st, s); }
  void seed(const mpz_class &s) { gmp_randseed(st, s.get_mpz_t()); }
  mpz_class get_z_bits(mp_bitcnt_t bits) {
    mpz_class r;
    mpz_urandomb(r.get_mpz_t(), st, bits);
    return r;
  }
  mpz_class get_z_bits(const mpz_class &bits) { return get_z_bits(bits.get_ui()); }
  mpz_class get_z_range(const mpz_class &n) {
    mpz_class r;
    mpz_urandomm(r.get_mpz_t(), st, n.get_mpz_t());
    return r;
  }
};

/* ---------------------------------------------------------------------------------------- */
/* Literals (123_mpz, 0x7b_mpz, 3_mpq), swap, std::hash and numeric_limits. */

inline mpz_class operator"" _mpz(const char *s) { return mpz_class(s); }
inline mpq_class operator"" _mpq(const char *s) { return mpq_class(mpz_class(s)); }

namespace std {
template <> inline void swap<mpz_class>(mpz_class &a, mpz_class &b) noexcept { a.swap(b); }
template <> inline void swap<mpq_class>(mpq_class &a, mpq_class &b) noexcept { a.swap(b); }

template <> struct hash<mpz_class> {
  size_t operator()(const mpz_class &z) const {
    mpz_srcptr p = z.get_mpz_t();
    size_t n = mpz_size(p), h = (size_t)mpz_sgn(p);
    for (size_t i = 0; i < n; i++) h = h * 1000003u ^ (size_t)mpz_getlimbn(p, (mp_size_t)i);
    return h;
  }
};
template <> struct hash<mpq_class> {
  size_t operator()(const mpq_class &q) const {
    hash<mpz_class> h;
    return h(q.get_num()) * 31u ^ h(q.get_den());
  }
};

template <> class numeric_limits<mpz_class> {
public:
  static const bool is_specialized = true;
  static mpz_class min() { return mpz_class(); }
  static mpz_class max() { return mpz_class(); }
  static mpz_class lowest() { return mpz_class(); }
  static const int digits = 0;
  static const int digits10 = 0;
  static const int max_digits10 = 0;
  static const bool is_signed = true;
  static const bool is_integer = true;
  static const bool is_exact = true;
  static const int radix = 2;
  static mpz_class epsilon() { return mpz_class(); }
  static mpz_class round_error() { return mpz_class(); }
  static const int min_exponent = 0;
  static const int min_exponent10 = 0;
  static const int max_exponent = 0;
  static const int max_exponent10 = 0;
  static const bool has_infinity = false;
  static const bool has_quiet_NaN = false;
  static const bool has_signaling_NaN = false;
  static const float_denorm_style has_denorm = denorm_absent;
  static const bool has_denorm_loss = false;
  static mpz_class infinity() { return mpz_class(); }
  static mpz_class quiet_NaN() { return mpz_class(); }
  static mpz_class signaling_NaN() { return mpz_class(); }
  static mpz_class denorm_min() { return mpz_class(); }
  static const bool is_iec559 = false;
  static const bool is_bounded = false;
  static const bool is_modulo = false;
  static const bool traps = false;
  static const bool tinyness_before = false;
  static const float_round_style round_style = round_toward_zero;
};

template <> class numeric_limits<mpq_class> {
public:
  static const bool is_specialized = true;
  static mpq_class min() { return mpq_class(); }
  static mpq_class max() { return mpq_class(); }
  static mpq_class lowest() { return mpq_class(); }
  static const int digits = 0;
  static const int digits10 = 0;
  static const int max_digits10 = 0;
  static const bool is_signed = true;
  static const bool is_integer = false;
  static const bool is_exact = true;
  static const int radix = 2;
  static mpq_class epsilon() { return mpq_class(); }
  static mpq_class round_error() { return mpq_class(); }
  static const int min_exponent = 0;
  static const int min_exponent10 = 0;
  static const int max_exponent = 0;
  static const int max_exponent10 = 0;
  static const bool has_infinity = false;
  static const bool has_quiet_NaN = false;
  static const bool has_signaling_NaN = false;
  static const float_denorm_style has_denorm = denorm_absent;
  static const bool has_denorm_loss = false;
  static mpq_class infinity() { return mpq_class(); }
  static mpq_class quiet_NaN() { return mpq_class(); }
  static mpq_class signaling_NaN() { return mpq_class(); }
  static mpq_class denorm_min() { return mpq_class(); }
  static const bool is_iec559 = false;
  static const bool is_bounded = false;
  static const bool is_modulo = false;
  static const bool traps = false;
  static const bool tinyness_before = false;
  static const float_round_style round_style = round_toward_zero;
};
}  // namespace std

#undef LMPN_IF_BUILTIN
#endif
