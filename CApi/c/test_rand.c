/*
 * Copyright © 2026 François G. Dorais. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Tests of the random number functions. lmpn's numbers differ from GMP's for the same seed, so
 * unlike test.c this does not compare outputs: it checks properties that hold for both (ranges,
 * sizes, repeatability, rough uniformity), and is built against both by scripts/test_capi.sh.
 * Against lmpn it also checks MT19937's reference outputs.
 */
#include <stdio.h>
#include <stdlib.h>
#include <gmp.h>

static int failures = 0, checks = 0;

#define CHECK(c, ...)                                                    \
  do {                                                                   \
    checks++;                                                            \
    if (!(c)) { failures++; printf("FAIL %s:%d: ", __FILE__, __LINE__);  \
                printf(__VA_ARGS__); printf("\n"); }                     \
  } while (0)

/* Draws from s with each function and checks ranges and sizes. */
static void ranges(gmp_randstate_t s, const char *name) {
  mpz_t x, m;
  mpz_inits(x, m, NULL);
  static const unsigned long sizes[] = {0, 1, 2, 31, 32, 33, 63, 64, 65, 127, 128, 129, 1000, 4096};
  for (size_t i = 0; i < sizeof sizes / sizeof sizes[0]; i++) {
    unsigned long n = sizes[i];
    for (int k = 0; k < 20; k++) {
      mpz_urandomb(x, s, n);
      CHECK(mpz_sgn(x) >= 0 && mpz_sizeinbase(x, 2) <= (n ? n : 1), "%s urandomb %lu", name, n);
      mpz_rrandomb(x, s, n);
      CHECK(n == 0 ? mpz_sgn(x) == 0 : mpz_sizeinbase(x, 2) == n && mpz_sgn(x) > 0,
            "%s rrandomb %lu", name, n);
      if (n > 0) {
        mpz_urandomb(m, s, n); mpz_add_ui(m, m, 1);
        mpz_urandomm(x, s, m);
        CHECK(mpz_sgn(x) >= 0 && mpz_cmp(x, m) < 0, "%s urandomm below %lu bits", name, n);
      }
    }
  }
  for (unsigned long n = 1; n <= 64; n++) {
    unsigned long w = gmp_urandomb_ui(s, n);
    CHECK(n == 64 || w >> n == 0, "%s urandomb_ui %lu", name, n);
  }
  for (unsigned long n = 1; n < 1000; n += 37)
    CHECK(gmp_urandomm_ui(s, n) < n, "%s urandomm_ui %lu", name, n);
  /* A power of two and one past it as the bound. */
  mpz_set_ui(m, 1); mpz_mul_2exp(m, m, 200);
  for (int k = 0; k < 50; k++) {
    mpz_urandomm(x, s, m); CHECK(mpz_cmp(x, m) < 0, "%s 2^200", name);
  }
  mpz_add_ui(m, m, 1);
  for (int k = 0; k < 50; k++) {
    mpz_urandomm(x, s, m); CHECK(mpz_cmp(x, m) < 0, "%s 2^200+1", name);
  }
  mpz_clears(x, m, NULL);
}

/* Every value below 10 comes up, each about a tenth of the time, and every bit of a draw too. */
static void spread(gmp_randstate_t s, const char *name) {
  unsigned long count[10] = {0};
  for (int k = 0; k < 10000; k++) count[gmp_urandomm_ui(s, 10)]++;
  for (int v = 0; v < 10; v++)
    CHECK(count[v] > 800 && count[v] < 1200, "%s urandomm_ui(10) gives %d %lu times", name, v,
          count[v]);
  mpz_t x;
  mpz_init(x);
  unsigned ones[300] = {0};
  for (int k = 0; k < 2000; k++) {
    mpz_urandomb(x, s, 300);
    for (int b = 0; b < 300; b++) ones[b] += mpz_tstbit(x, b);
  }
  for (int b = 0; b < 300; b++)
    CHECK(ones[b] > 850 && ones[b] < 1150, "%s urandomb bit %d set %u times of 2000", name, b,
          ones[b]);
  mpz_clear(x);
}

/* The same seed gives the same numbers, also through gmp_randinit_set; another seed others. */
static void repeat(gmp_randstate_t s, const char *name) {
  gmp_randstate_t t;
  mpz_t x, y, seed;
  mpz_inits(x, y, seed, NULL);
  mpz_set_str(seed, "123456789012345678901234567890", 10);
  gmp_randseed(s, seed);
  gmp_randinit_set(t, s);
  for (int k = 0; k < 10; k++) {
    mpz_urandomb(x, s, 300); mpz_urandomb(y, t, 300);
    CHECK(mpz_cmp(x, y) == 0, "%s randinit_set copy", name);
  }
  gmp_randseed(s, seed);
  mpz_urandomb(x, s, 300);
  gmp_randseed(t, seed);
  mpz_urandomb(y, t, 300);
  CHECK(mpz_cmp(x, y) == 0, "%s reseed repeats", name);
  gmp_randseed_ui(t, 42);
  mpz_urandomb(y, t, 300);
  CHECK(mpz_cmp(x, y) != 0, "%s other seed", name);
  gmp_randseed_ui(s, 42);
  mpz_urandomb(x, s, 300);
  CHECK(mpz_cmp(x, y) == 0, "%s randseed_ui repeats", name);
  gmp_randclear(t);
  mpz_clears(x, y, seed, NULL);
}

static void all(gmp_randstate_t s, const char *name) {
  ranges(s, name);
  spread(s, name);
  repeat(s, name);
  gmp_randclear(s);
}

int main(void) {
  gmp_randstate_t s;
  gmp_randinit_default(s); all(s, "default");
  gmp_randinit_mt(s); all(s, "mt");
  mpz_t a;
  mpz_init_set_str(a, "6364136223846793005", 10);
  gmp_randinit_lc_2exp(s, a, 1442695040888963407UL, 64); all(s, "lc_2exp 64");
  mpz_set_ui(a, 1103515245);
  gmp_randinit_lc_2exp(s, a, 12345, 62); all(s, "lc_2exp 62");
  static const unsigned long lc_sizes[] = {1, 16, 32, 33, 64};
  for (size_t i = 0; i < sizeof lc_sizes / sizeof lc_sizes[0]; i++) {
    CHECK(gmp_randinit_lc_2exp_size(s, lc_sizes[i]), "lc_2exp_size %lu", lc_sizes[i]);
    all(s, "lc_2exp_size");
  }
  CHECK(!gmp_randinit_lc_2exp_size(s, 1000), "lc_2exp_size 1000 is refused");
  mpz_clear(a);

  mpz_t x;
  mpz_init(x);
  for (int k = 0; k < 20; k++) {
    mpz_random(x, 3); CHECK(mpz_sgn(x) >= 0 && mpz_size(x) <= 3, "mpz_random 3");
    mpz_random(x, -3); CHECK(mpz_sgn(x) <= 0 && mpz_size(x) <= 3, "mpz_random -3");
    mpz_random2(x, 2); CHECK(mpz_sgn(x) >= 0 && mpz_size(x) <= 2, "mpz_random2 2");
    mpz_random2(x, -2); CHECK(mpz_sgn(x) <= 0 && mpz_size(x) <= 2, "mpz_random2 -2");
  }

#ifdef LMPN_H
  /* MT19937's reference outputs: std::mt19937 (init_genrand(5489)), and init_by_array of the
     key {0x123, 0x234, 0x345, 0x456} from Matsumoto and Nishimura's mt19937ar.out. */
  gmp_randinit_mt(s);
  CHECK(gmp_urandomb_ui(s, 32) == 3499211612UL, "unseeded MT19937 is init_genrand(5489)");
  gmp_randseed_ui(s, 5489);
  unsigned long w = 0;
  for (int k = 0; k < 10000; k++) w = gmp_urandomb_ui(s, 32);
  CHECK(w == 4123659995UL, "10000th word of std::mt19937: %lu", w);
  mpz_set_str(x, "456000003450000023400000123", 16);
  gmp_randseed(s, x);
  static const unsigned long ref[] = {1067595299UL, 955945823UL, 477289528UL, 4107218783UL,
                                      4228976476UL};
  for (int k = 0; k < 5; k++) {
    w = gmp_urandomb_ui(s, 32);
    CHECK(w == ref[k], "init_by_array word %d: %lu", k, w);
  }
  /* Two words to a limb, the first one low. */
  gmp_randseed_ui(s, 5489);
  mpz_urandomb(x, s, 64);
  CHECK(mpz_get_ui(x) == (3499211612UL | 581869302UL << 32), "limb of two words");
  gmp_randclear(s);
#endif
  mpz_clear(x);

  printf("random: %d checks, %d failed\n", checks, failures);
  return failures != 0;
}
