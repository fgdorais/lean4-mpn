/* Small-number microbenchmark of the C API: the same source against GMP and liblmpn.
   Usage: small OP LIMBS ITERS; prints the time per operation. The operands are random, half of
   them negative. See scripts/bench_capi_small.sh. */
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
static unsigned long long rs = 88172645463325252ULL;
static unsigned long rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static void setr(mpz_t x, int limbs, int neg){
  mpz_set_ui(x, rnd() | 1);
  for (int i=1;i<limbs;i++){ mpz_mul_2exp(x,x,64); mpz_add_ui(x,x,rnd()); }
  if (limbs>0 && neg) mpz_neg(x,x);
}
int main(int argc,char**argv){
  const char*op=argv[1]; int L=atoi(argv[2]); long N=atol(argv[3]);
  mpz_t a[8], b[8], c[8], d[8], r, s, t, m; mpz_init(r); mpz_init(s); mpz_init(t); mpz_init(m);
  for(int i=0;i<8;i++){ mpz_init(a[i]); mpz_init(b[i]); setr(a[i],L,i&1); setr(b[i],L,(i>>1)&1); mpz_init(c[i]); mpz_abs(c[i],b[i]); }
  setr(m,L,0); mpz_setbit(m,0);
  for(int i=0;i<8;i++){ mpz_init(d[i]); mpz_mul(d[i],a[i],b[(i+1)&7]); mpz_add(d[i],d[i],a[(i+3)&7]); }
  struct timespec t0,t1; clock_gettime(CLOCK_MONOTONIC,&t0);
  unsigned long acc=0;
  #define LOOP(body) for(long i=0;i<N;i++){ int j=i&7; body; }
  if(!strcmp(op,"add")) LOOP(mpz_add(r,a[j],b[j]))
  else if(!strcmp(op,"sub")) LOOP(mpz_sub(r,a[j],b[j]))
  else if(!strcmp(op,"mul")) LOOP(mpz_mul(r,a[j],b[j]))
  else if(!strcmp(op,"addmul")) LOOP(mpz_mul(t,a[j],b[j]); mpz_add(r,r,t))
  else if(!strcmp(op,"add_ui")) LOOP(mpz_add_ui(r,a[j],12345))
  else if(!strcmp(op,"sub_ui")) LOOP(mpz_sub_ui(r,a[j],12345))
  else if(!strcmp(op,"accum_ui")) LOOP(mpz_add_ui(r,r,i))
  else if(!strcmp(op,"accmul_ui")) LOOP(mpz_mul_ui(r,a[j],3); mpz_mul_ui(r,r,5))
  else if(!strcmp(op,"addmul2")) LOOP(mpz_addmul(r,a[j],b[j]))
  else if(!strcmp(op,"neg")) LOOP(mpz_neg(r,a[j]))
  else if(!strcmp(op,"mul_ui")) LOOP(mpz_mul_ui(r,a[j],12345))
  else if(!strcmp(op,"accum")) LOOP(mpz_add(r,r,a[j]))
  else if(!strcmp(op,"tdiv_q")) LOOP(mpz_tdiv_q(r,a[j],b[(j+1)&7]))
  else if(!strcmp(op,"tdiv_q2")) LOOP(mpz_tdiv_q(r,d[j],b[(j+1)&7]))
  else if(!strcmp(op,"tdiv_qr2")) LOOP(mpz_tdiv_qr(r,s,d[j],b[(j+1)&7]))
  else if(!strcmp(op,"fdiv_q2")) LOOP(mpz_fdiv_q(r,d[j],b[(j+1)&7]))
  else if(!strcmp(op,"fdiv_qr2")) LOOP(mpz_fdiv_qr(r,s,d[j],b[(j+1)&7]))
  else if(!strcmp(op,"mod2")) LOOP(mpz_mod(r,d[j],m))
  else if(!strcmp(op,"mod")) LOOP(mpz_mod(r,a[j],m))
  else if(!strcmp(op,"cmp")) LOOP(acc+=mpz_cmp(a[j],b[j]))
  else if(!strcmp(op,"set")) LOOP(mpz_set(r,a[j]))
  else if(!strcmp(op,"set_ui")) LOOP(mpz_set_ui(r,i))
  else if(!strcmp(op,"gcd")) LOOP(mpz_gcd(r,a[j],b[j]))
  else if(!strcmp(op,"gcdext")) LOOP(mpz_gcdext(r,s,t,a[j],b[j]))
  else if(!strcmp(op,"powm")) LOOP(mpz_powm(r,a[j],c[j],m))
  else if(!strcmp(op,"shl")) LOOP(mpz_mul_2exp(r,a[j],5))
  else { fprintf(stderr,"op?\n"); return 1; }
  clock_gettime(CLOCK_MONOTONIC,&t1);
  double ns=((t1.tv_sec-t0.tv_sec)*1e9+(t1.tv_nsec-t0.tv_nsec))/(N?N:1);
  printf("%s %d %.1f ns %lu %lu\n",op,L,ns,acc,mpz_get_ui(r)&1);
  return 0;
}
