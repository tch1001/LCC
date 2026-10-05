/* Conversions between int, unsigned, long long, float and double, and the
   rounding they perform.  Exercises: Cop.sem_cast paths, float<->double
   demotion/promotion, negative-zero, denormals, comparisons of NaN-free
   values, and printf's %f/%e/%g formatting. */
#include <stdio.h>

static const int ivals[] = {
  0, 1, -1, 2, -2, 16777216, 16777217, -16777217,
  2147483647, -2147483648, 1000000, 123456789
};
#define NI ((int) (sizeof(ivals) / sizeof(ivals[0])))

static const double dvals[] = {
  0.0, -0.0, 0.5, -0.5, 1.0, -1.0, 1.5, 2.5, -1.5, -2.5,
  0.1, 1e-10, 1e10, 3.14159265358979, 1.0 / 3.0,
  16777215.5, 16777216.5, 4294967295.0, 9007199254740993.0,
  1.7976931348623157e308, 2.2250738585072014e-308, 4.9406564584124654e-324
};
#define ND ((int) (sizeof(dvals) / sizeof(dvals[0])))

static double idf(int x) { return (double) x; }
static float  iff(int x) { return (float) x; }

int main(void)
{
  int i;

  printf("--- int -> float/double ---\n");
  for (i = 0; i < NI; i++)
    printf("%12d  f=%.9g  d=%.17g  back=%d\n",
           ivals[i], (double) iff(ivals[i]), idf(ivals[i]), (int) iff(ivals[i]));

  printf("--- unsigned -> double ---\n");
  for (i = 0; i < NI; i++) {
    unsigned u = (unsigned) ivals[i];
    printf("%12u  d=%.17g  f=%.9g\n", u, (double) u, (double) (float) u);
  }

  printf("--- long long -> double ---\n");
  {
    long long lv[] = { 0LL, 1LL, -1LL, 9007199254740992LL, 9007199254740993LL,
                       -9007199254740993LL, 9223372036854775807LL,
                       -9223372036854775807LL - 1LL };
    unsigned long long uv[] = { 0ULL, 1ULL, 9007199254740993ULL,
                                18446744073709551615ULL, 9223372036854775808ULL };
    int n;
    for (n = 0; n < 8; n++) printf("%21lld -> %.17g\n", lv[n], (double) lv[n]);
    for (n = 0; n < 5; n++) printf("%21llu -> %.17g\n", uv[n], (double) uv[n]);
  }

  printf("--- double -> integers (truncation toward zero) ---\n");
  for (i = 0; i < ND; i++) {
    double d = dvals[i];
    if (d > -2147483649.0 && d < 2147483648.0)
      printf("%.17g -> int %d  ll %lld\n", d, (int) d, (long long) d);
    else
      printf("%.17g -> (out of int range)\n", d);
  }

  printf("--- double -> float rounding ---\n");
  for (i = 0; i < ND; i++) {
    float f = (float) dvals[i];
    printf("%.17g -> %.9g  (roundtrip equal: %d)\n",
           dvals[i], (double) f, (double) f == dvals[i]);
  }

  printf("--- arithmetic in float vs double ---\n");
  {
    float fa = 0.1f, fb = 0.2f;
    double da = 0.1, db = 0.2;
    printf("float  0.1+0.2 = %.9g\n", (double) (fa + fb));
    printf("double 0.1+0.2 = %.17g\n", da + db);
    printf("float  1/3     = %.9g\n", (double) (1.0f / 3.0f));
    printf("double 1/3     = %.17g\n", 1.0 / 3.0);
    printf("mixed  0.1f==0.1 : %d   (double)0.1f==0.1 : %d\n",
           (double) fa == da, (double) fa == da);
  }

  printf("--- signs and zeros ---\n");
  {
    double z = 0.0, nz = -0.0;
    printf("0.0==-0.0 %d  1/0 sign test skipped  %.1f %.1f\n", z == nz, z, nz);
    printf("-1.5 -> %d  1.5 -> %d  -0.9 -> %d  0.9 -> %d\n",
           (int) -1.5, (int) 1.5, (int) -0.9, (int) 0.9);
  }

  printf("--- formats ---\n");
  printf("%f|%e|%g|%.0f|%.10f\n", 1234.5678, 1234.5678, 1234.5678, 1234.5678, 1234.5678);
  printf("%f|%e|%g\n", 0.000012345, 0.000012345, 0.000012345);
  return (int) ((long long) (dvals[13] * 100.0) % 128);
}
