/* The builtins to which CompCert gives no meaning, with C versions of the
   ones that other compilers do not have. */
#include <stdio.h>
#ifdef __COMPCERT__
#define cls __builtin_cls
#define clsl __builtin_clsl
#define clsll __builtin_clsll
#define fmadd __builtin_fmadd
#define fmsub __builtin_fmsub
#define fnmadd __builtin_fnmadd
#define fnmsub __builtin_fnmsub
#else
static int clsll(long long x) { int n = 0; while (n < 63 && ((x >> (62 - n)) & 1) == ((x >> 63) & 1)) n++; return n; }
static int clsl(long x) { return clsll(x); }
static int cls(int x) { return clsll(x) - 32; }
static double fmadd(double x, double y, double z) { return __builtin_fma(x, y, z); }
static double fmsub(double x, double y, double z) { return __builtin_fma(-x, y, z); }
static double fnmadd(double x, double y, double z) { return __builtin_fma(-x, y, -z); }
static double fnmsub(double x, double y, double z) { return __builtin_fma(x, y, -z); }
#define __builtin_membar() __sync_synchronize()
#endif

static unsigned long long next(unsigned long long *s) { *s = *s * 6364136223846793005ULL + 1442695040888963407ULL; return *s; }

static unsigned long long image(double x) { union { double d; unsigned long long n; } u; u.d = x; return u.n; }

int main(void)
{
  unsigned long long seed = 2026, sum = 0, h = 14695981039346656037ULL;
  int i;
  printf("%d %d %d\n", __builtin_clz(1), __builtin_clzl(1), __builtin_clzll(1ULL << 63));
  printf("%d %d %d\n", __builtin_ctz(1u << 31), __builtin_ctzl(1UL << 40), __builtin_ctzll(96));
  printf("%d %d %d %d\n", cls(0), cls(-1), clsl(-5), clsll(1LL << 62));
  for (i = 0; i < 2000; i++) {
    unsigned long long x = next(&seed) >> (i % 64);
    long long y = (long long) next(&seed) >> (i % 61);
    if ((unsigned) x == 0 || x == 0) continue;
    sum += __builtin_clz((unsigned) x) + 3 * __builtin_ctz((unsigned) x) + 5 * __builtin_clzll(x) + 7 * __builtin_ctzl(x);
    sum += 11 * cls((int) y) + 13 * clsl(y) + 17 * clsll(-y);
    sum = sum * 31 + (sum >> 7);
  }
  printf("%llu\n", sum);
  __builtin_membar();
  for (i = 0; i < 300; i++) {
    double x = (double) (long long) next(&seed) / 4294967296.0;
    double y = (double) (int) next(&seed) / 3.0;
    double z = -x * y * (1.0 + (i % 5 - 2) / 1048576.0 / 1048576.0 / 4096.0);
    h = (h ^ image(fmadd(x, y, z))) * 1099511628211ULL;
    h = (h ^ image(fmsub(x, y, z))) * 1099511628211ULL;
    h = (h ^ image(fnmadd(x, y, z))) * 1099511628211ULL;
    h = (h ^ image(fnmsub(x, y, z))) * 1099511628211ULL;
    h = (h ^ image(__builtin_fmax(x, z))) * 1099511628211ULL;
    h = (h ^ image(__builtin_fmin(x, z))) * 1099511628211ULL;
  }
  printf("%llx\n", h);
  return 0;
}
