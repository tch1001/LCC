/* 64-bit arithmetic: signed and unsigned long long division, modulo,
   shifts, comparisons and conversions -- the paths that go through
   CompCert's __compcert_i64_* helper functions.
   Exercises: SplitLong helpers, 64-bit constants, mixed-width promotion. */
#include <stdio.h>

typedef long long ll;
typedef unsigned long long ull;

static const ll svals[] = {
  0LL, 1LL, -1LL, 2LL, -2LL, 7LL, -7LL, 1000003LL, -1000003LL,
  2147483647LL, -2147483648LL, 4294967296LL, -4294967296LL,
  9223372036854775807LL, -9223372036854775807LL - 1LL,
  123456789012345LL, -987654321098765LL
};
#define NS ((int) (sizeof(svals) / sizeof(svals[0])))

static const ull uvals[] = {
  0ULL, 1ULL, 2ULL, 3ULL, 255ULL, 65537ULL, 4294967295ULL, 4294967296ULL,
  18446744073709551615ULL, 12297829382473034410ULL, 1000000007ULL,
  9223372036854775808ULL
};
#define NU ((int) (sizeof(uvals) / sizeof(uvals[0])))

static ull mix(ull h, ull x) { return (h ^ x) * 1099511628211ULL; }

int main(void)
{
  int i, j;
  ull h = 1469598103934665603ULL;

  for (i = 0; i < NS; i++)
    for (j = 0; j < NS; j++) {
      if (svals[j] == 0) continue;
      /* avoid the one UB case: LLONG_MIN / -1 */
      if (svals[i] == -9223372036854775807LL - 1LL && svals[j] == -1LL) continue;
      h = mix(h, (ull) (svals[i] / svals[j]));
      h = mix(h, (ull) (svals[i] % svals[j]));
      /* wrap through unsigned so no signed overflow is ever executed */
      h = mix(h, (ull) svals[i] * (ull) svals[j]);
      h = mix(h, (ull) svals[i] + (ull) svals[j]);
      h = mix(h, (ull) svals[i] - (ull) svals[j]);
      h = mix(h, (ull) (svals[i] < svals[j]));
      h = mix(h, (ull) (svals[i] >= svals[j]));
    }
  printf("signed hash %llu\n", h);

  for (i = 0; i < NU; i++)
    for (j = 0; j < NU; j++) {
      if (uvals[j] == 0) continue;
      h = mix(h, uvals[i] / uvals[j]);
      h = mix(h, uvals[i] % uvals[j]);
      h = mix(h, uvals[i] * uvals[j]);
      h = mix(h, uvals[i] < uvals[j]);
    }
  printf("unsigned hash %llu\n", h);

  for (i = 0; i < 64; i++) {
    ll s = -1234567890123456789LL;
    ull u = 0xfedcba9876543210ULL;
    h = mix(h, (ull) (s >> i));
    h = mix(h, (ull) s << i);
    h = mix(h, u >> i);
    h = mix(h, u << i);
    if (i % 16 == 0)
      printf("shift %2d: %lld %llu %llu %llu\n", i, s >> i, (ull) s << i, u >> i, u << i);
  }
  printf("shift hash %llu\n", h);

  /* conversions */
  {
    int a = -5;
    unsigned b = 4000000000u;
    ll c = -9007199254740993LL;
    ull d = 18446744073709551615ULL;
    printf("int->ll %lld  uint->ll %lld  uint->ull %llu\n", (ll) a, (ll) b, (ull) b);
    printf("ll->int %d  ull->int %d  ll->uint %u\n", (int) c, (int) d, (unsigned) c);
    printf("ll->double %.1f  ull->double %.1f\n", (double) c, (double) d);
    printf("double->ll %lld  double->ull %llu\n",
           (ll) -1.5e18, (ull) 1.5e19);
    printf("ll->float %.6e\n", (double) (float) c);
  }

  printf("div edge %lld %llu\n",
         (-9223372036854775807LL - 1LL) / 2LL,
         18446744073709551615ULL / 3ULL);
  return (int) (h % 128);
}
