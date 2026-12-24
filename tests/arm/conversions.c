/* Conversions from 64-bit integers to floating point, bit by bit. The values
   lie around the points where a rounding goes the other way. Some of them
   would be wrong in single precision after a first rounding to double. */
typedef unsigned long long u64;
typedef long long s64;

union wide { double d; u64 n; };
union narrow { float f; unsigned n; };

static u64 mix(u64 h, u64 x) { return (h ^ x) * 0x100000001b3ULL + (h >> 29); }

static u64 ofdouble(double d) { union wide u; u.d = d; return u.n; }
static unsigned offloat(float f) { union narrow u; u.f = f; return u.n; }

static double sd(s64 a) { return a; }
static double ud(u64 a) { return a; }
static float sf(s64 a) { return a; }
static float uf(u64 a) { return a; }

static u64 all(u64 h, u64 a) {
  h = mix(h, ofdouble(sd((s64) a)));
  h = mix(h, ofdouble(ud(a)));
  h = mix(h, offloat(sf((s64) a)));
  h = mix(h, offloat(uf(a)));
  return h;
}

int main(void) {
  u64 h = 14695981039346656037ULL;
  int i, j, k;
  for (i = 0; i < 64; i++) {
    u64 top = (u64) 1 << i;
    for (j = -2; j <= 2; j++) {
      h = all(h, top + j);
      h = all(h, 0 - (top + j));
      /* Half of the last place in single precision, and in double precision. */
      for (k = 24; k <= 54; k += 5)
        if (i >= k) {
          h = all(h, top + (top >> k) + j);
          h = all(h, top + (top >> (k - 1)) + (top >> k) + j);
          h = all(h, 0 - (top + (top >> k) + j));
        }
      if (i >= 53) {
        h = all(h, top + (top >> 24) + (top >> 53) + j);
        h = all(h, top + (top >> 24) - (top >> 53) + j);
        h = all(h, 0 - (top + (top >> 24) + (top >> 53) + j));
      }
    }
  }
  /* 2^60 + 2^36 + 1 is above the middle of two single precision numbers. */
  if (offloat(uf(0x1000001000000001ULL)) != 0x5d800001) return 251;
  if (offloat(sf(-0x1000001000000001LL)) != 0xdd800001) return 252;
  if (sd(-3) != -3.0 || ud(0x8000000000000000ULL) != 9223372036854775808.0) return 253;
  return (int) ((h ^ (h >> 32)) & 0x7fffffff) % 251;
}
