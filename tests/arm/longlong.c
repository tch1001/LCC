/* 64-bit operations that 32-bit ARM has no instructions for: division,
   remainder, the high half of a product and shifts by a variable amount. */
typedef unsigned long long u64;
typedef long long s64;

static const s64 values[] = {
  0, 1, -1, 2, -2, 3, 10, -10, 1000003, -1000003,
  0x7fffffffLL, 0x80000000LL, 0xffffffffLL, 0x100000000LL, 0x100000001LL, -0x100000000LL,
  0x123456789abcdefLL, -0x123456789abcdefLL, 0x7fffffffffffffffLL, -0x7fffffffffffffffLL - 1
};
#define COUNT ((int) (sizeof values / sizeof values[0]))

static u64 mix(u64 h, u64 x) { return (h ^ x) * 0x100000001b3ULL + (h >> 29); }
static s64 quotient(s64 a, s64 b) { return a / b; }
static s64 rest(s64 a, s64 b) { return a % b; }
static u64 uquotient(u64 a, u64 b) { return a / b; }
static u64 urest(u64 a, u64 b) { return a % b; }

int main(void) {
  u64 h = 14695981039346656037ULL;
  int i, j;
  for (i = 0; i < COUNT; i++) {
    s64 a = values[i];
    for (j = 0; j < COUNT; j++) {
      s64 b = values[j];
      if (b == 0) continue;
      if (b != -1 || a != values[COUNT - 1]) {
        h = mix(h, quotient(a, b));
        h = mix(h, rest(a, b));
      }
      h = mix(h, uquotient(a, b));
      h = mix(h, urest(a, b));
    }
    for (j = 0; j < 64; j++) {
      h = mix(h, (u64) a << j);
      h = mix(h, (u64) a >> j);
      h = mix(h, a >> j);
    }
    /* Division by constants multiplies. */
    h = mix(h, a / 7); h = mix(h, a % 1000000007LL); h = mix(h, (u64) a / 641); h = mix(h, (u64) a % 10);
  }
  return (int) ((h ^ (h >> 32)) & 0x7fffffff) % 251;
}
