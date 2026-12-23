/* Jump tables, nested loops, and bodies long enough to need the long forms of
   bit-test and conditional branches. */
extern int printf(const char *, ...);

static int dense(unsigned x) {
  switch (x) {
    case 0: return 3; case 1: return 14; case 2: return 15; case 3: return 92; case 4: return 65;
    case 5: return 35; case 6: return 89; case 7: return 79; case 8: return 32; case 9: return 38;
    case 10: return 46; case 12: return 26; case 13: return 43;
    default: return -1;
  }
}
static int nested(int x, int y) {
  int r = 0;
  switch (x) {
    case 10: r += 1;
    case 11: r += 2; break;
    case 12:
      switch (y) {
        case 0: r = 100; break; case 1: r = 101; break; case 2: r = 102; break;
        case 3: r = 103; break; case 4: r = 104; break; default: r = 105;
      }
      break;
    case 13: r += 4;
    case 14: r += 8;
    case 15: r += 16;
  }
  return r;
}
static int sparse(long x) {
  switch (x) {
    case -5: return 1; case 100: return 2; case 100000: return 3; case 0x7fffffffffffL: return 4;
    default: return 0;
  }
}

#define S1(x) x = x * 33 + (a[i & 7] ^ 0x1234567); a[(i + 3) & 7] += x >> 3;
#define S4(x) S1(x) S1(x) S1(x) S1(x)
#define S16(x) S4(x) S4(x) S4(x) S4(x)
#define S64(x) S16(x) S16(x) S16(x) S16(x)
#define S256(x) S64(x) S64(x) S64(x) S64(x)

static unsigned a[8];
/* More than 32 KB between the bit test and its target. */
static unsigned bittest(unsigned x, int n) {
  int i;
  for (i = 0; i < n; i++) {
    if (x & 8) { S256(x) S256(x) S256(x) S256(x) S256(x) }
    if ((x & 64) == 0) { S256(x) S256(x) S256(x) S256(x) S256(x) }
    if (i & 1) continue;
    x += i;
  }
  return x;
}

int main(void) {
  int i, s = 0;
  for (i = -2; i < 16; i++) s = s * 7 + dense(i);
  printf("%d\n", s);
  for (i = 8; i < 18; i++) s = s * 7 + nested(i, i) + nested(12, i - 10);
  printf("%d\n", s);
  printf("%d %d %d %d\n", sparse(-5), sparse(100), sparse(0x7fffffffffffL), sparse(7));
  printf("%u %u\n", bittest(8, 5), bittest(0x55, 4));
  return 0;
}
