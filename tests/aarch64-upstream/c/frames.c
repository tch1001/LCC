/* Frames around every limit of the prologue and epilogue: the 512-byte reach
   of STP, 12-bit and shifted 12-bit immediates, and larger ones that need a
   register. The number of stack arguments varies the link offset. */
extern int printf(const char *, ...);

static int sum8(int a, int b, int c, int d, int e, int f, int g, int h) {
  return a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g + 8 * h;
}
static int sum9(int a, int b, int c, int d, int e, int f, int g, int h, int i) {
  return sum8(a, b, c, d, e, f, g, h) + 9 * i;
}
static int sum12(int a, int b, int c, int d, int e, int f, int g, int h, int i, int j, int k,
                 int l) {
  return sum9(a, b, c, d, e, f, g, h, i) + 10 * j + 11 * k + 12 * l;
}
static double fsum(double a, double b, double c, double d, double e, double f, double g, double h,
                   double i, double j, double k) {
  return a + b * 2 + c * 4 + d * 8 + e * 16 + f * 32 + g * 64 + h * 128 + i * 256 + j * 512 +
         k * 1024;
}

static void fill(volatile char *p, int n) {
  int i;
  for (i = 0; i < n; i++) p[i] = (char)(i * 7 + 1);
}
static int check(volatile char *p, int n) {
  int i, s = 0;
  for (i = 0; i < n; i++) s += p[i] == (char)(i * 7 + 1);
  return s == n;
}

#define FRAME(name, size, call)                                       \
  static int name(int depth) {                                        \
    volatile char buf[size];                                          \
    int r;                                                            \
    fill(buf, size);                                                  \
    r = call;                                                         \
    if (depth > 0) r += name(depth - 1);                              \
    return check(buf, size) ? r : -1000000;                           \
  }

FRAME(tiny0, 3, sum8(1, 2, 3, 4, 5, 6, 7, depth))
FRAME(tiny1, 3, sum9(1, 2, 3, 4, 5, 6, 7, 8, depth))
FRAME(under, 440, sum9(1, 2, 3, 4, 5, 6, 7, 8, depth))
FRAME(edge1, 456, sum8(1, 2, 3, 4, 5, 6, 7, depth))
FRAME(edge2, 472, sum12(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, depth))
FRAME(edge3, 480, sum9(1, 2, 3, 4, 5, 6, 7, 8, depth))
FRAME(edge4, 488, sum9(1, 2, 3, 4, 5, 6, 7, 8, depth))
FRAME(over0, 800, sum8(1, 2, 3, 4, 5, 6, 7, depth))
FRAME(over1, 800, sum9(1, 2, 3, 4, 5, 6, 7, 8, depth))
FRAME(over4, 800, sum12(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, depth))
FRAME(page0, 4096, sum8(1, 2, 3, 4, 5, 6, 7, depth))
FRAME(page1, 5000, sum9(1, 2, 3, 4, 5, 6, 7, 8, depth))
FRAME(big0, 70000, sum12(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, depth))
FRAME(huge, 17000000, (int)fsum(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, depth))

/* Enough stack arguments to push the link slot past the reach of STP. */
#define TEN(a) a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, a + 7, a + 8, a + 9
#define PTEN(p) long p##0, long p##1, long p##2, long p##3, long p##4, long p##5, long p##6, \
    long p##7, long p##8, long p##9
static long many(PTEN(a), PTEN(b), PTEN(c), PTEN(d), PTEN(e), PTEN(f), PTEN(g), PTEN(h), long last) {
  return a0 + 2 * b1 + 3 * c2 + 4 * d3 + 5 * e4 + 6 * f5 + 7 * g6 + 8 * h7 + 9 * h9 + last;
}
FRAME(wide, 1000, (int)many(TEN(1L), TEN(2L), TEN(3L), TEN(4L), TEN(5L), TEN(6L), TEN(7L),
                            TEN(8L), depth))

static int leaf(void) { return 42; }

int main(void) {
  printf("%d %d %d %d\n", leaf(), tiny0(3), tiny1(3), under(3));
  printf("%d %d %d %d\n", edge1(3), edge2(3), edge3(3), edge4(3));
  printf("%d %d %d %d %d\n", over0(3), over1(3), over4(3), page0(3), page1(3));
  printf("%d %d %d\n", big0(2), huge(1), wide(2));
  return 0;
}
