/* Block copies of every size and alignment, volatile accesses, bit counting,
   floating-point builtins, annotations and inline assembly. */
extern int printf(const char *, ...);
extern void *memcpy(void *, const void *, unsigned long);

#define COPY(n)                                                         \
  struct s##n { char c[n]; };                                           \
  static struct s##n g##n;                                              \
  static int copy##n(struct s##n *p, int seed) {                        \
    struct s##n a, b;                                                   \
    int i, s = 0;                                                       \
    for (i = 0; i < n; i++) a.c[i] = (char)(seed + i * 5);              \
    b = a;                                                              \
    *p = b;                                                             \
    g##n = *p;                                                          \
    for (i = 0; i < n; i++) s = s * 31 + g##n.c[i] + b.c[i];            \
    return s;                                                           \
  }
COPY(1) COPY(2) COPY(3) COPY(5) COPY(7) COPY(8) COPY(11) COPY(15) COPY(16) COPY(23) COPY(31)
COPY(47) COPY(63) COPY(64) COPY(65) COPY(79) COPY(111) COPY(127) COPY(128) COPY(255) COPY(1000)

struct aligned { double d[9]; int i; };
static struct aligned garr[4];
static double copy_aligned(int k) {
  struct aligned x[3];
  int i;
  for (i = 0; i < 9; i++) x[1].d[i] = i + k;
  x[1].i = k;
  x[2] = x[1];
  x[0] = x[2];
  garr[k & 3] = x[0];
  return garr[k & 3].d[8] + garr[k & 3].i;
}

static volatile signed char vsc; static volatile unsigned char vuc; static volatile short vss;
static volatile unsigned short vus; static volatile int vi; static volatile long vl;
static volatile float vf; static volatile double vd;
struct far { char pad[40000]; volatile int x; volatile long y; };
static struct far big;

static double volatiles(struct far *p, int v) {
  volatile int local[3];
  vsc = v; vuc = v; vss = v; vus = v; vi = v; vl = v; vf = v; vd = v;
  local[2] = v; p->x = v; p->y = v + 1;
  return vsc + vuc + vss + vus + vi + vl + vf + vd + local[2] + p->x + p->y;
}

static long bits(unsigned x, unsigned long y) {
  long r = __builtin_clz(x) + 100 * __builtin_ctz(x) + 10000 * __builtin_clzll(y) +
           1000000 * __builtin_ctzll(y);
  return r + (long)__builtin_bswap32(x) + (long)__builtin_bswap16(x) + (long)__builtin_bswap64(y);
}
static double fp(double x, double y) {
#ifdef __COMPCERT__
  return __builtin_fsqrt(x) + __builtin_fmax(x, y) * 2 + __builtin_fmin(x, y) * 3 +
         __builtin_fmadd(x, y, 1.0) + __builtin_fmsub(x, y, 1.0) + __builtin_fnmadd(x, y, 1.0) +
         __builtin_fnmsub(x, y, 1.0) + __builtin_fabs(-x) + __builtin_cls(-1000) +
         __builtin_clsll(12345678L);
#else
  return __builtin_sqrt(x) + __builtin_fmax(x, y) * 2 + __builtin_fmin(x, y) * 3 +
         (x * y + 1.0) + (-(x * y) + 1.0) + (-(x * y) - 1.0) + (x * y - 1.0) + __builtin_fabs(-x) +
         __builtin_clrsb(-1000) + __builtin_clrsbll(12345678L);
#endif
}
static int notes(int x) {
#ifdef __COMPCERT__
  int y;
  __builtin_annot("x is %1, twice", x);
  y = __builtin_annot_intval("value %1 of %%", x + 1);
  __builtin_membar();
  return y;
#else
  return x + 1;
#endif
}

int main(void) {
  static char buf[1200];
#define USE(n) copy##n((struct s##n *)(buf + (n & 7)), n)
  printf("%d %d %d %d %d %d %d\n", USE(1), USE(2), USE(3), USE(5), USE(7), USE(8), USE(11));
  printf("%d %d %d %d %d %d %d\n", USE(15), USE(16), USE(23), USE(31), USE(47), USE(63), USE(64));
  printf("%d %d %d %d %d %d %d\n", USE(65), USE(79), USE(111), USE(127), USE(128), USE(255),
         USE(1000));
  printf("%.2f %.2f\n", copy_aligned(5), copy_aligned(6));
  printf("%.2f\n", volatiles(&big, 1234567));
  printf("%ld\n", bits(0x00123400u, 0x0000123456780000ul));
  printf("%.6f\n", fp(2.25, 7.5));
  printf("%d\n", notes(6));
  return 0;
}
