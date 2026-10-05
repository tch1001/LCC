/* Preprocessor-heavy code: function-like macros, stringification, token
   pasting, X-macro tables, recursive-looking expansions, variadic macros
   and conditional compilation.  After preprocessing this is a large flat
   translation unit, which is the point: it stresses the parser and Elab
   with deeply nested expressions and many generated functions. */
#include <stdio.h>

#define STR_(x) #x
#define STR(x)  STR_(x)
#define CAT_(a, b) a ## b
#define CAT(a, b)  CAT_(a, b)

#define MAX(a, b) ((a) > (b) ? (a) : (b))
#define MIN(a, b) ((a) < (b) ? (a) : (b))
#define CLAMP(x, lo, hi) MIN(MAX((x), (lo)), (hi))
#define ABS(x) ((x) < 0 ? -(x) : (x))
#define SQUARE(x) ((x) * (x))
#define CUBE(x) (SQUARE(x) * (x))
#define POLY(x) (CUBE(x) - 3 * SQUARE(x) + 2 * (x) - 7)
#define SWAP(T, a, b) do { T t_ = (a); (a) = (b); (b) = t_; } while (0)
#define ARRAY_LEN(a) ((int) (sizeof (a) / sizeof (a)[0]))

#define REP2(m, i)  m(i) m(i + 1)
#define REP4(m, i)  REP2(m, i) REP2(m, i + 2)
#define REP8(m, i)  REP4(m, i) REP4(m, i + 4)
#define REP16(m, i) REP8(m, i) REP8(m, i + 8)

#define ADD_TERM(i) + (long) (i) * (i)
#define SUM_SQUARES_16 (0 REP16(ADD_TERM, 0))

/* X-macro table: one list, three uses */
#define SHAPES(X)                        \
  X(circle,    1, 3.14159265358979)      \
  X(square,    2, 1.0)                   \
  X(triangle,  3, 0.5)                   \
  X(pentagon,  5, 1.7204774005889666)    \
  X(hexagon,   6, 2.598076211353316)

#define DECL_ENUM(name, sides, k) CAT(SHAPE_, name),
enum shape { SHAPES(DECL_ENUM) SHAPE_COUNT };

#define DECL_NAME(name, sides, k) STR(name),
static const char *shape_names[] = { SHAPES(DECL_NAME) };

#define DECL_SIDES(name, sides, k) sides,
static const int shape_sides[] = { SHAPES(DECL_SIDES) };

#define DECL_AREA(name, sides, k)                                  \
  static double CAT(area_, name)(double a) { return (k) * (a) * (a); }
SHAPES(DECL_AREA)

#define DECL_FPTR(name, sides, k) CAT(area_, name),
static double (*area_fns[])(double) = { SHAPES(DECL_FPTR) };

/* generate a family of accumulator functions */
#define MAKE_ACC(n)                                          \
  static long CAT(acc_, n)(long x) { return x * (n) + (n); }
MAKE_ACC(1) MAKE_ACC(2) MAKE_ACC(3) MAKE_ACC(4)
MAKE_ACC(5) MAKE_ACC(6) MAKE_ACC(7) MAKE_ACC(8)

#define ACC_ENTRY(n) CAT(acc_, n),
static long (*accs[])(long) = { ACC_ENTRY(1) ACC_ENTRY(2) ACC_ENTRY(3) ACC_ENTRY(4)
                                ACC_ENTRY(5) ACC_ENTRY(6) ACC_ENTRY(7) ACC_ENTRY(8) };

/* variadic macros */
#define LOG(fmt, ...) printf("[log] " fmt "\n", __VA_ARGS__)
#define LOG0(msg)     printf("[log] %s\n", msg)
#define COUNT_ARGS(...) count_args_impl(0, __VA_ARGS__, -1)

static int count_args_impl(int first, ...)
{
  /* not a real varargs count -- just something deterministic */
  return first + 1;
}

#define VERSION_MAJOR 2
#define VERSION_MINOR 7
#define VERSION_STRING STR(VERSION_MAJOR) "." STR(VERSION_MINOR)

#if VERSION_MAJOR >= 2
#  define FEATURE_LEVEL 2
#elif VERSION_MAJOR == 1
#  define FEATURE_LEVEL 1
#else
#  define FEATURE_LEVEL 0
#endif

#ifndef DISABLED_FEATURE
#  define EXTRA_TERM(x) ((x) + 1)
#else
#  define EXTRA_TERM(x) (x)
#endif

#define DEEP1(x) ((x) + 1)
#define DEEP2(x) (DEEP1(x) * 2)
#define DEEP3(x) (DEEP2(x) - 3)
#define DEEP4(x) (DEEP3(x) * DEEP2(x))
#define DEEP5(x) (DEEP4(x) + DEEP3(DEEP1(x)))
#define DEEP6(x) (DEEP5(x) ^ DEEP4(DEEP2(x)))

static int values[] = { -5, -1, 0, 1, 2, 3, 7, 11, 100 };

int main(void)
{
  int i;
  long total = 0;

  printf("version %s feature level %d\n", VERSION_STRING, FEATURE_LEVEL);
  printf("stringify: %s %s %s\n", STR(MAX(1, 2)), STR(a + b), STR(CAT(x, y)));
  printf("sum of squares 0..15 = %ld\n", SUM_SQUARES_16);

  for (i = 0; i < ARRAY_LEN(values); i++) {
    int v = values[i];
    printf("v=%4d max=%d min=%d clamp=%d abs=%d sq=%d cube=%d poly=%d extra=%d\n",
           v, MAX(v, 3), MIN(v, 3), CLAMP(v, 0, 10), ABS(v),
           SQUARE(v), CUBE(v), POLY(v), EXTRA_TERM(v));
    total += POLY(v) + DEEP6(v);
    printf("  deep %d %d %d %d %d %d\n",
           DEEP1(v), DEEP2(v), DEEP3(v), DEEP4(v), DEEP5(v), DEEP6(v));
  }

  for (i = 0; i < SHAPE_COUNT; i++)
    printf("shape %-9s sides %d area(2) %.6f\n",
           shape_names[i], shape_sides[i], area_fns[i](2.0));

  {
    long x = 3;
    for (i = 0; i < 8; i++) { x = accs[i](x); total += x; }
    printf("acc chain = %ld\n", x);
  }

  {
    int a = 1, b = 2;
    double p = 0.5, q = 1.5;
    SWAP(int, a, b);
    SWAP(double, p, q);
    printf("swapped %d %d %.1f %.1f\n", a, b, p, q);
  }

  LOG("value %d and %s", 42, "text");
  LOG0("no arguments");
  printf("count args = %d\n", COUNT_ARGS(1, 2, 3));
  printf("total = %ld\n", total);
  return (int) (total % 128);
}
