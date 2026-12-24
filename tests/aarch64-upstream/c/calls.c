/* Stack arguments of every size, variadic calls and definitions, and calls
   through pointers. */
#include <stdarg.h>
extern int printf(const char *, ...);

static int small(int a, int b, int c, int d, int e, int f, int g, int h, char i, short j, char k,
                 int l, signed char m, long n, unsigned short o) {
  return a + b + c + d + e + f + g + h + i * 3 + j * 5 + k * 7 + l * 11 + m * 13 + (int)n * 17 +
         o * 19;
}
static double floats(float a, double b, float c, double d, float e, double f, float g, double h,
                     float i, double j, float k, float l, double m) {
  return a + b * 2 + c * 3 + d * 4 + e * 5 + f * 6 + g * 7 + h * 8 + i * 9 + j * 10 + k * 11 +
         l * 12 + m * 13;
}
static long mixed(int a, double b, long c, float d, char e, double f, int g, long h, short i,
                  int j, long k, char l, int m, float n, double o, double p, float q, double r,
                  float s, double t) {
  return a + (long)b * 2 + c * 3 + (long)d * 4 + e * 5 + (long)f * 6 + g * 7 + h * 8 + i * 9 +
         j * 10 + k * 11 + l * 12 + m * 13 + (long)(n + o + p + q + r + s + t);
}

static long va_ints(int n, ...) {
  va_list ap, cp;
  long s = 0;
  int i;
  va_start(ap, n);
  va_copy(cp, ap);
  for (i = 0; i < n; i++) s = s * 3 + va_arg(ap, int);
  for (i = 0; i < n; i++) s = s * 5 + va_arg(cp, int);
  va_end(ap);
  va_end(cp);
  return s;
}
static double va_mix(int a, int b, double c, const char *kinds, ...) {
  va_list ap;
  double s = a + b + c;
  va_start(ap, kinds);
  for (; *kinds; kinds++) switch (*kinds) {
      case 'i': s = s * 1.5 + va_arg(ap, int); break;
      case 'l': s = s * 1.5 + va_arg(ap, long); break;
      case 'd': s = s * 1.5 + va_arg(ap, double); break;
      default: s = -1;
    }
  va_end(ap);
  return s;
}
/* All argument registers and some stack taken by fixed parameters. */
static long va_deep(long a, long b, long c, long d, long e, long f, long g, long h, char i, int j,
                    ...) {
  va_list ap;
  long s = a + b + c + d + e + f + g + h + i + j;
  int k;
  va_start(ap, j);
  for (k = 0; k < j; k++) s = s * 7 + va_arg(ap, long);
  va_end(ap);
  return s;
}

static int twice(int (*f)(int, int, int, int, int, int, int, int, char, short, char, int,
                          signed char, long, unsigned short), int x) {
  return f(x, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, -12, 13, 14) * 2;
}
static int odd(int n);
static int even(int n) { return n == 0 ? 1 : odd(n - 1); }
static int odd(int n) { return n == 0 ? 0 : even(n - 1); }

int main(void) {
  printf("%d %d\n", small(1, 2, 3, 4, 5, 6, 7, 8, 9, -10, 11, -12, -13, 14, 15), twice(small, 5));
  printf("%.3f\n", floats(1, 2, 3, 4, 5, 6, 7, 8, 9.5f, 10.25, 11.5f, 12.75f, 13.125));
  printf("%ld\n", mixed(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20));
  printf("%ld %ld %ld\n", va_ints(0), va_ints(3, 1, 2, 3), va_ints(12, 1, 2, 3, 4, 5, 6, 7, 8, 9,
                                                                   10, 11, 12));
  printf("%.6f\n", va_mix(1, 2, 3.5, "idlidldddddddiiii", 1, 2.5, 3L, 4, 5.5, 6L, 7.5, 8.5, 9.5,
                          10.5, 11.5, 12.5, 13.5, 14, 15, 16, 17));
  printf("%ld\n", va_deep(1, 2, 3, 4, 5, 6, 7, 8, 9, 4, 10L, 11L, 12L, 13L));
  printf("%d %d\n", even(1001), odd(1001));
  return 0;
}
