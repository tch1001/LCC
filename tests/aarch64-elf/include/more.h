/* More of a C library, for the programs of CompCert's own test directories
   (tests/aarch64-elf-upstream.sh). It comes after start.h. The functions of
   math.h have errors of a few units in the last place. */
#ifndef MORE_H
#define MORE_H
#include "start.h"

static void *memset(void *data, int c, unsigned long n)
{
  char *p = data;
  while (n-- > 0) *p++ = c;
  return data;
}

static void *memcpy(void *data, const void *from, unsigned long n)
{
  char *p = data;
  const char *q = from;
  while (n-- > 0) *p++ = *q++;
  return data;
}

static int memcmp(const void *a, const void *b, unsigned long n)
{
  const unsigned char *p = a, *q = b;
  for (; n > 0; n--, p++, q++) if (*p != *q) return *p < *q ? -1 : 1;
  return 0;
}

static int strcmp(const char *a, const char *b)
{
  while (*a && *a == *b) { a++; b++; }
  return (unsigned char) *a - (unsigned char) *b;
}

static char *strcpy(char *to, const char *from)
{
  char *p = to;
  while ((*p++ = *from++) != 0) ;
  return to;
}

static long atol(const char *s)
{
  long n = 0;
  int minus = *s == '-';
  if (*s == '-' || *s == '+') s++;
  while (*s >= '0' && *s <= '9') n = 10 * n + (*s++ - '0');
  return minus ? -n : n;
}

static void abort(void) { exit(134); }
static int atoi(const char *s) { return atol(s); }
static int toupper(int c) { return c >= 'a' && c <= 'z' ? c - 'a' + 'A' : c; }

static void *realloc(void *p, unsigned long n)
{
  char *q = malloc(n);
  if (p && q) {
    unsigned long old = (1UL << *(long *) ((char *) p - 16)) - 16;
    memcpy(q, p, old < n ? old : n);
    free(p);
  }
  return q;
}

/* glibc's numbers */
static unsigned lib_random[34 + 31];
static int lib_random_index = -1;

static int rand(void)
{
  if (lib_random_index < 0) {
    int r = 1;
    lib_random[0] = 1;
    for (int k = 1; k < 31; k++) {
      r = 16807LL * r % 2147483647;
      if (r < 0) r += 2147483647;
      lib_random[k] = r;
    }
    lib_random_index = 0;
    for (int k = 0; k < 310; k++) {
      lib_random[lib_random_index] += lib_random[(lib_random_index + 28) % 31];
      lib_random_index = (lib_random_index + 1) % 31;
    }
  }
  {
    unsigned x = lib_random[lib_random_index] += lib_random[(lib_random_index + 28) % 31];
    lib_random_index = (lib_random_index + 1) % 31;
    return x >> 1;
  }
}

/* Merging, which keeps the order of equal elements like the sort of glibc. */
static void lib_sort(char *data, char *other, unsigned long n, unsigned long size, int (*compare)(const void *, const void *))
{
  unsigned long half = n / 2, i = 0, j = half;
  if (n < 2) return;
  lib_sort(data, other, half, size, compare);
  lib_sort(data + half * size, other, n - half, size, compare);
  for (unsigned long k = 0; k < n; k++)
    memcpy(other + k * size,
           data + (j >= n || (i < half && compare(data + i * size, data + j * size) <= 0) ? i++ : j++) * size, size);
  memcpy(data, other, n * size);
}

static void lib_merge_sort(void *data, unsigned long n, unsigned long size, int (*compare)(const void *, const void *))
{
  char *other = malloc(n * size);
  lib_sort(data, other, n, size, compare);
  free(other);
}
#define qsort lib_merge_sort

/* Files: 1 and 2 are the output, all others are the input. */
typedef struct { int number; } FILE;
static FILE lib_files[3];
#define stdin (&lib_files[0])
#define stdout (&lib_files[1])
#define stderr (&lib_files[2])
static FILE *fopen(const char *name, const char *mode) { return stdin; }
static int ungetc(int c, FILE *f) { return EOF; }
static int fclose(FILE *f) { return 0; }
static int fflush(FILE *f) { return 0; }
static int putc(int c, FILE *f) { if (f == stdout) putchar(c); return c; }
#define fputc putc
static int fputs(const char *s, FILE *f) { while (*s) putc(*s++, f); return 0; }
#define fprintf(f, ...) ((f) == stdout ? printf(__VA_ARGS__) : 0)
static void perror(const char *s) { }
static char *fgets(char *line, int n, FILE *f)
{
  int k = 0;
  while (k < n - 1) {
    int c = getchar();
    if (c == EOF) break;
    line[k++] = c;
    if (c == '\n') break;
  }
  if (k == 0) return 0;
  line[k] = 0;
  return line;
}

/* Mathematics */

static double floor(double x)
{
  double y;
  if (!(fabs(x) < 4503599627370496.0)) return x;
  y = (double) (long) x;
  return y > x ? y - 1 : y;
}

static double fmod(double x, double y)
{
  double r = fabs(x), a = fabs(y);
  while (r >= a) {
    double s = a;
    while (r - s >= s) s += s;
    r -= s;
  }
  return x < 0 ? -r : r;
}

/* sin(x + e) and cos(x + e) for |x| < 0.8 */
static double lib_sin(double x, double e)
{
  double z = x * x, s = 0;
  for (int n = 19; n >= 5; n -= 2) s = (s + 1) * -z / (n * (n - 1));
  return x + (x * ((s + 1) * -z / 6) + e);
}

static double lib_cos(double x, double e)
{
  double z = x * x, s = 0, h = 0.5 * z, w;
  for (int n = 20; n >= 4; n -= 2) s = (s + 1) * -z / (n * (n - 1));
  /* 1 - z/2 * (1 + s) */
  w = 1 - h;
  return w + ((1 - w - h) - h * s - x * e);
}

/* The multiple of pi/2 next to x, and the rest in two parts. */
static int lib_reduce(double x, double *high, double *low)
{
  double n = floor(x * 0.63661977236758134308 + 0.5);
  double a = x - n * 1.57079632673412561417e+00, b = n * 6.07710050630396597660e-11, t;
  double c = n * 2.02226624879595063154e-21;
  t = a - b;
  b = (a - t) - b;
  *high = t + (b - c);
  *low = (t - *high) + (b - c);
  return (int) ((long) n & 3);
}

static double sin(double x)
{
  double a, e;
  int k = lib_reduce(x, &a, &e);
  a = k & 1 ? lib_cos(a, e) : lib_sin(a, e);
  return k & 2 ? -a : a;
}

static double cos(double x)
{
  double a, e;
  int k = lib_reduce(x, &a, &e);
  a = k & 1 ? lib_sin(a, e) : lib_cos(a, e);
  return k == 1 || k == 2 ? -a : a;
}

static float fabsf(float x) { return x < 0 ? -x : x; }
static float sinf(float x) { return sin(x); }
static float cosf(float x) { return cos(x); }

/* The angle of (x, y) in the first quadrant, by halving it three times. */
static double atan2(double y, double x)
{
  double a = fabs(x), b = fabs(y), t, z, s = 0, angle;
  int swap = b > a, scale = 1;
  if (a == 0 && b == 0) return x < 0 ? 3.14159265358979323846 : 0;
  t = swap ? a / b : b / a;
  while (t > 0.1) { t = t / (1 + sqrt(1 + t * t)); scale *= 2; }
  z = t * t;
  for (int n = 25; n >= 3; n -= 2) s = -z * (1.0 / n + s);
  angle = scale * (t + t * s);
  if (swap) angle = 1.57079632679489661923 - angle;
  if (x < 0) angle = 3.14159265358979323846 - angle;
  return y < 0 ? -angle : angle;
}

static double asin(double x) { return atan2(x, sqrt((1 - x) * (1 + x))); }

/* for integer exponents */
static double pow(double x, double y)
{
  double r = 1;
  int minus = y < 0;
  for (long n = (long) fabs(y); n > 0; n >>= 1, x *= x) if (n & 1) r *= x;
  return minus ? 1 / r : r;
}

#define assert(condition) ((condition) ? (void) 0 : abort())

#endif
