/* A mini printf built on <stdarg.h>: %d %u %x %o %c %s %ld %lu %% and
   width/zero padding, plus a fixed-point %f.  Output goes to a buffer and
   is then written with real printf so both compilers can be compared.
   Exercises: va_list passed to a helper (va_list as a parameter),
   va_arg of several types, char buffers, recursion in the digit loop. */
#include <stdio.h>
#include <stdarg.h>

static char out[4096];
static int outlen;

static void put(char c) { if (outlen < (int) sizeof(out) - 1) out[outlen++] = c; }

static void put_str(const char *s, int width, int left)
{
  int n = 0, i;
  while (s[n]) n++;
  if (!left) for (i = n; i < width; i++) put(' ');
  for (i = 0; i < n; i++) put(s[i]);
  if (left) for (i = n; i < width; i++) put(' ');
}

static void put_uint(unsigned long long v, unsigned base, int upper,
                     int width, int zero, int neg)
{
  char tmp[32];
  int n = 0, i;
  const char *digits = upper ? "0123456789ABCDEF" : "0123456789abcdef";
  if (v == 0) tmp[n++] = '0';
  while (v != 0) { tmp[n++] = digits[v % base]; v /= base; }
  if (neg) { if (zero) { put('-'); width--; } else tmp[n++] = '-'; }
  for (i = n; i < width; i++) put(zero ? '0' : ' ');
  for (i = n - 1; i >= 0; i--) put(tmp[i]);
}

static void vformat(const char *fmt, va_list ap)
{
  while (*fmt) {
    if (*fmt != '%') { put(*fmt++); continue; }
    fmt++;
    {
      int left = 0, zero = 0, width = 0, lng = 0;
      if (*fmt == '-') { left = 1; fmt++; }
      if (*fmt == '0') { zero = 1; fmt++; }
      while (*fmt >= '0' && *fmt <= '9') { width = width * 10 + (*fmt - '0'); fmt++; }
      while (*fmt == 'l') { lng++; fmt++; }
      switch (*fmt) {
        case 'd': {
          long long v = lng ? va_arg(ap, long) : (long long) va_arg(ap, int);
          int neg = v < 0;
          unsigned long long u = neg ? (unsigned long long) (-v) : (unsigned long long) v;
          put_uint(u, 10, 0, width, zero, neg);
          break;
        }
        case 'u': {
          unsigned long long v = lng ? va_arg(ap, unsigned long)
                                     : (unsigned long long) va_arg(ap, unsigned);
          put_uint(v, 10, 0, width, zero, 0);
          break;
        }
        case 'x': case 'X': {
          unsigned long long v = lng ? va_arg(ap, unsigned long)
                                     : (unsigned long long) va_arg(ap, unsigned);
          put_uint(v, 16, *fmt == 'X', width, zero, 0);
          break;
        }
        case 'o': {
          unsigned long long v = (unsigned long long) va_arg(ap, unsigned);
          put_uint(v, 8, 0, width, zero, 0);
          break;
        }
        case 'c': put((char) va_arg(ap, int)); break;
        case 's': put_str(va_arg(ap, const char *), width, left); break;
        case 'f': {
          double d = va_arg(ap, double);
          int neg = d < 0.0;
          long long scaled;
          if (neg) d = -d;
          scaled = (long long) (d * 1000.0 + 0.5);
          put_uint((unsigned long long) (scaled / 1000), 10, 0, 0, 0, neg);
          put('.');
          put_uint((unsigned long long) (scaled % 1000), 10, 0, 3, 1, 0);
          break;
        }
        case '%': put('%'); break;
        default:  put('?'); break;
      }
      fmt++;
    }
  }
}

static void format(const char *fmt, ...)
{
  va_list ap;
  va_start(ap, fmt);
  vformat(fmt, ap);
  va_end(ap);
}

static int total(int n, ...)
{
  va_list ap;
  int i, s = 0;
  va_start(ap, n);
  for (i = 0; i < n; i++) s += va_arg(ap, int);
  va_end(ap);
  return s;
}

static double dtotal(int n, ...)
{
  va_list ap, copy;
  double s = 0.0;
  int i;
  va_start(ap, n);
  va_copy(copy, ap);
  for (i = 0; i < n; i++) s += va_arg(ap, double);
  for (i = 0; i < n; i++) s -= 0.5 * va_arg(copy, double);
  va_end(copy);
  va_end(ap);
  return s;
}

int main(void)
{
  outlen = 0;
  format("plain\n");
  format("d=%d u=%u x=%x X=%X o=%o\n", -12345, 4000000000u, 48879u, 48879u, 511u);
  format("pad |%8d|%-8d|%08d|\n", 42, 42, -42);
  format("str |%10s|%-10s|%s|\n", "abc", "abc", "");
  format("chr %c%c%c pct %%\n", 'x', 'y', 'z');
  format("long %ld %lu %lx\n", -1234567890123L, 18446744073709551615UL, 305419896UL);
  format("fixed %f %f %f\n", 3.14159, -2.5, 0.0009);
  out[outlen] = 0;
  printf("%s", out);
  printf("sum10 = %d\n", total(10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10));
  printf("sum0 = %d\n", total(0));
  printf("dtotal = %.4f\n", dtotal(5, 1.5, 2.25, -3.0, 8.125, 0.5));
  printf("outlen = %d\n", outlen);
  return outlen % 128;
}
