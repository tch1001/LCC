/* A small C library over putchar, getchar and exit, for programs that are
   compiled to an executable file without a system library. It is included in
   front of a test program, whose main function gets the name user_main.

   printf is a macro: the arguments go into an array of numbers, since the
   variadic functions of C need builtins without a proof. */
#ifndef START_H
#define START_H

int putchar(int c);
int getchar(void);
void exit(int status);

#include <stddef.h>

struct print_arg { long long i; double d; };

static char *out_buffer;    /* sprintf */
static int out_count;

static void out(int c)
{
  if (out_buffer) out_buffer[out_count] = c; else putchar(c);
  out_count++;
}

static void pad(int c, int n) { while (n-- > 0) out(c); }

/* The exact decimal digits of a number. */

static char digits[1500];
static int digit_count, point;

static void put_limb(unsigned v, int width)
{
  for (int k = width - 1; k >= 0; k--) { digits[digit_count + k] = '0' + v % 10; v /= 10; }
  digit_count += width;
}

static void expand(unsigned long long m, int e)
{
  unsigned big[40];
  int n = 0;
  digit_count = 0;
  if (e >= 0) {
    big[n++] = m % 1000000000; m /= 1000000000;
    while (m) { big[n++] = m % 1000000000; m /= 1000000000; }
    while (e > 0) {
      int step = e < 29 ? e : 29;
      unsigned long long carry = 0;
      for (int k = 0; k < n; k++) {
        carry += (unsigned long long) big[k] << step;
        big[k] = carry % 1000000000;
        carry /= 1000000000;
      }
      while (carry) { big[n++] = carry % 1000000000; carry /= 1000000000; }
      e -= step;
    }
    while (n > 0) put_limb(big[--n], 9);
    point = digit_count;
  } else {
    unsigned long long whole = -e < 64 ? m >> -e : 0;
    for (int k = 0; k < 19; k++) { digits[18 - k] = '0' + whole % 10; whole /= 10; }
    digit_count = 19;
    point = 19;
    /* The fraction is big[n-1] ... big[0], with 32 n bits. */
    n = (-e + 31) / 32;
    if (n < 2) n = 2;
    for (int k = 0; k < n; k++) big[k] = 0;
    /* m * 2^(32 n + e) without the bits of the whole part */
    int shift = 32 * n + e;
    int word = shift / 32, bit = shift % 32;
    unsigned long long low = (m & 0xffffffff) << bit;
    unsigned long long high = (m >> 32) << bit;
    big[word] = low;
    unsigned long long t = (low >> 32) + (high & 0xffffffff);
    if (word + 1 < n) big[word + 1] = t;
    t = (t >> 32) + (high >> 32);
    if (word + 2 < n) big[word + 2] = t;
    for (;;) {
      unsigned long long carry = 0;
      int zero = 1;
      for (int k = 0; k < n; k++) {
        if (big[k]) zero = 0;
        carry += (unsigned long long) big[k] * 1000000000;
        big[k] = carry;
        carry >>= 32;
      }
      if (zero) break;
      put_limb(carry, 9);
    }
  }
}

/* Keep k digits, rounding to nearest, ties to even. */
static void keep(int k)
{
  int up = 0;
  if (k < 0) { digit_count = 0; return; }
  if (k < digit_count) {
    if (digits[k] > '5') up = 1;
    else if (digits[k] == '5') {
      up = k > 0 && (digits[k - 1] - '0') % 2;
      for (int j = k + 1; j < digit_count; j++) if (digits[j] != '0') { up = 1; break; }
    }
    digit_count = k;
    if (up) {
      int j = k - 1;
      while (j >= 0 && digits[j] == '9') digits[j--] = '0';
      if (j >= 0) digits[j]++;
      else {
        for (int i = digit_count; i > 0; i--) digits[i] = digits[i - 1];
        digits[0] = '1';
        digit_count++;
        point++;
      }
    }
  }
  while (digit_count < k) digits[digit_count++] = '0';
}

static void drop_zeros(void)
{
  int k = 0;
  while (k < digit_count && digits[k] == '0') k++;
  for (int j = k; j < digit_count; j++) digits[j - k] = digits[j];
  digit_count -= k;
  point -= k;
}

static char text[1700];
static int text_size;

static void put(int c) { text[text_size++] = c; }

static void fixed(int precision, int strip, int alternative)
{
  int end;
  if (point < 1) {
    int more = 1 - point;
    for (int k = digit_count - 1; k >= 0; k--) digits[k + more] = digits[k];
    for (int k = 0; k < more; k++) digits[k] = '0';
    digit_count += more;
    point += more;
  }
  keep(point + precision);
  end = digit_count;
  if (strip) while (end > point && digits[end - 1] == '0') end--;
  for (int k = 0; k < point; k++) put(digits[k]);
  if (end > point || alternative) put('.');
  for (int k = point; k < end; k++) put(digits[k]);
}

static void scientific(int precision, int strip, int alternative, int letter)
{
  int e = digit_count ? point - 1 : 0, end;
  if (digit_count) {
    int before = point;
    keep(precision + 1);
    if (point > before) { e++; digit_count--; }
  } else while (digit_count <= precision) digits[digit_count++] = '0';
  end = digit_count;
  if (strip) while (end > 1 && digits[end - 1] == '0') end--;
  put(digits[0]);
  if (end > 1 || alternative) put('.');
  for (int k = 1; k < end; k++) put(digits[k]);
  put(letter);
  if (e < 0) { put('-'); e = -e; } else put('+');
  if (e >= 100) put('0' + e / 100);
  put('0' + e / 10 % 10);
  put('0' + e % 10);
}

static int number(double x, int conversion, int precision, int alternative)
{
  union { double d; unsigned long long n; } u;
  int e, upper = conversion >= 'A' && conversion <= 'Z';
  unsigned long long m;
  u.d = x;
  m = u.n & 0xfffffffffffffULL;
  e = u.n >> 52 & 0x7ff;
  text_size = 0;
  if (e == 0x7ff) {
    const char *s = m ? (upper ? "NAN" : "nan") : (upper ? "INF" : "inf");
    while (*s) put(*s++);
    return 0;
  }
  if (e) m |= 1ULL << 52; else e = 1;
  expand(m, e - 1075);
  if (precision < 0) precision = 6;
  if (upper) conversion += 'a' - 'A';
  if (conversion == 'f') fixed(precision, 0, alternative);
  else {
    drop_zeros();
    if (conversion == 'e') scientific(precision, 0, alternative, upper ? 'E' : 'e');
    else {
      int exponent;
      if (precision == 0) precision = 1;
      if (digit_count) keep(precision); else point = 1;
      exponent = point - 1;
      if (exponent < -4 || exponent >= precision) scientific(precision - 1, !alternative, alternative, upper ? 'E' : 'e');
      else fixed(precision - 1 - exponent, !alternative, alternative);
    }
  }
  return 1;
}

static int print_formatted(const char *f, struct print_arg *a)
{
  out_count = 0;
  a++;
  for (; *f; f++) {
    int left = 0, zero = 0, plus = 0, space = 0, alternative = 0, width = 0, precision = -1, size = 4, sign = 0, c;
    if (*f != '%') { out(*f); continue; }
    f++;
    for (;; f++) {
      if (*f == '-') left = 1; else if (*f == '0') zero = 1; else if (*f == '+') plus = 1;
      else if (*f == ' ') space = 1; else if (*f == '#') alternative = 1; else break;
    }
    if (*f == '*') { width = (a++)->i; f++; if (width < 0) { left = 1; width = -width; } }
    else while (*f >= '0' && *f <= '9') width = width * 10 + *f++ - '0';
    if (*f == '.') {
      f++;
      precision = 0;
      if (*f == '*') { precision = (a++)->i; f++; }
      else while (*f >= '0' && *f <= '9') precision = precision * 10 + *f++ - '0';
    }
    for (;; f++) {
      if (*f == 'l' || *f == 'z' || *f == 'j' || *f == 't') size = 8;
      else if (*f == 'h') size = size == 2 ? 1 : 2;
      else break;
    }
    c = *f;
    text_size = 0;
    if (c == '%') { out('%'); continue; }
    if (c == 'c') put((a++)->i);
    else if (c == 's') {
      const char *s = (const char *) (a++)->i;
      int n = 0;
      while (n != precision && s[n]) n++;
      if (!left) pad(' ', width - n);
      for (int k = 0; k < n; k++) out(s[k]);
      if (left) pad(' ', width - n);
      continue;
    }
    else if (c == 'f' || c == 'e' || c == 'g' || c == 'F' || c == 'E' || c == 'G') {
      union { double d; long long n; } u;
      u.d = (a++)->d;
      if (u.n < 0) { sign = '-'; u.n &= 0x7fffffffffffffffLL; }
      else if (plus) sign = '+'; else if (space) sign = ' ';
      if (!number(u.d, c, precision, alternative)) zero = 0;
    } else {
      long long n = (a++)->i;
      unsigned long long u;
      unsigned base = c == 'o' ? 8 : c == 'x' || c == 'X' || c == 'p' ? 16 : 10;
      const char *digit = c == 'X' ? "0123456789ABCDEF" : "0123456789abcdef";
      char reversed[24];
      int count = 0;
      if (c == 'p') { size = 8; alternative = 1; }
      if (c == 'd' || c == 'i') {
        if (size == 4) n = (int) n; else if (size == 2) n = (short) n; else if (size == 1) n = (signed char) n;
        u = n;
        if (n < 0) { sign = '-'; u = -u; } else if (plus) sign = '+'; else if (space) sign = ' ';
      } else {
        u = n;
        if (size == 4) u = (unsigned) u; else if (size == 2) u = (unsigned short) u; else if (size == 1) u = (unsigned char) u;
      }
      if (alternative && base == 16 && u) sign = c == 'X' ? 'X' : 'x';
      while (u) { reversed[count++] = digit[u % base]; u /= base; }
      if (alternative && base == 8 && precision <= count) precision = count + 1;
      if (precision < 0) precision = 1; else zero = 0;
      for (int k = precision - count; k > 0; k--) put('0');
      while (count) put(reversed[--count]);
    }
    {
      int n = text_size + (sign ? sign == 'x' || sign == 'X' ? 2 : 1 : 0);
      if (!left && !zero) pad(' ', width - n);
      if (sign == 'x' || sign == 'X') { out('0'); out(sign); } else if (sign) out(sign);
      if (!left && zero) pad('0', width - n);
      for (int k = 0; k < text_size; k++) out(text[k]);
      if (left) pad(' ', width - n);
    }
  }
  return out_count;
}

static int print_to(char *buffer, const char *f, struct print_arg *a)
{
  int n;
  out_buffer = buffer;
  n = print_formatted(f, a);
  buffer[n] = 0;
  out_buffer = 0;
  return n;
}

#define ARG_(x) , { _Generic((x), double: 0LL, float: 0LL, default: (long long) (x)), \
                    _Generic((x), double: (x), float: (x), default: 0.0) }
#define FIRST_(f, ...) f
#define COUNT_(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, n, ...) n
#define SELECT__(n) ARGS_##n
#define SELECT_(n) SELECT__(n)
#define ARGS_1(f) (struct print_arg[]) { { 0, 0.0 }  }
#define ARGS_2(f, a1) (struct print_arg[]) { { 0, 0.0 } ARG_(a1) }
#define ARGS_3(f, a1, a2) (struct print_arg[]) { { 0, 0.0 } ARG_(a1) ARG_(a2) }
#define ARGS_4(f, a1, a2, a3) (struct print_arg[]) { { 0, 0.0 } ARG_(a1) ARG_(a2) ARG_(a3) }
#define ARGS_5(f, a1, a2, a3, a4) (struct print_arg[]) { { 0, 0.0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) }
#define ARGS_6(f, a1, a2, a3, a4, a5) (struct print_arg[]) { { 0, 0.0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) }
#define ARGS_7(f, a1, a2, a3, a4, a5, a6) (struct print_arg[]) { { 0, 0.0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) }
#define ARGS_8(f, a1, a2, a3, a4, a5, a6, a7) (struct print_arg[]) { { 0, 0.0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) }
#define ARGS_9(f, a1, a2, a3, a4, a5, a6, a7, a8) (struct print_arg[]) { { 0, 0.0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) ARG_(a8) }
#define ARGS_10(f, a1, a2, a3, a4, a5, a6, a7, a8, a9) (struct print_arg[]) { { 0, 0.0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) ARG_(a8) ARG_(a9) }
#define ARGS_11(f, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10) (struct print_arg[]) { { 0, 0.0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) ARG_(a8) ARG_(a9) ARG_(a10) }
#define ARGS_12(f, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11) (struct print_arg[]) { { 0, 0.0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) ARG_(a8) ARG_(a9) ARG_(a10) ARG_(a11) }
#define ARGS_13(f, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12) (struct print_arg[]) { { 0, 0.0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) ARG_(a8) ARG_(a9) ARG_(a10) ARG_(a11) ARG_(a12) }
#define ARGS_14(f, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13) (struct print_arg[]) { { 0, 0.0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) ARG_(a8) ARG_(a9) ARG_(a10) ARG_(a11) ARG_(a12) ARG_(a13) }
#define ARGS_15(f, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14) (struct print_arg[]) { { 0, 0.0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) ARG_(a8) ARG_(a9) ARG_(a10) ARG_(a11) ARG_(a12) ARG_(a13) ARG_(a14) }
#define ARGS_16(f, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15) (struct print_arg[]) { { 0, 0.0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) ARG_(a8) ARG_(a9) ARG_(a10) ARG_(a11) ARG_(a12) ARG_(a13) ARG_(a14) ARG_(a15) }
#define ARGS_17(f, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16) (struct print_arg[]) { { 0, 0.0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) ARG_(a8) ARG_(a9) ARG_(a10) ARG_(a11) ARG_(a12) ARG_(a13) ARG_(a14) ARG_(a15) ARG_(a16) }
#define ARGS_18(f, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17) (struct print_arg[]) { { 0, 0.0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) ARG_(a8) ARG_(a9) ARG_(a10) ARG_(a11) ARG_(a12) ARG_(a13) ARG_(a14) ARG_(a15) ARG_(a16) ARG_(a17) }
#define ARGS_19(f, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18) (struct print_arg[]) { { 0, 0.0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) ARG_(a8) ARG_(a9) ARG_(a10) ARG_(a11) ARG_(a12) ARG_(a13) ARG_(a14) ARG_(a15) ARG_(a16) ARG_(a17) ARG_(a18) }
#define ARGS_20(f, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19) (struct print_arg[]) { { 0, 0.0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) ARG_(a8) ARG_(a9) ARG_(a10) ARG_(a11) ARG_(a12) ARG_(a13) ARG_(a14) ARG_(a15) ARG_(a16) ARG_(a17) ARG_(a18) ARG_(a19) }
#define ARGS_(...) SELECT_(COUNT_(__VA_ARGS__, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0))(__VA_ARGS__)
#define printf(...) print_formatted(FIRST_(__VA_ARGS__, 0), ARGS_(__VA_ARGS__))
#define sprintf(b, ...) print_to(b, FIRST_(__VA_ARGS__, 0), ARGS_(__VA_ARGS__))

static int puts(const char *s) { while (*s) putchar(*s++); return putchar('\n'); }

static long write(int file, const void *data, unsigned long n)
{
  const char *s = data;
  if (file == 1) for (unsigned long k = 0; k < n; k++) putchar(s[k]);
  return n;
}

/* Memory comes from an array and is reused by blocks of the same size. */

#ifndef HEAP
#define HEAP 0x200000
#endif
static double heap[HEAP / 8];
static unsigned long heap_used;
static void *free_blocks[64];

static void *malloc(unsigned long n)
{
  int k = 4;
  while ((1UL << k) < n + 16) k++;
  if (free_blocks[k]) {
    char *p = free_blocks[k];
    free_blocks[k] = *(void **) p;
    return p;
  }
  if (heap_used + (1UL << k) > HEAP) return 0;
  {
    char *p = (char *) heap + heap_used;
    heap_used += 1UL << k;
    *(long *) p = k;
    return p + 16;
  }
}

static void free(void *p)
{
  if (p) {
    long k = *(long *) ((char *) p - 16);
    *(void **) p = free_blocks[k];
    free_blocks[k] = p;
  }
}

static void *calloc(unsigned long n, unsigned long size)
{
  char *p = malloc(n * size);
  if (p) for (unsigned long k = 0; k < n * size; k++) p[k] = 0;
  return p;
}

static void swap_bytes(char *p, char *q, unsigned long size)
{
  while (size--) { char c = *p; *p++ = *q; *q++ = c; }
}

static void sift(char *base, unsigned long k, unsigned long n, unsigned long size, int (*compare)(const void *, const void *))
{
  for (;;) {
    unsigned long child = 2 * k + 1;
    if (child >= n) return;
    if (child + 1 < n && compare(base + child * size, base + (child + 1) * size) < 0) child++;
    if (compare(base + k * size, base + child * size) >= 0) return;
    swap_bytes(base + k * size, base + child * size, size);
    k = child;
  }
}

static void qsort(void *data, unsigned long n, unsigned long size, int (*compare)(const void *, const void *))
{
  char *base = data;
  for (unsigned long k = n / 2; k-- > 0; ) sift(base, k, n, size, compare);
  while (n > 1) {
    n--;
    swap_bytes(base, base + n * size, size);
    sift(base, 0, n, size, compare);
  }
}

static double fabs(double x) { return x < 0 ? -x : x; }

static double sqrt(double x)
{
  /* The bits of the root, one by one: exact and correctly rounded. */
  union { double d; unsigned long long n; } u;
  unsigned long long m, root = 0, rest = 0;
  int e;
  if (!(x > 0)) return x;
  u.d = x;
  e = u.n >> 52;
  m = u.n & 0xfffffffffffffULL;
  if (e == 0x7ff) return x;
  if (e) m |= 1ULL << 52; else { e = 1; while (!(m >> 52)) { m <<= 1; e--; } }
  e -= 1023;
  if (e & 1) { m <<= 1; e--; }
  /* m has 52 fractional bits; 54 bits of the root */
  for (int k = 53; k >= 0; k--) {
    int s = 2 * k - 54;
    unsigned long long two = s >= 0 ? m >> s & 3 : s >= -1 ? m << 1 & 3 : 0;
    rest = rest << 2 | two;
    root <<= 1;
    if (rest >= 2 * root + 1) { rest -= 2 * root + 1; root++; }
  }
  /* root has 53 fractional bits and a leading one: round to 52 */
  {
    unsigned long long r = root >> 1;
    if ((root & 1) && (rest || (r & 1))) r++;
    u.n = ((unsigned long long) (e / 2 + 1022) << 52) + r;
  }
  return u.d;
}

static unsigned long strlen(const char *s) { unsigned long n = 0; while (s[n]) n++; return n; }

#define main user_main
#endif
