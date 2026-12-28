/* A small C library over putchar and getchar, for programs that lcc-arm
   -static compiles to an executable file without a system library. It is
   included in front of a test program. This is the library of lane
   aarch64-back (tests/aarch64-elf/include/start.h) for a target with pointers
   and long of 32 bits.

   printf is a macro: the arguments go into an array, since calls of variadic
   functions with more arguments than parameters have no semantics in CompCert
   C. An argument has three fields, an integer, a floating-point number and a
   pointer, because a pointer cannot be converted to long long here.

   %p with a pointer other than null computes with the address, which the
   semantics of CompCert C does not define. */
#ifndef START_H
#define START_H

#define EOF (-1)

int putchar(int c);
int getchar(void);

#include <stddef.h>

struct lib_print_arg { long long i; double d; const void *p; };

static char *lib_out_buffer;    /* sprintf */
static int lib_out_count;

static int lib_out_off;         /* fprintf to another file than stdout */

static void lib_out(int c)
{
  if (lib_out_buffer) lib_out_buffer[lib_out_count] = c; else if (!lib_out_off) putchar(c);
  lib_out_count++;
}

static void lib_pad(int c, int n) { while (n-- > 0) lib_out(c); }

/* The exact decimal lib_digits of a lib_number. */

static char lib_digits[1500];
static int lib_digit_count, lib_point;

static void lib_put_limb(unsigned v, int width)
{
  for (int k = width - 1; k >= 0; k--) { lib_digits[lib_digit_count + k] = '0' + v % 10; v /= 10; }
  lib_digit_count += width;
}

static void lib_expand(unsigned long long m, int e)
{
  unsigned big[40];
  int n = 0;
  lib_digit_count = 0;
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
    while (n > 0) lib_put_limb(big[--n], 9);
    lib_point = lib_digit_count;
  } else {
    unsigned long long whole = -e < 64 ? m >> -e : 0;
    for (int k = 0; k < 19; k++) { lib_digits[18 - k] = '0' + whole % 10; whole /= 10; }
    lib_digit_count = 19;
    lib_point = 19;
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
      lib_put_limb(carry, 9);
    }
  }
}

/* Keep k lib_digits, rounding to nearest, ties to even. */
static void lib_keep(int k)
{
  int up = 0;
  if (k < 0) { lib_digit_count = 0; return; }
  if (k < lib_digit_count) {
    if (lib_digits[k] > '5') up = 1;
    else if (lib_digits[k] == '5') {
      up = k > 0 && (lib_digits[k - 1] - '0') % 2;
      for (int j = k + 1; j < lib_digit_count; j++) if (lib_digits[j] != '0') { up = 1; break; }
    }
    lib_digit_count = k;
    if (up) {
      int j = k - 1;
      while (j >= 0 && lib_digits[j] == '9') lib_digits[j--] = '0';
      if (j >= 0) lib_digits[j]++;
      else {
        for (int i = lib_digit_count; i > 0; i--) lib_digits[i] = lib_digits[i - 1];
        lib_digits[0] = '1';
        lib_digit_count++;
        lib_point++;
      }
    }
  }
  while (lib_digit_count < k) lib_digits[lib_digit_count++] = '0';
}

static void lib_drop_zeros(void)
{
  int k = 0;
  while (k < lib_digit_count && lib_digits[k] == '0') k++;
  for (int j = k; j < lib_digit_count; j++) lib_digits[j - k] = lib_digits[j];
  lib_digit_count -= k;
  lib_point -= k;
}

static char lib_text[1700];
static int lib_text_size;

static void lib_put(int c) { lib_text[lib_text_size++] = c; }

static void lib_fixed(int precision, int strip, int alternative)
{
  int end;
  if (lib_point < 1) {
    int more = 1 - lib_point;
    for (int k = lib_digit_count - 1; k >= 0; k--) lib_digits[k + more] = lib_digits[k];
    for (int k = 0; k < more; k++) lib_digits[k] = '0';
    lib_digit_count += more;
    lib_point += more;
  }
  lib_keep(lib_point + precision);
  end = lib_digit_count;
  if (strip) while (end > lib_point && lib_digits[end - 1] == '0') end--;
  for (int k = 0; k < lib_point; k++) lib_put(lib_digits[k]);
  if (end > lib_point || alternative) lib_put('.');
  for (int k = lib_point; k < end; k++) lib_put(lib_digits[k]);
}

static void lib_scientific(int precision, int strip, int alternative, int letter)
{
  int e = lib_digit_count ? lib_point - 1 : 0, end;
  if (lib_digit_count) {
    int before = lib_point;
    lib_keep(precision + 1);
    if (lib_point > before) { e++; lib_digit_count--; }
  } else while (lib_digit_count <= precision) lib_digits[lib_digit_count++] = '0';
  end = lib_digit_count;
  if (strip) while (end > 1 && lib_digits[end - 1] == '0') end--;
  lib_put(lib_digits[0]);
  if (end > 1 || alternative) lib_put('.');
  for (int k = 1; k < end; k++) lib_put(lib_digits[k]);
  lib_put(letter);
  if (e < 0) { lib_put('-'); e = -e; } else lib_put('+');
  if (e >= 100) lib_put('0' + e / 100);
  lib_put('0' + e / 10 % 10);
  lib_put('0' + e % 10);
}

/* All binary digits of m * 2^e, without rounding. */
static void lib_hexadecimal(unsigned long long m, int e, int upper)
{
  const char *digit = upper ? "0123456789ABCDEF" : "0123456789abcdef";
  char reversed[8];
  int count = 0;
  lib_put('0'); lib_put(upper ? 'X' : 'x');
  lib_put(digit[m >> 52]);
  m &= 0xfffffffffffffULL;
  if (m) lib_put('.'); else if (lib_text[2] == '0') e = 0;
  for (; m; m = m << 4 & 0xfffffffffffffULL) lib_put(digit[m >> 48]);
  lib_put(upper ? 'P' : 'p');
  if (e < 0) { lib_put('-'); e = -e; } else lib_put('+');
  do { reversed[count++] = '0' + e % 10; e /= 10; } while (e);
  while (count) lib_put(reversed[--count]);
}

static int lib_number(double x, int conversion, int precision, int alternative)
{
  union { double d; unsigned long long n; } u;
  int e, upper = conversion >= 'A' && conversion <= 'Z';
  unsigned long long m;
  u.d = x;
  m = u.n & 0xfffffffffffffULL;
  e = u.n >> 52 & 0x7ff;
  lib_text_size = 0;
  if (e == 0x7ff) {
    const char *s = m ? (upper ? "NAN" : "nan") : (upper ? "INF" : "inf");
    while (*s) lib_put(*s++);
    return 0;
  }
  if (e) m |= 1ULL << 52; else e = 1;
  if (conversion == 'a' || conversion == 'A') { lib_hexadecimal(m, e - 1023, upper); return 1; }
  lib_expand(m, e - 1075);
  if (precision < 0) precision = 6;
  if (upper) conversion += 'a' - 'A';
  lib_drop_zeros();
  if (conversion == 'f') lib_fixed(precision, 0, alternative);
  else {
    if (conversion == 'e') lib_scientific(precision, 0, alternative, upper ? 'E' : 'e');
    else {
      int exponent;
      if (precision == 0) precision = 1;
      if (lib_digit_count) lib_keep(precision); else lib_point = 1;
      exponent = lib_point - 1;
      if (exponent < -4 || exponent >= precision) lib_scientific(precision - 1, !alternative, alternative, upper ? 'E' : 'e');
      else lib_fixed(precision - 1 - exponent, !alternative, alternative);
    }
  }
  return 1;
}

static int lib_print_formatted(const char *f, struct lib_print_arg *a)
{
  lib_out_count = 0;
  a++;
  for (; *f; f++) {
    int left = 0, zero = 0, plus = 0, space = 0, alternative = 0, width = 0, precision = -1, size = 4, sign = 0, c;
    if (*f != '%') { lib_out(*f); continue; }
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
      if (*f == 'l') { if (f[1] == 'l') { size = 8; f++; } }
      else if (*f == 'j') size = 8;
      else if (*f == 'z' || *f == 't') size = 4;
      else if (*f == 'h') size = size == 2 ? 1 : 2;
      else break;
    }
    c = *f;
    lib_text_size = 0;
    if (c == '%') { lib_out('%'); continue; }
    if (c == 'c') lib_put((a++)->i);
    else if (c == 'p' && a->p == 0) { const char *s = "(nil)"; a++; while (*s) lib_put(*s++); zero = 0; }
    else if (c == 's') {
      const char *s = (a++)->p;
      int n = 0;
      while (n != precision && s[n]) n++;
      if (!left) lib_pad(' ', width - n);
      for (int k = 0; k < n; k++) lib_out(s[k]);
      if (left) lib_pad(' ', width - n);
      continue;
    }
    else if (c == 'f' || c == 'e' || c == 'g' || c == 'F' || c == 'E' || c == 'G' || c == 'a' || c == 'A') {
      union { double d; long long n; } u;
      u.d = (a++)->d;
      if (u.n < 0) { sign = '-'; u.n &= 0x7fffffffffffffffLL; }
      else if (plus) sign = '+'; else if (space) sign = ' ';
      if (!lib_number(u.d, c, precision, alternative)) zero = 0;
    } else {
      long long n = c == 'p' ? (long long) (unsigned long) a->p : a->i;
      unsigned long long u;
      unsigned base = c == 'o' ? 8 : c == 'x' || c == 'X' || c == 'p' ? 16 : 10;
      const char *digit = c == 'X' ? "0123456789ABCDEF" : "0123456789abcdef";
      char reversed[24];
      int count = 0;
      a++;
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
      for (int k = precision - count; k > 0; k--) lib_put('0');
      while (count) lib_put(reversed[--count]);
    }
    {
      int n = lib_text_size + (sign ? sign == 'x' || sign == 'X' ? 2 : 1 : 0);
      if (!left && !zero) lib_pad(' ', width - n);
      if (sign == 'x' || sign == 'X') { lib_out('0'); lib_out(sign); } else if (sign) lib_out(sign);
      if (!left && zero) lib_pad('0', width - n);
      for (int k = 0; k < lib_text_size; k++) lib_out(lib_text[k]);
      if (left) lib_pad(' ', width - n);
    }
  }
  return lib_out_count;
}

static int lib_print_to(char *buffer, const char *f, struct lib_print_arg *a)
{
  int n;
  lib_out_buffer = buffer;
  n = lib_print_formatted(f, a);
  buffer[n] = 0;
  lib_out_buffer = 0;
  return n;
}

#define INTS_(v) _Bool: v, char: v, signed char: v, unsigned char: v, short: v, unsigned short: v, int: v, unsigned: v, \
                 long: v, unsigned long: v, long long: v, unsigned long long: v
#define ARG_(x) , { _Generic((x), INTS_((x)), default: 0LL), \
                    _Generic((x), double: (x), float: (x), default: 0.0), \
                    _Generic((x), INTS_((void *) 0), double: (void *) 0, float: (void *) 0, default: (x)) }
#define FIRST_(f, ...) f
#define COUNT_(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, n, ...) n
#define SELECT__(n) ARGS_##n
#define SELECT_(n) SELECT__(n)
#define ARGS_1(f) (struct lib_print_arg[]) { { 0, 0.0, 0 }  }
#define ARGS_2(f, a1) (struct lib_print_arg[]) { { 0, 0.0, 0 } ARG_(a1) }
#define ARGS_3(f, a1, a2) (struct lib_print_arg[]) { { 0, 0.0, 0 } ARG_(a1) ARG_(a2) }
#define ARGS_4(f, a1, a2, a3) (struct lib_print_arg[]) { { 0, 0.0, 0 } ARG_(a1) ARG_(a2) ARG_(a3) }
#define ARGS_5(f, a1, a2, a3, a4) (struct lib_print_arg[]) { { 0, 0.0, 0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) }
#define ARGS_6(f, a1, a2, a3, a4, a5) (struct lib_print_arg[]) { { 0, 0.0, 0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) }
#define ARGS_7(f, a1, a2, a3, a4, a5, a6) (struct lib_print_arg[]) { { 0, 0.0, 0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) }
#define ARGS_8(f, a1, a2, a3, a4, a5, a6, a7) (struct lib_print_arg[]) { { 0, 0.0, 0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) }
#define ARGS_9(f, a1, a2, a3, a4, a5, a6, a7, a8) (struct lib_print_arg[]) { { 0, 0.0, 0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) ARG_(a8) }
#define ARGS_10(f, a1, a2, a3, a4, a5, a6, a7, a8, a9) (struct lib_print_arg[]) { { 0, 0.0, 0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) ARG_(a8) ARG_(a9) }
#define ARGS_11(f, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10) (struct lib_print_arg[]) { { 0, 0.0, 0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) ARG_(a8) ARG_(a9) ARG_(a10) }
#define ARGS_12(f, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11) (struct lib_print_arg[]) { { 0, 0.0, 0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) ARG_(a8) ARG_(a9) ARG_(a10) ARG_(a11) }
#define ARGS_13(f, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12) (struct lib_print_arg[]) { { 0, 0.0, 0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) ARG_(a8) ARG_(a9) ARG_(a10) ARG_(a11) ARG_(a12) }
#define ARGS_14(f, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13) (struct lib_print_arg[]) { { 0, 0.0, 0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) ARG_(a8) ARG_(a9) ARG_(a10) ARG_(a11) ARG_(a12) ARG_(a13) }
#define ARGS_15(f, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14) (struct lib_print_arg[]) { { 0, 0.0, 0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) ARG_(a8) ARG_(a9) ARG_(a10) ARG_(a11) ARG_(a12) ARG_(a13) ARG_(a14) }
#define ARGS_16(f, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15) (struct lib_print_arg[]) { { 0, 0.0, 0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) ARG_(a8) ARG_(a9) ARG_(a10) ARG_(a11) ARG_(a12) ARG_(a13) ARG_(a14) ARG_(a15) }
#define ARGS_17(f, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16) (struct lib_print_arg[]) { { 0, 0.0, 0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) ARG_(a8) ARG_(a9) ARG_(a10) ARG_(a11) ARG_(a12) ARG_(a13) ARG_(a14) ARG_(a15) ARG_(a16) }
#define ARGS_18(f, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17) (struct lib_print_arg[]) { { 0, 0.0, 0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) ARG_(a8) ARG_(a9) ARG_(a10) ARG_(a11) ARG_(a12) ARG_(a13) ARG_(a14) ARG_(a15) ARG_(a16) ARG_(a17) }
#define ARGS_19(f, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18) (struct lib_print_arg[]) { { 0, 0.0, 0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) ARG_(a8) ARG_(a9) ARG_(a10) ARG_(a11) ARG_(a12) ARG_(a13) ARG_(a14) ARG_(a15) ARG_(a16) ARG_(a17) ARG_(a18) }
#define ARGS_20(f, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19) (struct lib_print_arg[]) { { 0, 0.0, 0 } ARG_(a1) ARG_(a2) ARG_(a3) ARG_(a4) ARG_(a5) ARG_(a6) ARG_(a7) ARG_(a8) ARG_(a9) ARG_(a10) ARG_(a11) ARG_(a12) ARG_(a13) ARG_(a14) ARG_(a15) ARG_(a16) ARG_(a17) ARG_(a18) ARG_(a19) }
#define ARGS_(...) SELECT_(COUNT_(__VA_ARGS__, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0))(__VA_ARGS__)
#define printf(...) lib_print_formatted(FIRST_(__VA_ARGS__, 0), ARGS_(__VA_ARGS__))
#define sprintf(b, ...) lib_print_to(b, FIRST_(__VA_ARGS__, 0), ARGS_(__VA_ARGS__))
#define fprintf(file, ...) lib_print_file(file, FIRST_(__VA_ARGS__, 0), ARGS_(__VA_ARGS__))

typedef struct lib_file FILE;
#define stdin ((FILE *) 0)
#define stdout ((FILE *) 1)
#define stderr ((FILE *) 2)

/* Only standard output is a file. */
static int lib_print_file(FILE *file, const char *f, struct lib_print_arg *a)
{
  int n;
  lib_out_off = file != stdout;
  n = lib_print_formatted(f, a);
  lib_out_off = 0;
  return n;
}

static int fputc(int c, FILE *file) { return file == stdout ? putchar(c) : c; }
#define putc(c, file) fputc(c, file)

static int puts(const char *s) { while (*s) putchar(*s++); return putchar('\n'); }

static long write(int file, const void *data, unsigned long n)
{
  const char *s = data;
  if (file == 1) for (unsigned long k = 0; k < n; k++) putchar(s[k]);
  return n;
}

/* Memory comes from an array and is reused by blocks of the same size. */

#ifndef HEAP
#define HEAP 0x100000
#endif
static double lib_heap[HEAP / 8];
static unsigned long lib_heap_used;
static void *lib_free_blocks[32];

static void *malloc(unsigned long n)
{
  int k = 4;
  while ((1UL << k) < n + 16) k++;
  if (lib_free_blocks[k]) {
    char *p = lib_free_blocks[k];
    lib_free_blocks[k] = *(void **) p;
    return p;
  }
  if (lib_heap_used + (1UL << k) > HEAP) return 0;
  {
    char *p = (char *) lib_heap + lib_heap_used;
    lib_heap_used += 1UL << k;
    *(long *) p = k;
    return p + 16;
  }
}

static void free(void *p)
{
  if (p) {
    long k = *(long *) ((char *) p - 16);
    *(void **) p = lib_free_blocks[k];
    lib_free_blocks[k] = p;
  }
}

static void *calloc(unsigned long n, unsigned long size)
{
  char *p = malloc(n * size);
  if (p) for (unsigned long k = 0; k < n * size; k++) p[k] = 0;
  return p;
}

static void lib_swap_bytes(char *p, char *q, unsigned long size)
{
  while (size--) { char c = *p; *p++ = *q; *q++ = c; }
}

/* Insertion, which keeps the order of equal elements like the sort of glibc. */
static void qsort(void *data, unsigned long n, unsigned long size, int (*compare)(const void *, const void *))
{
  char *base = data;
  for (unsigned long k = 1; k < n; k++)
    for (char *p = base + k * size; p > base && compare(p - size, p) > 0; p -= size) lib_swap_bytes(p - size, p, size);
}

static void *bsearch(const void *key, const void *data, unsigned long n, unsigned long size, int (*compare)(const void *, const void *))
{
  const char *base = data;
  unsigned long low = 0, high = n;
  while (low < high) {
    unsigned long middle = low + (high - low) / 2;
    int order = compare(key, base + middle * size);
    if (order == 0) return (void *)(base + middle * size);
    if (order < 0) high = middle; else low = middle + 1;
  }
  return 0;
}

static unsigned long strlen(const char *s) { unsigned long n = 0; while (s[n]) n++; return n; }

static void *realloc(void *p, unsigned long n)
{
  char *q = malloc(n);
  if (p && q) {
    unsigned long old = (1UL << *(long *) ((char *) p - 16)) - 16;
    for (unsigned long k = 0; k < old && k < n; k++) q[k] = ((char *) p)[k];
    free(p);
  }
  return q;
}

static int atoi(const char *s)
{
  int n = 0, minus = *s == '-';
  if (*s == '-' || *s == '+') s++;
  while (*s >= '0' && *s <= '9') n = 10 * n + (*s++ - '0');
  return minus ? -n : n;
}

static int abs(int n) { return n < 0 ? -n : n; }

#define EXIT_SUCCESS 0
#define EXIT_FAILURE 1

#endif
