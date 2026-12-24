/* Conversions between unsigned 64-bit integers and floating point call
   functions of the compiler's library, whose code is in the image. Both
   ways through each of them are taken. */
extern int printf(const char *, ...);

static unsigned long half(unsigned long n) { return (unsigned long)((double)n / 2.0); }

static float single(unsigned long n) { return (float)n; }

int main(void) {
  unsigned long xs[] = {0UL, 1UL, 9007199254740993UL, 9223372036854775807UL,
    9223372036854775808UL, 13835058055282163712UL, 18000000000000000001UL};
  unsigned long sum = 0;
  int i;
  for (i = 0; i < 7; i++) {
    unsigned long n = half(xs[i]) * 2;
    printf("%lu %.1f %.1f\n", n, (double)xs[i], single(xs[i]));
    sum += n / 1000003 + (unsigned long)single(xs[i]) % 97;
  }
  printf("%lu\n", sum);
  return (int)(sum % 251);
}
