/* Mixed integer and floating arguments beyond both register budgets. */
#include <stdio.h>

static double mix_arguments(long a1, double b1, long a2, double b2,
                            long a3, double b3, long a4, double b4,
                            long a5, double b5, long a6, double b6,
                            long a7, double b7, long a8, double b8,
                            double b9, double b10)
  __attribute__((noinline));

static double mix_arguments(long a1, double b1, long a2, double b2,
                            long a3, double b3, long a4, double b4,
                            long a5, double b5, long a6, double b6,
                            long a7, double b7, long a8, double b8,
                            double b9, double b10)
{
  long integer_part = a1 + 2 * a2 + 3 * a3 + 4 * a4
                    + 5 * a5 + 6 * a6 + 7 * a7 + 8 * a8;
  double floating_part = 2.0 * b1 + 4.0 * b2 + 6.0 * b3 + 8.0 * b4
                       + 10.0 * b5 + 12.0 * b6 + 14.0 * b7 + 16.0 * b8
                       + 18.0 * b9 + 20.0 * b10;
  return (double) integer_part + floating_part;
}

static long long narrow_arguments(signed char a, unsigned char b,
                                  short c, unsigned short d,
                                  int e, unsigned f)
  __attribute__((noinline));

static long long narrow_arguments(signed char a, unsigned char b,
                                  short c, unsigned short d,
                                  int e, unsigned f)
{
  return (long long) a + (long long) b + (long long) c
       + (long long) d + (long long) e + (long long) f;
}

int main(void)
{
  double mixed = mix_arguments(1, 0.5, 2, 1.0, 3, 1.5, 4, 2.0,
                               5, 2.5, 6, 3.0, 7, 3.5, 8, 4.0,
                               4.5, 5.0);
  long long narrow = narrow_arguments(-5, 250, -30000, 60000,
                                      -1234567, 3000000000U);

  printf("mixed %.1f narrow %lld\n", mixed, narrow);
  return mixed == 589.0 && narrow == 2998795678LL ? 0 : 1;
}
