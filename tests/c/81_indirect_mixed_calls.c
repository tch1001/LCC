/* Indirect calls with mixed scalar classes and spilled arguments. */
#include <stdio.h>

typedef long long (*mixed_operation)(long long, double, int, float,
                                     long long, double, int, float,
                                     long long, double);

static long long add_mixed(long long a, double b, int c, float d,
                           long long e, double f, int g, float h,
                           long long i, double j)
  __attribute__((noinline));
static long long alternate_mixed(long long a, double b, int c, float d,
                                 long long e, double f, int g, float h,
                                 long long i, double j)
  __attribute__((noinline));

static long long add_mixed(long long a, double b, int c, float d,
                           long long e, double f, int g, float h,
                           long long i, double j)
{
  return a + (long long) b + c + (long long) d + e
       + (long long) f + g + (long long) h + i + (long long) j;
}

static long long alternate_mixed(long long a, double b, int c, float d,
                                 long long e, double f, int g, float h,
                                 long long i, double j)
{
  return a - (long long) b + c - (long long) d + e
       - (long long) f + g - (long long) h + i - (long long) j;
}

static long long invoke(mixed_operation operation)
  __attribute__((noinline));

static long long invoke(mixed_operation operation)
{
  return operation(1, 2.0, 3, 4.0f, 5, 6.0, 7, 8.0f, 9, 10.0);
}

int main(void)
{
  static mixed_operation operations[2] = { add_mixed, alternate_mixed };
  volatile unsigned selector = 0;
  long long sum = invoke(operations[selector]);
  long long alternating;
  selector = 1;
  alternating = invoke(operations[selector]);

  printf("indirect %lld %lld\n", sum, alternating);
  return sum == 55 && alternating == -5 ? 0 : 1;
}
