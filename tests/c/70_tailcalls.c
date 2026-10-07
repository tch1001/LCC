/* Direct, indirect, recursive, and mutually recursive tail calls, including
   enough arguments to use stack slots in the x86-64 calling convention. */
#include <stdio.h>

typedef long (*long_fn10)(long, long, long, long, long,
                          long, long, long, long, long);
typedef long (*long_fn3)(long, long, long);

long combine3(long a, long b, long c)
  __attribute__((noinline))
{
  return a + 10 * b + 100 * c;
}

long direct3(long a, long b, long c)
  __attribute__((noinline))
{
  return combine3(a, b, c);
}

long indirect3(long_fn3 fn, long a, long b, long c)
  __attribute__((noinline))
{
  return fn(a, b, c);
}

long weighted10(long a1, long a2, long a3, long a4, long a5,
                long a6, long a7, long a8, long a9, long a10)
  __attribute__((noinline))
{
  return a1 + 2 * a2 + 3 * a3 + 4 * a4 + 5 * a5
       + 6 * a6 + 7 * a7 + 8 * a8 + 9 * a9 + 10 * a10;
}

long direct10(long a1, long a2, long a3, long a4, long a5,
              long a6, long a7, long a8, long a9, long a10)
  __attribute__((noinline))
{
  return weighted10(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10);
}

long indirect10(long_fn10 fn, long a1, long a2, long a3, long a4,
                long a5, long a6, long a7, long a8, long a9, long a10)
  __attribute__((noinline))
{
  return fn(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10);
}

static unsigned long sum_tail(unsigned n, unsigned long accumulator)
  __attribute__((noinline))
{
  return n == 0 ? accumulator : sum_tail(n - 1, accumulator + n);
}

static int odd_tail(unsigned n);

static int even_tail(unsigned n)
  __attribute__((noinline))
{
  return n == 0 ? 1 : odd_tail(n - 1);
}

static int odd_tail(unsigned n)
  __attribute__((noinline))
{
  return n == 0 ? 0 : even_tail(n - 1);
}

double sum10d(double a1, double a2, double a3, double a4, double a5,
              double a6, double a7, double a8, double a9, double a10)
  __attribute__((noinline))
{
  return a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10;
}

double direct10d(double a1, double a2, double a3, double a4, double a5,
                 double a6, double a7, double a8, double a9, double a10)
  __attribute__((noinline))
{
  return sum10d(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10);
}

int main(void)
{
  long direct_small = direct3(1, 2, 3);
  long indirect_small = indirect3(combine3, 3, 2, 1);
  long direct = direct10(1, 2, 3, 4, 5, 6, 7, 8, 9, 10);
  long indirect = indirect10(weighted10, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1);
  unsigned long recursive = sum_tail(100, 0);
  int even = even_tail(77);
  int odd = odd_tail(77);
  double floating = direct10d(1.0, 2.0, 3.0, 4.0, 5.0,
                              6.0, 7.0, 8.0, 9.0, 10.0);

  printf("small %ld %ld calls %ld %ld %lu\n",
         direct_small, indirect_small, direct, indirect, recursive);
  printf("parity %d %d floating %.1f\n", even, odd, floating);
  return direct_small == 321 && indirect_small == 123
      && direct == 385 && indirect == 220 && recursive == 5050
      && even == 0 && odd == 1 && floating == 55.0 ? 0 : 1;
}
