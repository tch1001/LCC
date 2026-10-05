/* nsieve: sieve of Eratosthenes over a byte array, three sizes.
   Exercises: large static arrays, unsigned char flags, nested loops
   with strided inner loop, function returning a count. */
#include <stdio.h>

#define MAXSIZE (10000 << 3)

static unsigned char flags[MAXSIZE];

static int nsieve(int m)
{
  int i, k, count = 0;
  for (i = 2; i < m; i++) flags[i] = 1;
  for (i = 2; i < m; i++) {
    if (flags[i]) {
      for (k = i + i; k < m; k += i) flags[k] = 0;
      count++;
    }
  }
  return count;
}

int main(void)
{
  int n = 3;
  int i;
  for (i = 0; i < 3; i++) {
    int m = 10000 << (n - i);
    printf("Primes up to %8d %8d\n", m, nsieve(m));
  }
  return nsieve(1000) % 200;
}
