/* nsieve-bits: sieve of Eratosthenes over a bit array.
   Exercises: unsigned long bit manipulation, shifts by variable amounts,
   sizeof in a macro, division and modulo by a power of two on unsigned. */
#include <stdio.h>

typedef unsigned long bits;

#define NBITS (8 * (int) sizeof(bits))
#define MAXSIZE (10000 << 3)
#define NWORDS ((MAXSIZE + NBITS - 1) / NBITS)

static bits sieve[NWORDS];

#define SETALL(m)  do { int w_; for (w_ = 0; w_ < NWORDS; w_++) sieve[w_] = ~(bits)0; } while (0)
#define GETBIT(i)  ((sieve[(unsigned)(i) / NBITS] >> ((unsigned)(i) % NBITS)) & 1)
#define CLRBIT(i)  (sieve[(unsigned)(i) / NBITS] &= ~((bits)1 << ((unsigned)(i) % NBITS)))

static int nsieve_bits(int m)
{
  int i, k, count = 0;
  SETALL(m);
  for (i = 2; i < m; i++) {
    if (GETBIT(i)) {
      for (k = i + i; k < m; k += i) CLRBIT(k);
      count++;
    }
  }
  return count;
}

int main(void)
{
  int n = 3;
  int i;
  printf("bits per word: %d, words: %d\n", NBITS, NWORDS);
  for (i = 0; i < 3; i++) {
    int m = 10000 << (n - i);
    printf("Primes up to %8d %8d\n", m, nsieve_bits(m));
  }
  return nsieve_bits(10000) % 128;
}
