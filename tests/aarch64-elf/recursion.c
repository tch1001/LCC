/* Recursion with small and large frames, stack arguments and output on the
   way. With little stack this program does not come to its end. */
#include <stdio.h>

struct block { long word[40]; };

static long mix(long a, long b) { return (a ^ (b << 3)) * 1000003 + (b >> 5); }

long many(int n, long a, long b, long c, long d, long e, long f, long g, long h, long i)
{
  if (n == 0) return a + b + c + d + e + f + g + h + i;
  return many(n - 1, b, c, d, e, f, g, h, i, mix(a, n)) + 1;
}

long large(int n, struct block *p)
{
  struct block b;
  int k;
  if (n == 0) return p->word[7];
  for (k = 0; k < 40; k++) b.word[k] = mix(p->word[(k + 1) % 40], n + k);
  if (n % 10 == 0) printf("large %d %ld\n", n, b.word[3]);
  return large(n - 1, &b) ^ b.word[n % 40];
}

int odd(int n);
int even(int n) { return n == 0 ? 1 : odd(n - 1); }
int odd(int n)
{
  int r = n == 0 ? 0 : even(n - 1);
  if (n % 500 == 1) printf("odd %d %d\n", n, r);
  return r;
}

int ackermann(int m, int n)
{
  if (m == 0) return n + 1;
  if (n == 0) return ackermann(m - 1, 1);
  return ackermann(m - 1, ackermann(m, n - 1));
}

int main(void)
{
  struct block b;
  int k;
  for (k = 0; k < 40; k++) b.word[k] = k;
  for (k = 1; k <= 1000; k *= 10) printf("many %d %ld\n", k, many(k, 1, 2, 3, 4, 5, 6, 7, 8, 9));
  for (k = 1; k <= 4; k++) printf("ackermann %d\n", ackermann(2, 30 * k));
  printf("large %ld\n", large(100, &b));
  printf("even %d\n", even(3000));
  return 0;
}
