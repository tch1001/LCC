// FLAGS: -fstruct-passing
/* Frames of several sizes, arguments on the stack, and calls through them. */
#include <stdio.h>

struct block { int a[40]; };

static long many(int a, long b, int c, long d, int e, long f, int g, long h, int i, long j, signed char k, double x, short l)
{
  return a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g + 8 * h + 9 * i + 10 * j + 11 * k + (long) (12 * x) + 13 * l;
}

static int small(int n) { int a[3]; for (int i = 0; i < 3; i++) a[i] = n + i; return a[n % 3]; }

static int medium(int n)
{
  int a[600], s = 0;
  for (int i = 0; i < 600; i++) a[i] = i * n;
  for (int i = 0; i < 600; i += 7) s += a[i] + small(i);
  return s;
}

static int large(int n)
{
  int a[9000], s = 0;
  for (int i = 0; i < 9000; i++) a[i] = i ^ n;
  for (int i = 0; i < 9000; i += 100) s += a[i] % 17 + medium(i % 5);
  return s;
}

static int huge(int n)
{
  double a[20000];
  int s = 0;
  for (int i = 0; i < 20000; i++) a[i] = i * 0.5;
  for (int i = 0; i < 20000; i += 997) s += (int) a[i] + n;
  return s + large(n);
}

static struct block copy(struct block *b, int n) { struct block r = *b; r.a[n] = n; return r; }

int main(void)
{
  struct block b;
  int (*volatile_free[4])(int) = { small, medium, large, huge };
  for (int i = 0; i < 40; i++) b.a[i] = i * i;
  b = copy(&b, 7);
  b = copy(&b, 11);
  printf("%d %d %d\n", b.a[7], b.a[11], b.a[39]);
  printf("%ld\n", many(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, -11, 12.5, 13));
  for (int i = 0; i < 4; i++) printf("%d: %d\n", i, volatile_free[i](i + 3));
  return 0;
}
