/* Deep and mutual recursion: Ackermann (small), Takeuchi, mutually
   recursive even/odd, McCarthy 91, Hanoi, permutation generation and a
   memoised Fibonacci with a function-local static cache.
   Exercises: deep call stacks, static locals, recursion with arrays,
   tail-call-shaped loops, call-by-value copies. */
#include <stdio.h>

static long calls = 0;

static int ackermann(int m, int n)
{
  calls++;
  if (m == 0) return n + 1;
  if (n == 0) return ackermann(m - 1, 1);
  return ackermann(m - 1, ackermann(m, n - 1));
}

static int tak(int x, int y, int z)
{
  calls++;
  if (y >= x) return z;
  return tak(tak(x - 1, y, z), tak(y - 1, z, x), tak(z - 1, x, y));
}

static int is_even(int n);
static int is_odd(int n) { return n == 0 ? 0 : is_even(n - 1); }
static int is_even(int n) { return n == 0 ? 1 : is_odd(n - 1); }

static int mccarthy(int n)
{
  calls++;
  if (n > 100) return n - 10;
  return mccarthy(mccarthy(n + 11));
}

static int hanoi_moves;
static void hanoi(int n, int from, int to, int via)
{
  if (n == 0) return;
  hanoi(n - 1, from, via, to);
  hanoi_moves++;
  if (hanoi_moves <= 8) printf("move disk %d: %d -> %d\n", n, from, to);
  hanoi(n - 1, via, to, from);
}

static long long memo_fib(int n)
{
  static long long cache[128];
  static int seen[128];
  if (n < 2) return n;
  if (seen[n]) return cache[n];
  seen[n] = 1;
  cache[n] = memo_fib(n - 1) + memo_fib(n - 2);
  return cache[n];
}

static int perm[8];
static int used[8];
static long perm_count;
static long perm_hash;

static void permute(int n, int depth)
{
  int i;
  if (depth == n) {
    long h = 0;
    for (i = 0; i < n; i++) h = h * 10 + perm[i];
    perm_hash = (perm_hash * 31 + h) % 1000000007L;
    perm_count++;
    return;
  }
  for (i = 0; i < n; i++)
    if (!used[i]) {
      used[i] = 1;
      perm[depth] = i;
      permute(n, depth + 1);
      used[i] = 0;
    }
}

static int deep(int n) { return n == 0 ? 0 : 1 + deep(n - 1); }

int main(void)
{
  int i;

  printf("ackermann(2,3) = %d\n", ackermann(2, 3));
  printf("ackermann(3,3) = %d\n", ackermann(3, 3));
  printf("ackermann(3,5) = %d\n", ackermann(3, 5));
  printf("calls so far = %ld\n", calls);   /* order-independent: one call per line */

  calls = 0;
  { int t = tak(18, 12, 6); printf("tak(18,12,6) = %d in %ld calls\n", t, calls); }

  for (i = 0; i < 6; i++) printf("even(%d)=%d odd(%d)=%d\n", i, is_even(i), i, is_odd(i));
  printf("even(1000)=%d\n", is_even(1000));

  calls = 0;
  { int m1 = mccarthy(1), m2 = mccarthy(99), m3 = mccarthy(150);
    printf("mccarthy(1)=%d mccarthy(99)=%d mccarthy(150)=%d calls=%ld\n",
           m1, m2, m3, calls); }

  hanoi_moves = 0;
  hanoi(12, 1, 3, 2);
  printf("hanoi(12) = %d moves\n", hanoi_moves);

  for (i = 0; i <= 90; i += 10) printf("fib(%d) = %lld\n", i, memo_fib(i));

  permute(8, 0);
  printf("permutations %ld hash %ld\n", perm_count, perm_hash);

  printf("deep(50000) = %d\n", deep(50000));
  return (int) (perm_hash % 128);
}
