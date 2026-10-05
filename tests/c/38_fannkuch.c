/* Fannkuch-redux: permutation generation and pancake flipping.
   Exercises: int arrays, tight loops, in-place reversal, memcpy-free copies. */
#include <stdio.h>

#define NMAX 32

static int perm[NMAX];
static int perm1[NMAX];
static int count[NMAX];

static int fannkuch(int n)
{
  int maxflips = 0;
  int checksum = 0;
  int permcount = 0;
  int r = n;
  int i;

  for (i = 0; i < n; i++) perm1[i] = i;

  for (;;) {
    while (r != 1) { count[r - 1] = r; r--; }

    for (i = 0; i < n; i++) perm[i] = perm1[i];

    {
      int flips = 0;
      int k = perm[0];
      while (k != 0) {
        int j;
        for (j = 0; j <= k / 2; j++) {
          int t = perm[j];
          perm[j] = perm[k - j];
          perm[k - j] = t;
        }
        flips++;
        k = perm[0];
      }
      if (flips > maxflips) maxflips = flips;
      checksum += (permcount % 2 == 0) ? flips : -flips;
      permcount++;
    }

    for (;;) {
      int perm0, j;
      if (r == n) {
        printf("checksum: %d\n", checksum);
        printf("permutations: %d\n", permcount);
        return maxflips;
      }
      perm0 = perm1[0];
      for (j = 0; j < r; j++) perm1[j] = perm1[j + 1];
      perm1[r] = perm0;
      count[r] = count[r] - 1;
      if (count[r] > 0) break;
      r++;
    }
  }
}

int main(void)
{
  int n = 9;
  int res = fannkuch(n);
  printf("Pfannkuchen(%d) = %d\n", n, res);
  return res;
}
