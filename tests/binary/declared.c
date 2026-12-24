/* The program only declares `stderr`: the C library defines it. Its address
   comes from the global offset table, in lines which this run does not
   reach. */
#include <stdio.h>
#include <stdlib.h>

static int parts[8];

static void fail(const char *what, int n)
{
  fprintf(stderr, "%s: %d\n", what, n);
  exit(2);
}

static int split(int n)
{
  int i;
  if (n < 0) fail("negative", n);
  for (i = 0; n != 0; i++) {
    if (i == 8) fail("too long", n);
    parts[i] = n % 10;
    n /= 10;
  }
  return i;
}

int main(void)
{
  int k = split(30517578), sum = 0;
  while (k-- > 0) {
    printf("%d ", parts[k]);
    sum += parts[k];
  }
  printf("= %d\n", sum);
  return sum;
}
