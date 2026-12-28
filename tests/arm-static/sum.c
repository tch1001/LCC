/* Reads numbers and prints them in several forms. */
#include <stdio.h>

static int next(long long *n)
{
  int c = getchar(), minus = 0, digits = 0;
  while (c == ' ' || c == '\n') c = getchar();
  if (c == '-') { minus = 1; c = getchar(); }
  *n = 0;
  while (c >= '0' && c <= '9') { *n = *n * 10 + (c - '0'); digits++; c = getchar(); }
  if (minus) *n = -*n;
  return digits;
}

int main(void)
{
  long long n, sum = 0;
  int count = 0;
  while (next(&n)) {
    count++;
    sum += n;
    printf("%3d: %lld = %#llx, %10.3f, %-6d|%+d %c\n", count, n, (unsigned long long) n, (double) n / 7, (int) n, (int) (n >> 4),
           (char) ('a' + (int) (n & 15)));
  }
  printf("%s of %u numbers: %lld (%5.1e)\n", "sum", (unsigned) count, sum, (double) sum);
  return count;
}
