#include "queue.h"

static void number(unsigned long n)
{
  char digits[24];
  int k = 0;
  do digits[k++] = '0' + n % 10; while (n /= 10);
  while (k) putchar(digits[--k]);
  putchar('\n');
}

/* The numbers without other prime factors than 2, 3 and 5 */
int main(void)
{
  struct queue *q = queue(), *r = queue(), *s = queue();
  long n = 1, a = 2, b = 3, c = 5;
  int k;
  for (k = 1; k < 1500; k++) {
    put(q, 2 * n);
    put(r, 3 * n);
    put(s, 5 * n);
    if (k == 1) { a = take(q); b = take(r); c = take(s); }
    n = a < b ? a < c ? a : c : b < c ? b : c;
    if (n == a) a = empty(q) ? 2 * n : take(q);
    if (n == b) b = empty(r) ? 3 * n : take(r);
    if (n == c) c = empty(s) ? 5 * n : take(s);
    if (k % 100 == 99) number(n);
  }
  number(cells);
  return 0;
}
