/* Recursion and pointers to functions across units. The call graph gives no
   bound for the stack. */
#include "parity.h"

static const char *text = "0123456789abcdef";

int even(unsigned n) { return n == 0 ? 1 : odd(n - 1); }

static unsigned twice(unsigned x) { return 2 * x; }
static unsigned next(unsigned x) { return x + 1; }

static void hex(unsigned n)
{
  if (n >= 16) hex(n / 16);
  putchar(text[n % 16]);
}

int main(void)
{
  unsigned (*steps[3])(unsigned) = { twice, next, square };
  unsigned x = 3;
  int i;
  for (i = 0; i < 12; i++) {
    x = compose(steps[i % 3], steps[(i + 1) % 3], x) % 10007;
    hex(x);
    putchar(even(x) ? '+' : '-');
  }
  putchar('\n');
  hex(walk(tree(9), next));
  putchar(' ');
  hex(depth);
  putchar('\n');
  return x % 100;
}
