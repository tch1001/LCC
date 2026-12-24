/* Recursion with output on the way down and up. The call graph gives no bound
   for the stack, of which the program needs about half a megabyte. With less,
   the process ends on the way down. */
int putchar(int);

static void number(unsigned n)
{
  if (n >= 10) number(n / 10);
  putchar('0' + n % 10);
}

static unsigned descend(unsigned depth, unsigned x)
{
  unsigned block[16], i, y;
  for (i = 0; i < 16; i++) block[i] = x = x * 1103515245 + 12345;
  if (depth % 500 == 0) { number(depth); putchar(':'); number(x); putchar('\n'); }
  if (depth == 0) return x;
  y = descend(depth - 1, x);
  for (i = 0; i < 16; i++) y = (y ^ block[i]) * 16777619;
  if (depth % 500 == 0) { number(y); putchar('\n'); }
  return y;
}

int main(void)
{
  unsigned x = 1, i;
  for (i = 0; i < 100; i++) x = descend(i % 7, x);
  return descend(5000, x) % 256;
}
