/* Square roots with Newton's method, struct arguments by address, a function
   pointer in a table, and char, whose sign differs between the systems. */
int putchar(int c);

struct item { double value; const char *name; };

static const struct item items[] = { { 2.0, "two" }, { 3.0, "three" }, { 0.5, "half" }, { 1e6, "million" } };

static double root(double x)
{
  double r = x > 1 ? x : 1;
  int i;
  for (i = 0; i < 30; i++) r = (r + x / r) / 2;
  return r;
}

static void show(const struct item *it)
{
  const char *s = it->name;
  double r = root(it->value);
  int whole = (int) r, i, d[4], k = 0;
  while (*s) putchar(*s++);
  putchar(' ');
  r -= whole;
  do { d[k++] = whole % 10; whole /= 10; } while (whole);
  while (k > 0) putchar('0' + d[--k]);
  putchar('.');
  for (i = 0; i < 9; i++) {
    r *= 10;
    whole = (int) r;
    putchar('0' + whole);
    r -= whole;
  }
  putchar('\n');
}

int main(void)
{
  unsigned i;
  char c = (char) 200;
  for (i = 0; i < sizeof items / sizeof items[0]; i++) show(&items[i]);
  putchar(c < 0 ? 's' : 'u');
  putchar('\n');
  return c < 0 ? 3 : 4;
}
