/* Recursion, also through a pointer and between functions. The call graph
   gives no bound for the stack. */
int putchar(int);

static void number(int n)
{
  if (n >= 10) number(n / 10);
  putchar('0' + n % 10);
}

static void line(const char *name, int n)
{
  while (*name) putchar(*name++);
  putchar(' ');
  number(n);
  putchar('\n');
}

static int queens(int all, int row, int left, int right)
{
  int n = 0, free = all & ~(row | left | right);
  if (row == all) return 1;
  while (free) {
    int bit = free & -free;
    free ^= bit;
    n += queens(all, row | bit, (left | bit) << 1, (right | bit) >> 1);
  }
  return n;
}

static int ackermann(int m, int n)
{
  if (m == 0) return n + 1;
  if (n == 0) return ackermann(m - 1, 1);
  return ackermann(m - 1, ackermann(m, n - 1));
}

struct tree { struct tree *left, *right; int key; };
static struct tree nodes[200];
static int used;

static struct tree *insert(struct tree *t, int key)
{
  if (!t) {
    t = &nodes[used++];
    t->key = key;
    return t;
  }
  if (key < t->key) t->left = insert(t->left, key);
  else if (key > t->key) t->right = insert(t->right, key);
  return t;
}

static int fold(struct tree *t, int (*f)(int, int), int x)
{
  if (!t) return x;
  return fold(t->right, f, f(fold(t->left, f, x), t->key));
}

static int mix(int x, int key) { return (x * 31 + key) & 0xffffff; }
static int largest(int x, int key) { return x > key ? x : key; }

static int odd(unsigned n);
static int even(unsigned n) { return n == 0 ? 1 : odd(n - 1); }
static int odd(unsigned n) { return n == 0 ? 0 : even(n - 1); }

int main(void)
{
  struct tree *t = 0;
  int i, x = 1;
  line("queens", queens(63, 0, 0, 0));
  line("ackermann", ackermann(2, 5));
  for (i = 0; i < 200; i++) {
    x = x * 75 % 65537;
    t = insert(t, x);
  }
  line("nodes", used);
  line("mix", fold(t, mix, 7));
  line("largest", fold(t, largest, 0));
  line("even", even(501));
  return odd(501) + 40;
}
