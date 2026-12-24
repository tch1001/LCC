/* Declarations of functions without a prototype after one with a prototype
   have the type of the first one. */
static int twice(int x) { return 2 * x; }
struct pair { int a, b; };
int sum(struct pair *p, double d), twice();

int main(void)
{
  struct pair p = {3, 4};
  int sum(), twice();
  int (*f)(int) = twice;
  int r = f(5) + twice(7.9);
  {
    int twice(), sum(struct pair *, double);
    r += sum(&p, 5) + (sizeof(twice(1)) == 4);
  }
  return r;
}

int sum(p, d) struct pair *p; double d; { return p->a * 10 + p->b + (d == 5.0) * 100; }
