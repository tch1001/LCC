/* Elab drops v, w, f, s2, n and struct unused. */
struct unused { double d; };
static int f(struct unused *p) { return p->d; }
static int g(void) { return 3; }
static int h(void) { return g(); }
static struct unused v, *w = &v;
int k = 4;
static int s1 = 5, s2 = 6;
static int *p = &s1;
int main(void) {
  static int n = 9;
  static int m = 2;
  return h() + *p + m + k + (int) sizeof s2;
}
