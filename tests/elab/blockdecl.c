/* Types, constants and functions declared in blocks. */
int g(void) { return 7; }
int later = 3;
int main(void) {
  typedef struct { int a, b; } pair;
  enum { X = 3, Y };
  extern int later;
  int g(void);
  int f(int);
  struct s { int v; } a = {1};
  {
    struct s { char c[3]; pair p; } b = {{1, 2, 3}, {4, 5}};
    a.v += sizeof b + b.p.b;
    typedef int s;
    s q = 2;
    a.v += q;
  }
  pair p = {X, Y};
  struct s c = a;
  return p.a + p.b * 2 + c.v + g() + f(2) + later;
}
int f(int x) { return x + 1; }
