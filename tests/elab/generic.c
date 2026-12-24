/* Generic selections. The first operand is not evaluated and keeps its narrow
   type, but an array becomes a pointer. The selected expression can be an
   object or a function. */
typedef double real;
enum color { RED, GREEN };
struct s { int a; };
union u { int a; double d; };

static int iabs(int x) { return x < 0 ? -x : x; }
static double dabs(double x) { return x < 0 ? -x : x; }

static int count;
static int next(void) { return ++count; }

int main(void)
{
  real d = -2.5;
  float f = 1;
  const int i = -7;
  unsigned n = 3;
  short h = 1;
  unsigned short k = 1;
  _Bool b = 1;
  struct s s = {3};
  union u u;
  long l = 5;
  char c = 1;
  int *p = &count;
  int r = 0;

  r = r * 3 + _Generic(d, float: 1, double: 2, default: 0);
  r = r * 3 + _Generic(f, double: 1, float: 2, default: 0);
  r = r * 3 + _Generic(i, unsigned: 1, int: 2, default: 0);
  r = r * 3 + _Generic(n, default: 0, unsigned: 1, int: 2);
  r = r * 3 + _Generic(h, unsigned short: 0, short: 1, int: 2);
  r = r * 3 + _Generic(k, unsigned short: 0, short: 1, int: 2);
  r = r * 3 + _Generic(b, _Bool: 2, char: 0, int: 1);
  r = r * 3 + _Generic(s, union u: 2, struct s: 1);
  r = r * 3 + _Generic(u, union u: 2, struct s: 1);
  r = r * 3 + _Generic(l, int: 2, double: 1, default: 0);
  r = r * 3 + _Generic(c, int: 2, short: 1, default: 0);
  r = r * 3 + _Generic(p, int: 2, double *: 0, default: 1);
  r = r * 3 + _Generic("a", int: 2, int *: 0, default: 1);
  r = r * 3 + _Generic(h + h, short: 0, int: 2);
  r = r * 3 + _Generic(d + f, float: 0, real: 2);
  r = r * 3 + _Generic(RED, unsigned: 1, int: 2);
  r += _Generic(i, int: iabs, real: dabs)(i) + (int) _Generic(d, int: iabs, real: dabs)(d);
  r += _Generic(next(), int: 100, default: next());
  _Generic(n, unsigned: s, default: n).a = 9;
  _Generic(1, default: n) = 40;
  r += count * 1000 + s.a + n + sizeof(_Generic(d, double: b, default: d));
  return r % 251;
}
