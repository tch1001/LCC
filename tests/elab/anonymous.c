/* Members of anonymous structures and unions (C11 6.7.2.1), and offsetof. */
struct value {
  int kind;
  union {
    long whole;
    double real;
    struct { short low, high; };
    struct { int x, y; } point;
  };
  struct { union { struct { int deep; }; }; };
  char last[3];
};

struct value first = {1, {2}, {{{3}}}, "ab"};
struct value second = {.point.y = 5, .deep = 6, 'c', .kind = 7};
struct value third = {8, 9, 10, 'd', 'e'};
union { struct { int a, b; }; int v[2]; } both = {.b = 4};

static int total(const struct value *p)
{
  return p->kind + p->low + p->high * 2 + p->deep * 3 + p->last[0] - 'a';
}

int main(void)
{
  struct value v = {.real = 1.5, .last = "xy"}, *p = &v;
  struct value w[2] = {[1].high = 3, [0] = {1, {.low = 2}, 4}};
  int r = 0;
  r += v.real == 1.5;
  p->whole = 0x30002;
  p->deep = 7;
  (*p).last[0] = 'a';
  r += total(p) * 2;
  r += total(&first) + total(&second) + total(&third) + total(w) + total(w + 1);
  r += both.v[1] * 10 + both.a;
  *&p->high = 11;
  r += v.point.x >> 16;
  r += __builtin_offsetof(struct value, deep) + __builtin_offsetof(struct value, last[2]) + __builtin_offsetof(struct value, high)
    + __builtin_offsetof(struct value, point.y);
  int a[__builtin_offsetof(struct value, real)];
  return (r + sizeof a + sizeof p->low) % 251;
}
