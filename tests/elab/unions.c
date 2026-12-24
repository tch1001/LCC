union u { int i; char c[4]; } a = {258}, b = {.c = {1, 1}};
struct s { union u u; int n; } s = {{3}}, t = {.u.c[1] = 1};
union { struct { int x, y; } p; int q; } w = {1, 2};
int main(void) {
  union u l = {.i = 5}, m = l;
  struct s z = {.n = 2};
  return a.c[0] + a.c[1] + b.i % 100 + s.u.i + t.u.i % 100
    + l.c[0] + m.i + z.n + z.u.i + w.p.y + w.q;
}
