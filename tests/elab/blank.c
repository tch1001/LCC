/* Missing initializers are zeros, in automatic and static objects. */
struct p {
  int x;
  double d;
  char *s;
  struct { short h[2]; union { float f; int i; } u; } in;
};
int main(void) {
  struct p a[2] = {{1}}, b = {2, 3.0};
  static struct p c[2] = {{4}};
  int zeros = (a[1].s == 0) + (b.s == 0) + (a[1].d == 0.0);
  return zeros + a[0].x + (int) a[0].d + a[1].in.h[1] + a[0].in.u.i
    + (int) b.d + b.in.h[0] + c[0].x + c[1].in.h[0];
}
