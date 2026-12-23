/* A tag in a structure is known outside of it. */
struct o {
  int t;
  struct i { char c; int v[2]; } i;
  union { int n; char b[4]; } u;
} g = {1, {2, {3, 4}}, {0x01020304}};
struct i h = {5, {6, 7}};
int main(void) {
  struct o x = g;
  struct i *p = &x.i;
  p->v[1] += h.v[0];
  return x.t + p->c + p->v[0] + x.i.v[1] + x.u.b[0] + x.u.b[3] + sizeof(struct o);
}
