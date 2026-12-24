_Static_assert(sizeof(int) == 4, "int");
struct p { char c; int x; };
_Static_assert(sizeof(struct p) - 4 == _Alignof(struct p), "p");
int main(void) {
  int r = 6;
  _Static_assert(1 << 2 == 4, "shift");
  enum { A = 3 };
  _Static_assert(A, "A");
  int s = A;
  return r * s;
}
