/* Designators, and the elements that follow them. */
struct p { int x, y; };
struct r { struct p a, b[2]; int z; };
int a[8] = {1, [3] = 4, 5, [1] = 2, [6] = 7};
struct r g = {.z = 9, .b[1].y = 8, .a = {.y = 2}, {3, 4}, 5};
int s[] = {[4] = 1, [2] = 3};
enum { A, B, C };
const char *n[] = {[B] = "b", [A] = "a", [C] = "c"};
int main(void) {
  struct r l = {.b = {{1}, {.y = 2}}, 6};
  int q[4] = {[1] = 5, 6};
  struct p v[] = {[1].x = 3, 4, [0] = {5}};
  int t = a[0] + a[1] * 2 + a[3] + a[4] + a[5] + a[6] + a[7];
  t += g.a.x + g.a.y + g.b[0].x + g.b[0].y + g.b[1].x + g.b[1].y + g.z;
  t += sizeof s / 4 + s[2] + n[1][0] - 'a';
  t += l.b[0].x + l.b[0].y + l.b[1].y + l.z;
  t += q[0] + q[1] + q[2] + q[3];
  return t + v[1].y + v[1].x + v[0].x + v[0].y + sizeof v / 8;
}
