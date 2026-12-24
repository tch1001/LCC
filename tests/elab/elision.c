/* Initializers without the inner braces. */
int m[2][3] = {1, 2, 3, 4, 5, 6}, k[][2] = {1, 2, 3};
struct p { int x; char s[3]; short y; } a[2] = {1, "ab", 2, 3, 'c', 'd', 0, 4};
struct q { struct p p; int w; };
int main(void) {
  struct p t = {7, "xy", 8};
  struct q u = {t, 9}, v = {5, "z"};
  char b[] = {"hey"}, c[2][3] = {"ab", {'c'}};
  int r = m[1][0] * 10 + a[0].y + a[1].s[1] - 'a' + a[1].y;
  r += u.p.y + u.w + v.p.s[0] - 'z' + v.w;
  return r + sizeof b + sizeof k / sizeof *k + c[1][0] - 'b' + c[0][1] - 'b';
}
