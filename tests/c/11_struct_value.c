// FLAGS: -fstruct-passing
struct P { int x; int y; };
struct P add(struct P a, struct P b) {
  struct P r;
  r.x = a.x + b.x;
  r.y = a.y + b.y;
  return r;
}
int main(void) {
  struct P a = {3, 4}, b = {10, 20};
  struct P c = add(a, b);
  return (c.x * c.y) % 100;
}
