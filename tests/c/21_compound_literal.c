// FLAGS: -fstruct-passing
struct P { int x, y; };
int dot(struct P a, struct P b) { return a.x*b.x + a.y*b.y; }
int main(void) {
  int s = dot((struct P){1, 2}, (struct P){3, 4});
  int *v = (int[]){10, 20, 30};
  s += v[0] + v[2];
  struct P p = (struct P){7, 8};
  s += p.x * p.y;
  return s % 100;
}
