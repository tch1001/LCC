static inline int sq(int x) { return x * x; }
static int cu(int);
int main(void) {
  register int i;
  auto int s = 0;
  for (register int j = 0; j < 3; j++) s += sq(j);
  i = cu(2);
  return i + s;
}
int cu(int x) { return x * sq(x); }
