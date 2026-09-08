int f(int x) {
  int r = 0;
  switch (x) {
    case 0: r = 1; break;
    case 1:
    case 2: r = 2; /* fallthrough */
    case 3: r += 10; break;
    case 100: r = 50; break;
    default: r = -1;
  }
  return r;
}
int main(void) {
  int s = 0;
  for (int i = 0; i < 6; i++) s += f(i);
  s += f(100);
  return s & 0x7f;
}
