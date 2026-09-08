void swap(int *x, int *y) { int t = *x; *x = *y; *y = t; }
int main(void) {
  int v[5] = {5, 4, 3, 2, 1};
  int *p = v;
  swap(p, p + 4);
  swap(&v[1], &v[3]);
  int s = 0;
  for (int *q = v; q < v + 5; q++) s = s * 10 + *q;
  return (int)(s % 97);
}
