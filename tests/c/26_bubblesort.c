int a[16] = {9, 3, 7, 1, 14, 2, 11, 5, 0, 13, 6, 8, 4, 15, 10, 12};
int main(void) {
  for (int i = 0; i < 16; i++)
    for (int j = 0; j < 15 - i; j++)
      if (a[j] > a[j+1]) { int t = a[j]; a[j] = a[j+1]; a[j+1] = t; }
  int ok = 1;
  for (int i = 0; i < 16; i++) if (a[i] != i) ok = 0;
  return ok ? a[7] + a[15] : 99;
}
