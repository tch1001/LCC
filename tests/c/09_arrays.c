int a[10];
int main(void) {
  int s = 0;
  for (int i = 0; i < 10; i++) a[i] = i * i;
  int b[10];
  for (int i = 0; i < 10; i++) b[i] = a[9-i];
  for (int i = 0; i < 10; i++) s += b[i] - a[i] + i;
  return (s + 45) % 100;
}
