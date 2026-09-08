int main(void) {
  int s = 0;
  for (int i = 0; i < 50; i++) {
    if (i == 30) break;
    if (i & 1) continue;
    s += i;
  }
  do { s -= 1; } while (s > 100);
  return s & 0x7f;
}
