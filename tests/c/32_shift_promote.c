int main(void) {
  long long s = 0;
  for (int i = 0; i < 31; i++) s += (1 << i) % 7;
  unsigned long long u = 1ULL;
  for (int i = 0; i < 63; i++) u = (u << 1) | 1ULL;
  s += (long long)(u % 1000ULL);
  short h = -300;
  int hi = h;
  s += hi;
  char c = -5;
  s += c * 3;
  return (int)(s % 100);
}
