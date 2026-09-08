int main(void) {
  int a = 17, b = 5;
  int r = a + b - 3 * 2 + a / b + a % b;
  r = r * 2 - (-a) + (+b);
  r = r ^ 0x0f;
  r = (r << 2) >> 1;
  r = r & 0xff;
  r = r | 0x100;
  return r & 0x7f;
}
