double poly(double x) { return 3.0*x*x*x - 2.5*x*x + x - 0.5; }
int main(void) {
  double s = 0.0;
  for (int i = 0; i < 10; i++) s += poly((double)i * 0.5);
  float f = (float)s;
  f = f / 3.0f + 1.25f;
  int r = (int)(s + (double)f);
  return r % 100;
}
