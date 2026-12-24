double half(double x) { return x / 2; }
float g = 1.5f, z;
double a[3] = {1, 2.25};
int main(void) {
  double d = 3.0;
  float f = d;
  double b[3] = {0x1p3, .5e1};
  f += 0.25;
  d = half(d) * f + a[1] + z + b[2] - 1e-3;
  return (int) (d * 10) + (f > 3) + (int) (b[0] + b[1]) + (g == 1.5) + (-d < 0) + !z;
}
