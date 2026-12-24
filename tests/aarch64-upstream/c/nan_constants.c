/* The default NaN of AArch64 is positive, that of x86-64 is negative. Constant
   initializers, constant propagation and execution must agree on the bits. */
#include <stdio.h>
#include <string.h>

double a = 0.0 / 0.0, b = -(0.0 / 0.0), c = (float) (0.0 / 0.0), d = 1e308 * 10 - 1e308 * 10;
float e = 0.0f / 0.0f, f = (float) -(0.0 / 0.0);
double zero = 0.0, big = 1e308;

static void show(double x) {
  unsigned long long bits;
  memcpy(&bits, &x, 8);
  printf("%llx\n", bits);
}

int main(void) {
  double z = 0.0, y = 1e308;
  show(a); show(b); show(c); show(d); show(e); show(f);
  show(z / z); show(-(z / z)); show(y * 10 - y * 10);
  show(zero / zero); show(-(zero / zero)); show(big * 10 - big * 10);
  return 0;
}
