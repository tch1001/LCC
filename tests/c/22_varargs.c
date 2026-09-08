#include <stdarg.h>
int sum(int n, ...) {
  va_list ap;
  int s = 0;
  va_start(ap, n);
  for (int i = 0; i < n; i++) s += va_arg(ap, int);
  va_end(ap);
  return s;
}
double dsum(int n, ...) {
  va_list ap;
  double s = 0.0;
  va_start(ap, n);
  for (int i = 0; i < n; i++) s += va_arg(ap, double);
  va_end(ap);
  return s;
}
int main(void) {
  int a = sum(10, 1,2,3,4,5,6,7,8,9,10);
  double d = dsum(4, 0.5, 1.5, 2.5, 3.5);
  return (a + (int)d) % 100;
}
