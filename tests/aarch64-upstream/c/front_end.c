// FLAGS: -Wno-implicit-function-declaration
/* A call of an undeclared function, also as an argument, and named asm operands. */
double twice(double x) { return x + x; }

int first(int x) {
  second(x, 2);
  return third(x + 1);
}

double nested(int x) { return twice(third(x)); }

int second(int x, int y) { return x * y; }
int third(int x) { return x - 3; }

int named(int x) {
  int y;
  asm("add %w[res], %w[a], #%[n]" : [res] "=r"(y) : [a] "r"(x), [n] "i"(12));
  return y;
}

int main(void) { return first(20) + (int) nested(5) + named(1); }
