#include "parity.h"

int odd(unsigned n) { return n == 0 ? 0 : even(n - 1); }

static unsigned twice(unsigned x) { return x * x; }
unsigned square(unsigned x) { return twice(x); }

unsigned compose(unsigned (*f)(unsigned), unsigned (*g)(unsigned), unsigned x) { return g(f(x)); }
