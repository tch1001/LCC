/* Uses the functions for 64-bit integers, and a table in this file. */
#include "table.h"

const int powers[8] = { 1, 10, 100, 1000, 10000, 100000, 1000000, 10000000 };
static double count(unsigned long long x) { return (double) x; }
static int rank(unsigned long long x) { return x % 7; }

unsigned long long scale(unsigned long long x, double factor) {
  return (unsigned long long) (count(x) * factor) / (unsigned) powers[2] + rank(x);
}
