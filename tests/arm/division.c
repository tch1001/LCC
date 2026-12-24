/* 32-bit division and remainder against long division, over many pairs. */
static unsigned seed = 12345;
static unsigned next(void) {
  unsigned r;
  seed = seed * 1103515245u + 12345u;
  r = seed;
  seed = seed * 1103515245u + 12345u;
  return (r >> 16 | seed & 0xffff0000u) >> (seed >> 8 & 31);
}
static unsigned slow(unsigned n, unsigned d) {
  unsigned q = 0, r = 0; int i;
  for (i = 31; i >= 0; i--) {
    unsigned top = r >> 31;
    r = r << 1 | (n >> i & 1);
    if (top || r >= d) { r -= d; q |= 1u << i; }
  }
  return q;
}
static const unsigned edge[8] = { 1, 2, 3, 0x7fffffff, 0x80000000, 0x80000001, 0xfffffffe, 0xffffffff };
static int check(unsigned a, unsigned b) {
  int x = (int) a, y = (int) b;
  unsigned p = x < 0 ? -a : a, q = y < 0 ? -b : b, m;
  if (b == 0) return 0;
  if (a / b != slow(a, b) || a % b != a - slow(a, b) * b) return 1;
  if (a == 0x80000000u && b == 0xffffffffu) return 0;
  m = slow(p, q);
  if ((x < 0) != (y < 0)) m = -m;
  return (unsigned) (x / y) != m || (unsigned) (x % y) != a - m * b;
}
int main(void) {
  int i, j, bad = 0;
  for (i = 0; i < 8; i++) for (j = 0; j < 8; j++) bad += check(edge[i], edge[j]) + check(edge[i], next()) + check(next(), edge[j]);
  for (i = 0; i < 3000; i++) { unsigned a = next(); bad += check(a, next()); }
  return bad == 0 ? 55 : bad & 127;
}
