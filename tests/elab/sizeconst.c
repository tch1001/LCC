struct s { char c; double d; short h[3]; };
struct s x;
int a[sizeof(struct s) / 2];
int b[] = {1, 2, 3, 4, 5};
char t[sizeof b / sizeof b[0]];
enum {
  A = 1 << 4, B = A | 3, C = -A + 20, D = 'a' < 98, E = ~0u > 0, F = !A,
  N = sizeof(int *), M = _Alignof(struct s), K = N > 4 ? 3 : 2, L = N && M || 0
};
typedef unsigned char byte;
int d[(byte) 260 + 1];
int main(void) {
  switch (8) {
  case sizeof(long):
    return sizeof a / sizeof *a + sizeof t + N + M + K + L + sizeof d
      + A + B + C + D + E + F;
  }
  return 0;
}
