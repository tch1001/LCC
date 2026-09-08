typedef unsigned int uint;
typedef struct Pt { int x, y; } Pt;
typedef int (*fnp)(int);
enum Color { RED, GREEN = 5, BLUE, BLACK = -2 };
static const int k = 9;
int twice(int x) { return 2*x; }
int main(void) {
  uint u = 100u;
  Pt p = {2, 3};
  fnp f = twice;
  enum Color c = BLUE;
  int s = (int)u + p.x*p.y + f(4) + (int)c + (int)RED + (int)GREEN + (int)BLACK + k;
  return s % 100;
}
