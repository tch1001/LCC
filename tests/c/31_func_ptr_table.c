static int add(int a, int b) { return a + b; }
static int sub(int a, int b) { return a - b; }
static int mul(int a, int b) { return a * b; }
typedef int (*binop)(int, int);
static binop ops[3] = {add, sub, mul};
int main(void) {
  int s = 0;
  for (int i = 0; i < 3; i++) s += ops[i](7, 3);
  return s % 100;
}
