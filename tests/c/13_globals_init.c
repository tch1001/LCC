int g1 = 7;
int g2[4] = {1, 2, 3, 4};
struct S { int a; char b; int c[2]; };
struct S gs = {1, 'z', {5, 6}};
char *msg = "hello";
int *gp = &g1;
int main(void) {
  int s = g1 + g2[0] + g2[3] + gs.a + (int)gs.b + gs.c[0] + gs.c[1] + *gp;
  s += (int)msg[0] + (int)msg[4];
  return s % 100;
}
