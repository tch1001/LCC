struct B { unsigned a : 3; int b : 5; unsigned c : 1; unsigned d : 20; };
int main(void) {
  struct B x;
  x.a = 5; x.b = -7; x.c = 1; x.d = 1000;
  int s = (int)x.a + x.b + (int)x.c + (int)x.d;
  x.a = x.a + 4;
  s += (int)x.a;
  return s % 100;
}
