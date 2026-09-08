union U { int i; float f; char b[4]; };
struct Inner { int a; short s; };
struct Outer { struct Inner in; union U u; int tail[3]; };
int main(void) {
  struct Outer o;
  o.in.a = 12; o.in.s = -3;
  o.u.i = 0x41424344;
  o.tail[0] = 1; o.tail[1] = 2; o.tail[2] = 3;
  struct Outer p = o;
  int s = p.in.a + p.in.s + (int)p.u.b[0] + p.tail[0] + p.tail[1] + p.tail[2];
  s += (int)sizeof(struct Outer);
  return s % 100;
}
