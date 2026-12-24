/* The new variables of -fstruct-passing are different from a global variable
   that has the same name. */
struct triple { int x, y, z; };
struct triple _res = { 1, 2, 3 };
struct triple make(int i) { struct triple t; t.x = i; t.y = 2 * i; t.z = 3 * i; return t; }
int main(void)
{
  struct triple a;
  int s = 0;
  a = make(0); s += a.y;
  a = make(1); s += a.y;
  a = make(2); s += a.y;
  a = make(3); s += a.y;
  a = make(4); s += a.y;
  a = make(5); s += a.y;
  a = make(6); s += a.y;
  a = make(7); s += a.y;
  a = make(8); s += a.y;
  a = make(9); s += a.y;
  a = make(10); s += a.y;
  a = make(11); s += a.y;
  a = make(12); s += a.y;
  a = make(13); s += a.y;
  a = make(14); s += a.y;
  a = make(15); s += a.y;
  a = make(16); s += a.y;
  a = make(17); s += a.y;
  a = make(18); s += a.y;
  a = make(19); s += a.y;
  a = make(20); s += a.y;
  a = make(21); s += a.y;
  a = make(22); s += a.y;
  a = make(23); s += a.y;
  a = make(24); s += a.y;
  a = make(25); s += a.y;
  a = make(26); s += a.y;
  a = make(27); s += a.y;
  a = make(28); s += a.y;
  a = make(29); s += a.y;
  a = make(30); s += a.y;
  a = make(31); s += a.y;
  return _res.x + (s & 1);
}
