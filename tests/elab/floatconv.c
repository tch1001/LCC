int main(void) {
  unsigned u = 3000000000u;
  double d = u;
  float f = 16777217;
  long l = -7;
  d -= 2999999990.0;
  l = l * 0.5;
  unsigned char c = 200.7;
  return (int) d + (f == 16777216.0f) + (int) l + c + (1 ? 2 : 3.5);
}
