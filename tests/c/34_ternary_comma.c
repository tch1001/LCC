int main(void) {
  int a = 3, b = 4, c;
  c = (a > b) ? (a - b) : (b - a, b + a);
  int i = 0, s = 0;
  for (i = 0, s = 0; i < 10; i++, s += i) ;
  int x = 0;
  int y = (x = 5, x * 2);
  return (c + s + y) % 100;
}
