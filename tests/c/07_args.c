int g(int a, int b, int c, int d, int e, int f, int g_, int h, int i, int j) {
  return a + 2*b + 3*c + 4*d + 5*e + 6*f + 7*g_ + 8*h + 9*i + 10*j;
}
int main(void) { return g(1,2,3,4,5,6,7,8,9,10) % 101; }
