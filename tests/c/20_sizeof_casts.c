struct S { char c; int i; double d; };
int main(void) {
  int s = (int)(sizeof(char) + sizeof(short) + sizeof(int) + sizeof(long)
                + sizeof(long long) + sizeof(float) + sizeof(double)
                + sizeof(void *) + sizeof(struct S));
  double d = 3.99;
  int i = (int)d;
  char c = (char)300;
  unsigned u = (unsigned)(-1);
  long l = (long)u;
  s += i + (int)c + (int)(u % 7u) + (int)(l % 11);
  return s % 100;
}
