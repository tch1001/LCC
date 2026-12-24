/* The caller of an old-style function promotes the arguments. */
int add3(a, b, c) int a; int b, c; { return a + b + c; }
double scale(x, k) double x; double k; { return x * k; }
char pick(s, i) const char *s; int i; { return s[i]; }
int promoted(c, s, f) char c; short s; float f; {
  c++;
  { int c = 1; s += c; }
  return (int) c + (int) s + (int) f;
}
int f();
int nullary() { return 42; }
int main() {
  return add3(1, 2, 3) + (int) scale(2.5, 2.0) + pick("abc", 1) - 'a'
    + promoted(300, 5, 2.75f) + nullary();
}
