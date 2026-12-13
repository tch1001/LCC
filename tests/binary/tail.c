__attribute__((noinline)) int inc(int n) { return n + 1; }
__attribute__((noinline)) int relay(int n) { return inc(n); }
#define FOUR(n) inc(inc(inc(inc(n))))
__attribute__((noinline)) int adjust(int n) {
  if (n > 0) {
    n = FOUR(n);
    n = FOUR(n);
    n = FOUR(n);
    n = FOUR(n);
    n = FOUR(n);
    n = FOUR(n);
  }
  return n;
}
int main(void) { return adjust(relay(1)); }
