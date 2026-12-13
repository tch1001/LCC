/* Keep a branch over 127 bytes of calls to exercise a signed disp32. */
__attribute__((noinline)) int inc(int n) { return n + 1; }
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
  return n + 5;
}
int main(void) { return adjust(1) + adjust(0); }
