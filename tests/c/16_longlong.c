int main(void) {
  long long a = 1234567890123456789LL;
  long long b = 987654321LL;
  long long q = a / b;
  long long r = a % b;
  unsigned long long ua = 18446744073709551615ULL;
  unsigned long long ub = ua / 3ULL;
  long long s = q + r + (long long)(ub % 1000ULL);
  return (int)(s % 100);
}
