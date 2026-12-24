/* Builtins that count zeros, which CompCert leaves without a meaning. */
int putchar(int c);

static void number(unsigned long n)
{
  char digits[20];
  int k = 0;
  do { digits[k++] = '0' + n % 10; n /= 10; } while (n);
  while (k > 0) putchar(digits[--k]);
}

int main(void)
{
  unsigned long x = 1, sum = 0;
  int i;
  for (i = 0; i < 60; i++) {
    x = x * 6364136223846793005UL + 1442695040888963407UL;
    if ((unsigned)(x >> (i & 31)) != 0) {
      sum = sum * 31 + __builtin_clz((unsigned)(x >> (i & 31)));
      sum = sum * 31 + __builtin_ctz((unsigned)(x >> (i & 31)));
    }
    sum = sum * 31 + __builtin_clzl(x >> i | 1);
    sum = sum * 31 + __builtin_ctzl(x << i | 1UL << 63);
  }
  number(sum);
  putchar('\n');
  return __builtin_ctz(48);
}
