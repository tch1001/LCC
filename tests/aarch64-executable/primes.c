/* A sieve, and numbers without printf. */
int putchar(int c);

static unsigned char composite[500];

static void number(unsigned n, int width)
{
  char digits[12];
  int k = 0;
  do { digits[k++] = '0' + n % 10; n /= 10; } while (n);
  while (width-- > k) putchar(' ');
  while (k > 0) putchar(digits[--k]);
}

int main(void)
{
  unsigned i, j, count = 0;
  for (i = 2; i < 500; i++) {
    if (composite[i]) continue;
    number(i, 5);
    if (++count % 12 == 0) putchar('\n');
    for (j = i * i; j < 500; j += i) composite[j] = 1;
  }
  putchar('\n');
  return count;
}
