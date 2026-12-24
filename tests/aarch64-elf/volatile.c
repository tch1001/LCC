/* Volatile accesses to memory that is not declared volatile. */
int putchar(int c);

static unsigned char bytes[8];
static short halves[4];
static long words[2];
static float singles[2];

static void number(unsigned n)
{
  char digits[12];
  int k = 0;
  do { digits[k++] = '0' + n % 10; n /= 10; } while (n);
  while (k > 0) putchar(digits[--k]);
  putchar(' ');
}

/* Waits by counting down, as code for a delay does. */
static int delay(int n)
{
  volatile int left = n;
  int turns = 0;
  while (left > 0) { left = left - 3; turns++; }
  return turns;
}

int main(void)
{
  volatile unsigned char *b = bytes;
  volatile signed char *c = (volatile signed char *)bytes;
  volatile short *h = halves;
  volatile unsigned short *u = (volatile unsigned short *)halves;
  volatile long *w = words;
  volatile float *f = singles;
  volatile double d = 0.5;
  volatile _Bool yes = 7;
  volatile int big[2000];
  int i;
  for (i = 0; i < 8; i++) b[i] = 250 + i;
  for (i = 0; i < 8; i++) number(b[i] + c[i] + 256);
  putchar('\n');
  h[1] = -2; h[2] = 300;
  number(u[1]); number(h[1] + 10); number(h[2]);
  w[1] = -5L; w[0] = w[1] + 7;
  number((unsigned)w[0]);
  f[1] = 1.5f; f[0] = f[1] * 2;
  d = d + f[0];
  number((unsigned)(d * 10));
  number(yes);
  big[1999] = 40; big[0] = big[1999] + 2;
  number(big[0]);
  number(delay(100));
  putchar('\n');
  return bytes[7];
}
