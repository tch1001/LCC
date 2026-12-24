/* A table of the CRC-32 polynomial, 64-bit numbers and shifts, in hex. */
int putchar(int c);

static unsigned table[256];
static const unsigned char text[] = "123456789";

static void hex(unsigned long long n, int digits)
{
  static const char digit[] = "0123456789abcdef";
  while (digits-- > 0) putchar(digit[(n >> (4 * digits)) & 15]);
}

static unsigned crc(const unsigned char *p, int len)
{
  unsigned c = 0xffffffffu;
  while (len-- > 0) c = table[(c ^ *p++) & 255] ^ (c >> 8);
  return ~c;
}

int main(void)
{
  unsigned n, k, c;
  unsigned long long h = 14695981039346656037ULL;
  for (n = 0; n < 256; n++) {
    for (c = n, k = 0; k < 8; k++) c = c & 1 ? 0xedb88320u ^ (c >> 1) : c >> 1;
    table[n] = c;
  }
  c = crc(text, sizeof text - 1);
  hex(c, 8);
  putchar('\n');
  for (n = 0; n < sizeof text - 1; n++) h = (h ^ text[n]) * 1099511628211ULL;
  hex(h, 16);
  putchar('\n');
  return c == 0xcbf43926u ? 0 : 1;
}
