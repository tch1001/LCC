/* Bytes in the opposite order: BSWAP on 32 and 64 bits. */
static unsigned words[4] = { 0x01020304, 0x80000001, 0xff00ff00, 0x12345678 };

static unsigned long mix(unsigned long x, unsigned y)
{
  return __builtin_bswap64(x + y) ^ __builtin_bswap32(y);
}

int main(void)
{
  unsigned long h = 0x1122334455667788;
  int i;
  for (i = 0; i < 12; i++) h = mix(h * 31, words[i % 4] + i);
  if (__builtin_bswap32(words[0]) != 0x04030201) return 1;
  if (__builtin_bswap64(__builtin_bswap64(h)) != h) return 2;
  return (h ^ h >> 29 ^ h >> 47) & 0xff;
}
