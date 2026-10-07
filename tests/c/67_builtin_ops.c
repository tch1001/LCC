/* CompCert's explicitly supported integer and floating-point builtins.
   Zero is deliberately excluded from clz/ctz, whose result is undefined. */
#include <stdio.h>

int main(void)
{
  unsigned short s = 0x1234u;
  unsigned u = 0x01234567u;
  unsigned long l = 1UL << 40;
  unsigned long long q = 1ULL << 55;
  unsigned short rs = __builtin_bswap16(s);
  unsigned ru = __builtin_bswap32(u);
  unsigned long long rq = __builtin_bswap64(0x0123456789abcdefULL);
  int c32 = __builtin_clz(1u) + __builtin_ctz(0x100u);
  int cl = __builtin_clzl(l) + __builtin_ctzl(l);
  int cq = __builtin_clzll(q) + __builtin_ctzll(q);
  double ad = __builtin_fabs(-12.5);
  float af = __builtin_fabsf(-3.5f);
  double root = __builtin_fsqrt(81.0);

  printf("swap %04x %08x %016llx\n", (unsigned) rs, ru, rq);
  printf("counts %d %d %d\n", c32, cl, cq);
  printf("float %.1f %.1f %.1f\n", ad, (double) af, root);

  return rs == 0x3412u
      && ru == 0x67452301u
      && rq == 0xefcdab8967452301ULL
      && c32 == 39 && cl == 63 && cq == 63
      && ad == 12.5 && af == 3.5f && root == 9.0 ? 0 : 1;
}
