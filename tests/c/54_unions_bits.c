/* Unions, bit-fields and bit manipulation on unsigned integers.
   Exercises: union type punning through unsigned char, anonymous-free
   nested unions, bit-fields of several widths, popcount/clz/parity
   written by hand, shifts near the width boundary, hex printing. */
#include <stdio.h>

union bits32 {
  unsigned u;
  int i;
  float f;
  unsigned char b[4];
  struct { unsigned lo : 16; unsigned hi : 16; } h;
};

union bits64 {
  unsigned long long u;
  double d;
  unsigned char b[8];
  struct { unsigned a, b; } w;
};

struct flags {
  unsigned kind    : 3;
  unsigned dirty   : 1;
  signed   level   : 5;
  unsigned         : 2;   /* unnamed padding */
  unsigned tag     : 8;
};

static int popcount(unsigned x)
{
  int n = 0;
  while (x) { x &= x - 1; n++; }
  return n;
}

static int clz32(unsigned x)
{
  int n = 0;
  if (x == 0) return 32;
  while ((x & 0x80000000u) == 0) { x <<= 1; n++; }
  return n;
}

static int parity(unsigned x)
{
  x ^= x >> 16; x ^= x >> 8; x ^= x >> 4; x ^= x >> 2; x ^= x >> 1;
  return (int) (x & 1u);
}

static unsigned reverse_bits(unsigned x)
{
  x = ((x & 0x55555555u) << 1) | ((x >> 1) & 0x55555555u);
  x = ((x & 0x33333333u) << 2) | ((x >> 2) & 0x33333333u);
  x = ((x & 0x0f0f0f0fu) << 4) | ((x >> 4) & 0x0f0f0f0fu);
  x = ((x & 0x00ff00ffu) << 8) | ((x >> 8) & 0x00ff00ffu);
  return (x << 16) | (x >> 16);
}

static unsigned rotl(unsigned x, int n) { return n == 0 ? x : (x << n) | (x >> (32 - n)); }

int main(void)
{
  union bits32 v;
  union bits64 w;
  struct flags f;
  int i;
  unsigned acc = 0;

  v.u = 0x3f800000u;
  printf("u=%08x i=%d f=%.4f lo=%u hi=%u\n", v.u, v.i, (double) v.f, v.h.lo, v.h.hi);
  printf("bytes %02x %02x %02x %02x\n", v.b[0], v.b[1], v.b[2], v.b[3]);
  v.f = -0.5f;
  printf("after f=-0.5: u=%08x sign=%u\n", v.u, v.u >> 31);
  v.i = -1;
  printf("after i=-1: u=%u lo=%u\n", v.u, v.h.lo);

  w.d = 1.0;
  printf("double 1.0 = %016llx  words %08x %08x\n", w.u, w.w.a, w.w.b);
  w.u = 0x400921fb54442d18ULL;
  printf("bits -> %.12f\n", w.d);
  printf("bytes");
  for (i = 0; i < 8; i++) printf(" %02x", w.b[i]);
  printf("\n");

  f.kind = 5; f.dirty = 1; f.level = -7; f.tag = 200;
  printf("flags kind=%u dirty=%u level=%d tag=%u size=%d\n",
         f.kind, f.dirty, f.level, f.tag, (int) sizeof f);
  f.level = 15;
  f.kind = 9;   /* truncated to 3 bits */
  printf("after: kind=%u level=%d\n", f.kind, f.level);

  for (i = 0; i < 32; i += 3) {
    unsigned x = 0xdeadbeefu ^ (1u << i);
    acc += (unsigned) popcount(x) + (unsigned) clz32(x) * 3u + (unsigned) parity(x);
    printf("i=%2d pop=%2d clz=%2d par=%d rev=%08x rotl=%08x\n",
           i, popcount(x), clz32(x), parity(x), reverse_bits(x), rotl(x, i));
  }
  printf("acc=%u\n", acc);
  printf("edge: clz(0)=%d clz(1)=%d pop(~0u)=%d rev(1)=%08x\n",
         clz32(0), clz32(1), popcount(~0u), reverse_bits(1));
  return (int) (acc % 128);
}
