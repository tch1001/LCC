/* SHA-256 message digest, self-contained.
   Exercises: large const unsigned tables, 32-bit rotates and shifts,
   unsigned long long lengths, arrays of structs, string literals. */
#include <stdio.h>

typedef unsigned int u32;
typedef unsigned char u8;

static const u32 K[64] = {
  0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,
  0x923f82a4u,0xab1c5ed5u,0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,
  0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,0xe49b69c1u,0xefbe4786u,
  0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
  0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,
  0x06ca6351u,0x14292967u,0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,
  0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,0xa2bfe8a1u,0xa81a664bu,
  0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
  0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,
  0x5b9cca4fu,0x682e6ff3u,0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,
  0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
};

#define ROR(x, n) (((x) >> (n)) | ((x) << (32 - (n))))
#define S0(x) (ROR(x, 2) ^ ROR(x, 13) ^ ROR(x, 22))
#define S1(x) (ROR(x, 6) ^ ROR(x, 11) ^ ROR(x, 25))
#define s0(x) (ROR(x, 7) ^ ROR(x, 18) ^ ((x) >> 3))
#define s1(x) (ROR(x, 17) ^ ROR(x, 19) ^ ((x) >> 10))

struct sha256 {
  u32 h[8];
  unsigned long long len;
  u8 buf[64];
  unsigned fill;
};

static void compress(struct sha256 *c, const u8 *p)
{
  u32 w[64], v[8];
  int i;
  for (i = 0; i < 16; i++)
    w[i] = ((u32) p[4*i] << 24) | ((u32) p[4*i+1] << 16)
         | ((u32) p[4*i+2] << 8) | (u32) p[4*i+3];
  for (i = 16; i < 64; i++)
    w[i] = s1(w[i-2]) + w[i-7] + s0(w[i-15]) + w[i-16];
  for (i = 0; i < 8; i++) v[i] = c->h[i];
  for (i = 0; i < 64; i++) {
    u32 t1 = v[7] + S1(v[4]) + ((v[4] & v[5]) ^ ((~v[4]) & v[6])) + K[i] + w[i];
    u32 t2 = S0(v[0]) + ((v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]));
    v[7] = v[6]; v[6] = v[5]; v[5] = v[4]; v[4] = v[3] + t1;
    v[3] = v[2]; v[2] = v[1]; v[1] = v[0]; v[0] = t1 + t2;
  }
  for (i = 0; i < 8; i++) c->h[i] += v[i];
}

static void init(struct sha256 *c)
{
  static const u32 iv[8] = {
    0x6a09e667u,0xbb67ae85u,0x3c6ef372u,0xa54ff53au,
    0x510e527fu,0x9b05688cu,0x1f83d9abu,0x5be0cd19u
  };
  int i;
  for (i = 0; i < 8; i++) c->h[i] = iv[i];
  c->len = 0; c->fill = 0;
}

static void update(struct sha256 *c, const u8 *p, unsigned n)
{
  unsigned i;
  c->len += n;
  for (i = 0; i < n; i++) {
    c->buf[c->fill++] = p[i];
    if (c->fill == 64) { compress(c, c->buf); c->fill = 0; }
  }
}

static void final(struct sha256 *c, u8 *out)
{
  unsigned long long bits = c->len * 8ULL;
  u8 tmp[8];
  u8 pad = 0x80, zero = 0;
  int i;
  update(c, &pad, 1);
  while (c->fill != 56) update(c, &zero, 1);
  for (i = 0; i < 8; i++) tmp[i] = (u8) ((bits >> (56 - 8 * i)) & 0xffU);
  update(c, tmp, 8);
  for (i = 0; i < 8; i++) {
    out[4*i+0] = (u8) (c->h[i] >> 24);
    out[4*i+1] = (u8) (c->h[i] >> 16);
    out[4*i+2] = (u8) (c->h[i] >> 8);
    out[4*i+3] = (u8) (c->h[i]);
  }
}

static unsigned slen(const char *s) { unsigned n = 0; while (s[n]) n++; return n; }

static void hash_str(const char *s)
{
  struct sha256 c;
  u8 out[32];
  int i;
  init(&c);
  update(&c, (const u8 *) s, slen(s));
  final(&c, out);
  for (i = 0; i < 32; i++) printf("%02x", out[i]);
  printf("  \"%s\"\n", s);
}

static u8 block[4096];

int main(void)
{
  struct sha256 c;
  u8 out[32];
  int i;

  hash_str("");
  hash_str("abc");
  hash_str("The quick brown fox jumps over the lazy dog");

  for (i = 0; i < 4096; i++) block[i] = (u8) ((i * 37 + 11) & 0xff);
  init(&c);
  for (i = 0; i < 64; i++) update(&c, block, 4096);
  final(&c, out);
  printf("bulk ");
  for (i = 0; i < 32; i++) printf("%02x", out[i]);
  printf("\n");
  return out[31] & 0x3f;
}
