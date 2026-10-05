/* SHA-1 message digest, self-contained.
   Exercises: unsigned int rotation, big-endian packing, unsigned char
   buffers, 64-bit length counters, do/while, struct state. */
#include <stdio.h>

typedef unsigned int u32;
typedef unsigned char u8;

struct sha1_ctx {
  u32 h[5];
  unsigned long long len;
  u8 buf[64];
  int fill;
};

#define ROL(x, n) (((x) << (n)) | ((x) >> (32 - (n))))

static void sha1_compress(struct sha1_ctx *c, const u8 *p)
{
  u32 w[80];
  u32 a, b, d, e, f;
  int i;

  for (i = 0; i < 16; i++)
    w[i] = ((u32) p[4*i] << 24) | ((u32) p[4*i+1] << 16)
         | ((u32) p[4*i+2] << 8) | (u32) p[4*i+3];
  for (i = 16; i < 80; i++) {
    u32 t = w[i-3] ^ w[i-8] ^ w[i-14] ^ w[i-16];
    w[i] = ROL(t, 1);
  }

  a = c->h[0]; b = c->h[1]; f = c->h[2]; d = c->h[3]; e = c->h[4];

  for (i = 0; i < 80; i++) {
    u32 k, g, tmp;
    if (i < 20)      { g = (b & f) | ((~b) & d);      k = 0x5a827999u; }
    else if (i < 40) { g = b ^ f ^ d;                 k = 0x6ed9eba1u; }
    else if (i < 60) { g = (b & f) | (b & d) | (f & d); k = 0x8f1bbcdcu; }
    else             { g = b ^ f ^ d;                 k = 0xca62c1d6u; }
    tmp = ROL(a, 5) + g + e + k + w[i];
    e = d; d = f; f = ROL(b, 30); b = a; a = tmp;
  }

  c->h[0] += a; c->h[1] += b; c->h[2] += f; c->h[3] += d; c->h[4] += e;
}

static void sha1_init(struct sha1_ctx *c)
{
  c->h[0] = 0x67452301u; c->h[1] = 0xefcdab89u; c->h[2] = 0x98badcfeu;
  c->h[3] = 0x10325476u; c->h[4] = 0xc3d2e1f0u;
  c->len = 0; c->fill = 0;
}

static void sha1_update(struct sha1_ctx *c, const u8 *p, unsigned n)
{
  unsigned i;
  c->len += n;
  for (i = 0; i < n; i++) {
    c->buf[c->fill++] = p[i];
    if (c->fill == 64) { sha1_compress(c, c->buf); c->fill = 0; }
  }
}

static void sha1_final(struct sha1_ctx *c, u8 *out)
{
  unsigned long long bits = c->len * 8ULL;
  u8 pad = 0x80;
  u8 zero = 0;
  int i;
  sha1_update(c, &pad, 1);
  while (c->fill != 56) sha1_update(c, &zero, 1);
  for (i = 7; i >= 0; i--) {
    u8 byte = (u8) ((bits >> (8 * i)) & 0xff);
    sha1_update(c, &byte, 1);   /* c->len is no longer read after this */
  }
  for (i = 0; i < 5; i++) {
    out[4*i+0] = (u8) (c->h[i] >> 24);
    out[4*i+1] = (u8) (c->h[i] >> 16);
    out[4*i+2] = (u8) (c->h[i] >> 8);
    out[4*i+3] = (u8) (c->h[i]);
  }
}

static void hexdump(const char *label, const u8 *d, int n)
{
  int i;
  printf("%s", label);
  for (i = 0; i < n; i++) printf("%02x", d[i]);
  printf("\n");
}

static unsigned my_strlen(const char *s)
{
  const char *p = s;
  while (*p) p++;
  return (unsigned) (p - s);
}

static void digest_string(const char *s)
{
  struct sha1_ctx c;
  u8 out[20];
  sha1_init(&c);
  sha1_update(&c, (const u8 *) s, my_strlen(s));
  sha1_final(&c, out);
  hexdump("", out, 20);
}

static u8 big[1000];

int main(void)
{
  struct sha1_ctx c;
  u8 out[20];
  int i;

  digest_string("");
  digest_string("abc");
  digest_string("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq");

  for (i = 0; i < 1000; i++) big[i] = (u8) ('a' + (i % 26));
  sha1_init(&c);
  for (i = 0; i < 100; i++) sha1_update(&c, big, 1000);
  sha1_final(&c, out);
  hexdump("bulk: ", out, 20);
  return out[19] & 0x7f;
}
