/* SHA-256 of a megabyte. */
int putchar(int);

typedef unsigned int word;

static const word K[64] = {
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
};

static word H[8] = {
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
};

static word rotate(word x, int n) { return x >> n | x << (32 - n); }

static void block(const unsigned char *p)
{
  word w[64], s[8];
  int i;
  for (i = 0; i < 16; i++, p += 4)
    w[i] = (word) p[0] << 24 | (word) p[1] << 16 | (word) p[2] << 8 | p[3];
  for (; i < 64; i++) {
    word a = w[i - 15], b = w[i - 2];
    w[i] = w[i - 16] + w[i - 7] + (rotate(a, 7) ^ rotate(a, 18) ^ a >> 3) + (rotate(b, 17) ^ rotate(b, 19) ^ b >> 10);
  }
  for (i = 0; i < 8; i++) s[i] = H[i];
  for (i = 0; i < 64; i++) {
    word e = s[4], a = s[0];
    word t = s[7] + (rotate(e, 6) ^ rotate(e, 11) ^ rotate(e, 25)) + ((e & s[5]) ^ (~e & s[6])) + K[i] + w[i];
    word u = (rotate(a, 2) ^ rotate(a, 13) ^ rotate(a, 22)) + ((a & s[1]) ^ (a & s[2]) ^ (s[1] & s[2]));
    int j;
    for (j = 7; j > 0; j--) s[j] = s[j - 1];
    s[4] += t;
    s[0] = t + u;
  }
  for (i = 0; i < 8; i++) H[i] += s[i];
}

int main(void)
{
  unsigned char data[64];
  unsigned long size = 1 << 20, k;
  int i;
  word x = 1;
  for (k = 0; k < size; k += 64) {
    for (i = 0; i < 64; i++) {
      x = x * 1103515245 + 12345;
      data[i] = x >> 16;
    }
    block(data);
  }
  for (i = 0; i < 64; i++) data[i] = 0;
  data[0] = 0x80;
  for (i = 0; i < 8; i++) data[56 + i] = (size * 8) >> (56 - 8 * i);
  block(data);
  for (i = 0; i < 64; i++) putchar("0123456789abcdef"[H[i / 8] >> (28 - 4 * (i % 8)) & 15]);
  putchar('\n');
  return 0;
}
