/* Bit-fields: widths, signs, enumerations, _Bool, members without a name,
   anonymous members, initializers with designators, unions and arrays of
   them, and every operator that changes one. */
enum color { RED, GREEN, BLUE = 3 };
typedef enum { LOW = -2, MID, HIGH = 1 } level;
typedef unsigned char byte;

struct flags {
  unsigned a : 3;
  int b : 5, c : 7;
  unsigned : 2;
  _Bool d : 1;
  enum color e : 2;
  level f : 3;
  enum { NO, YES } g : 1;
  unsigned : 0;
  byte h : 6;
  short i : 9;
  const unsigned j : 32;
  int k;
};

static struct flags x = { 5, -9, 63, 1, BLUE, LOW, YES, 40, -200, 4000000000u, 7 };
static struct flags y = { .e = GREEN, .h = 9, 10, .b = -1, 2 };
static struct flags z[3] = { [1] = { 1, 2, 3 }, [2].f = MID, [2].k = 4 };

union word {
  struct { unsigned low : 16, high : 16; };
  unsigned all;
  int : 4;
  byte bytes[4];
};
static union word w = { { 0x1234, 0xabcd } };
static union { int : 3; unsigned n : 4; int m; } u = { 25 };

enum { WIDTH = 4 };
struct outer { int first; struct { int in : WIDTH * 2 - 1; union { unsigned p : 5; byte q; }; } mid; int last : sizeof(int); };
static struct outer o = { 1, { -60, { 17 } }, -8 };

static int sum(const struct flags *p)
{
  return p->a + p->b + p->c + p->d + p->e + p->f + p->g + p->h + p->i + (p->j > 5) + p->k;
}

static struct flags *next(void) { static int n; return &z[n++ % 3]; }

int main(void)
{
  int s = sum(&x) * 3 + sum(&y) + sum(&z[1]) * 5 + sum(&z[2]);
  if (x.a - 6 < 0) s += 1;               /* int, not unsigned */
  if (x.j - 6 < 0) s += 1000;            /* unsigned */
  if (-1 < x.h) s += 2;
  s += x.a++; s += --x.a; s += x.b--; s += ++x.c;    /* the last one overflows */
  s += x.a = 13; s += x.d = 6; s += (x.f += 3) + (x.k -= 100); s += x.i *= 2;
  next()->a = 6; next()->a |= 6; next()->a ^= 5;
  s += z[0].a * 100 + z[1].a * 10 + z[2].a;
  struct flags t = x;
  t.h <<= 1; t.e = RED;
  s += sum(&t) + (t.a ? t.b : t.c) + (t.b, t.c) + !t.d + ~t.a;
  w.high += w.low;
  s += w.all % 251 + w.bytes[3] + u.n + u.m;
  o.mid.in /= 7; o.mid.p %= 6; o.last >>= 1;
  s += o.first + o.mid.in + o.mid.p + o.mid.q + o.last + (int) sizeof(struct flags) + (int) sizeof o;
  return (s % 251 + 251) % 251;
}
