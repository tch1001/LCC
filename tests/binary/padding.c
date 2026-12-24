// FLAGS: -fstruct-passing
// Copies of structures with bytes that were never written, and with
// addresses, through a register.
struct small { char c; int x; char d; short e; };          // 12 bytes, 4 of padding
struct link { int n; struct small s; struct link *next; }; // 24 bytes
struct tiny { short a; char b; };                          // 4 bytes, 1 of padding

struct link chain[2];
struct small kept;

static struct small make(int x) {
  struct small s;
  s.c = (char)x;
  s.x = x * 3;
  s.d = (char)(x + 1);
  s.e = (short)(x - 9);
  return s;
}

static int sum(struct small s) { return s.c + s.x + s.d + s.e; }

static int walk(struct link l) {
  int n = 0;
  for (struct link *p = &l; p; p = p->next) n += p->n + sum(p->s);
  return n;
}

int main(void) {
  struct small a = make(5), b;
  struct link first, last;
  struct tiny t, u;
  b = a;
  kept = b;
  last.n = 7;
  last.s = kept;
  last.next = 0;
  first.n = 1;
  first.s = b;
  first.next = &last;          // an address in the stack
  chain[1].s = a;
  chain[0].next = &chain[1];   // an address in a variable
  chain[0].s = kept;
  t.a = 11;
  t.b = 2;
  u = t;
  return walk(first) + walk(chain[0]) + u.a * u.b - 20;
}
