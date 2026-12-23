/* Tags that are used before their definition, or never defined. */
struct b;
typedef struct a { struct b *b; int v; } a;
struct b { struct a *a; int w; };
union never;
struct q *unused(union never *);
int main(void) {
  a x = {0, 3};
  struct b y = {&x, 4};
  x.b = &y;
  return x.b->a->b->w * 10 + y.a->v;
}
