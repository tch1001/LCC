/* An open-hashing string/int hash table and a singly linked list, both
   parameterised by function pointers (hash and compare).
   Exercises: struct with function-pointer members, malloc/free, pointer-to-
   pointer removal, string comparison, casts between void* and struct*. */
#include <stdio.h>
#include <stdlib.h>

typedef unsigned (*hashfn)(const char *);
typedef int (*cmpfn)(const char *, const char *);

struct entry {
  struct entry *next;
  const char *key;
  long value;
};

struct table {
  struct entry **buckets;
  unsigned nbuckets;
  unsigned count;
  hashfn hash;
  cmpfn  cmp;
};

static unsigned hash_djb2(const char *s)
{
  unsigned h = 5381u;
  while (*s) h = h * 33u + (unsigned char) *s++;
  return h;
}

static unsigned hash_fnv(const char *s)
{
  unsigned h = 2166136261u;
  while (*s) { h ^= (unsigned char) *s++; h *= 16777619u; }
  return h;
}

static int str_cmp(const char *a, const char *b)
{
  while (*a && *a == *b) { a++; b++; }
  return (int) ((unsigned char) *a) - (int) ((unsigned char) *b);
}

static void table_init(struct table *t, unsigned n, hashfn h, cmpfn c)
{
  unsigned i;
  t->buckets = (struct entry **) malloc(n * sizeof(struct entry *));
  for (i = 0; i < n; i++) t->buckets[i] = NULL;
  t->nbuckets = n;
  t->count = 0;
  t->hash = h;
  t->cmp = c;
}

static struct entry **table_slot(struct table *t, const char *key)
{
  struct entry **p = &t->buckets[t->hash(key) % t->nbuckets];
  while (*p != NULL && t->cmp((*p)->key, key) != 0) p = &(*p)->next;
  return p;
}

static void table_put(struct table *t, const char *key, long v)
{
  struct entry **p = table_slot(t, key);
  if (*p != NULL) { (*p)->value = v; return; }
  *p = (struct entry *) malloc(sizeof(struct entry));
  (*p)->next = NULL;
  (*p)->key = key;
  (*p)->value = v;
  t->count++;
}

static int table_get(struct table *t, const char *key, long *out)
{
  struct entry **p = table_slot(t, key);
  if (*p == NULL) return 0;
  *out = (*p)->value;
  return 1;
}

static int table_del(struct table *t, const char *key)
{
  struct entry **p = table_slot(t, key);
  struct entry *e = *p;
  if (e == NULL) return 0;
  *p = e->next;
  free(e);
  t->count--;
  return 1;
}

static void table_free(struct table *t)
{
  unsigned i;
  for (i = 0; i < t->nbuckets; i++) {
    struct entry *e = t->buckets[i];
    while (e != NULL) { struct entry *n = e->next; free(e); e = n; }
  }
  free(t->buckets);
  t->buckets = NULL;
}

/* linked list with a function-pointer visitor */
struct cell { struct cell *next; int v; };

static struct cell *cons(int v, struct cell *tl)
{
  struct cell *c = (struct cell *) malloc(sizeof(struct cell));
  c->v = v; c->next = tl; return c;
}

static long fold(struct cell *l, long (*f)(long, int), long acc)
{
  while (l) { acc = f(acc, l->v); l = l->next; }
  return acc;
}

static long add_f(long a, int x) { return a + x; }
static long max_f(long a, int x) { return x > a ? x : a; }

static char names[64][8];

int main(void)
{
  struct table t1, t2;
  struct cell *l = NULL;
  long v;
  int i;

  for (i = 0; i < 64; i++) {
    names[i][0] = 'k';
    names[i][1] = (char) ('a' + i / 26);
    names[i][2] = (char) ('a' + i % 26);
    names[i][3] = 0;
  }

  table_init(&t1, 17, hash_djb2, str_cmp);
  table_init(&t2, 31, hash_fnv,  str_cmp);
  for (i = 0; i < 64; i++) { table_put(&t1, names[i], i * i); table_put(&t2, names[i], i * i); }
  printf("counts %u %u\n", t1.count, t2.count);
  for (i = 0; i < 64; i += 9) {
    long a = -1, b = -1;
    table_get(&t1, names[i], &a);
    table_get(&t2, names[i], &b);
    printf("%s -> %ld %ld\n", names[i], a, b);
  }
  for (i = 0; i < 64; i += 2) { table_del(&t1, names[i]); }
  printf("after delete %u\n", t1.count);
  printf("missing lookup: %d\n", table_get(&t1, names[0], &v));
  printf("hash of \"kaa\": %u %u\n", hash_djb2("kaa"), hash_fnv("kaa"));
  table_free(&t1);
  table_free(&t2);

  for (i = 1; i <= 100; i++) l = cons(i * (i % 7 - 3), l);
  printf("sum %ld max %ld\n", fold(l, add_f, 0), fold(l, max_f, -1000000));
  while (l) { struct cell *n = l->next; free(l); l = n; }
  return (int) (fold(NULL, add_f, 77) % 128);
}
