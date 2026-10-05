/* Library qsort/bsearch driven by comparison callbacks, over ints,
   strings and structs.  Exercises: void* callbacks, casts from void*,
   struct arrays, const-qualified parameters, pointer comparison. */
#include <stdio.h>
#include <stdlib.h>

struct rec { int key; const char *name; double weight; };

static int cmp_int_asc(const void *a, const void *b)
{
  int x = *(const int *) a, y = *(const int *) b;
  return (x > y) - (x < y);
}

static int cmp_int_desc(const void *a, const void *b)
{
  return cmp_int_asc(b, a);
}

static int cmp_str(const void *a, const void *b)
{
  const char *x = *(const char * const *) a;
  const char *y = *(const char * const *) b;
  while (*x && *x == *y) { x++; y++; }
  return (int) (unsigned char) *x - (int) (unsigned char) *y;
}

static int cmp_rec(const void *a, const void *b)
{
  const struct rec *x = (const struct rec *) a;
  const struct rec *y = (const struct rec *) b;
  if (x->weight < y->weight) return -1;
  if (x->weight > y->weight) return 1;
  return x->key - y->key;
}

#define NI 200
static int ints[NI];

static const char *words[] = {
  "delta", "alpha", "echo", "charlie", "bravo", "foxtrot",
  "golf", "hotel", "india", "juliet", "kilo", "lima"
};
#define NW ((int) (sizeof(words) / sizeof(words[0])))

static struct rec recs[] = {
  { 3, "three", 2.5 }, { 1, "one", 9.25 }, { 4, "four", -1.5 },
  { 1, "uno", 9.25 },  { 5, "five", 0.0 }, { 9, "nine", 2.5 },
  { 2, "two", 100.0 }, { 6, "six", -7.75 }
};
#define NR ((int) (sizeof(recs) / sizeof(recs[0])))

int main(void)
{
  int i;
  unsigned st = 7u;
  int key = 500;
  int *found;

  for (i = 0; i < NI; i++) { st = st * 1103515245u + 12345u; ints[i] = (int) ((st >> 17) % 1000); }
  qsort(ints, NI, sizeof(int), cmp_int_asc);
  printf("asc:");
  for (i = 0; i < 10; i++) printf(" %d", ints[i]);
  printf(" ... %d\n", ints[NI - 1]);

  found = (int *) bsearch(&key, ints, NI, sizeof(int), cmp_int_asc);
  printf("bsearch %d -> %s\n", key, found ? "found" : "absent");
  key = ints[42];
  found = (int *) bsearch(&key, ints, NI, sizeof(int), cmp_int_asc);
  printf("bsearch %d -> %d\n", key, found ? *found : -1);

  qsort(ints, NI, sizeof(int), cmp_int_desc);
  printf("desc:");
  for (i = 0; i < 10; i++) printf(" %d", ints[i]);
  printf("\n");

  qsort((void *) words, NW, sizeof(words[0]), cmp_str);
  printf("words:");
  for (i = 0; i < NW; i++) printf(" %s", words[i]);
  printf("\n");

  qsort(recs, NR, sizeof(struct rec), cmp_rec);
  for (i = 0; i < NR; i++)
    printf("rec %d %-6s %.2f\n", recs[i].key, recs[i].name, recs[i].weight);

  return ints[0] % 128;
}
