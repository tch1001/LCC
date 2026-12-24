/* A list, with a private variable and a private function whose names other
   files use for something else. */
#include "table.h"

struct entry *first;
int lookups;
static int count = 3;

static int step(int x) { count += x; return count; }

void insert(struct entry *e) {
  struct entry **p = &first;
  while (*p && (*p)->key < e->key) p = &(*p)->next;
  e->next = *p;
  *p = e;
  step(1);
}

const struct entry *find(int key) {
  const struct entry *e;
  for (e = first; e; e = e->next) {
    lookups += step(0) > 0;
    if (e->key == key) return e;
  }
  return 0;
}

int rank(const struct entry *e) {
  int n = 0;
  for (; e; e = e->next) n++;
  return n;
}
