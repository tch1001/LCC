/* The other two files define what this one declares. */
#include "table.h"

/* In table.c. The one in scale.c is private. */
int rank(const struct entry *e);

static struct entry entries[4] = { { 7, "seven" }, { 2, "two" }, { 5, "five" }, { 11, "eleven" } };
static const char *count = "count";
static int step(const char *s) { int n = 0; while (*s) n = n * 31 + *s++; return n; }

int main(void) {
  int i, h = step(count);
  for (i = 0; i < 4; i++) insert(&entries[i]);
  for (i = 0; i < 12; i++) {
    const struct entry *e = find(i);
    if (e) h = h * 17 + step(e->name);
  }
  h += (int) (scale(123456789012345ULL, 2.5) >> 7) + powers[3] + lookups;
  h = h * 17 + rank(find(5));
  return (h & 0x7fffffff) % 251;
}
