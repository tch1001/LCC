// FLAGS: -DNATIVE_HEAP
/* malloc and free as the compiler and the theorem know them. */
#include <stdio.h>
#undef malloc
#undef free
void *malloc(unsigned long);
void free(void *);

struct node { struct node *left, *right; int key; };

static struct node *insert(struct node *t, int key)
{
  if (!t) {
    t = malloc(sizeof *t);
    t->left = t->right = 0;
    t->key = key;
  } else if (key < t->key) t->left = insert(t->left, key);
  else if (key > t->key) t->right = insert(t->right, key);
  return t;
}

static int count, sum;

static void walk(struct node *t)
{
  if (!t) return;
  walk(t->left);
  count++;
  sum = sum * 31 + t->key;
  walk(t->right);
  free(t);
}

int main(void)
{
  struct node *t = 0;
  unsigned x = 1;
  char *blocks[40];
  int k, wrong = 0;
  for (k = 0; k < 5000; k++) {
    x = x * 1103515245 + 12345;
    t = insert(t, x >> 12 & 0xffff);
  }
  walk(t);
  printf("%d nodes, %d\n", count, sum);
  /* blocks of all sizes are disjoint and aligned */
  for (k = 0; k < 40; k++) {
    int i, n = k * k * 7;
    blocks[k] = malloc(n);
    if ((unsigned long) blocks[k] % 16) wrong++;
    for (i = 0; i < n; i++) blocks[k][i] = k + i;
  }
  for (k = 0; k < 40; k++) {
    int i, n = k * k * 7;
    for (i = 0; i < n; i++) wrong += blocks[k][i] != (char) (k + i);
    if (k % 3) free(blocks[k]);
  }
  free(0);
  /* a large block */
  {
    long *p = malloc(50000000), total = 0;
    for (k = 0; k < 6250000; k += 4099) p[k] = k;
    for (k = 0; k < 6250000; k += 4099) total += p[k];
    free(p);
    printf("%d wrong, %ld\n", wrong, total);
  }
  return count & 63;
}
