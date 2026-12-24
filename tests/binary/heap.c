/* Blocks from malloc in a list, a tree and a table which grows. Regions are
   used again after free, and a block without bytes is not null. */
#include <stdlib.h>

struct node { struct node *left, *right; int key; short weight; };

static struct node *insert(struct node *t, int key)
{
  if (t == NULL) {
    t = malloc(sizeof(struct node));
    t->left = t->right = NULL;
    t->key = key;
    t->weight = (short) (key * 3);
    return t;
  }
  if (key < t->key) t->left = insert(t->left, key);
  else t->right = insert(t->right, key);
  return t;
}

static int discard(struct node *t)
{
  int n;
  if (t == NULL) return 0;
  n = discard(t->left) + t->weight + discard(t->right);
  free(t);
  return n;
}

struct node *kept;
int *cells;
int count, room;

static void push(int x)
{
  if (count == room) {
    int i, *more = malloc((2 * room + 1) * sizeof(int));
    for (i = 0; i < count; i++) more[i] = cells[i];
    free(cells);
    cells = more;
    room = 2 * room + 1;
  }
  cells[count++] = x;
}

int main(void)
{
  int i, sum;
  struct node *t = NULL;
  void *none = malloc(0);
  for (i = 0; i < 9; i++) t = insert(t, (i * 5) % 9);
  sum = discard(t);
  for (i = 0; i < 5; i++) kept = insert(kept, (i * 3) % 5);
  for (i = 0; i < 6; i++) push(i * i - sum);
  sum = sum + cells[5] + kept->right->key + (none != NULL);
  free(none);
  free(NULL);
  return sum;
}
