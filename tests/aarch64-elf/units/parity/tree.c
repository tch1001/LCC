#include "parity.h"

int depth;
static struct node nodes[1024];
static int next;

struct node *tree(int height)
{
  struct node *t = &nodes[next++];
  if (height > 0) {
    t->left = tree(height - 1);
    t->right = height % 3 ? tree(height - 1) : 0;
  }
  t->key = next * 7;
  return t;
}

unsigned walk(struct node *t, unsigned (*f)(unsigned))
{
  static int level;
  unsigned n;
  if (!t) return 0;
  if (++level > depth) depth = level;
  n = f(walk(t->left, f)) ^ (t->key + walk(t->right, f));
  level--;
  return n;
}
