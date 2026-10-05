/* Binary trees: malloc/free, recursive allocation and deallocation.
   Exercises: struct with self-pointers, malloc/free, deep recursion. */
#include <stdio.h>
#include <stdlib.h>

typedef struct node {
  struct node *left;
  struct node *right;
  int item;
} node;

static long allocated = 0;
static long freed = 0;

static node *new_node(node *l, node *r, int item)
{
  node *n = (node *) malloc(sizeof(node));
  if (n == NULL) { printf("out of memory\n"); exit(1); }
  n->left = l;
  n->right = r;
  n->item = item;
  allocated++;
  return n;
}

static node *bottom_up_tree(int item, int depth)
{
  if (depth > 0)
    return new_node(bottom_up_tree(2 * item - 1, depth - 1),
                    bottom_up_tree(2 * item, depth - 1),
                    item);
  return new_node(NULL, NULL, item);
}

static int item_check(node *t)
{
  if (t->left == NULL) return t->item;
  return t->item + item_check(t->left) - item_check(t->right);
}

static int depth_of(node *t)
{
  int a, b;
  if (t->left == NULL) return 1;
  a = depth_of(t->left);
  b = depth_of(t->right);
  return 1 + (a > b ? a : b);
}

static void delete_tree(node *t)
{
  if (t->left != NULL) {
    delete_tree(t->left);
    delete_tree(t->right);
  }
  free(t);
  freed++;
}

int main(void)
{
  int min_depth = 4;
  int max_depth = 12;
  int stretch_depth = max_depth + 1;
  int depth;
  node *long_lived;

  {
    node *stretch = bottom_up_tree(0, stretch_depth);
    printf("stretch tree of depth %d\t check: %d\n",
           stretch_depth, item_check(stretch));
    delete_tree(stretch);
  }

  long_lived = bottom_up_tree(0, max_depth);

  for (depth = min_depth; depth <= max_depth; depth += 2) {
    int iterations = 1 << (max_depth - depth + min_depth);
    int check = 0;
    int i;
    for (i = 1; i <= iterations; i++) {
      node *a = bottom_up_tree(i, depth);
      node *b = bottom_up_tree(-i, depth);
      check += item_check(a) + item_check(b);
      delete_tree(a);
      delete_tree(b);
    }
    printf("%d\t trees of depth %d\t check: %d\n",
           iterations * 2, depth, check);
  }

  printf("long lived tree of depth %d\t check: %d\t height: %d\n",
         max_depth, item_check(long_lived), depth_of(long_lived));
  delete_tree(long_lived);
  printf("allocated %ld, freed %ld, leak %ld\n",
         allocated, freed, allocated - freed);
  return (int)(allocated % 97);
}
