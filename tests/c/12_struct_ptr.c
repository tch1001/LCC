struct Node { int v; struct Node *next; };
int sum(struct Node *n) { int s = 0; while (n) { s += n->v; n = n->next; } return s; }
int main(void) {
  struct Node c = {3, 0}, b = {2, &c}, a = {1, &b};
  return sum(&a) * 7;
}
