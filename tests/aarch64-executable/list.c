void *malloc(unsigned long);
void free(void *);
int putchar(int);
struct list { int value; struct list *next; };
struct list *cons(int v, struct list *l) {
  struct list *p = malloc(sizeof(struct list));
  p->value = v;
  p->next = l;
  return p;
}
int main(void) {
  struct list *l = 0;
  int i, s = 0;
  for (i = 0; i < 10; i++) l = cons(i, l);
  while (l) {
    struct list *n = l->next;
    putchar('0' + l->value);
    s += l->value;
    free(l);
    l = n;
  }
  putchar('\n');
  return s;
}
