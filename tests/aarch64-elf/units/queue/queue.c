#include "queue.h"
struct cell { struct cell *next; long value; };
struct queue { struct cell *first, **last; };
unsigned long cells;

struct queue *queue(void)
{
  struct queue *q = malloc(sizeof *q);
  q->first = 0;
  q->last = &q->first;
  return q;
}

void put(struct queue *q, long value)
{
  struct cell *c = malloc(sizeof *c);
  c->next = 0;
  c->value = value;
  *q->last = c;
  q->last = &c->next;
  cells++;
}

long take(struct queue *q)
{
  struct cell *c = q->first;
  long value = c->value;
  q->first = c->next;
  if (!q->first) q->last = &q->first;
  free(c);
  return value;
}

int empty(const struct queue *q) { return !q->first; }
