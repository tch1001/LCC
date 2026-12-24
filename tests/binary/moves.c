/* Large structures are copied by REP MOVSL, MOVSW and MOVSB: between
   variables and the stack in all directions, with addresses inside. */
struct part { int xs[17]; char tail[3]; };
struct link { struct link *next; long pad[9]; int n; };

struct part store, other;
struct link first, second;

int sum(struct part *p) {
  int i, s = 0;
  for (i = 0; i < 17; i++) s += p->xs[i];
  return s + p->tail[0] + 2 * p->tail[1] + 3 * p->tail[2];
}

int turn(struct part *from, struct part *to, int k) {
  struct part mine = *from;
  mine.xs[k] += k;
  mine.tail[k % 3] ^= 5;
  *to = mine;
  return k == 0 ? sum(to) : turn(to, from, k - 1);
}

int main(void) {
  struct part a, b;
  struct link local, copy;
  int i;
  for (i = 0; i < 17; i++) a.xs[i] = 3 * i + 1;
  for (i = 0; i < 3; i++) a.tail[i] = i + 7;
  store = a;
  other = store;
  b = other;
  first.next = &second;
  first.n = 5;
  second = first;
  local = second;
  local.next = &local;
  local.n = 11;
  copy = local;
  copy.next->n += copy.n;
  return turn(&a, &b, 6) + 3 * turn(&store, &b, 3) + second.next->n + local.n + copy.n;
}
