/* Functions of the C library which write memory: to variables, to arrays and
   structures on the stack, to the ends of blocks from malloc, and between
   them. Copied structures hold addresses. Results point into all of these. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>

struct entry { char name[12]; struct entry *next; char *text; short count; };

static char table[40] = "one";
static struct entry first = { "first", &first, table + 1, 7 };
static int numbers[6] = { 5, 4, 3, 2, 1, 0 };

static struct entry *copied(const struct entry *e)
{
  struct entry *r = malloc(sizeof(struct entry));
  if (r == NULL) exit(3);
  return memcpy(r, e, sizeof(struct entry));
}

/* The buffer is that of the caller. */
static int join(char *to, const char *a, const char *b)
{
  strcpy(to, a);
  strcat(to, "-");
  strncat(to, b, 3);
  return strlen(to);
}

static int deep(int n, char *out)
{
  char here[24];
  char *p;
  if (n == 0) { *out = 0; return 0; }
  sprintf(here, "%d:%s,", n, n % 2 ? "odd" : "even");
  n = deep(n - 1, out);
  p = strchr(here, ':');
  *p = '=';
  strcat(out, here);
  return n + (p - here);
}

int main(void)
{
  char buffer[64];
  int squares[6];
  struct entry local = first, *e, *f;
  char *p;
  int i, n;

  n = join(buffer, table, "three");
  printf("%s %d\n", buffer, n);

  strcpy(table + 4, buffer);
  memmove(table + 6, table + 4, 8);
  printf("%s %s\n", table, table + 4);

  strncpy(local.name, "a longer name", sizeof(local.name) - 1);
  local.next = &first;
  e = copied(&local);
  f = copied(&first);
  e->next = f;
  strcpy(f->name, "second");
  memcpy(&local, f, sizeof(local));
  printf("%s %s %s %s %d\n", e->name, e->next->name, local.name, local.next->name, e->count + local.count);
  printf("%s %d\n", local.text, e->next->next == &first);

  for (i = 0; i < 6; i++) squares[i] = i * i;
  memcpy(numbers + 1, squares + 2, 4 * sizeof(int));
  memset(squares, 0, sizeof(squares));
  for (i = n = 0; i < 6; i++) n = n * 10 + numbers[i] + squares[i];
  printf("%d\n", n);

  n = deep(5, buffer);
  printf("%s %d\n", buffer, n);
  p = strrchr(buffer, '=');
  *p = 0;
  printf("%s %s %d\n", buffer, p + 1, strcmp(buffer, p + 1) < 0);
  p = strstr(buffer, "even");
  n = snprintf(buffer + 40, 6, "%s", p);
  printf("%s %d\n", buffer + 40, n);
  p = memchr(buffer, 'x', 20);
  if (p != NULL) return 1;

  n = memcmp(e, f, 4) != 0;
  free(f);
  memset(e, 'z', 5);
  e->name[5] = 0;
  n += atoi("  42 ") + strlen(e->name) + toupper('a');
  free(e);
  return n;
}
