// FLAGS: -DNATIVE_HEAP
/* More memory than the arena has: the process may do the beginning of this
   and then fault in malloc. */
#include <stdio.h>
#undef malloc
#undef free
void *malloc(unsigned long);
void free(void *);

int main(void)
{
  int k;
  for (k = 0; k < 20; k++) {
    char *p = malloc(100000000);
    p[k] = 'a' + k;
    putchar(p[k]);
    free(p);
  }
  putchar('\n');
  return 0;
}
