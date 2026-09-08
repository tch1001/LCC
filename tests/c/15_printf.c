#include <stdio.h>
int main(void) {
  printf("int %d hex %x str %s char %c\n", -17, 255, "abc", 'Q');
  printf("long %ld ulong %lu\n", 1234567890123L, 18446744073709551615UL);
  printf("double %.4f %e\n", 3.14159265358979, 1.5e-8);
  return 0;
}
