/* Strings are bytes for printf, also in the interpreter. */
#include <stdio.h>

int main(void) {
  int n = printf("caf\xc3\xa9 %s %c\n", "\xff\x80", 0xe9);
  printf("%d\n", n);
  return 0;
}
