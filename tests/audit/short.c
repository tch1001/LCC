/* The model of printf ignores `hh` and `h`, as CompCert's interpreter does:
   it prints 300 and 70000. The C library prints 44 and 4464. */
#include <stdio.h>
int main(void) {
  printf("%hhd %hd\n", 300, 70000);
  return 0;
}
