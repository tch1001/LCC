/* The events are those of the calls, in their order: printf, then write.
   The C library keeps the bytes of printf until the process ends, so the
   bytes reach the file in the other order. */
#include <stdio.h>
#include <unistd.h>
int main(void) {
  printf("first ");
  write(1, "second\n", 7);
  return 0;
}
