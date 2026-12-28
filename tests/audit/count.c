/* The model of write always writes all bytes. If the standard output is a
   device without room (/dev/full), the kernel writes none and the program
   returns 1. */
#include <unistd.h>
int main(void) {
  return write(1, "x\n", 2) == 2 ? 0 : 1;
}
