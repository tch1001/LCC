#include "constants.h"
#include "constants.h"

#if defined(__COMPCERT__)
static int NAME = INC(INC(BA\
SE));
#else
#error missing target definition
#endif

int main(void) {
  return NAME/**/;
}
