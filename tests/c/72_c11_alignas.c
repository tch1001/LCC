// FLAGS: -std=c11
/* C11 alignment specifiers on globals, arrays, and members, plus
   the corresponding static layout and run-time address guarantees. */
#include <stddef.h>
#include <stdio.h>

_Alignas(32) static unsigned char global_byte;
_Alignas(double) static char double_aligned[3];

struct aligned_fields {
  char lead;
  _Alignas(16) unsigned char payload[3];
  short tail;
};

int main(void)
{
  struct aligned_fields object = { 1, { 2, 3, 4 }, 5 };
  unsigned long global_mod = (unsigned long) &global_byte % 32UL;
  unsigned long double_mod = (unsigned long) double_aligned % 8UL;

  global_byte = 7;
  double_aligned[0] = 8;

  printf("align %lu %lu %lu\n",
         (unsigned long) __alignof__(unsigned char),
         (unsigned long) __alignof__(double),
         (unsigned long) __alignof__(struct aligned_fields));
  printf("layout %lu %lu %lu address-mod %lu %lu values %u %d\n",
         (unsigned long) sizeof(struct aligned_fields),
         (unsigned long) offsetof(struct aligned_fields, payload),
         (unsigned long) offsetof(struct aligned_fields, tail),
         global_mod, double_mod,
         (unsigned) object.payload[2], object.tail);

  return __alignof__(unsigned char) == 1
      && __alignof__(double) == 8
      && __alignof__(struct aligned_fields) == 16
      && sizeof(struct aligned_fields) == 32
      && offsetof(struct aligned_fields, payload) == 16
      && offsetof(struct aligned_fields, tail) == 20
      && global_mod == 0 && double_mod == 0
      && global_byte == 7 && double_aligned[0] == 8
      && object.payload[2] == 4 && object.tail == 5 ? 0 : 1;
}
