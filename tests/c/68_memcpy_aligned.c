/* Directly exercise CompCert's aligned block-copy builtin for odd, small,
   and out-of-line copy sizes.  Source and destination never overlap. */
#include <stdio.h>

union block {
  unsigned long long force_alignment;
  unsigned char bytes[96];
};

int main(void)
{
  union block source;
  union block destination;
  unsigned long long hash = 1469598103934665603ULL;
  int mismatches = 0;
  int i;

  for (i = 0; i < 96; ++i) {
    source.bytes[i] = (unsigned char) (i * 37 + 11);
    destination.bytes[i] = 0xa5u;
  }

  __builtin_memcpy_aligned(destination.bytes, source.bytes, 3, 1);
  __builtin_memcpy_aligned(destination.bytes + 8, source.bytes + 8, 24, 8);
  __builtin_memcpy_aligned(destination.bytes + 32, source.bytes + 32, 64, 8);

  for (i = 0; i < 96; ++i) {
    unsigned char expected = (i < 3 || i >= 8) ? source.bytes[i] : 0xa5u;
    if (destination.bytes[i] != expected) ++mismatches;
    hash = (hash ^ destination.bytes[i]) * 1099511628211ULL;
  }

  printf("edges %u %u %u %u %u %u\n",
         destination.bytes[0], destination.bytes[2], destination.bytes[3],
         destination.bytes[7], destination.bytes[8], destination.bytes[95]);
  printf("hash %llu mismatches %d\n", hash, mismatches);
  return mismatches == 0 ? 0 : 1;
}
