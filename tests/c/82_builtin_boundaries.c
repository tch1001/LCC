/* Defined endpoint inputs for bit builtins plus zero/small aligned copies. */
#include <stdio.h>

union aligned_block {
  unsigned long long alignment;
  unsigned char bytes[128];
};

int main(void)
{
  union aligned_block source;
  union aligned_block destination;
  unsigned high_bit = 0x80000000U;
  unsigned all_bits = 0xffffffffU;
  unsigned long long high_longlong = 0x8000000000000000ULL;
  int counts;
  int selected_false;
  long long selected_true;
  long expected;
  int index;

  for (index = 0; index < 128; ++index) {
    source.bytes[index] = (unsigned char) (index ^ 0x5a);
    destination.bytes[index] = 0xa5U;
  }

  __builtin_memcpy_aligned(destination.bytes, source.bytes, 0, 1);
  __builtin_memcpy_aligned(destination.bytes, source.bytes, 1, 1);
  __builtin_memcpy_aligned(destination.bytes + 8, source.bytes + 8, 120, 8);
  __builtin_membar();

  counts = __builtin_clz(1U) + __builtin_clz(high_bit)
         + __builtin_clz(all_bits) + __builtin_ctz(1U)
         + __builtin_ctz(high_bit) + __builtin_ctz(all_bits)
         + __builtin_clzll(1ULL) + __builtin_clzll(high_longlong)
         + __builtin_ctzll(1ULL) + __builtin_ctzll(high_longlong);
  selected_false = __builtin_sel(0, 11, 22);
  selected_true = __builtin_sel(7, -9LL, 13LL);
  expected = __builtin_expect(1234L, 0L);

  printf("builtins %d %d %lld %ld swap %08x %016llx\n",
         counts, selected_false, selected_true, expected,
         __builtin_bswap32(0x01000080U),
         __builtin_bswap64(0x0100000000000080ULL));
  printf("copy %u %u %u\n",
         destination.bytes[0], destination.bytes[1], destination.bytes[127]);
  return counts == 188 && selected_false == 22 && selected_true == -9
      && expected == 1234L
      && __builtin_bswap32(0x01000080U) == 0x80000001U
      && __builtin_bswap64(0x0100000000000080ULL) == 0x8000000000000001ULL
      && destination.bytes[0] == 0x5aU
      && destination.bytes[1] == 0xa5U
      && destination.bytes[127] == (unsigned char) (127 ^ 0x5a) ? 0 : 1;
}
