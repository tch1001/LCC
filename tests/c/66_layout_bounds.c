// FLAGS: -fpacked-structs
#include <stddef.h>
#include <stdio.h>

struct bits {
  int head;
  unsigned low : 3;
  unsigned high : 5;
  char tail;
};

struct zero_width {
  char first;
  unsigned : 0;
  char last;
};

struct packed_pair {
  char byte;
  int word;
} __packed__(1);

struct flexible {
  int length;
  char contents[];
};

int main(void)
{
  int values[300] = {[0] = 7, [255] = 11, [256] = 13, [299] = 17};
  struct bits fields = {19, 5, 23, 29};
  struct packed_pair packed = {31, 1234567};
  unsigned checksum = 0;
  int index;
  for (index = 0; index < 300; ++index)
    checksum += (unsigned)(index + 1) * (unsigned)values[index];
  printf("%lu %lu %lu %lu %lu %lu %lu\n",
         (unsigned long)sizeof(struct bits),
         (unsigned long)offsetof(struct bits, tail),
         (unsigned long)sizeof(struct zero_width),
         (unsigned long)offsetof(struct zero_width, last),
         (unsigned long)sizeof(struct packed_pair),
         (unsigned long)offsetof(struct packed_pair, word),
         (unsigned long)sizeof(struct flexible));
  printf("%u %d %u %u %d %d %d\n", checksum, fields.head,
         fields.low, fields.high, fields.tail, packed.byte, packed.word);
  return values[299] == 17 && checksum == 11264 ? 0 : 1;
}
