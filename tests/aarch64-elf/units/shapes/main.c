#include "print.h"
#include "shape.h"

static struct shape copies[8];
static int put = 5;

int main(void)
{
  int i;
  double all = 0;
  for (i = 0; i < shape_count; i++) {
    copies[i] = shapes[i];
    scale(&copies[i], i + 0.5);
    print_string(shapes[i].name);
    print_string(" ");
    print_fixed(shapes[i].area(&shapes[i]), 4);
    print_string(" ");
    print_fixed(copies[i].area(&copies[i]), 6);
    print_string("\n");
    all += copies[i].area(&copies[i]) - put;
  }
  print_fixed(all, 3);
  print_string("\n");
  print_long(-9223372036854775807L - 1);
  print_string("\n");
  return printed;
}
