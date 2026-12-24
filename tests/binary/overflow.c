/* memset writes the byte before the array. In the image this belongs to a
   register which the function has saved, so the run has to show that external
   functions write to data only. This program has to be refused. */
#include <string.h>

int identity(int n) { return n; }

int spill(int n)
{
  char b[8];
  int kept = identity(n);
  memset(b - identity(1), 1, 8);
  return identity(b[3]) + kept;
}

int main(void)
{
  return spill(3);
}
