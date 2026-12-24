/* A library in its own unit. */
#include "print.h"

int printed;
static char buffer[24];
static int count;

static void put(int c) { putchar(c); printed++; }

void print_string(const char *s) { while (*s) put(*s++); }

void print_long(long n)
{
  unsigned long m = n < 0 ? -(unsigned long) n : n;
  count = 0;
  do buffer[count++] = '0' + m % 10; while (m /= 10);
  if (n < 0) buffer[count++] = '-';
  while (count > 0) put(buffer[--count]);
}

void print_fixed(double x, int digits)
{
  double unit = 1;
  long whole;
  int i;
  for (i = 0; i < digits; i++) unit *= 10;
  if (x < 0) { put('-'); x = -x; }
  whole = (long) (x * unit + 0.5);
  print_long(whole / (long) unit);
  put('.');
  for (i = 0; i < digits; i++) { unit /= 10; put('0' + whole / (long) unit % 10); }
}
