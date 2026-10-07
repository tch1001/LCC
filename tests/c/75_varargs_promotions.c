/* Default argument promotions and exact va_arg type matching. */
#include <stdarg.h>
#include <stdio.h>

enum shade { SHADE_BLUE = 17 };

static int check_promotions(int marker, ...)
{
  va_list arguments;
  int signed_byte;
  int unsigned_byte;
  int signed_short;
  int unsigned_short;
  int enum_value;
  double promoted_float;
  double ordinary_double;
  long long wide_signed;
  unsigned long long wide_unsigned;
  const char *text;

  va_start(arguments, marker);
  signed_byte = va_arg(arguments, int);
  unsigned_byte = va_arg(arguments, int);
  signed_short = va_arg(arguments, int);
  unsigned_short = va_arg(arguments, int);
  enum_value = va_arg(arguments, int);
  promoted_float = va_arg(arguments, double);
  ordinary_double = va_arg(arguments, double);
  wide_signed = va_arg(arguments, long long);
  wide_unsigned = va_arg(arguments, unsigned long long);
  text = va_arg(arguments, const char *);
  va_end(arguments);

  printf("promoted %d %d %d %d %d %.2f %.2f %lld %llu %s\n",
         signed_byte, unsigned_byte, signed_short, unsigned_short, enum_value,
         promoted_float, ordinary_double, wide_signed, wide_unsigned, text);
  return marker == 91 && signed_byte == -7 && unsigned_byte == 250
      && signed_short == -1234 && unsigned_short == 54321
      && enum_value == SHADE_BLUE && promoted_float == 1.25
      && ordinary_double == -2.5 && wide_signed == -4000000000LL
      && wide_unsigned == 9000000000ULL && text[0] == 'o' && text[1] == 'k'
      && text[2] == '\0';
}

int main(void)
{
  signed char signed_byte = -7;
  unsigned char unsigned_byte = 250;
  short signed_short = -1234;
  unsigned short unsigned_short = 54321;
  float single = 1.25f;

  return check_promotions(91, signed_byte, unsigned_byte,
                          signed_short, unsigned_short, SHADE_BLUE,
                          single, -2.5, -4000000000LL, 9000000000ULL, "ok")
       ? 0 : 1;
}
