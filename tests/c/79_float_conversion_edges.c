/* In-range floating-to-integer edges and exact integer/floating round trips. */
#include <stdio.h>

static int to_int(double value) __attribute__((noinline));
static unsigned to_unsigned(double value) __attribute__((noinline));
static long long to_longlong(double value) __attribute__((noinline));
static unsigned long long to_ulonglong(double value) __attribute__((noinline));
static int float_to_int(float value) __attribute__((noinline));
static unsigned float_to_unsigned(float value) __attribute__((noinline));
static float to_float(double value) __attribute__((noinline));

static int to_int(double value) { return (int) value; }
static unsigned to_unsigned(double value) { return (unsigned) value; }
static long long to_longlong(double value) { return (long long) value; }
static unsigned long long to_ulonglong(double value)
{
  return (unsigned long long) value;
}
static int float_to_int(float value) { return (int) value; }
static unsigned float_to_unsigned(float value) { return (unsigned) value; }
static float to_float(double value) { return (float) value; }

int main(void)
{
  int minimum = to_int(-2147483648.0);
  int maximum = to_int(2147483647.0);
  int positive_truncation = to_int(12345.875);
  int negative_truncation = to_int(-12345.875);
  unsigned unsigned_maximum = to_unsigned(4294967295.0);
  long long signed_exact = to_longlong(-4503599627370496.0);
  unsigned long long unsigned_exact = to_ulonglong(9007199254740992.0);
  int float_high = float_to_int(2147483520.0f);
  unsigned float_unsigned_high = float_to_unsigned(4294967040.0f);
  float exact_single = to_float(65536.5);

  printf("int %d %d %d %d unsigned %u\n",
         minimum, maximum, positive_truncation, negative_truncation,
         unsigned_maximum);
  printf("wide %lld %llu float %d %u %.1f\n",
         signed_exact, unsigned_exact, float_high, float_unsigned_high,
         (double) exact_single);
  return minimum == (-2147483647 - 1) && maximum == 2147483647
      && positive_truncation == 12345 && negative_truncation == -12345
      && unsigned_maximum == 4294967295U
      && signed_exact == -4503599627370496LL
      && unsigned_exact == 9007199254740992ULL
      && float_high == 2147483520
      && float_unsigned_high == 4294967040U
      && exact_single == 65536.5f ? 0 : 1;
}
